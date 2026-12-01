# MONAD

MONAD studies what a description can tell apart and which distinctions survive compression or a change of description. Its Lean library defines and proves mathematical results. A paper explains them, and a small Rust kernel provides types and numerical operations for other research code.

Use the Rust kernel to compare finite observation laws from a local checkout. Use Lean to follow a proof or extend the formal library. [Descriptions and repair](https://causality.in/monad/descriptions-and-repair/) and its [four-state worked example](https://causality.in/monad/what-a-summary-preserves/) explain the research without requiring a build. The name is short for Minimal Ontological Notions for Axiomatic Distinction. Category theory and programming languages use “monad” for a different concept.

## MONAD has three surfaces

Lean owns the formal definitions and proofs. Each mathematical module has a matching TeX chapter, so the paper explains the same objects and results. The Rust kernel represents only part of a finite observer model. Read [the kernel guide](kernel.md#what-the-kernel-types-establish) for what its type names and operations establish.

MONAD runs in a caller’s process. There is no daemon, CLI or service to start.

<a id="the-mathematics-is-partly-proved-and-nothing-is-published"></a>

## Read the paper and the proofs

[Download the released paper](https://github.com/getHarshOnline/MONAD/releases/download/v0.1.0/MONAD.pdf) or open the [Lean library guide](../formal/README.md).

The Lean library and paper share 42 mathematical modules. The correspondence checker links 82 displayed proofs to Lean declarations. The [coverage register](../formal/coverage.toml) tracks the open proof and review work.

> [!IMPORTANT]
>
> **Build from a source checkout.** Use the Rust crate directly from `kernel/`. The Lean library and paper build from `formal/` and `paper/`. The wider SDKs and integrations are designs.

## Read these pages next

::::card-group

:::card

[Use the Rust kernel](kernel.md#a-first-rust-call)

Create a consumer project and compare two finite probability distributions.

:::

:::card

[Read a theorem in Lean](mathematics.md#read-a-preservation-claim-in-lean)

Translate the four-state example into definitions and inspect the preservation and quotient results.

:::

:::card

[Prepare the toolchains](getting-started.md)

Build the kernel, Lean library or paper and understand what each check covers.

:::

:::card

[Find a formal definition](../formal/README.md#contents)

Look up the mathematical modules and the notation that connects Lean to the paper.

:::

::::

The [repository overview](../README.md) explains the dependency direction and licensing. Return to [the product explanation](https://causality.in/monad/descriptions-and-repair/) for the broader research question.

The [library design](library-design.md) explains the planned language interfaces, shared scene records and acceleration, and what must exist before they are implemented.

Maintainers follow `docs/stage-checks.md` in the source checkout when a Causality candidate uses MONAD. It lists what to record for each connection between the repositories, and separates resolved dependencies from mathematical correspondence.
