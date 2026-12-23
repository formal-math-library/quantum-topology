/-
The standard classical r-matrix of a Lie algebra with an invariant form and a system of simple
roots.
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Canon.Lie.Casimir
import Canon.Lie.Root
import Canon.Lie.RootLength

/-!
# The standard classical r-matrix

Let `L` be a reductive Lie algebra, `H` a split Cartan subalgebra, `κ` a nondegenerate invariant
symmetric form and `α` a system of simple roots. The standard r-matrix is
`r = ½ t₀ + ∑ e_β ⊗ f_β`, the sum over the positive roots `β`, with root vectors `e_β` of `β`,
`f_β` of `-β` and `κ (e_β, f_β) = 1`, for the Casimir tensor `t₀` of the restriction of `κ` to
`H`. It is the tensor `r` with `r + r₂₁` the Casimir tensor of `κ` and with `r - ½ t₀` in
`𝔫₊ ⊗ 𝔫₋`.

## Main definitions

* `LieSubalgebra.positiveRootSpan H α`: the span `𝔫₊` of the root vectors of the positive roots.
* `LieSubalgebra.IsStandardRMatrix H κ α r`: `r` is the standard r-matrix.
* `LieSubalgebra.IsChevalleyGenerators H α e f`: for a Cartan subalgebra `H` and a base `α` of
  the roots, root vectors of the `α i` and `-α i` that form `sl₂`-triples with the coroots in `H`,
  commute for different roots and generate `L` with `H`.
-/

open TensorProduct

noncomputable section

namespace LieSubalgebra

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

/-- The span of the root vectors of the roots that are combinations of the linear forms `α i`
with natural coefficients: `𝔫₊` when `α` is a base of the roots, and `𝔫₋` for `-α`. -/
def positiveRootSpan {ι : Type*} [Fintype ι] (α : ι → Module.Dual K H) : Submodule K L :=
  Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H, ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x}

/-- The families `e`, `f` are **Chevalley generators** of `L` for the simple roots `α` with respect
to the Cartan subalgebra `H`, in characteristic zero: `H` is a Cartan subalgebra and `α` a base of
the roots (`IsRootBase`); `e i` is a root vector of `α i` and `f i` one of `-α i`, normalised so
that `h i = ⁅e i, f i⁆`, an element of `H`, is the simple coroot, that is, `α i (h i) = 2`: with
it they form an `sl₂`-triple. Further, `e i` and `f j` commute for `i ≠ j`, and `H` with all
`e i`, `f i` generates `L`. For an invariant symmetric form the normalisation says that
`κ (e i, f i)` is `2 / (α i, α i)`.

See more: standard textbooks
See more: kirillov-jr-lie-groups-lie-algebras p.107
See more: kirillov-jr-lie-groups-lie-algebras p.87
Convention: for reductive `L`, elsewhere the same clauses are the default; characteristic zero; the `h i` are given by the brackets and the whole of `H`, which contains the centre, is among the generators. -/
def IsChevalleyGenerators [CharZero K] {ι : Type*} [Fintype ι] (α : ι → Module.Dual K H)
    (e f : ι → L) : Prop :=
  H.IsRootBase α ∧
  (∀ i, ⁅e i, f i⁆ ∈ H ∧ IsSl2Triple ⁅e i, f i⁆ (e i) (f i) ∧
    ∀ x : H, ⁅(x : L), e i⁆ = α i x • e i ∧ ⁅(x : L), f i⁆ = -(α i x • f i)) ∧
  (∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) ∧
  lieSpan K L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤

/-- The tensor `r` is the **standard classical r-matrix** of the form `κ` on the Lie algebra `L`,
the subalgebra `H` and the simple roots `α`, in characteristic zero: `r + r₂₁` is the Casimir
tensor of `κ`, and `r - ½ t₀`, for the Casimir tensor `t₀` of the restriction of `κ` to `H`, is a
sum of tensors `e ⊗ f` with `e` in `𝔫₊` and `f` in `𝔫₋`. So `r = ½ t₀ + ∑ e_β ⊗ f_β` over the
positive roots, with `κ (e_β, f_β) = 1`, when `L` is reductive, `H` a split Cartan subalgebra, `κ`
nondegenerate, symmetric and invariant and `α` a base of the roots.

See more: standard textbooks
Convention: the first factor carries the positive root vectors; `r + r₂₁` is the whole Casimir tensor (not half or twice it); meant for reductive `L` in characteristic zero, split Cartan `H`, nondegenerate invariant symmetric `κ` and a base `α`, elsewhere the same clauses are the default. -/
def IsStandardRMatrix [FiniteDimensional K L] {ι : Type*} [Fintype ι]
    (κ : LinearMap.BilinForm K L) (α : ι → Module.Dual K H) (r : L ⊗[K] L) : Prop :=
  r + TensorProduct.comm K L L r = LieAlgebra.casimirTensor κ ∧
    r - (2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)
        (LieAlgebra.casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) ∈
      LinearMap.range (TensorProduct.map (H.positiveRootSpan α).subtype
        (H.positiveRootSpan (-α)).subtype)

end LieSubalgebra
