import Canon.NumberTheory.Automorphic.Adelic.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing

open MeasureTheory Matrix.GeneralLinearGroup
open scoped NumberField NumberField.AdeleRing

noncomputable section

namespace AutomorphicForm

variable (K : Type*) [Field K] [NumberField K]

/-- `L²(η)`, for a number field `K` with adèle ring `𝔸 = 𝔸[K]`, `G = GL₂`, and a character `η`
of the idèle class group `K^× \ 𝔸^×`: the measurable functions `h` on `G_K \ G_𝔸` (that is,
`h(γg) = h(g)` for `γ ∈ GL₂(K)`) with `h((a 0; 0 a) g) = η(a) h(g)` for all `g ∈ G_𝔸` and
`a ∈ 𝔸^×`, and `∫_{G_K Z_𝔸 \ G_𝔸} |h(g)|² dg < ∞`, read as: `|h|` is bounded by the pull-back of
a function in `L²(G_K Z_𝔸 \ G_𝔸, μ)`, `μ` the invariant measure `dg`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered (p. 172).
Catalogue: nt-con-l-square-integrable-functions-on-gf-ga-with-central-characte. -/
def l2CentralCharacter [MeasurableSpace (GL (Fin 2) 𝔸[K])]
    (η : 𝔸[K]ˣ ⧸ (Units.map (algebraMap K 𝔸[K]).toMonoidHom).range →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre K 𝔸[K])))) :
    Submodule ℂ (GL (Fin 2) 𝔸[K] → ℂ) :=
  gl2L2 K 𝔸[K] (η.comp (QuotientGroup.mk' _)) μ

end AutomorphicForm

namespace MulAction

/-- A fundamental set for a group `Γ` acting on `X`: a subset `Ω ⊆ X` such that every point of
`X` is `Γ`-equivalent to a point of `Ω` (`X = Γ Ω`), and such that only finitely many `γ ∈ Γ`
satisfy `γ Ω ∩ Ω ≠ ∅`. This is weaker than a fundamental domain: the translates of `Ω` may
overlap, but each meets `Ω` for only finitely many `γ`.
See more: Harmonic Analysis, the Trace Formula, and Shimura Varieties (Clay Math. Proc. 4),
p. 292, prose (in discussion after Theorem 3.12).
Catalogue: nt-def-fundamental-set. -/
structure IsFundamentalSet (Γ : Type*) {X : Type*} [Group Γ] [MulAction Γ X] (Ω : Set X) :
    Prop where
  /-- Every point of `X` is `Γ`-equivalent to a point of `Ω`. -/
  exists_smul_mem : ∀ x : X, ∃ γ : Γ, γ • x ∈ Ω
  /-- Only finitely many `γ ∈ Γ` move some point of `Ω` into `Ω`. -/
  finite_setOf_smul_mem : {γ : Γ | ∃ x ∈ Ω, γ • x ∈ Ω}.Finite

end MulAction
