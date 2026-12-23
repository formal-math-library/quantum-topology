/-
Immersions of a flow category, and flat numbers for its morphisms.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.StatementNotions.KhovanovFlow.Interior
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Canon.StatementNotions.FlowCategory
import Canon.StatementNotions.FlowRealization
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Immersions of a flow category, and flat numbers for its morphisms

## Main definitions

* `StatementNotions.KhovanovFlow.IsImmersed b ι`: a smooth immersion of a flow category, perpendicular
  to the faces of the space.
* `StatementNotions.KhovanovFlow.IsFlat b ι κ`: numbers for the morphisms that do not change to first
  order in the directions orthogonal to the faces.
-/

universe u

open CategoryTheory Burnside
open scoped ContDiff Topology

namespace StatementNotions.KhovanovFlow

/-- A function that is zero on a permutohedron has the derivative zero in the directions along
it. -/
theorem fderiv_eq_zero_of_forall_mem {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Finset ι} {P : (ι → ℝ) → V} {p τ : ι → ℝ} (hp : p ∈ permutohedron S)
    (hP : DifferentiableAt ℝ P p) (h : ∀ q ∈ permutohedron S, P q = 0) (hτ : τ ∈ tangent S) :
    fderiv ℝ P p τ = 0 := by
  classical
  let R : (ι → ℝ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun i => if i ∈ S then ContinuousLinearMap.proj i else 0
  have hR (q : ι → ℝ) (i : ι) : R q i = if i ∈ S then q i else 0 := by
    by_cases hi : i ∈ S <;> simp [R, hi]
  have hRq {q : ι → ℝ} (hq : ∀ i ∉ S, q i = 0) : R q = q := by
    funext i
    rw [hR]
    split_ifs with hi
    exacts [rfl, (hq i hi).symm]
  have h₁ : HasFDerivAt (fun q => P (R q)) (fderiv ℝ P p ∘L R) p :=
    HasFDerivAt.comp p ((hRq hp.1).symm ▸ hP.hasFDerivAt) R.hasFDerivAt
  have h₂ := (mem_permutohedron_iff.1 hp).2.fderiv_eq_zero h₁.differentiableAt
    (fun q hq => h _ (mem_permutohedron_iff.2 ⟨fun i hi => (hR q i).trans (if_neg hi),
      hq.congr fun i hi => ((hR q i).trans (if_pos hi)).symm⟩)) hτ.2
  rw [h₁.fderiv] at h₂
  exact (congrArg (fderiv ℝ P p) (hRq hτ.1)).symm.trans h₂

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- A smooth immersion of a flow category that is additive for the composition and perpendicular to
the faces of the space. -/
structure IsImmersed (b : ℕ)
    (ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d) : Prop where
  eventually_contDiffAt : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
    ∀ᶠ p in 𝓝 (f.2 : Fin n → ℝ), ContDiffAt ℝ ∞ (ι f.1) p
  comp : ∀ ⦃x y z : FlowCategory F⦄ (f : x ⟶ z) (h : z ⟶ y),
    ι (f ≫ h).1 (f ≫ h).2 = ι f.1 f.2 + ι h.1 h.2
  isBetween : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
    (ι f.1 f.2).IsBetween (b + y.vertex.weight) (b + x.vertex.weight)
  eq_zero : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (τ : Fin n → ℝ),
    τ ∈ tangent (dropped x.vertex y.vertex) → fderiv ℝ (ι f.1) f.2 τ = 0 → τ = 0
  exists_eq_single : ∀ ⦃x y z : FlowCategory F⦄ (f : x ⟶ z) (h : z ⟶ y) (i : Fin N),
    (i : ℕ) = b + z.vertex.weight → y.vertex.weight < z.vertex.weight →
      z.vertex.weight < x.vertex.weight → ∃ τ ∈ tangent (dropped x.vertex y.vertex),
        fderiv ℝ (ι (f ≫ h).1) (f ≫ h).2 τ = EuclideanSpace.single (.inl i) 1
  nonneg : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (i : Fin N), 0 ≤ ι f.1 f.2 (.inl i)
  exists_comp_eq : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (i : Fin N), b + y.vertex.weight < i →
    i < b + x.vertex.weight → ι f.1 f.2 (.inl i) = 0 →
      ∃ (z : FlowCategory F) (h : x ⟶ z) (h' : z ⟶ y), b + z.vertex.weight = i ∧ h ≫ h' = f

namespace IsImmersed

variable {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
  (hι : IsImmersed b ι) {x y : FlowCategory F}
include hι

theorem contDiffAt (f : x ⟶ y) : ContDiffAt ℝ ∞ (ι f.1) f.2 :=
  (hι.eventually_contDiffAt f).self_of_nhds

/-- The coordinates `rᵢ` of the other levels do not change in the directions along the
permutohedron. -/
theorem fderiv_inl_eq_zero (f : x ⟶ y) {τ : Fin n → ℝ}
    (hτ : τ ∈ tangent (dropped x.vertex y.vertex)) {i : Fin N}
    (hi : ¬ (b + y.vertex.weight < i ∧ i < b + x.vertex.weight)) :
    fderiv ℝ (ι f.1) f.2 τ (.inl i) = 0 := by
  have hp := (EuclideanSpace.proj (.inl i) : FlowSpace d →L[ℝ] ℝ).hasFDerivAt.comp _
    ((hι.contDiffAt f).differentiableAt (by simp)).hasFDerivAt
  refine (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L τ) hp.fderiv).symm.trans ?_
  exact fderiv_eq_zero_of_forall_mem f.2.2 hp.differentiableAt
    (fun q hq => (hι.isBetween (show x ⟶ y from (f.1, ⟨q, hq⟩))).1 i hi) hτ

end IsImmersed

/-- Numbers for the morphisms of an immersed flow category that are smooth and additive for the
composition, and that do not change to first order in the directions orthogonal to the faces. -/
structure IsFlat (b : ℕ) (ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d)
    (κ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e i)) → ℝ) :
    Prop where
  eventually_contDiffAt : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
    ∀ᶠ p in 𝓝 (f.2 : Fin n → ℝ), ContDiffAt ℝ ∞ (κ f.1) p
  comp : ∀ ⦃x y z : FlowCategory F⦄ (f : x ⟶ z) (h : z ⟶ y),
    κ (f ≫ h).1 (f ≫ h).2 = κ f.1 f.2 + κ h.1 h.2
  eq_zero : ∀ ⦃x y : FlowCategory F⦄ (γ : x.Sheet y) (p : Fin n → ℝ) (k : Σ i : Fin N, Fin (e i)),
    ¬ (b + y.vertex.weight ≤ k.1 ∧ k.1 < b + x.vertex.weight) → κ γ p k = 0
  fderiv_eq_zero : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (i : Fin N) (τ : Fin n → ℝ),
    ι f.1 f.2 (.inl i) = 0 → τ ∈ tangent (dropped x.vertex y.vertex) →
      fderiv ℝ (ι f.1) f.2 τ = EuclideanSpace.single (.inl i) 1 → fderiv ℝ (κ f.1) f.2 τ = 0

theorem IsFlat.contDiffAt {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
    {κ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (e i)) → ℝ}
    (hκ : IsFlat b ι κ) {x y : FlowCategory F} (f : x ⟶ y) : ContDiffAt ℝ ∞ (κ f.1) f.2 :=
  (hκ.eventually_contDiffAt f).self_of_nhds

end StatementNotions.KhovanovFlow
