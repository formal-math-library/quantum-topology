/-
Relative forms and classes on a disjoint union.
-/
import Canon.Lemmas.Manifold.LocalCohomology.RelativePullback
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Pieces
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorFacts

/-!
# Relative forms on a disjoint union

Relative forms of the pieces make relative forms of the union, and a closed form of the union has
class zero relative to `∂₁M` if and only if its restrictions have.

## Main results

* `QuantisationTheory.BVBFV.Union.unionForm_mem_relativeForms`: the union of relative forms.
* `QuantisationTheory.BVBFV.Union.classA_eq_zero_iff`: the classes.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- A form is zero at the image of a point with surjective differential if its pull-back is. -/
theorem eq_zero_of_pullback_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] {k : ℕ} {f : X → Y} {x : X}
    (hf : Surjective (mfderiv I J f x))
    {η : (y : Y) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ}
    (h : Manifold.pullback I J f η x = 0) : η (f x) = 0 := by
  ext w
  choose v hv using fun i => hf (w i)
  have e := DFunLike.congr_fun h v
  rw [Manifold.pullback_apply] at e
  rwa [show (fun i => mfderiv I J f x (v i)) = w from funext hv] at e

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]

/-- The differential of the inclusion of the first boundary is surjective. -/
theorem surjective_mfderiv_boundaryLeft (y : P₁.N) :
    Surjective (mfderiv (𝓡 n) (𝓡 n) (boundaryLeft G) y) :=
  ((isLocalDiffeomorphAt_comp_inl_iff.2
    ((outerDiffeomorph G).symm.isLocalDiffeomorph (Sum.inl y))).mfderivToContinuousLinearEquiv
      (by simp)).surjective

/-- The differential of the inclusion of the second boundary is surjective. -/
theorem surjective_mfderiv_boundaryRight (y : P₂.N) :
    Surjective (mfderiv (𝓡 n) (𝓡 n) (boundaryRight G) y) :=
  ((isLocalDiffeomorphAt_comp_inr_iff.2
    ((outerDiffeomorph G).symm.isLocalDiffeomorph (Sum.inr y))).mfderivToContinuousLinearEquiv
      (by simp)).surjective

variable {q : ℕ}

/-- **The union of relative forms is relative.** -/
theorem unionForm_mem_relativeForms (s : Set P.N)
    {α : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {β : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : α ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl (boundaryLeft G ⁻¹' s) q)
    (hβ : β ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl (boundaryRight G ⁻¹' s) q) :
    unionForm G α β ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := by
  refine ⟨isSmoothForm_unionForm G hα.1 hβ.1, fun z hz => ?_⟩
  have hP := P.smooth_incl.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rcases boundaryLeft_or_boundaryRight G z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · refine eq_zero_of_pullback_apply_eq_zero (surjective_mfderiv_boundaryLeft G y) ?_
    rw [← Manifold.pullback_comp hP ((contMDiff_boundaryLeft G).mdifferentiable (by simp)),
      show P.incl ∘ boundaryLeft G = (G.fold ∘ Sum.inl) ∘ P₁.incl from funext (incl_boundaryLeft G),
      Manifold.pullback_comp (G.contMDiff_fold_inl.mdifferentiable (by simp))
        (P₁.smooth_incl.mdifferentiable (by simp)), pullback_left_unionForm]
    exact hα.2 y hz
  · refine eq_zero_of_pullback_apply_eq_zero (surjective_mfderiv_boundaryRight G y) ?_
    rw [← Manifold.pullback_comp hP ((contMDiff_boundaryRight G).mdifferentiable (by simp)),
      show P.incl ∘ boundaryRight G = (G.fold ∘ Sum.inr) ∘ P₂.incl from
        funext (incl_boundaryRight G),
      Manifold.pullback_comp (G.contMDiff_fold_inr.mdifferentiable (by simp))
        (P₂.smooth_incl.mdifferentiable (by simp)), pullback_right_unionForm]
    exact hβ.2 y hz

/-- Forms relative to `∂₁M` of the pieces as one of the union. -/
def unionA (α : FieldTheoryResults.BV.formsA P₁ q) (β : FieldTheoryResults.BV.formsA P₂ q) :
    FieldTheoryResults.BV.formsA P q :=
  ⟨unionForm G α.1 β.1, unionForm_mem_relativeForms G P.aPart (aPart_left G ▸ α.2)
    (aPart_right G ▸ β.2)⟩

/-- Forms relative to `∂₂M` of the pieces as one of the union. -/
def unionB (α : Manifold.relativeForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.bPart q)
    (β : Manifold.relativeForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl P₂.bPart q) :
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q :=
  ⟨unionForm G α.1 β.1, unionForm_mem_relativeForms G P.bPart
    (by rw [PolarisedManifold.bPart, preimage_compl, ← aPart_left G]; exact α.2)
    (by rw [PolarisedManifold.bPart, preimage_compl, ← aPart_right G]; exact β.2)⟩

omit [IsEmpty G.S] in
/-- The pull-back to the first piece commutes with the derivative. -/
theorem pullback_left_extDeriv
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡∂ (n + 1)) η) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
        (Manifold.extDeriv (𝓡∂ (n + 1)) η) =
      Manifold.extDeriv (𝓡∂ (n + 1))
        (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η) :=
  (Manifold.extDeriv_pullback hη G.contMDiff_fold_inl).symm

/-- The derivative of a union of forms. -/
theorem extDeriv_unionForm {α : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {β : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡∂ (n + 1)) α) (hβ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) β) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (unionForm G α β) =
      unionForm G (Manifold.extDeriv (𝓡∂ (n + 1)) α) (Manifold.extDeriv (𝓡∂ (n + 1)) β) := by
  refine eq_of_pullback_eq G ?_ ?_
  · rw [pullback_left_extDeriv G (isSmoothForm_unionForm G hα hβ), pullback_left_unionForm,
      pullback_left_unionForm]
  · rw [← Manifold.extDeriv_pullback (isSmoothForm_unionForm G hα hβ) G.contMDiff_fold_inr,
      pullback_right_unionForm, pullback_right_unionForm]

/-- The union of zero forms is zero. -/
theorem unionForm_zero : unionForm G (0 : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (0 : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) = 0 :=
  eq_of_pullback_eq G (by rw [pullback_left_unionForm, Manifold.pullback_zero])
    (by rw [pullback_right_unionForm, Manifold.pullback_zero])

/-- Closed forms of the pieces as one of the union. -/
def unionClosedA (α : P₁.closedA q) (β : P₂.closedA q) : P.closedA q :=
  ⟨unionA G α.1 β.1, LinearMap.mem_ker.2 (by
    show Manifold.extDeriv (𝓡∂ (n + 1)) (unionForm G α.1.1 β.1.1) = 0
    rw [extDeriv_unionForm G α.1.2.1 β.1.2.1,
      show Manifold.extDeriv (𝓡∂ (n + 1)) α.1.1 = 0 from LinearMap.mem_ker.1 α.2,
      show Manifold.extDeriv (𝓡∂ (n + 1)) β.1.1 = 0 from LinearMap.mem_ker.1 β.2,
      unionForm_zero])⟩

/-- Restriction to the second piece of closed forms relative to `∂₁M` and of their classes. -/
theorem exists_restrictionA_right (p : ℕ) :
    ∃ (res : P.closedA p →ₗ[ℝ] P₂.closedA p) (r : P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p),
      (∀ α, (res α).1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) ∧
        ∀ α, r (P.classA p α) = P₂.classA p (res α) :=
  Manifold.LocalCohomology.exists_relativePullback P₂.smooth_incl P₂.incl_spec.2.1
    P₂.incl_spec.2.2 P₂.incl_spec.1.injective P₂.isClopen_aPart.isOpen P.smooth_incl
    P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inr
    (fun z hz => G.fold_inr_mem_aPart z ⟨hz, by simp [range_eq_empty]⟩)
    P.isClopen_aPart.isOpen p

/-- **A class on the union vanishes** if and only if the restricted classes do. -/
theorem classA_eq_zero_iff (α : P.closedA q) {α₁ : P₁.closedA q} {α₂ : P₂.closedA q}
    (h₁ : α₁.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (h₂ : α₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) :
    P.classA q α = 0 ↔ P₁.classA q α₁ = 0 ∧ P₂.classA q α₂ = 0 := by
  constructor
  · intro h
    obtain ⟨res₁, r₁, hres₁, hr₁⟩ := G.exists_restrictionA q
    obtain ⟨res₂, r₂, hres₂, hr₂⟩ := exists_restrictionA_right G q
    refine ⟨?_, ?_⟩
    · rw [show α₁ = res₁ α from Subtype.ext (Subtype.ext (h₁.trans (hres₁ α).symm)), ← hr₁, h,
        map_zero]
    · rw [show α₂ = res₂ α from Subtype.ext (Subtype.ext (h₂.trans (hres₂ α).symm)), ← hr₂, h,
        map_zero]
  · rintro ⟨c₁, c₂⟩
    rcases q with _ | p
    · have z₁ := FieldTheoryResults.BV.closedA_eq_zero α₁ c₁
      have z₂ := FieldTheoryResults.BV.closedA_eq_zero α₂ c₂
      have hz : α = 0 := by
        refine Subtype.ext (Subtype.ext (eq_of_pullback_eq G ?_ ?_))
        · rw [← h₁, z₁]
          exact (Manifold.pullback_zero _).symm
        · rw [← h₂, z₂]
          exact (Manifold.pullback_zero _).symm
      rw [hz, map_zero]
    · obtain ⟨a, ha⟩ := FieldTheoryResults.BV.exists_primitiveA α₁ c₁
      obtain ⟨b, hb⟩ := FieldTheoryResults.BV.exists_primitiveA α₂ c₂
      refine (Submodule.Quotient.mk_eq_zero _ (x := α)).2 ⟨unionA G a b, ?_⟩
      show Manifold.extDeriv (𝓡∂ (n + 1)) (unionForm G a.1 b.1) = α.1.1
      rw [extDeriv_unionForm G a.2.1 b.2.1, ha, hb]
      exact eq_of_pullback_eq G ((pullback_left_unionForm G _ _).trans h₁)
        ((pullback_right_unionForm G _ _).trans h₂)

end QuantisationTheory.BVBFV.Union
