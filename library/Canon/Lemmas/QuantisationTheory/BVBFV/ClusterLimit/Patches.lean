/-
Coordinates in which the height of a seam is linear, and coordinates away from it.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Coordinates of points at a seam

Near a point where a function has nonzero differential there are smooth coordinates in which it
is a given linear height.  Points away from the seam get coordinates in which that height does
not vanish: the first two axes are exchanged and the origin is moved along the new first one, so
that a boundary hyperplane and the differences of points stay linear.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsPatch`: a smooth change of coordinates.
* `QuantisationTheory.BVBFV.ClusterLimit.axisSwap`: the exchange of the first two axes.
* `QuantisationTheory.BVBFV.ClusterLimit.shiftPatch`: the coordinates away from the seam.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_isPatch`, `exists_straightPatch`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **A smooth change of coordinates**, with inverse `ψ`. -/
structure IsPatch (τ : OpenPartialHomeomorph X X) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ τ τ.source
  contDiffOn_symm : ContDiffOn ℝ ∞ τ.symm τ.target

variable {τ : OpenPartialHomeomorph X X} (hτ : IsPatch τ) {x : X}

include hτ in
/-- The differential of the inverse inverts that of the change of coordinates. -/
theorem IsPatch.fderiv_symm_fderiv (hx : x ∈ τ.source) (v : X) :
    fderiv ℝ τ.symm (τ x) (fderiv ℝ τ x v) = v := by
  have h1 : HasFDerivAt τ (fderiv ℝ τ x) x :=
    ((hτ.contDiffOn.contDiffAt (τ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt τ.symm (fderiv ℝ τ.symm (τ x)) (τ x) :=
    ((hτ.contDiffOn_symm.contDiffAt (τ.open_target.mem_nhds (τ.map_source hx))).differentiableAt
      (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (τ.symm ∘ τ) (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventually_of_mem (τ.open_source.mem_nhds hx) fun y hy => τ.left_inv hy)
  exact DFunLike.congr_fun ((h2.comp x h1).unique h3) v

include hτ in
/-- The differential of the change of coordinates inverts that of the inverse. -/
theorem IsPatch.fderiv_fderiv_symm {y : X} (hy : y ∈ τ.target) (v : X) :
    fderiv ℝ τ (τ.symm y) (fderiv ℝ τ.symm y v) = v := by
  have h := IsPatch.fderiv_symm_fderiv (τ := τ.symm)
    ⟨hτ.contDiffOn_symm, by simpa using hτ.contDiffOn⟩ (x := y) hy v
  simpa using h

include hτ in
/-- The inverse has injective differential. -/
theorem IsPatch.injective_fderiv_symm {y : X} (hy : y ∈ τ.target) :
    Injective (fderiv ℝ τ.symm y) :=
  HasLeftInverse.injective ⟨_, hτ.fderiv_fderiv_symm hy⟩

variable [FiniteDimensional ℝ X] {l : X →L[ℝ] ℝ} {e : X}

/-- **A map with injective differential at a point is a change of coordinates** near it. -/
theorem exists_isPatch {F : X → X} {T : Set X} (hT : IsOpen T) (hF : ContDiffOn ℝ ∞ F T)
    (hx : x ∈ T) (hinj : Injective (fderiv ℝ F x)) :
    ∃ τ : OpenPartialHomeomorph X X,
      IsPatch τ ∧ x ∈ τ.source ∧ τ.source ⊆ T ∧ ∀ y, τ y = F y := by
  let B := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap hinj).toContinuousLinearEquiv
  have hat := hF.contDiffAt (hT.mem_nhds hx)
  have hB : HasFDerivAt F (B : X →L[ℝ] X) x := (hat.differentiableAt (by simp)).hasFDerivAt
  set e₀ := hat.toOpenPartialHomeomorph F hB (by simp)
  have hcoe : (e₀ : X → X) = F := hat.toOpenPartialHomeomorph_coe hB (by simp)
  set G : Set X := T ∩ {y | (fderiv ℝ F y).det ≠ 0}
  have hG : IsOpen G := (ContinuousLinearMap.continuous_det.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen hT (by simp))).isOpen_inter_preimage hT isOpen_compl_singleton
  have hxG : x ∈ G := ⟨hx, by
    show (fderiv ℝ F x).det ≠ 0
    rw [hB.fderiv]
    exact (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero⟩
  refine ⟨e₀.restrOpen G hG, ⟨?_, fun y hy => ?_⟩,
    ⟨hat.mem_toOpenPartialHomeomorph_source hB (by simp), hxG⟩, fun y hy => hy.2.1, fun y => ?_⟩
  · refine ContDiffOn.congr (hF.mono fun y hy => hy.2.1) fun y _ => ?_
    simp [hcoe]
  · obtain ⟨hy1, hy2⟩ := hy
    let C := (LinearMap.equivOfDetNeZero (fderiv ℝ F (e₀.symm y)).toLinearMap
      hy2.2).toContinuousLinearEquiv
    have hC : HasFDerivAt e₀ (C : X →L[ℝ] X) (e₀.symm y) := by
      rw [hcoe]
      exact ((hF.contDiffAt (hT.mem_nhds hy2.1)).differentiableAt (by simp)).hasFDerivAt
    exact (e₀.contDiffAt_symm hy1 hC
      (by rw [hcoe]; exact hF.contDiffAt (hT.mem_nhds hy2.1))).contDiffWithinAt
  · simp [hcoe]

/-- **Straightening.** Near a point with `df ≠ 0` some coordinates have height `f`. -/
theorem exists_straightPatch (he : l e = 1) {f : X → ℝ} {T : Set X} (hT : IsOpen T)
    (hf : ContDiffOn ℝ ∞ f T) (hx : x ∈ T) (hd : fderiv ℝ f x ≠ 0) :
    ∃ τ : OpenPartialHomeomorph X X, IsPatch τ ∧ x ∈ τ.source ∧ τ.source ⊆ T ∧
      ∀ y ∈ τ.source, l (τ y) = f y := by
  obtain ⟨a, ha, hfa⟩ : ∃ a, l a = 1 ∧ fderiv ℝ f x a ≠ 0 := by
    by_cases h : fderiv ℝ f x e = 0
    · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x v ≠ 0 := by
        by_contra! h'
        exact hd (ContinuousLinearMap.ext h')
      refine ⟨e + (v - l v • e), by simp [he], ?_⟩
      simp [h, hv]
    · exact ⟨e, he, h⟩
  set F : X → X := fun y => y + (f y - l y) • a
  have hA : HasFDerivAt F (ContinuousLinearMap.id ℝ X + (fderiv ℝ f x - l).smulRight a) x :=
    (hasFDerivAt_id x).add
      ((((hf.contDiffAt (hT.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.sub
        l.hasFDerivAt).smul_const a)
  obtain ⟨τ, hτ, hxτ, hτT, hτF⟩ := exists_isPatch hT (F := F)
    (contDiffOn_id.add ((hf.sub l.contDiff.contDiffOn).smul contDiffOn_const)) hx (by
      rw [hA.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v + (fderiv ℝ f x v - l v) • a = 0 := hv
      have h2 : fderiv ℝ f x v = 0 := by simpa [ha] using congrArg l h1
      have h3 := congrArg (fderiv ℝ f x) h1
      simp [h2, hfa] at h3
      simpa [h2, h3] using h1)
  exact ⟨τ, hτ, hxτ, hτT, fun y _ => by simp [hτF, F, ha]⟩

variable {n : ℕ}

/-- The exchange of the first two axes. -/
def axisSwap (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

theorem axisSwap_apply (v : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 2)) :
    axisSwap n v i = v (Equiv.swap 0 1 i) := by
  simp [axisSwap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_swap]

/-- Coordinates away from the seam: the axes exchanged, the origin moved along the first. -/
def shiftPatch (c : ℝ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 2))) (EuclideanSpace ℝ (Fin (n + 2))) :=
  ((axisSwap n).toHomeomorph.trans
    (Homeomorph.addRight (c • EuclideanSpace.single 0 1))).toOpenPartialHomeomorph

theorem shiftPatch_apply (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    shiftPatch c v = axisSwap n v + c • EuclideanSpace.single 0 1 :=
  rfl

/-- These are changes of coordinates. -/
theorem isPatch_shiftPatch (c : ℝ) : IsPatch (shiftPatch (n := n) c) := by
  refine ⟨((axisSwap n).contDiff.add contDiff_const).contDiffOn, ?_⟩
  refine ContDiff.contDiffOn ?_
  exact (axisSwap n).symm.contDiff.comp (contDiff_id.sub contDiff_const)

end QuantisationTheory.BVBFV.ClusterLimit

end
