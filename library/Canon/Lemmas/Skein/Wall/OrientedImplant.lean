/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Implanting a compactly supported isotopy as an interior diffeotopy

A compactly supported isotopy of `ℝ³` (`Skein.Fibred.IsCompactIsotopy`) is carried by an
injective oriented coordinate ball of a three-manifold to an interior diffeotopy of the manifold
(`Skein.IsInteriorDiffeotopy`), all of whose maps preserve the orientation.

## Main results

* `Skein.Fibred.IsCompactIsotopy.det_fderiv_pos`: the maps of a compactly supported isotopy have
  positive Jacobian determinant.
* `Skein.Fibred.IsCompactIsotopy.preserves`: they preserve the standard orientation of `ℝ³`.
* `Skein.exists_isInteriorDiffeotopy_of_isCompactIsotopy`: the implanted interior diffeotopy.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- The maps of a compactly supported isotopy have positive Jacobian determinant: the
determinant depends continuously on the time, does not vanish, and is `1` at the time `0`. -/
theorem IsCompactIsotopy.det_fderiv_pos {D : ℝ → E3 → E3} {K : Set E3}
    (h : IsCompactIsotopy D K) (s : ℝ) (x : E3) : 0 < (fderiv ℝ (D s) x).det := by
  obtain ⟨hD, h0, -, hder, -, -⟩ := h
  have hFd : Differentiable ℝ fun z : ℝ × E3 => D z.1 z.2 := hD.differentiable (by simp)
  have hfd : ∀ t, fderiv ℝ (D t) x = (fderiv ℝ (fun z : ℝ × E3 => D z.1 z.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E3) := by
    intro t
    have h1 : HasFDerivAt (fun y : E3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
      hasFDerivAt_prodMk_right t x
    exact ((hFd (t, x)).hasFDerivAt.comp x h1).fderiv
  have hcont : Continuous fun t => (fderiv ℝ (D t) x).det := by
    have h1 : Continuous fun t : ℝ => fderiv ℝ (fun z : ℝ × E3 => D z.1 z.2) (t, x) :=
      (hD.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun t : ℝ =>
        (fderiv ℝ (fun z : ℝ × E3 => D z.1 z.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3) :=
      h1.clm_comp continuous_const
    have h3 : (fun t => (fderiv ℝ (D t) x).det) = fun t : ℝ =>
        ((fderiv ℝ (fun z : ℝ × E3 => D z.1 z.2) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E3)).det := funext fun t => by rw [hfd t]
    rw [h3]
    exact ContinuousLinearMap.continuous_det.comp h2
  have hne : ∀ t, (fderiv ℝ (D t) x).det ≠ 0 := by
    intro t
    obtain ⟨f', hf'⟩ := hder t x
    rw [hf'.fderiv]
    exact (LinearEquiv.isUnit_det' f'.toLinearEquiv).ne_zero
  have h1 : (fderiv ℝ (D 0) x).det = 1 := by
    have hid : D 0 = id := funext h0
    rw [hid, fderiv_id]
    exact LinearMap.det_id
  by_contra hcon
  have hle : (fderiv ℝ (D s) x).det ≤ 0 := not_lt.1 hcon
  have hmem : (0 : ℝ) ∈ uIcc ((fderiv ℝ (D 0) x).det) ((fderiv ℝ (D s) x).det) := by
    rw [h1, mem_uIcc]
    exact Or.inr ⟨hle, zero_le_one⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := s) hcont.continuousOn hmem
  exact hne t ht

/-- The maps of a compactly supported isotopy preserve the standard orientation of `ℝ³`. -/
theorem IsCompactIsotopy.preserves {D : ℝ → E3 → E3} {K : Set E3} (h : IsCompactIsotopy D K)
    (s : ℝ) : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (D s) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have h1 : (fun j => fderiv ℝ (D s) x (EuclideanSpace.single j (1 : ℝ))) =
      ⇑((fderiv ℝ (D s) x : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘
        ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j
    simp
  rw [h1, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  exact h.det_fderiv_pos s x

end Skein.Fibred

namespace Skein

open BallStandard Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Implanting an isotopy through a ball.**  A compactly supported isotopy of `ℝ³` is carried
by an injective oriented coordinate ball `χ` to an interior diffeotopy of `M` whose maps preserve
the orientation, act on the ball as the isotopy and are the identity outside the image of the
support. -/
theorem exists_isInteriorDiffeotopy_of_isCompactIsotopy [T2Space M]
    {o : Manifold.Orientation I M} {χ : E3 → M} (hχ : IsOrientedBall o χ)
    (hinj : Function.Injective χ) {D : ℝ → E3 → E3} {K : Set E3} (hD : IsCompactIsotopy D K) :
    ∃ Θ : ℝ → M → M, IsInteriorDiffeotopy I Θ ∧ (∀ s, o.Preserves o (Θ s)) ∧
      (∀ s x, Θ s (χ x) = χ (D s x)) ∧ ∀ s x, x ∉ χ '' K → Θ s x = x := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ := isLocalDiffeomorph_of_preserves hχ.1 hχ.2.1
  have hint : ∀ y, I.IsInteriorPoint (χ y) := fun y =>
    isInteriorPoint_of_preserves hχ.1 hχ.2.1 BoundarylessManifold.isInteriorPoint
  obtain ⟨Ξ, hΞsm, hΞ0, hΞ, hΞout⟩ := exists_diffeomorph_family_of_isCompactIsotopy hinj hloc hD
  have hKc : IsClosed (χ '' K) := (hD.2.2.2.2.1.image hχ.1.continuous).isClosed
  refine ⟨fun s x => Ξ s x, isInteriorDiffeotopy_of_diffeomorph hΞsm hΞ0 fun s x hx => ?_,
    fun s x => ?_, hΞ, hΞout⟩
  · refine hΞout s x ?_
    rintro ⟨y, -, rfl⟩
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint y) hx
  · by_cases hx : x ∈ χ '' K
    · obtain ⟨y, -, rfl⟩ := hx
      have hΞd : MDifferentiableAt I I (Ξ s) (χ y) :=
        (Ξ s).contMDiff.mdifferentiableAt (by simp)
      have hχd : ∀ z, MDifferentiableAt 𝓘(ℝ, E3) I χ z := fun z =>
        hχ.1.mdifferentiableAt (by simp)
      have hDd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (D s) y :=
        ((contDiff_of_contDiff_uncurry hD.1 s).differentiable (by simp) y).mdifferentiableAt
      have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt o (⇑(Ξ s) ∘ χ) y := by
        have h1 : (⇑(Ξ s) ∘ χ) = χ ∘ D s := funext fun z => hΞ s z
        rw [h1]
        exact Manifold.Orientation.PreservesAt.comp (hχ.2.1 (D s y)) (hD.preserves s y)
          (hχd _) hDd
      exact Manifold.Orientation.PreservesAt.of_comp_right (hχ.2.1 y) hcomp hΞd (hχd y)
    · refine (Manifold.Orientation.preservesAt_id o x).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hx] with z hz
      exact (hΞout s z hz).symm

end Skein
