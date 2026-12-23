/-
Local degree on finite-dimensional normed spaces: two statements used to compare the notions of
orientation-preserving maps of the library.
-/
import Canon.Lemmas.Topology.LocalDegree

/-!
# Local degree on normed spaces

* `not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg`: on a finite-dimensional real normed
  space, not necessarily an inner product space, a map that is differentiable at a point with a
  derivative of negative determinant does not preserve orientation there.
* `NonvanishingHomotopy.exists_continuousOn_of_homotopic`: a homotopy between maps from a subset
  into the complement of the origin, read as one map on the product of the real line with the
  ambient space.
-/

open Metric Filter Topology Set Module

/-- A map of a finite-dimensional real normed space that is differentiable at `x`, with a
derivative of negative determinant, does not preserve orientation at `x`: the statement for inner
product spaces, carried over by a linear homeomorphism onto a Euclidean space. -/
theorem not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E} {x : E}
    {L : E →L[ℝ] E} (hg : HasFDerivAt g L x) (hL : L.det < 0) :
    ¬ IsOrientationPreservingAt g x := by
  intro h
  let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 := h.conj Λ
  have h2 : HasFDerivAt g L (Λ.symm (Λ x)) := by rwa [Λ.symm_apply_apply]
  have hd : HasFDerivAt (Λ ∘ g ∘ Λ.symm)
      ((Λ : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).comp
        (L.comp (Λ.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E))) (Λ x) :=
    (Λ : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).hasFDerivAt.comp (Λ x)
      (h2.comp (Λ x) (Λ.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E).hasFDerivAt)
  have hdet : ((Λ : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).comp
      (L.comp (Λ.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E))).det = L.det :=
    LinearMap.det_conj (L : E →ₗ[ℝ] E) Λ.toLinearEquiv
  exact not_isOrientationPreservingAt_of_hasFDerivAt hd (by rw [hdet]; exact hL) h1

namespace NonvanishingHomotopy

/-- A homotopy between maps from a subset `S` into the complement of the origin, read as one map
on the product of the real line with the ambient space: it is continuous on `ℝ × S`, has no zero
there, and vanishes off `S`. -/
theorem exists_continuousOn_of_homotopic {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Zero E] {S : Set X} {φ ψ : C({y : X // y ∈ S}, {z : E // z ≠ 0})} (h : φ.Homotopic ψ) :
    ∃ H : ℝ × X → E, ContinuousOn H (univ ×ˢ S) ∧ (∀ y : {y : X // y ∈ S}, H (0, y) = φ y) ∧
      (∀ y : {y : X // y ∈ S}, H (1, y) = ψ y) ∧ (∀ t, ∀ y ∈ S, H (t, y) ≠ 0) ∧
      ∀ t, ∀ y ∉ S, H (t, y) = 0 := by
  classical
  obtain ⟨K⟩ := h
  refine ⟨fun z => if hz : z.2 ∈ S then
    (K (projIcc (0 : ℝ) 1 zero_le_one z.1, ⟨z.2, hz⟩) : E) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun z : (univ ×ˢ S : Set (ℝ × X)) =>
        (K (projIcc (0 : ℝ) 1 zero_le_one z.1.1, ⟨z.1.2, z.2.2⟩) : E) := by
      refine continuous_subtype_val.comp (K.continuous.comp ?_)
      refine Continuous.prodMk
        (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)) ?_
      exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
    refine hcont.congr fun z => ?_
    simp [dif_pos z.2.2]
  · intro y
    simp only [dif_pos y.2, projIcc_left]
    exact congrArg Subtype.val (K.apply_zero y)
  · intro y
    simp only [dif_pos y.2, projIcc_right]
    exact congrArg Subtype.val (K.apply_one y)
  · intro t y hy
    simp only [dif_pos hy]
    exact (K _).2
  · intro t y hy
    simp only [dif_neg hy]

end NonvanishingHomotopy
