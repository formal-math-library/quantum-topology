/-
A stabilisation of the genus zero trisection of the four-sphere.
-/
import Canon.Lemmas.HandleCalculus.Trisection.SpherePoles
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Models.HandleCalculus.SphereTrisection

/-!
# Stabilising the genus zero trisection of the 4-sphere

The sum of the genus zero trisection of the 4-sphere with a trisection of genus one of the
4-sphere is that trisection: the two stereographic charts from the ends of an axis in the surface
are sector charts matched by the inversion.

* `HandleCalculus.SphereExample.isStabilisation_piece`: this statement.
-/

open Set Metric Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.SphereExample

open Trisection.SphereTrisection

theorem isTrisectionChart_pole {s : ℝ} (hs : s ^ 2 = 1) :
    IsTrisectionChart piece (pole s hs) :=
  ⟨isOpenEmbedding_pole hs, isLocalDiffeomorph_pole hs, pole_preimage_piece hs⟩

/-- The reflection of four-space in the hyperplane `x₀ = 0`. -/
def flip : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))ᗮ.reflection

theorem flip_apply (x : EuclideanSpace ℝ (Fin 4)) :
    flip x = x - (2 * x 0) • EuclideanSpace.single 0 1 := by
  rw [flip, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  simp [EuclideanSpace.inner_single_left]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem reverses_flip (oE : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves (-(Manifold.Orientation.ofModel (𝓡 4) oE))
      flip := by
  refine Manifold.Orientation.preserves_ofModel_neg_of_mfderiv_eq oE
    (D := fun _ => (flip.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] _))
    (fun x => ?_) fun _ => ?_
  · rw [mfderiv_eq_fderiv]
    exact flip.toContinuousLinearEquiv.hasFDerivAt.fderiv
  · have h := (ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h
    exact lt_of_eq_of_lt h (by norm_num)

/-- The genus zero trisection of the 4-sphere stabilises to every trisection of genus one of the
4-sphere with one parameter equal to one. -/
theorem isStabilisation_piece {i : Fin 3} {T₀ : Fin 3 → Set S4}
    (h₀ : IsTrisection 1 (Pi.single i 1) T₀) {ψ₀ : EuclideanSpace ℝ (Fin 4) → S4}
    (hψ₀ : IsTrisectionChart T₀ ψ₀) :
    IsStabilisation (Manifold.sphereOrientation 4) piece T₀ := by
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  set φ := pole 1 (one_pow 2) with hφd
  set φ' := pole (-1) (by norm_num) with hφ'd
  obtain ⟨oE, ho⟩ := Manifold.Orientation.exists_ofModel_preserves hone
    (isLocalDiffeomorph_pole (one_pow 2)) (Manifold.sphereOrientation 4)
  have ho' : (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses (Manifold.sphereOrientation 4) φ' :=
    Manifold.Orientation.reverses_of_eq_comp_inversion hone
      (isLocalDiffeomorph_pole (one_pow 2)) (isLocalDiffeomorph_pole (by norm_num))
      (fun x hx => pole_one_eq_inversion hx) ho
  -- a chart of the genus one trisection that reverses the orientation
  obtain ⟨ψ, hψ, hψr⟩ : ∃ ψ, IsTrisectionChart T₀ ψ ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses (Manifold.sphereOrientation 4) ψ := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.Orientation.ofModel (𝓡 4) oE) (Manifold.sphereOrientation 4) hone
      isPreconnected_univ (fun x _ => hψ₀.2.1 x) with h | h
    · refine ⟨ψ₀ ∘ flip, ⟨hψ₀.1.comp flip.toHomeomorph.isOpenEmbedding, fun x =>
        IsLocalDiffeomorphAt.comp (𝓡 4) S4
          (flip.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hψ₀.2.1 _),
        fun c => ?_⟩, fun x => ?_⟩
      · rw [preimage_comp, hψ₀.2.2]
        ext x
        simp [sectorBlock, flip_apply]
      · exact Manifold.Orientation.PreservesAt.comp
          (h (flip x) (mem_univ _)).neg (reverses_flip oE x)
          ((hψ₀.2.1 _).mdifferentiableAt (by simp))
          ((flip.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).mdifferentiableAt
            (by simp))
    · exact ⟨ψ₀, hψ₀, fun x => h x (mem_univ x)⟩
  refine ⟨i, T₀, φ, ψ, fun y => ψ (poleInv (-1) y), id, h₀, isTrisectionChart_pole _, hψ,
    ⟨oE, ho, hψr⟩, ?_⟩
  have hr : range φ' = {φ 0}ᶜ := by
    rw [hφ'd, range_pole]
    congr
    simp
  have hinv : ∀ x, poleInv (-1) (φ' x) = x := fun x => poleInv_pole _ x
  have hmem : ∀ y : S4, y ≠ φ 0 → ∃ x, φ' x = y := fun y hy => by
    have : y ∈ range φ' := hr.symm ▸ hy
    exact this
  have hj : ∀ y : S4, y ≠ φ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (fun y => ψ (poleInv (-1) y)) y := fun y hy => by
    obtain ⟨x, rfl⟩ := hmem y hy
    refine IsLocalDiffeomorphAt.comp (𝓡 4) S4 ⟨(poleDiffeo (-1) (by norm_num)).symm, ?_,
      fun _ _ => rfl⟩ (hψ.2.1 _)
    change 0 < 1 + (-1 : ℝ) * _
    rw [one_add_pole]
    exact div_pos two_pos (capDen_pos x)
  refine ⟨fun y => hj y.1 y.2, ?_, fun y => (Diffeomorph.refl (𝓡 4) S4 ∞).isLocalDiffeomorph _,
    Function.injective_id.injOn, fun y hy => ?_, fun y _ => Manifold.Orientation.preservesAt_id _ y,
    ?_, ?_, fun x hx => ?_, fun c => ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, rfl⟩ := hmem a ha
    obtain ⟨z, rfl⟩ := hmem b hb
    simp only [hinv] at hab
    rw [hψ.1.injective hab]
  · obtain ⟨x, rfl⟩ := hmem y hy
    have h1 : (Manifold.Orientation.ofModel (𝓡 4) oE).PreservesAt
        (-Manifold.sphereOrientation 4) ((fun y => ψ (poleInv (-1) y)) ∘ φ') x :=
      (hψr x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [hinv])
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (ho' x) h1
      ((hj _ hy).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_pole _ x).mdifferentiableAt (by simp))
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h2
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = ψ 0
    · exact Or.inl ⟨φ' 0, hr ▸ mem_range_self 0, by simp [hinv, hy]⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · ext y
    simp only [id_eq, image_id', mem_inter_iff, mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hne⟩
      obtain ⟨z, rfl⟩ := hmem a ha
      have hz : z ≠ 0 := fun h => hne (by rw [hinv, h])
      refine ⟨φ' z, ⟨EuclideanGeometry.inversion 0 1 z, ?_, ?_⟩, rfl⟩
      · simpa [EuclideanGeometry.inversion_eq_center'] using hz
      · rw [hφd, pole_one_eq_inversion (by simpa [EuclideanGeometry.inversion_eq_center'] using hz),
          EuclideanGeometry.inversion_inversion _ one_ne_zero]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨φ x, fun h => hx (injective_pole _ h), rfl⟩, fun h => ?_⟩
      rw [hφd, pole_one_eq_inversion hx, hinv] at h
      exact hx (by simpa [EuclideanGeometry.inversion_eq_center'] using hψ.1.injective h)
  · simp only [id_eq, hφd]
    rw [pole_one_eq_inversion hx, hinv]
  · ext y
    simp only [id_eq, image_id', mem_union, mem_image, mem_sdiff, mem_singleton_iff]
    constructor
    · intro hy
      by_cases h : y = ψ 0
      · refine Or.inl ⟨φ' 0, ⟨?_, fun e => ?_⟩, by simp [hinv, h]⟩
        · have : (0 : EuclideanSpace ℝ (Fin 4)) ∈ φ' ⁻¹' piece c := by
            rw [(isTrisectionChart_pole _).2.2 c, ← hψ.2.2 c]
            simpa [h] using hy
          exact this
        · exact (hr ▸ mem_range_self 0 : φ' 0 ∈ ({φ 0}ᶜ : Set S4)) e
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨a, ⟨ha, ha0⟩, rfl⟩ | ⟨hy, -⟩)
      · obtain ⟨z, rfl⟩ := hmem a ha0
        have : z ∈ φ' ⁻¹' piece c := ha
        rw [(isTrisectionChart_pole _).2.2 c, ← hψ.2.2 c] at this
        simpa [hinv] using this
      · exact hy

end HandleCalculus.SphereExample
