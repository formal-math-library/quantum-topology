/-
Smooth regular neighbourhoods and triangulations of space.
-/
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.FurtherTheorems.CurvedNeighbourhood.Proofs

/-!
# Smooth regular neighbourhoods are the regular neighbourhoods of triangulations

Around a tame compact polyhedron in three-space the regular neighbourhoods that are cut out by
smooth functions (`Manifold3.IsSmoothRegularNeighbourhood`) and the derived neighbourhoods of the
triangulations of space agree, up to isotopies with compact support.

## Main results

* `Manifold3.IsSmoothRegularNeighbourhood.isotopic_derived`: every smooth regular neighbourhood is
  isotopic to every derived neighbourhood.
* `Manifold3.isotopic_isSmoothRegularNeighbourhood_iff`: both notions have the same isotopy classes.
-/

open Set Topology Geometry.SimplicialComplex ComparisonTheorems.RegularNeighbourhood Supplements
  Supplements.RegularNeighbourhood Supplements.RegularNeighbourhood.Wedge Surface
open scoped Manifold ContDiff

namespace Manifold3

/-- The map from a normed space to the boundary of the pyramid is an embedding. -/
private theorem isEmbedding_toPyramid {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsEmbedding (toPyramid : V → V × ℝ) := by
  have h (u : V) : 1 - (toPyramid u).2 = (max 1 ‖u‖)⁻¹ := sub_sub_cancel _ _
  have h0 (u : V) : (max 1 ‖u‖)⁻¹ ≠ 0 := inv_ne_zero (one_pos.trans_le (le_max_left _ _)).ne'
  let j (u : V) : {q : V × ℝ // 1 - q.2 ≠ 0} := ⟨toPyramid u, h u ▸ h0 u⟩
  let r (q : {q : V × ℝ // 1 - q.2 ≠ 0}) : V := (1 - q.1.2)⁻¹ ^ 2 • q.1.1
  have hr : Continuous r := (((continuous_const.sub
    (continuous_snd.comp continuous_subtype_val)).inv₀ fun q => q.2).pow 2).smul
      (continuous_fst.comp continuous_subtype_val)
  have hj : Function.LeftInverse r j := fun u => by
    show (1 - (toPyramid u).2)⁻¹ ^ 2 • (max 1 ‖u‖)⁻¹ ^ 2 • u = u
    rw [h, smul_smul, ← mul_pow, inv_mul_cancel₀ (h0 u), one_pow, one_smul]
  exact IsEmbedding.subtypeVal.comp (hj.isEmbedding hr (continuous_toPyramid.subtype_mk _))

variable {X N D A : Set (EuclideanSpace ℝ (Fin 3))} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A tame compact polyhedron is a finite subcomplex of a triangulation of space. -/
theorem nonempty_subcomplexTriangulation_of_tame
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hX : IsCompactPolyhedron (h '' X)) :
    Nonempty (SubcomplexTriangulation X ((Fin 3 → ℝ) × ℝ)) := by
  -- a linear map carries the polyhedron into the unit cube, on which the pyramid rests
  let l := EuclideanSpace.equiv (Fin 3) ℝ
  obtain ⟨C, hC⟩ := ((Canon.GluingSpines.isCompact_of_isCompactPolyhedron hX).image
    l.continuous).isBounded.exists_norm_le
  have h0 : 0 < max 1 C := one_pos.trans_le (le_max_left _ _)
  let B := l.trans (.smulLeft (Units.mk0 _ (inv_ne_zero h0.ne')))
  have hB : ∀ x ∈ h '' X, toPyramid (B x) = (B x, 0) := fun x hx => by
    have h1 : ‖B x‖ ≤ 1 := by
      show ‖(max 1 C)⁻¹ • l x‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
      exact (inv_mul_le_one₀ h0).2 ((hC _ (mem_image_of_mem l hx)).trans (le_max_right _ _))
    simp [toPyramid, max_eq_left h1]
  refine nonempty_subcomplexTriangulation (V := {(0, 1)}) isCompactPolyhedron_pyramid ?_
    (isEmbedding_toPyramid.comp (B.toHomeomorph.isEmbedding.comp h.isEmbedding)) ?_ ?_
  · simp [pyramid]
  · rw [range_comp, (B.toHomeomorph.surjective.comp h.surjective).range_eq, image_univ,
      range_toPyramid, Finset.coe_singleton]
  · have h2 := Canon.GluingSpines.isCompactPolyhedron_image hX
      (Canon.isPiecewiseAffineOn_continuousAffineMap ((ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ).comp
        (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ)).toContinuousAffineMap _)
    convert h2 using 1
    rw [image_comp, image_comp, image_image]
    exact image_congr hB

/-- **Smooth regular neighbourhoods are derived neighbourhoods.**  Every smooth regular
neighbourhood of `X` is isotopic with compact support to every derived neighbourhood of `X` for a
triangulation of space. -/
theorem IsSmoothRegularNeighbourhood.isotopic_derived (hN : IsSmoothRegularNeighbourhood X N)
    {T : SubcomplexTriangulation X E} (hD : T.IsDerivedNeighbourhood D) :
    IsotopicWithCompactSupport N D := by
  obtain ⟨S, G, hS, hG, rfl⟩ := hD.exists_isCollarAround
  exact hG.isotopic_of_isSmoothRegularNeighbourhood hS 0 (isSmoothRegularNeighbourhood_three hN)

/-- **Derived neighbourhoods are smooth regular neighbourhoods.**  Every derived neighbourhood of a
tame compact polyhedron `X` for a triangulation of space is isotopic with compact support to a
smooth regular neighbourhood of `X`. -/
theorem exists_isSmoothRegularNeighbourhood_isotopic
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hX : IsCompactPolyhedron (h '' X))
    {T : SubcomplexTriangulation X E} (hD : T.IsDerivedNeighbourhood D) :
    ∃ N, IsSmoothRegularNeighbourhood X N ∧ IsotopicWithCompactSupport N D := by
  obtain ⟨S, G, hS, hG, rfl⟩ := hD.exists_isCollarAround
  obtain ⟨k, ⟨F, K, hK, -, hF, hF0, rfl, hfix⟩, hN, ρ, ε, hε, hρ, h0, hXρ, hs, hc⟩ :=
    hG.exists_isSmoothRegularNeighbourhood hS 0
  obtain ⟨K', hK', hXK⟩ := hX
  refine ⟨_, ⟨⟨h, K', hK', hXK.symm⟩, hN, ρ, ε, hε, hρ.contDiff, h0, hXρ, hs, fun x hx hxX => ?_⟩,
    (IsotopicWithCompactSupport.of_family F hF hF0 hK hfix _).symm⟩
  rw [← mfderiv_eq_fderiv]
  exact hc x hx hxX

/-- **Agreement.**  Let `X` be a tame compact polyhedron.  The sets that are isotopic to a smooth
regular neighbourhood of `X` are those that are isotopic to a derived neighbourhood of `X` for a
triangulation of space. -/
theorem isotopic_isSmoothRegularNeighbourhood_iff
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hX : IsCompactPolyhedron (h '' X)) :
    (∃ N, IsSmoothRegularNeighbourhood X N ∧ IsotopicWithCompactSupport N A) ↔
      ∃ (T : SubcomplexTriangulation X ((Fin 3 → ℝ) × ℝ)) (D : Set (EuclideanSpace ℝ (Fin 3))),
        T.IsDerivedNeighbourhood D ∧ IsotopicWithCompactSupport D A := by
  constructor
  · rintro ⟨N, hN, hA⟩
    obtain ⟨T⟩ := nonempty_subcomplexTriangulation_of_tame h hX
    obtain ⟨D, hD⟩ : ∃ D, T.IsDerivedNeighbourhood D :=
      ⟨_, _, _, isCentreMap_barycentre _, isCentreMap_barycentre _, rfl⟩
    exact ⟨T, D, hD, (hN.isotopic_derived hD).symm.trans hA⟩
  · rintro ⟨T, D, hD, hA⟩
    obtain ⟨N, hN, hND⟩ := exists_isSmoothRegularNeighbourhood_isotopic h hX hD
    exact ⟨N, hN, hND.trans hA⟩

end Manifold3
