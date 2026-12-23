/-
The tetrahedral points of a foam which are singular vertices.
-/
import Canon.Lemmas.Supplements.FoamVertices.Arcs
import Canon.Lemmas.Supplements.FoamVertices.Simplex

/-!
# Tetrahedral points which are singular vertices

A foam may look like the cone on any four points of the sphere and six arcs between them that do not
cross.  This is the cone on the edges of a tetrahedron, in smooth coordinates, exactly if the origin
lies inside the tetrahedron of the four points, since a change of coordinates carries the four seams
of the one cone to those of the other.

## Main results

* `Supplements.FoamVertices.hasLocalModel_tetrahedralCone_iff_zero_mem`: the criterion.
-/

open Set InstantonWeb InstantonWeb.Tetrahedron FurtherNotions.FoamSeams
open FoamBifolds (tetrahedralCone)

noncomputable section

namespace Supplements.FoamVertices

variable {v : Fin 4 → Space}

/-- Four points with a positive linear relation and no other are the corners of a tetrahedron about
the origin. -/
theorem zero_mem_interior_of_relation {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (h0 : ∑ i, a i • v i = 0)
    (hr : ∀ c : Fin 4 → ℝ, ∑ i, c i • v i = 0 → ∃ r : ℝ, ∀ i, c i = r * a i) :
    0 ∈ interior (convexHull ℝ (range v)) := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hi : AffineIndependent ℝ v := by
    refine (affineIndependent_iff_of_fintype ℝ v).2 fun w hw h i => ?_
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
    obtain ⟨r, hr⟩ := hr w h
    rw [Finset.sum_congr rfl fun i _ => hr i, ← Finset.mul_sum] at hw
    rw [hr, (mul_eq_zero.1 hw).resolve_right hA.ne', zero_mul]
  let T : Affine.Simplex ℝ Space 3 := ⟨v, hi⟩
  have hw : ∑ i, a i / ∑ j, a j = 1 := by rw [← Finset.sum_div, div_self hA.ne']
  have h1 : Finset.univ.affineCombination ℝ T.points (fun i => a i / ∑ j, a j) = 0 := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
    simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
    rw [h0, smul_zero]
  rw [← interior_eq T, ← h1, Affine.Simplex.affineCombination_mem_interior_iff hw]
  refine fun i => ⟨div_pos (ha i) hA, (div_lt_one hA).2 ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (ha j)
    fun k _ _ => (ha k).le

/-- If no two of the four points are opposite, the cone on the arcs between them consists of the
non-negative combinations of two of them. -/
theorem tetrahedralModel_eq {mid : Fin 4 → Fin 4 → Space} (h : IsTetrahedralData v mid)
    (hne : ∀ j k, j < k → v j + v k ≠ 0) : tetrahedralModel v mid = {z | z.1 = 0 ∧
      ∃ (j k : Fin 4) (s t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ z.2 = s • v j + t • v k} := by
  have hm {j k : Fin 4} (hjk : j < k) : mid j k = shortMiddle v j k := by
    rw [shortMiddle, eq_inv_smul_iff₀ (norm_ne_zero_iff.2 (hne j k hjk))]
    exact (h.2.2.1 j k hjk).2.2.symm
  ext z
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, k, hjk, hz⟩
    rw [hm hjk] at hz
    exact ⟨j, k, mem_arcSector_shortMiddle.1 hz⟩
  · rintro ⟨j, k, s, t, hs, ht, hz⟩
    have key {j k : Fin 4} (hjk : j < k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
        (h : z.2 = s • v j + t • v k) : ∃ j k, j < k ∧ z.2 ∈ arcSector (v j) (v k) (mid j k) :=
      ⟨j, k, hjk, hm hjk ▸ mem_arcSector_shortMiddle.2 ⟨s, t, hs, ht, h⟩⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact key hjk hs ht hz
    · obtain ⟨l, hl⟩ := exists_ne j
      obtain hl | hl := hl.symm.lt_or_gt
      · exact key hl (add_nonneg hs ht) le_rfl (by rw [hz, zero_smul, add_zero, add_smul])
      · exact key hl le_rfl (add_nonneg hs ht) (by rw [hz, zero_smul, zero_add, add_smul])
    · exact key hjk ht hs (hz.trans (add_comm _ _))

/-- Four points of space are the corners of a tetrahedron if their convex hull has an inner
point. -/
theorem affineIndependent_of_mem_interior {x : Space} (h : x ∈ interior (convexHull ℝ (range v))) :
    AffineIndependent ℝ v := by
  have h1 := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 ⟨x, h⟩
  refine (affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n := 3) (by simp)).2 ?_
  rw [← direction_affineSpan, h1, AffineSubspace.direction_top, finrank_top]
  simp

/-- The corners of a regular tetrahedron about the origin have sum zero. -/
theorem sum_corner : ∑ i, corner i = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [sum_inner, inner_sum, inner_corner]
  simp [Fin.sum_univ_four]
  norm_num

variable {mid : Fin 4 → Fin 4 → Space} {X : Set SpaceTime} {q : SpaceTime}

/-- **Which tetrahedral points are singular vertices.**  The cone on six arcs between four points of
the sphere looks like the cone on the edges of a tetrahedron if and only if the origin is an inner
point of the convex hull of the four points. -/
theorem hasLocalModel_tetrahedralCone_iff_zero_mem (h : IsTetrahedralData v mid)
    (hq : HasLocalModel X q (tetrahedralModel v mid)) :
    HasLocalModel X q tetrahedralCone ↔ 0 ∈ interior (convexHull ℝ (range v)) := by
  constructor
  · intro hc
    have h0 : 0 ∈ interior (convexHull ℝ (range corner)) :=
      zero_mem_interior_of_relation (a := fun _ => 1) (fun _ => one_pos) (by simp [sum_corner])
        fun _ h => (exists_eq_of_sum_smul_corner h).imp fun _ h i => by rw [h i, mul_one]
    have hne {j k : Fin 4} (hjk : j < k) : corner j + corner k ≠ 0 := fun e => by
      have := congrArg (inner ℝ (corner j)) e
      rw [inner_add_right, inner_corner, inner_corner, if_pos rfl, if_neg hjk.ne,
        inner_zero_right] at this
      norm_num at this
    have hc' : HasLocalModel X q (tetrahedralModel corner (shortMiddle corner)) := by
      rw [tetrahedralModel_eq isTetrahedralData_corner fun _ _ h => hne h]
      exact (hasLocalModel_tetrahedralCone_iff (affineIndependent_of_mem_interior h0) h0).1 hc
    -- the linear part of the change of model carries the seams to the seams
    obtain ⟨L, L', hL, hm, -⟩ := GaugeAnalysis.WebsProbes.exists_linear_of_models
      (hasLocalModel_offFacets_of_data isTetrahedralData_corner hc')
      (hasLocalModel_offFacets_of_data h hq)
      ((isClosed_eq continuous_fst continuous_const).inter
        (GaugeAnalysis.WebsProbes.isClosed_finite_rays corner fun i e => by
          simpa [e] using norm_corner i))
      (fun r hr v ⟨h2, i, s, hs, e⟩ => ⟨by simp [h2], i, r * s, by positivity, by
        simp [e, smul_smul]⟩)
      fun r hr v ⟨h2, i, s, hs, e⟩ => ⟨by simp [h2], i, r * s, by positivity, by
        simp [e, smul_smul]⟩
    have hi : Function.Injective L := Function.LeftInverse.injective hL
    have h3 (i) : ∃ j, ∃ r : ℝ, 0 < r ∧ L (0, v i) = (0, r • corner j) := by
      obtain ⟨e0, j, r, hr, e⟩ := hm (x := (0, v i)) ⟨rfl, i, 1, zero_le_one, (one_smul _ _).symm⟩
      refine ⟨j, r, hr.lt_of_ne fun hr0 => ?_, Prod.ext e0 e⟩
      have : L (0, v i) = L 0 := by
        rw [map_zero]
        exact Prod.ext e0 (by rw [e, ← hr0, zero_smul]; rfl)
      simpa [show v i = 0 from congrArg Prod.snd (hi this)] using h.1 i
    choose σ ρ hρ e using h3
    have hsum (c : Fin 4 → ℝ) :
        L (0, ∑ i, c i • v i) = (0, ∑ i, (c i * ρ i) • corner (σ i)) := by
      have : ((0, ∑ i, c i • v i) : SpaceTime) = ∑ i, c i • (0, v i) := by
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      simp_rw [this, map_sum, map_smul, e]
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, smul_smul]
    have hσ : Function.Bijective σ := by
      refine Finite.injective_iff_bijective.1 fun i j hij => h.2.1 ?_
      have h4 : ρ j • v i = ρ i • v j := by
        have : L (ρ j • (0, v i)) = L (ρ i • (0, v j)) := by
          rw [map_smul, map_smul, e, e, hij]
          simp [smul_smul, mul_comm]
        exact congrArg Prod.snd (hi this)
      have h5 := congrArg norm h4
      rw [norm_smul, norm_smul, h.1, h.1, Real.norm_of_nonneg (hρ j).le,
        Real.norm_of_nonneg (hρ i).le, mul_one, mul_one] at h5
      exact smul_right_injective Space (hρ i).ne' (h5 ▸ h4)
    refine zero_mem_interior_of_relation (a := fun i => (ρ i)⁻¹) (fun i => inv_pos.2 (hρ i)) ?_
      fun c hc => ?_
    · have h4 := hsum fun i => (ρ i)⁻¹
      simp_rw [inv_mul_cancel₀ (hρ _).ne', one_smul, hσ.sum_comp corner, sum_corner] at h4
      exact congrArg Prod.snd (hi (h4.trans (map_zero L).symm))
    · have h4 := hsum c
      rw [hc] at h4
      have h5 : ∑ i, (c i * ρ i) • corner (σ i) = 0 :=
        (congrArg Prod.snd (h4.symm.trans (map_zero L)))
      let f := Equiv.ofBijective σ hσ
      have h6 : ∑ j, (c (f.symm j) * ρ (f.symm j)) • corner j = 0 := by
        rw [← h5, ← f.sum_comp]
        simp [f]
      obtain ⟨r, hr⟩ := exists_eq_of_sum_smul_corner h6
      refine ⟨r, fun i => ?_⟩
      have := hr (f i)
      rw [f.symm_apply_apply] at this
      rw [← this, mul_inv_cancel_right₀ (hρ i).ne']
  · intro h0
    have hi := affineIndependent_of_mem_interior h0
    let T : Affine.Simplex ℝ Space 3 := ⟨v, hi⟩
    rw [hasLocalModel_tetrahedralCone_iff hi h0, ← tetrahedralModel_eq h fun j k hjk e => ?_]
    · exact hq
    · refine notMem_segment_of_mem_interior (T := T) (interior_eq T ▸ h0) j k ?_
      exact ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by
        rw [← smul_add]
        exact (congrArg _ e).trans (smul_zero _)⟩

end Supplements.FoamVertices
