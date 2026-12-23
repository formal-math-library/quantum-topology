/-
All cones on tetrahedra in the sphere are alike, and they have charts.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.SideGerm
import Canon.Lemmas.InstantonFloer.Webs.ConeHomeomorph
import Canon.Lemmas.WebFoams.Tetrahedral.ConeMaps
import Canon.Lemmas.WebFoams.Tetrahedral.RegularChart
import Canon.Lemmas.WebFoams.Tetrahedral.SmallMotion

/-!
# Existence of charts of the cone on a tetrahedron

The third local model of a foam is the cone on any four points of the sphere and six arcs between
them that do not cross.  The points and the arcs may be moved to those of a regular tetrahedron
without crossing.  For small motions there are maps between the cones, so there are such maps for
all motions.  They carry the chart of the cone on the regular tetrahedron to one of each other cone.

## Main results

* `WebFoams.exists_isConeMap_corner`: maps from the cone on the regular tetrahedron.
* `WebFoams.exists_isConeChart`: existence of charts.
-/

open Set Filter Function InstantonWeb InstantonWeb.Tetrahedron InstantonWeb.StandardPosition
open ConeMotion Supplements.FoamVertices FurtherNotions.FoamSeams
open FoamBifolds (tetrahedronVertex)
open scoped Topology

noncomputable section

namespace WebFoams

variable {v w : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

/-- **Paths of tetrahedra:** there are maps between the cones along a path. -/
theorem exists_isConeMap_of_path {V : ℝ → Fin 4 → Space} {M : ℝ → Fin 4 → Fin 4 → Space}
    (hV : Continuous V) (hM : ∀ j k, j < k → Continuous fun s => M s j k)
    (h : ∀ s, IsTetrahedralData (V s) (M s)) (s t : ℝ) :
    ∃ G, IsConeMap (V s) (M s) (V t) (M t) G := by
  refine PreconnectedSpace.induction₂' (fun s t => ∃ G, IsConeMap (V s) (M s) (V t) (M t) G)
    (fun s => ?_) ⟨fun s t r ⟨G, hG⟩ ⟨G', hG'⟩ => ⟨_, hG'.comp hG (h t).1⟩⟩ s t
  obtain ⟨ε, hε, h1⟩ := exists_isConeMap_near (h s)
  have h2 : ∀ᶠ t in 𝓝 s, ∀ i, dist (V t i) (V s i) < ε := eventually_all.2 fun i =>
    (((continuous_apply i).comp hV).tendsto s).eventually (Metric.ball_mem_nhds _ hε)
  have h3 : ∀ᶠ t in 𝓝 s, ∀ j k, j < k → dist (M t j k) (M s j k) < ε :=
    eventually_all.2 fun j => eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hjk =>
      ((hM j k hjk).tendsto s).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [h2, h3] with t h2 h3
  obtain ⟨G, hG⟩ := (h1 _ _ (h t).1 (h t).2.2.1 h2 h3).2
  exact ⟨⟨G, hG⟩, hG.exists_inverse⟩

/-! ### Tetrahedra with the smaller arcs -/

/-- The points of the sphere in the directions of four vectors. -/
def ends (w : Fin 4 → Space) (i : Fin 4) : Space := ‖w i‖⁻¹ • w i

/-- Points of the sphere are their own directions. -/
theorem ends_eq (hw : ∀ i, ‖w i‖ = 1) : ends w = w := funext fun i => by
  rw [ends, hw, inv_one, one_smul]

/-- Positive multiples of vectors have the same directions. -/
theorem ends_smul {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) : (ends fun i => c i • w i) = ends w :=
  funext fun i => by
    rw [ends, norm_smul, Real.norm_of_nonneg (hc i).le, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (hc i).ne', mul_one, ends]

/-- Non-negative coordinates on an edge. -/
theorem mem_coords_edges (j k : Fin 4) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (Pi.single j s + Pi.single k t : Fin 4 → ℝ) ∈ coords edges :=
  ⟨add_nonneg (Pi.single_nonneg.2 hs) (Pi.single_nonneg.2 ht), _, mem_edges j k,
    (support_add _ _).trans (union_subset (Pi.support_single_subset.trans (by simp))
      (Pi.support_single_subset.trans (by simp)))⟩

/-- The vectors are not zero if the sectors between them meet only in common rays. -/
theorem ne_zero_of_isEmbedded (hw : IsEmbedded edges w) (i : Fin 4) : w i ≠ 0 := fun e => by
  have h := congrFun (hw (mem_coords_edges i i zero_le_one le_rfl)
    (mem_coords_edges i i le_rfl le_rfl) (by simp only [sum_single, e, smul_zero])) i
  simp at h

/-- If the sectors between four vectors meet only in common rays, then their directions are the
corners of a tetrahedron in the sphere. -/
theorem isTetrahedralData_ends (hw : IsEmbedded edges w) :
    IsTetrahedralData (ends w) (shortMiddle (ends w)) := by
  have h0 (i) : ‖w i‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_isEmbedded hw i)
  refine isTetrahedralData_shortMiddle (fun i => norm_smul_inv_norm (norm_ne_zero_iff.1 (h0 i)))
    fun j k l m s t s' t' hs ht hs' ht' e => ?_
  simp only [ends, smul_smul] at e
  have h1 (i) : 0 ≤ ‖w i‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have h2 := hw (mem_coords_edges j k (mul_nonneg hs (h1 j)) (mul_nonneg ht (h1 k)))
    (mem_coords_edges l m (mul_nonneg hs' (h1 l)) (mul_nonneg ht' (h1 m)))
    (by simpa only [sum_single] using e)
  have h3 (j k : Fin 4) (s t : ℝ) : (Pi.single j s + Pi.single k t : Fin 4 → ℝ) =
      (fun i => ‖w i‖) * (Pi.single j (s * ‖w j‖⁻¹) + Pi.single k (t * ‖w k‖⁻¹)) := by
    rw [mul_add, ← Pi.single_mul_right, ← Pi.single_mul_right, mul_left_comm,
      mul_inv_cancel₀ (h0 j), mul_left_comm, mul_inv_cancel₀ (h0 k), mul_one, mul_one]
  rw [h3 j, h3 l, h2]

/-- If no two corners of a tetrahedron in the sphere are opposite, then the sectors between them
meet only in common rays. -/
theorem isEmbedded_edges (h : IsTetrahedralData v mid) (hne : ∀ j k, j ≠ k → v j + v k ≠ 0) :
    IsEmbedded edges v := by
  refine .of_subdivision (cone_halves (ρ := fun p => ‖v p.1 + v p.2‖) fun p hp =>
    norm_pos_iff.2 (hne _ _ hp)) ?_
  have h1 : (fun p => ∑ i, subdivision (fun p => ‖v p.1 + v p.2‖) p i • v i) = corners v mid := by
    funext ⟨i, k⟩
    by_cases hik : i = k
    · subst hik
      simp [subdivision, corners, Pi.single_apply, ite_smul]
    · have h2 := (isArc h hik).eq_sub
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), eq_sub_iff_add_eq'] at h2
      have h3 := sum_single v i k 1 1
      rw [one_smul, one_smul] at h3
      simp only [subdivision, corners, if_neg hik, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, h3]
      exact (inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hne i k hik))).2 h2
  rw [h1]
  exact isEmbedded_corners h

/-- There are maps between the cones along a path of vectors. -/
theorem exists_isConeMap_ends {W : ℝ → Fin 4 → Space} (hW : Continuous W)
    (h : ∀ s, IsEmbedded edges (W s)) (s t : ℝ) : ∃ G, IsConeMap (ends (W s))
      (shortMiddle (ends (W s))) (ends (W t)) (shortMiddle (ends (W t))) G := by
  have h1 (i) : Continuous fun s => ends (W s) i := by
    have h2 := (continuous_apply i).comp hW
    exact (h2.norm.inv₀ fun s => norm_ne_zero_iff.2 (ne_zero_of_isEmbedded (h s) i)).smul h2
  refine exists_isConeMap_of_path (V := fun s => ends (W s)) (continuous_pi h1)
    (fun j k hjk => ?_) (fun s => isTetrahedralData_ends (h s)) s t
  refine (((h1 j).add (h1 k)).norm.inv₀ fun s e => ?_).smul ((h1 j).add (h1 k))
  have h2 := ((isTetrahedralData_ends (h s)).2.2.1 j k hjk).1
  rw [shortMiddle, show ends (W s) j + ends (W s) k = 0 from norm_eq_zero.1 e, smul_zero,
    norm_zero] at h2
  exact zero_ne_one h2

/-! ### Opposite points -/

/-- **Opposite points are moved apart,** along the arcs between them. -/
theorem exists_isConeMap_edges (h : IsTetrahedralData v mid) : ∃ w : Fin 4 → Space,
    IsEmbedded edges w ∧ (∀ i, ‖w i‖ = 1) ∧ ∃ G, IsConeMap v mid w (shortMiddle w) G := by
  obtain ⟨ε, hε, hG⟩ := exists_isConeMap_near h
  let μ : Fin 4 → Space := fun i => ∑ k, if v i + v k = 0 then middle mid i k else 0
  have hμ {i k : Fin 4} (hik : v i + v k = 0) : μ i = middle mid i k := by
    refine (Fintype.sum_eq_single k fun l hl => if_neg fun e => hl (h.2.1 ?_)).trans (if_pos hik)
    exact add_left_cancel (e.trans hik.symm)
  let u : ℝ → Fin 4 → Space := fun r => ends fun i => v i + r • μ i
  have h1 (i) : ∀ᶠ r in 𝓝 (0 : ℝ), v i + r • μ i ≠ 0 := by
    have : Continuous fun r : ℝ => v i + r • μ i := by fun_prop
    exact (this.tendsto 0).eventually_ne (by simpa using norm_ne_zero_iff.1 (h.1 i ▸ one_ne_zero))
  have h2 (i) : Tendsto (fun r => u r i) (𝓝 0) (𝓝 (v i)) := by
    have h3 : ContinuousAt (fun r : ℝ => v i + r • μ i) 0 := by fun_prop
    have h4 : Tendsto (fun r => u r i) (𝓝 0)
        (𝓝 (‖v i + (0 : ℝ) • μ i‖⁻¹ • (v i + (0 : ℝ) • μ i))) :=
      (h3.norm.inv₀ (by simp [h.1])).smul h3
    rwa [zero_smul, add_zero, h.1, inv_one, one_smul] at h4
  have h3 (j k) (hjk : j < k) : ∀ᶠ r in 𝓝[>] (0 : ℝ), u r j + u r k ≠ 0 ∧
      dist (shortMiddle (u r) j k) (mid j k) < ε := by
    have hA := isArc h hjk.ne
    have hm : middle mid j k = mid j k := by rw [middle, min_eq_left hjk.le, max_eq_right hjk.le]
    rw [hm] at hA
    by_cases h0 : v j + v k = 0
    · have hj : μ j = mid j k := (hμ h0).trans hm
      have hk : μ k = mid j k := (hμ ((add_comm _ _).trans h0)).trans ((middle_comm k j).trans hm)
      filter_upwards [self_mem_nhdsWithin, (h1 j).filter_mono nhdsWithin_le_nhds] with r hr h4
      rw [hj] at h4
      have hr : 0 < r := hr
      have h5 : ‖v k + r • mid j k‖ = ‖v j + r • mid j k‖ := by
        have h6 : inner ℝ (v j) (r • mid j k) = 0 := by
          rw [real_inner_smul_right, hA.inner_eq, h0, norm_zero, zero_div, mul_zero]
        rw [eq_neg_of_add_eq_zero_right h0, neg_add_eq_sub, norm_sub_eq_norm_add h6, add_comm]
      have h6 : u r j + u r k = (‖v j + r • mid j k‖⁻¹ * (2 * r)) • mid j k := by
        simp only [u, ends, hj, hk, h5]
        rw [← smul_add, add_add_add_comm, h0, zero_add, mul_smul, two_mul, add_smul]
      have h7 : 0 < ‖v j + r • mid j k‖⁻¹ * (2 * r) := by
        have := norm_pos_iff.2 h4
        positivity
      have h8 : u r j + u r k ≠ 0 := by
        rw [h6]
        exact smul_ne_zero h7.ne' (norm_ne_zero_iff.1 (hA.norm_middle ▸ one_ne_zero))
      refine ⟨h8, ?_⟩
      rw [shortMiddle, h6, norm_smul, hA.norm_middle, mul_one, Real.norm_of_nonneg h7.le,
        inv_smul_smul₀ h7.ne', dist_self]
      exact hε
    · have h4 := (h2 j).add (h2 k)
      have h5 := (h4.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul h4
      rw [(inv_smul_eq_iff₀ (norm_ne_zero_iff.2 h0)).2 (h.2.2.1 j k hjk).2.2] at h5
      exact ((h4.eventually_ne h0).and (h5.eventually (Metric.ball_mem_nhds _ hε))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨r, h3, h4, h5⟩ := ((eventually_all.2 fun j => eventually_all.2 fun k =>
    eventually_imp_distrib_left.2 (h3 j k)).and (((eventually_all.2 fun i =>
      (h2 i).eventually (Metric.ball_mem_nhds _ hε)).and (eventually_all.2 h1)).filter_mono
        nhdsWithin_le_nhds)).exists
  have hn (i) : ‖u r i‖ = 1 := norm_smul_inv_norm (h5 i)
  obtain ⟨h6, h7⟩ := hG (u r) (shortMiddle (u r)) hn
    (fun j k hjk => shortMiddle_spec hn (h3 j k hjk).1) h4 fun j k hjk => (h3 j k hjk).2
  exact ⟨u r, isEmbedded_edges h6 fun j k hjk => hjk.lt_or_gt.elim (fun h => (h3 j k h).1)
    fun h => add_comm (u r k) _ ▸ (h3 k j h).1, hn, h7⟩

/-! ### The regular tetrahedron -/

/-- A linear automorphism of space is joined to an isometry. -/
theorem exists_path_isometry (L : Space ≃L[ℝ] Space) :
    ∃ (γ : ℝ → Space →L[ℝ] Space) (R : Space ≃ₗᵢ[ℝ] Space), Continuous γ ∧ (∀ x, γ 0 x = R x) ∧
      (∀ x, γ 1 x = L x) ∧ ∀ t, Injective (γ t) := by
  have h0 : (L : Space →L[ℝ] Space).det ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  rcases h0.lt_or_gt with h | h
  · have h1 : 0 < (-(L : Space →L[ℝ] Space)).det := by
      have h2 := LinearMap.det_smul (-1 : ℝ) (L : Space →L[ℝ] Space).toLinearMap
      rw [neg_one_smul, finrank_euclideanSpace_fin] at h2
      refine (neg_pos.2 h).trans_eq (Eq.trans ?_ h2.symm)
      rw [ContinuousLinearMap.det]
      ring
    obtain ⟨γ, hγ, h2, h3, h4⟩ := FurtherTheory.FloerNaturality.exists_path_of_det_pos h1
    exact ⟨fun t => -γ t, LinearIsometryEquiv.neg ℝ, hγ.continuous.neg, fun x => by simp [h2],
      fun x => by simp [h3], fun t => neg_injective.comp (h4 t)⟩
  · obtain ⟨γ, hγ, h2, h3, h4⟩ := FurtherTheory.FloerNaturality.exists_path_of_det_pos h
    exact ⟨γ, .refl ℝ Space, hγ.continuous, fun x => by simp [h2], fun x => by simp [h3], h4⟩

/-- **All cones on tetrahedra are alike:** there is a map from the cone on the regular tetrahedron
to each of them. -/
theorem exists_isConeMap_corner (h : IsTetrahedralData v mid) :
    ∃ G, IsConeMap corner middleArc v mid G := by
  obtain ⟨w, hw, hn, G, hG⟩ := exists_isConeMap_edges h
  obtain ⟨W, hWc, rfl, hW, s, hs⟩ := exists_path_tetrahedron hw
  obtain ⟨G₁, hG₁⟩ := exists_isConeMap_ends hWc hW s 0
  rw [ends_eq hn] at hG₁
  obtain ⟨L, c, hc, hL⟩ := exists_linearEquiv_tetrahedron (affineIndependent_of_mem_interior hs) hs
  obtain ⟨γ, R, hγ, h0, h1, hi⟩ := exists_path_isometry L
  have hE : IsEmbedded edges corner := isEmbedded_edges isTetrahedralData_corner fun j k hjk e => by
    have := congrArg (inner ℝ (corner j)) e
    rw [inner_add_right, inner_corner, inner_corner, if_pos rfl, if_neg hjk, inner_zero_right]
      at this
    norm_num at this
  obtain ⟨G₂, hG₂⟩ := exists_isConeMap_ends (W := fun t i => γ t (corner i)) (by fun_prop)
    (fun t a ha b hb e => hE ha hb (hi t (by simpa [map_sum] using e))) 0 1
  have h2 : ends (fun i => γ 0 (corner i)) = fun i => R (corner i) := by
    simp only [h0]
    exact ends_eq fun i => (R.norm_map _).trans (norm_corner i)
  have h3 : ends (fun i => γ 1 (corner i)) = ends (W s) := by
    have h4 (i) : γ 1 (corner i) = ((√3)⁻¹ * c i) • W s i := by
      rw [h1, show corner i = (√3)⁻¹ • tetrahedronVertex i from rfl, map_smul, hL, smul_smul]
    simp only [h4]
    exact ends_smul fun i => mul_pos (by positivity) (hc i)
  have h4 : shortMiddle (fun i => R (corner i)) = fun j k => R (shortMiddle corner j k) := by
    funext j k
    rw [shortMiddle, ← map_add, R.norm_map, ← map_smul, shortMiddle]
  rw [h2, h3, h4] at hG₂
  obtain ⟨G', hG'⟩ := hG.exists_inverse
  have h5 := hG'.comp (hG₁.comp (hG₂.comp (isConeMap_isometry norm_corner (shortMiddle corner) R)
    fun i => (R.norm_map _).trans (norm_corner i)) (isTetrahedralData_ends (hW s)).1) hn
  refine ⟨_, { h5 with mem_iff := fun p => (h5.mem_iff p).trans ?_ }⟩
  rw [StandardPosition.tetrahedralModel_corner,
    StatementNotions.ConicalBifold.tetrahedralModel_corner]

/-- **Existence of charts:** each cone on a tetrahedron in the sphere has a bifold chart. -/
theorem exists_isConeChart (h : IsTetrahedralData v mid) : ∃ q, IsConeChart v mid q :=
  (exists_isConeMap_corner h).imp' _ fun _ hG => hG.isConeChart norm_corner isConeChart_regular

end WebFoams
