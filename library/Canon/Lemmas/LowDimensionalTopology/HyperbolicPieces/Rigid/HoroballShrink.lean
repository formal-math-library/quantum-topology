/-
The horoballs of a lattice near a boundary point that is not a cusp are small.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Charts
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Conical
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspStabiliser
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary

/-!
# Horoballs near a point that is not a cusp

A horoball with a low point either has Euclidean diameter at most `δ` or holds the point above
that one at height `δ / 2`.  The horoballs of the second kind near one boundary point meet a
common bounded set, so they are one horoball, and near a point other than its foot there are
none.

## Main results

* `LowDimensionalTopology.eventually_small_horoball`.
-/

open OnePoint Real Filter Topology Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

variable {n k : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p₀ : HalfSpaceModel n} {R : ℝ}

/-- Two points of a horoball with low first point are near, or the horoball holds the point above
the first one at height `δ / 2`. -/
theorem small_or_one_le_height (b : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {δ : ℝ} (hδ : 0 < δ)
    {p : HalfSpaceModel n} (hp : p.height ≤ δ / 4) (hb : 1 ≤ (b p).height) :
    (∀ x, 1 ≤ (b x).height → ‖x.1 - p.1‖ ≤ 2 * δ) ∨
      1 ≤ (b (mk' (horiz p) (δ / 2) (half_pos hδ))).height := by
  have hh := height_pos' p
  cases hξ : cuspPoint b using OnePoint.rec with
  | infty =>
    obtain ⟨s, hs, L, v, hT⟩ := exists_similarity_of_boundaryMap_cuspPoint (γ := 1) (a := 1)
      (b := b)
      (by rw [hξ, boundaryMap_one]; exact cuspPoint_eq_of_boundaryMap (boundaryMap_one _))
    simp only [IsometryEquiv.coe_one, id_eq] at hT
    rw [hT, height_similarity] at hb
    refine Or.inr ?_
    rw [hT, height_similarity, height_mk']
    nlinarith
  | coe ξ =>
    set T := (horizTranslation (-ξ)).trans inversion with hTdef
    have hcp : cuspPoint T = (ξ : OnePoint _) := cuspPoint_eq_of_boundaryMap (by
      rw [hTdef, boundaryMap_trans, boundaryMap_horizTranslation_coe, add_neg_cancel,
        boundaryMap_inversion_zero])
    obtain ⟨s, hs, L, v, hT⟩ := exists_similarity_of_boundaryMap_cuspPoint (γ := 1) (a := T)
      (b := b)
      (by rw [hcp, hξ, boundaryMap_one])
    have hheight : ∀ x, (b x).height = s * x.height / rad ξ x ^ 2 := fun x => by
      rw [show b x = similarity s hs L v (T x) from hT x, height_similarity, hTdef,
        IsometryEquiv.trans_apply, height_inversion, height_horizTranslation, ← rad_zero,
        rad_horizTranslation, zero_sub, neg_neg, mul_div_assoc]
    have hball : ∀ x, 1 ≤ (b x).height → rad ξ x ^ 2 ≤ s * x.height := fun x hx => by
      rw [hheight, one_le_div (pow_pos (rad_pos ξ x) 2)] at hx
      exact hx
    rcases le_or_gt s δ with hsδ | hsδ
    · refine Or.inl fun x hx => ?_
      have hrad : ∀ y, 1 ≤ (b y).height → rad ξ y ≤ δ := fun y hy => by
        refine le_trans ?_ hsδ
        have h1 := (hball y hy).trans (mul_le_mul_of_nonneg_left (height_le_rad ξ y) hs.le)
        rw [sq] at h1
        exact le_of_mul_le_mul_right h1 (rad_pos ξ y)
      have h := norm_sub_le_norm_sub_add_norm_sub x.1 (joinCoord ξ 0) p.1
      linarith [hrad x hx, hrad p hb, norm_sub_rev (joinCoord ξ 0) p.1,
        show rad ξ x = ‖x.1 - joinCoord ξ 0‖ from rfl,
        show rad ξ p = ‖p.1 - joinCoord ξ 0‖ from rfl]
    · refine Or.inr ?_
      rw [hheight, one_le_div (pow_pos (rad_pos ξ _) 2), rad_sq, horiz_mk', height_mk']
      have h1 := hball p hb
      rw [rad_sq] at h1
      nlinarith [mul_le_mul_of_nonneg_left hp hs.le, mul_lt_mul_of_pos_right hsδ hδ]

/-- Near a point that is not a cusp the horoballs of the system are small. -/
theorem eventually_small_horoball (hc : IsCuspSystem Γ a p₀ R) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∉ cuspFeet Γ a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in boundaryNhds (u : OnePoint (EuclideanSpace ℝ (Fin n))), ∀ i, ∀ g ∈ Γ,
      1 ≤ (a i (g p)).height → ∀ x, 1 ≤ (a i (g x)).height → ‖x.1 - p.1‖ ≤ δ := by
  obtain ⟨hhor, hht⟩ := tendsto_boundaryNhds_coe.1
    (tendsto_id (x := boundaryNhds (u : OnePoint (EuclideanSpace ℝ (Fin n)))))
  obtain ⟨e, he, rfl⟩ : ∃ e, 0 < e ∧ δ = 2 * e := ⟨δ / 2, half_pos hδ, by ring⟩
  set o := mk' u (e / 2) (half_pos he)
  have hev : ∀ᶠ p in boundaryNhds (u : OnePoint (EuclideanSpace ℝ (Fin n))),
      p.height ≤ e / 4 ∧ dist (mk' (horiz p) (e / 2) (half_pos he)) o ≤ 1 := by
    filter_upwards [hht.eventually_le_const (show (0 : ℝ) < e / 4 by positivity),
      Metric.tendsto_nhds.1 hhor (e / 2) (half_pos he)] with p h1 h2
    exact ⟨h1, dist_horizontal_le_one _ _ _ (by rw [← dist_eq_norm]; exact h2.le)⟩
  by_cases hbig : ∃ i, ∃ g ∈ Γ, ∃ q, dist q o ≤ 1 ∧ 1 ≤ (a i (g q)).height
  · obtain ⟨j, h, hh, q, hqo, hq⟩ := hbig
    have hlow : ∀ᶠ p in boundaryNhds (u : OnePoint (EuclideanSpace ℝ (Fin n))),
        (a j (h p)).height < 1 := by
      have hne : boundaryMap (h.trans (a j)) u ≠ ∞ := fun he => hu ⟨j, h.symm, Γ.inv_mem hh, by
        rw [boundaryMap_trans, ← boundaryMap_cuspPoint (a j)] at he
        rw [← (boundaryMap_bijective (a j)).1 he, boundaryMap_symm_apply]⟩
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
      have hlim := tendsto_boundaryMap (h.trans (a j)) (u : OnePoint (EuclideanSpace ℝ (Fin n)))
      rw [← hw] at hlim
      exact (tendsto_boundaryNhds_coe.1 hlim).2.eventually_lt_const one_pos
    filter_upwards [hev, hlow] with p ⟨hp, hpo⟩ hlowp i g hg hgp
    refine (small_or_one_le_height (g.trans (a i)) he hp hgp).resolve_right fun hq' => ?_
    rw [IsometryEquiv.trans_apply] at hq'
    set q' := mk' (horiz p) (e / 2) (half_pos he)
    have h1 := height_mul_exp_neg_dist_le (a i (g q')) (a i (g q))
    rw [(a i).dist_eq, g.dist_eq] at h1
    have h2 : exp (-3) ≤ (a i (g q)).height := by
      refine le_trans ?_ h1
      refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hq')
      exact exp_le_exp.2 (by linarith [dist_triangle q' o q, dist_comm o q])
    have h3 : exp (-3) ≤ (a j ((h * g⁻¹) (g q))).height := by
      rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
      exact le_trans (exp_le_one_iff.2 (by norm_num)) hq
    obtain ⟨rfl, hs⟩ := hc.separated i j _ (Γ.mul_mem hh (Γ.inv_mem hg)) (g q) h2 h3
    have h4 := hc.height_eq i _ hs (g p)
    rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at h4
    linarith
  · filter_upwards [hev] with p ⟨hp, hpo⟩ i g hg hgp
    exact (small_or_one_le_height (g.trans (a i)) he hp hgp).resolve_right fun hq =>
      hbig ⟨i, g, hg, _, hpo, hq⟩

end LowDimensionalTopology
