/-
Collapsing the boundary sphere of a ball to a point.
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# A ball with a hole, its outer sphere collapsed

For a small closed ball inside an open ball of radius `R`, what lies between them becomes, when
the outer sphere is collapsed to a point, a ball of radius `R`: the small sphere becomes the
sphere, the outer sphere the centre.  The map moves each point along its ray from the small
centre; the outer end of the ray is measured by the gauge of the big ball about that centre.

* `TopologicalFour.Skyscraper.exists_sphereCollapse`: the map and its inverse off the centre.
-/

open Metric Set

namespace TopologicalFour.Skyscraper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Collapse of the outer sphere of a ball with a hole onto the centre of a ball. -/
theorem exists_sphereCollapse {u : E} {ρ R : ℝ} (hρ : 0 < ρ) (hu : closedBall u ρ ⊆ ball 0 R) :
    ∃ q : E → E, ∃ θ : OpenPartialHomeomorph E E,
      ContinuousOn q (closedBall 0 R \ ball u ρ) ∧
      (∀ x ∈ closedBall (0 : E) R \ ball u ρ, q x ∈ closedBall 0 R) ∧
      (∀ x ∈ sphere u ρ, q x = (R / ρ) • (x - u)) ∧
      (∀ x ∈ sphere (0 : E) R, q x = 0) ∧
      (∀ x ∈ closedBall (0 : E) R \ ball u ρ, q x ∈ sphere 0 R → x ∈ sphere u ρ) ∧
      θ.source = ball 0 R \ {0} ∧ θ.target = ball 0 R \ closedBall u ρ ∧ ⇑θ.symm = q := by
  have hu0 : u ∈ ball (0 : E) R := hu (mem_closedBall_self hρ.le)
  have hR : 0 < R := by
    have := mem_ball_zero_iff.1 hu0
    linarith [norm_nonneg u]
  set C : Set E := closedBall (-u) R with hC
  have hCc : Convex ℝ C := convex_closedBall _ _
  have hint : interior C = ball (-u) R := interior_closedBall _ hR.ne'
  have hC0 : C ∈ nhds (0 : E) := by
    rw [mem_interior_iff_mem_nhds.symm, hint, mem_ball, dist_zero_left, norm_neg]
    exact mem_ball_zero_iff.1 hu0
  set g : E → ℝ := gauge C with hg
  have hgc : Continuous g := continuous_gauge hCc hC0
  have hgpos : ∀ v : E, v ≠ 0 → 0 < g v := fun v hv =>
    (gauge_pos (absorbent_nhds_zero hC0) (NormedSpace.isVonNBounded_iff ℝ |>.2
      isBounded_closedBall)).2 hv
  have hg1 : ∀ v : E, g v < 1 ↔ u + v ∈ ball (0 : E) R := fun v => by
    rw [hg, gauge_lt_one_iff_mem_interior hCc hC0, hint, mem_ball, mem_ball_zero_iff,
      dist_eq_norm, sub_neg_eq_add, add_comm]
  have hgle : ∀ v : E, g v ≤ 1 ↔ u + v ∈ closedBall (0 : E) R := fun v => by
    rw [hg, gauge_le_one_iff_mem_closure hCc hC0, hC, closure_closedBall, mem_closedBall,
      mem_closedBall_zero_iff, dist_eq_norm, sub_neg_eq_add, add_comm]
  have hgs : ∀ (a : ℝ) (v : E), 0 ≤ a → g (a • v) = a * g v := fun a v ha => by
    rw [hg, gauge_smul_of_nonneg ha, smul_eq_mul]
  -- the small sphere is inside the open ball
  have hsmall : ∀ v : E, v ≠ 0 → ρ * g v < ‖v‖ := fun v hv => by
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : g ((ρ / ‖v‖) • v) < 1 := (hg1 _).2 <| hu <| by
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']
    rwa [hgs _ _ (by positivity), div_mul_eq_mul_div, div_lt_one hn] at h1
  have hden : ∀ v : E, v ≠ 0 → 0 < ‖v‖ - ρ * g v := fun v hv => sub_pos.2 (hsmall v hv)
  set q : E → E := fun x => (R * (1 - g (x - u)) / (‖x - u‖ - ρ * g (x - u))) • (x - u) with hq
  set p : E → E := fun z => u + (ρ / R + (1 - ‖z‖ / R) / g z) • z with hp
  have hqn : ∀ x, x - u ≠ 0 → g (x - u) ≤ 1 →
      ‖q x‖ = R * (1 - g (x - u)) / (‖x - u‖ - ρ * g (x - u)) * ‖x - u‖ := fun x hx hx1 => by
    rw [hq, norm_smul, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg hR.le (sub_nonneg.2 hx1)) (hden _ hx).le)]
  have hne : ∀ x, x ∉ ball u ρ → x - u ≠ 0 ∧ ρ ≤ ‖x - u‖ := fun x hx => by
    rw [mem_ball, not_lt, dist_eq_norm] at hx
    exact ⟨norm_pos_iff.1 (hρ.trans_le hx), hx⟩
  have hnorm : ∀ x ∈ closedBall (0 : E) R \ ball u ρ,
      q x ∈ closedBall 0 R ∧ (‖q x‖ = R → x ∈ sphere u ρ) := fun x hx => by
    obtain ⟨hx0, hxρ⟩ := hne x hx.2
    have hx1 : g (x - u) ≤ 1 := (hgle _).2 (by simpa using hx.1)
    have hd := hden _ hx0
    rw [mem_closedBall_zero_iff, hqn x hx0 hx1, div_mul_eq_mul_div]
    refine ⟨?_, fun h => ?_⟩
    · rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg (mul_nonneg hR.le (hgpos _ hx0).le) (sub_nonneg.2 hxρ)]
    · rw [div_eq_iff hd.ne'] at h
      have h0 : R * g (x - u) * (‖x - u‖ - ρ) = 0 := by nlinarith
      rw [mem_sphere, dist_eq_norm]
      have h1 : R * g (x - u) ≠ 0 := (mul_pos hR (hgpos _ hx0)).ne'
      have := (mul_eq_zero.1 h0).resolve_left h1
      linarith
  -- the two formulas are inverse to each other
  have hpv : ∀ z : E, z ≠ 0 → ‖z‖ < R →
      ρ < ‖p z - u‖ ∧ g (p z - u) < 1 ∧ q (p z) = z := fun z hz hzR => by
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hgz := hgpos z hz
    set a := ρ / R + (1 - ‖z‖ / R) / g z with ha
    have hs : 0 < 1 - ‖z‖ / R := by rw [sub_pos, div_lt_one hR]; exact hzR
    have ha0 : 0 < a := add_pos (by positivity) (div_pos hs hgz)
    have e : p z - u = a • z := by rw [hp]; simp [ha]
    have e1 : a * g z = 1 - (‖z‖ - ρ * g z) / R := by rw [ha]; field_simp; ring
    have hd := hden z hz
    rw [e, norm_smul, Real.norm_of_nonneg ha0.le, hgs _ _ ha0.le]
    refine ⟨?_, ?_, ?_⟩
    · have : ρ * g z < ‖z‖ := hsmall z hz
      rw [ha, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
      have h3 : ρ * (1 - ‖z‖ / R) < (1 - ‖z‖ / R) * ‖z‖ / g z := by
        rw [lt_div_iff₀ hgz]
        nlinarith
      have h4 : ρ = ρ * ‖z‖ / R + ρ * (1 - ‖z‖ / R) := by field_simp; ring
      linarith
    · rw [e1]
      have : 0 < (‖z‖ - ρ * g z) / R := div_pos hd hR
      linarith
    · rw [hq]
      simp only [e]
      rw [norm_smul, Real.norm_of_nonneg ha0.le, hgs _ _ ha0.le, smul_smul,
        show R * (1 - a * g z) / (a * ‖z‖ - ρ * (a * g z)) * a = 1 from ?_, one_smul]
      rw [e1, show a * ‖z‖ - ρ * (1 - (‖z‖ - ρ * g z) / R) = a * ‖z‖ - ρ * (a * g z) by
        rw [e1]]
      have : a * ‖z‖ - ρ * (a * g z) = a * (‖z‖ - ρ * g z) := by ring
      rw [this]
      field_simp
      ring
  have hqv : ∀ x, x - u ≠ 0 → g (x - u) < 1 → ρ < ‖x - u‖ →
      q x ≠ 0 ∧ ‖q x‖ < R ∧ p (q x) = x := fun x hx hx1 hxρ => by
    have hd := hden _ hx
    have hgx := hgpos _ hx
    set c := R * (1 - g (x - u)) / (‖x - u‖ - ρ * g (x - u)) with hc
    have hc0 : 0 < c := div_pos (mul_pos hR (sub_pos.2 hx1)) hd
    have e : q x = c • (x - u) := rfl
    have hlt : c * ‖x - u‖ < R := by
      rw [hc, div_mul_eq_mul_div, div_lt_iff₀ hd]
      nlinarith [mul_pos (mul_pos hR hgx) (sub_pos.2 hxρ)]
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact smul_ne_zero hc0.ne' hx
    · rwa [e, norm_smul, Real.norm_of_nonneg hc0.le]
    · simp only [hp, e]
      rw [norm_smul, Real.norm_of_nonneg hc0.le, hgs _ _ hc0.le, smul_smul,
        show (ρ / R + (1 - c * ‖x - u‖ / R) / (c * g (x - u))) * c = 1 from ?_, one_smul,
        add_sub_cancel]
      rw [hc]
      have h1g := (sub_pos.2 hx1).ne'
      field_simp
      ring
  let θ : PartialEquiv E E :=
    { toFun := p
      invFun := q
      source := ball 0 R \ {0}
      target := ball 0 R \ closedBall u ρ
      map_source' := fun z hz => by
        obtain ⟨h1, h2, -⟩ := hpv z hz.2 (mem_ball_zero_iff.1 hz.1)
        exact ⟨by simpa using (hg1 _).1 h2, fun h => absurd (mem_closedBall.1 h)
          (by rw [dist_eq_norm]; exact not_le.2 h1)⟩
      map_target' := fun x hx => by
        have h1 : ρ < ‖x - u‖ := by
          rw [← dist_eq_norm]; exact not_le.1 fun h => hx.2 (mem_closedBall.2 h)
        obtain ⟨h2, h3, -⟩ := hqv x (norm_pos_iff.1 (hρ.trans h1))
          ((hg1 _).2 (by simpa using hx.1)) h1
        exact ⟨mem_ball_zero_iff.2 h3, h2⟩
      left_inv' := fun z hz => (hpv z hz.2 (mem_ball_zero_iff.1 hz.1)).2.2
      right_inv' := fun x hx => by
        have h1 : ρ < ‖x - u‖ := by
          rw [← dist_eq_norm]; exact not_le.1 fun h => hx.2 (mem_closedBall.2 h)
        exact (hqv x (norm_pos_iff.1 (hρ.trans h1)) ((hg1 _).2 (by simpa using hx.1)) h1).2.2 }
  have hqc : ContinuousOn q (closedBall 0 R \ ball u ρ) := by
    refine ContinuousOn.smul (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)
      (by fun_prop)
    exact (hden _ (hne x hx.2).1).ne'
  refine ⟨q, ⟨⟨θ, ?_, ?_⟩, isOpen_ball.sdiff isClosed_singleton,
      isOpen_ball.sdiff isClosed_closedBall⟩, hqc, fun x hx => (hnorm x hx).1, fun x hx => ?_,
      fun x hx => ?_,
      fun x hx h => (hnorm x hx).2 (mem_sphere_zero_iff_norm.1 h), rfl, rfl, rfl⟩
  · refine ContinuousOn.add continuousOn_const (ContinuousOn.smul ?_ continuousOn_id)
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun z hz => (hgpos z hz.2).ne'
  · exact hqc.mono fun x hx =>
      ⟨ball_subset_closedBall hx.1, fun h => hx.2 (ball_subset_closedBall h)⟩
  · rw [mem_sphere, dist_eq_norm] at hx
    have h1 : g (x - u) < 1 := (hg1 _).2 (hu (by simp [dist_eq_norm, hx]))
    simp only [hq, hx]
    rw [show ρ - ρ * g (x - u) = ρ * (1 - g (x - u)) by ring,
      mul_div_mul_right _ _ (sub_pos.2 h1).ne']
  · have h1 : g (x - u) = 1 := by
      refine le_antisymm ((hgle _).2 (by simpa using sphere_subset_closedBall hx)) ?_
      exact not_lt.1 fun h => by
        have := mem_ball_zero_iff.1 ((hg1 _).1 h)
        rw [add_sub_cancel, mem_sphere_zero_iff_norm.1 hx] at this
        exact lt_irrefl _ this
    simp [hq, h1]

end TopologicalFour.Skyscraper
