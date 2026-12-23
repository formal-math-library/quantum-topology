/-
Model: the unknot of `S² × S¹` is the knot of an unlink.
-/
import Canon.Models.FurtherNotions.KnotFloer.TwoUnlink
import Canon.FurtherNotions.KnotFloer.Knotification

/-!
# The knot of the unlink with two components

A handle attached at a point of either component of the unlink joins the components to one knot.
That knot is the unknot of `S² × S¹`.

## Main results

* `FurtherNotions.KnotFloer.HandleUnknot.through`: the handle joins the components.
* `FurtherNotions.KnotFloer.HandleUnknot.isKnotification`: the unknot is the knot of the unlink.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open Schoenflies (sphereRetraction)

noncomputable section

namespace FurtherNotions.KnotFloer.HandleUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The feet of the handle lie on the two components. -/
theorem isOnLink : JoinsComponents.IsOnLink feet unlink := by
  have hs6 := Real.sin_pi_div_six
  have hπ := Real.pi_pos
  refine ⟨component, fun u v h => sphere_zero_ext ?_, fun u => ?_⟩
  · rw [← sign_component, h, sign_component]
  obtain ⟨r, hr⟩ : ∃ r, r = (u : EuclideanSpace ℝ (Fin 1)) 0 := ⟨_, rfl⟩
  have hr' := eq_one_or u
  have hfeet : ∀ w, feet.toFun (u, w) = ball r w := fun w => hr ▸ rfl
  have hlink : ∀ s, unlink (component u) s = sphereRetraction 3 (strand r s) := fun s => by
    rw [hr, ← sign_component]
    rfl
  rw [← hr] at hr'
  have hr2 : r ^ 2 = 1 := by rcases hr' with rfl | rfl <;> norm_num
  simp only [hfeet, hlink, ← hr]
  refine ⟨fun w => ⟨fun h => ?_, fun h => ?_⟩, 0, ?_, ?_⟩
  · obtain ⟨c, s, hs⟩ := mem_carrier_unlink.1 h
    have hw : ‖(w : E3)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hw
    simp only [Real.norm_eq_abs, sq_abs] at hw
    have h0 := ball_div hr' w 0
    have h1 := ball_div hr' w 1
    have h2 := ball_div hr' w 2
    obtain ⟨-, -, k⟩ := slope_strand (sign_eq c) s
    have hN : 0 < ‖strand (sign c) s‖ := norm_pos_iff.2 (strand_ne_zero (sign_eq c) s)
    have hr0 : r ≠ 0 := fun h => by simp [h] at hr2
    rw [turn_apply, hs] at h0 h1 h2
    have k1 : (sphereRetraction 3 (strand (sign c) s) : E4) 1 = 0 := by
      rw [Schoenflies.coe_sphereRetraction (strand_ne_zero (sign_eq c) s)]
      exact mul_zero _
    have e0 : (sphereRetraction 3 (strand (sign c) s) : E4) 0 /
      (sphereRetraction 3 (strand (sign c) s) : E4) 3 = (w : E3) 1 / (2 * r) := h0
    have e1 : (sphereRetraction 3 (strand (sign c) s) : E4) 1 /
      (sphereRetraction 3 (strand (sign c) s) : E4) 3 = (w : E3) 2 / (2 * r) := h1
    have e2 : (sphereRetraction 3 (strand (sign c) s) : E4) 2 /
      (sphereRetraction 3 (strand (sign c) s) : E4) 3 = (w : E3) 0 / (2 * r) := h2
    rw [e0, e2, div_pow, div_pow, mul_pow, hr2] at k
    have hp : push s = 0 := push_eq_zero (by nlinarith [sq_nonneg ((w : E3) 2)])
    have k0 : (sphereRetraction 3 (strand (sign c) s) : E4) 0 = 0 := by
      rw [Schoenflies.coe_sphereRetraction (strand_ne_zero (sign_eq c) s)]
      show _ * (_ * push s) = _
      rw [hp, mul_zero, mul_zero]
    rw [k0, zero_div, eq_comm, div_eq_zero_iff] at e0
    rw [k1, zero_div, eq_comm, div_eq_zero_iff] at e1
    exact ⟨e0.resolve_right (by simpa using hr0), e1.resolve_right (by simpa using hr0)⟩
  · have hw : |(w : E3) 0| ≤ 1 := (PiLp.norm_apply_le (w : E3) 0).trans
      (mem_closedBall_zero_iff.1 w.2)
    obtain ⟨hw1, hw2⟩ := abs_le.1 hw
    have hrw : |r * (w : E3) 0 / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_two]
      rcases hr' with rfl | rfl <;> simp <;> linarith
    obtain ⟨hx1, hx2⟩ := abs_le.1 hrw
    have hs1 : Real.arcsin (r * (w : E3) 0 / 2) ≤ Real.pi / 6 :=
      (Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩).2 (by rw [hs6]; exact hx2)
    have hs2 : -(Real.pi / 6) ≤ Real.arcsin (r * (w : E3) 0 / 2) :=
      (Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).2
        (by rw [Real.sin_neg, hs6]; exact hx1)
    have h' := strand_eq_ball (ε := r) (s := 2 * Real.arcsin (r * (w : E3) 0 / 2))
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)] at h'
    have e : (EuclideanSpace.single 0 (r * (2 * (r * (w : E3) 0 / 2))) : E3) = w := by
      have : r * (2 * (r * (w : E3) 0 / 2)) = (w : E3) 0 := by linear_combination (w : E3) 0 * hr2
      rw [this]
      ext i
      fin_cases i
      · simp
      · simpa using h.1.symm
      · simpa using h.2.symm
    rw [e] at h'
    rw [← h', ← hlink]
    exact mem_iUnion.2 ⟨_, _, rfl⟩
  · rw [strand_eq_ball (by rw [abs_zero]; positivity)]
    congr 1
    ext i
    fin_cases i <;> simp
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 3 by positivity)] with t ht
    have hpos : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [ht.2])
    have hle : Real.sin (t / 2) ≤ 1 / 2 := by
      rw [← hs6]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith)
        (by linarith [ht.2])
    refine ⟨⟨EuclideanSpace.single 0 (r * (2 * Real.sin (t / 2))), ?_⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos
        (by positivity :
        0 < 2 * Real.sin (t / 2))]
      rcases hr' with rfl | rfl <;> simp <;> linarith
    · exact (strand_eq_ball (by rw [abs_of_pos ht.1]; exact ht.2.le)).symm
    · show 0 < r * (EuclideanSpace.single 0 (r * (2 * Real.sin (t / 2))) : E3) 0
      rw [PiLp.single_apply, if_pos rfl, ← mul_assoc, ← sq, hr2]
      positivity

/-- **The unknot joins the components of the unlink** through the handle. -/
theorem through : JoinsComponents.Through feet unroll belt unlink SphereCircleModel.orientation
    unknot := by
  refine ⟨isOnLink, isBeltSphere, fun p => isLocalDiffeomorphAt_unroll p.2,
    injOn_unroll, fun p hp => preservesAt_unroll hp, core_feet ▸ image_unroll, ?_, fun c s hs => ?_⟩
  · rw [preimage_carrier]
    have hc : Continuous (unknot 0) := contMDiff_boundary.continuous
    have hr : unknot.carrier = range (unknot 0) := by
      ext
      simp [Knot.Link.carrier, Fin.exists_fin_one]
    rw [hr]
    refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
    · have hd : Dense {t : ℝ | Real.sin t = 0}ᶜ := Set.Countable.dense_compl ℝ
        ((countable_range fun n : ℤ => (n : ℝ) * Real.pi).mono fun t ht => Real.sin_eq_zero_iff.1
          ht)
      refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨t, hd t, rfl⟩)
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, fun h => ht (cayley_injective h)⟩
    · exact closure_minimal sdiff_subset ((unknot.periodic 0).compact_of_continuous
        Real.two_pi_pos.ne' hc).isClosed
  · have hs' : Real.sin s ≠ 0 := fun h => hs (congrArg cayley h)
    obtain ⟨a, ha⟩ := exists_sign hs'
    refine ⟨a, fun t => 2 * t, ?_, ?_⟩
    · rw [deriv_const_mul_id]
      norm_num
    · filter_upwards [(isOpen_lt continuous_const
        (continuous_const.mul Real.continuous_sin)).mem_nhds ha] with t ht
      exact unroll_disc (sign_eq a) ht

/-- **The unknot of `S² × S¹` is the knot of the unlink.** -/
theorem isKnotification : IsKnotification SphereCircleModel.orientation unknot
    (Manifold.sphereOrientation 3) unlink :=
  .join ⟨_, _, _, through⟩ .knot

end FurtherNotions.KnotFloer.HandleUnknot
