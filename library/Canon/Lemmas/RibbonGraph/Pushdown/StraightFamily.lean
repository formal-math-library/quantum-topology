/-
The deformation that makes the legs of all coupons straight.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.Windows
import Canon.RibbonGraph.Family

/-!
# Straightening all legs by a deformation

The ribbons of a diagram are straightened in the windows around their attached ends, in the
coordinates of the tubes along the tails. This is a smooth family of ribbon diagrams on the
graph of the diagram, with the squares fixed, which moves the ribbons inside the tubes only.

## Main definitions

* `RibbonGraphB.Diagram.TailSystem.LegWindows.moved`, `movedFraming`: the deformed ribbons.

## Main results

* `RibbonGraphB.Diagram.TailSystem.LegWindows.exists_straightFamily`: they form a family.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem}

namespace LegWindows

variable (W : τ.LegWindows)

/-- The deformed core of the ribbon `r` at the time and the parameter `z`. -/
def moved (r : Fin D.graph.ribbons) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if h : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |z.2 - τ.legParam ℓ| < W.ρ then
    frontTube (τ h.choose.coupon).chart (straightPoint (D.legX h.choose)
      (z.1 * straightWeight (τ.legParam h.choose) W.ρ z.2) (W.point h.choose z.2))
  else D.strand r z.2

/-- The deformed framing of the ribbon `r` at the time and the parameter `z`. -/
def movedFraming (r : Fin D.graph.ribbons) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if h : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |z.2 - τ.legParam ℓ| < W.ρ then
    fderiv ℝ (frontTube (τ h.choose.coupon).chart) (straightPoint (D.legX h.choose)
        (z.1 * straightWeight (τ.legParam h.choose) W.ρ z.2) (W.point h.choose z.2))
      (straightFrame (z.1 * straightWeight (τ.legParam h.choose) W.ρ z.2)
        (W.frame h.choose z.2))
  else D.framing r z.2

/-- Two windows of one ribbon that share a parameter are one window. -/
theorem leg_eq {ℓ ℓ' : D.graph.Leg} {r : Fin D.graph.ribbons} {s : ℝ}
    (h : (D.graph.legEnd ℓ).1 = r) (h' : (D.graph.legEnd ℓ').1 = r)
    (hs : |s - τ.legParam ℓ| ≤ W.ρa) (hs' : |s - τ.legParam ℓ'| ≤ W.ρa) : ℓ = ℓ' := by
  refine D.graph.legEnd_injective (Prod.ext (h.trans h'.symm) ?_)
  have := W.ρa_lt
  simp only [legParam] at hs hs'
  rw [abs_le] at hs hs'
  by_contra hne
  cases h1 : (D.graph.legEnd ℓ).2 <;> cases h2 : (D.graph.legEnd ℓ').2 <;>
    simp [h1, h2, level] at hne hs hs' <;> linarith

/-- The deformed core in a window. -/
theorem moved_eq {ℓ : D.graph.Leg} {r : Fin D.graph.ribbons} (hr : (D.graph.legEnd ℓ).1 = r)
    {z : ℝ × ℝ} (hz : |z.2 - τ.legParam ℓ| < W.ρ) :
    W.moved r z = frontTube (τ ℓ.coupon).chart (straightPoint (D.legX ℓ)
      (z.1 * straightWeight (τ.legParam ℓ) W.ρ z.2) (W.point ℓ z.2)) := by
  have h : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |z.2 - τ.legParam ℓ| < W.ρ := ⟨ℓ, hr, hz⟩
  rw [moved, dif_pos h, W.leg_eq h.choose_spec.1 hr (h.choose_spec.2.le.trans W.ρ_le)
    (hz.le.trans W.ρ_le)]

/-- The deformed framing in a window. -/
theorem movedFraming_eq {ℓ : D.graph.Leg} {r : Fin D.graph.ribbons}
    (hr : (D.graph.legEnd ℓ).1 = r) {z : ℝ × ℝ} (hz : |z.2 - τ.legParam ℓ| < W.ρ) :
    W.movedFraming r z = fderiv ℝ (frontTube (τ ℓ.coupon).chart) (straightPoint (D.legX ℓ)
        (z.1 * straightWeight (τ.legParam ℓ) W.ρ z.2) (W.point ℓ z.2))
      (straightFrame (z.1 * straightWeight (τ.legParam ℓ) W.ρ z.2) (W.frame ℓ z.2)) := by
  have h : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |z.2 - τ.legParam ℓ| < W.ρ := ⟨ℓ, hr, hz⟩
  rw [movedFraming, dif_pos h, W.leg_eq h.choose_spec.1 hr (h.choose_spec.2.le.trans W.ρ_le)
    (hz.le.trans W.ρ_le)]

/-- Where the weight of every window of a ribbon vanishes, the ribbon stands still. -/
theorem moved_of_weight {r : Fin D.graph.ribbons} {z : ℝ × ℝ}
    (h : ∀ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r →
      z.1 * straightWeight (τ.legParam ℓ) W.ρ z.2 = 0) :
    W.moved r z = D.strand r z.2 ∧ W.movedFraming r z = D.framing r z.2 := by
  by_cases hex : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |z.2 - τ.legParam ℓ| < W.ρ
  · obtain ⟨ℓ, hr, hz⟩ := hex
    rw [W.moved_eq hr hz, W.movedFraming_eq hr hz, h ℓ hr]
    have hs : z.2 ∈ Metric.closedBall (τ.legParam ℓ) W.ρa := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hz.le.trans W.ρ_le
    simp [straightPoint, straightFrame, W.strand_eq ℓ _ hs, W.framing_eq ℓ _ hs, hr]
  · rw [moved, movedFraming, dif_neg hex, dif_neg hex]
    exact ⟨rfl, rfl⟩

/-- At the time zero nothing has moved. -/
theorem moved_zero (r : Fin D.graph.ribbons) (s : ℝ) :
    W.moved r (0, s) = D.strand r s ∧ W.movedFraming r (0, s) = D.framing r s :=
  W.moved_of_weight (z := (0, s)) fun _ _ => zero_mul _

/-- Near a parameter at distance more than three quarters of the radius from all windows of a
ribbon, the ribbon stands still. -/
theorem eventually_moved {r : Fin D.graph.ribbons} {z : ℝ × ℝ}
    (h : ∀ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r → 3 * W.ρ / 4 < |z.2 - τ.legParam ℓ|) :
    ∀ᶠ w in 𝓝 z, W.moved r w = D.strand r w.2 ∧ W.movedFraming r w = D.framing r w.2 := by
  have : ∀ᶠ w in 𝓝 z, ∀ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r →
      3 * W.ρ / 4 < |w.2 - τ.legParam ℓ| := by
    refine eventually_all.2 fun ℓ => ?_
    by_cases hr : (D.graph.legEnd ℓ).1 = r
    · have hc : Continuous fun w : ℝ × ℝ => |w.2 - τ.legParam ℓ| := by fun_prop
      filter_upwards [(hc.tendsto z).eventually (eventually_gt_nhds (h ℓ hr))] with w hw _ using hw
    · exact Eventually.of_forall fun w h' => absurd h' hr
  filter_upwards [this] with w hw
  exact W.moved_of_weight fun ℓ hr => by
    rw [straightWeight_eq_zero W.ρ_pos (hw ℓ hr).le, mul_zero]

/-- Inside a window the deformed core and framing are given by the coordinates, also nearby. -/
theorem eventually_moved_eq {ℓ : D.graph.Leg} {r : Fin D.graph.ribbons}
    (hr : (D.graph.legEnd ℓ).1 = r) {z : ℝ × ℝ} (hz : |z.2 - τ.legParam ℓ| < W.ρ) :
    ∀ᶠ w in 𝓝 z, W.moved r w = frontTube (τ ℓ.coupon).chart (straightPoint (D.legX ℓ)
        (w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) (W.point ℓ w.2)) ∧
      W.movedFraming r w = fderiv ℝ (frontTube (τ ℓ.coupon).chart) (straightPoint (D.legX ℓ)
          (w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) (W.point ℓ w.2))
        (straightFrame (w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) (W.frame ℓ w.2)) := by
  have hc : Continuous fun w : ℝ × ℝ => |w.2 - τ.legParam ℓ| := by fun_prop
  filter_upwards [(hc.tendsto z).eventually (eventually_lt_nhds hz)] with w hw
  exact ⟨W.moved_eq hr hw, W.movedFraming_eq hr hw⟩

/-- The straightened coordinates of a leg are smooth in the time and the parameter. -/
theorem contDiffAt_straight (ℓ : D.graph.Leg) {z : ℝ × ℝ}
    (hz : |z.2 - τ.legParam ℓ| < W.ρ) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => straightPoint (D.legX ℓ)
        (w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) (W.point ℓ w.2)) z ∧
      ContDiffAt ℝ ∞ (fun w : ℝ × ℝ =>
        straightFrame (w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) (W.frame ℓ w.2)) z := by
  have hb : Metric.ball (τ.legParam ℓ) W.ρa ∈ 𝓝 z.2 := Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hz.trans_le W.ρ_le)
  have hg : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => W.point ℓ w.2) z :=
    (((W.point_contDiff ℓ).mono Metric.ball_subset_closedBall).contDiffAt hb).comp z contDiffAt_snd
  have hμ : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => W.frame ℓ w.2) z :=
    ((W.frame_contDiff ℓ).contDiffAt hb).comp z contDiffAt_snd
  have hw : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ =>
      1 - w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) z :=
    contDiffAt_const.sub (contDiffAt_fst.mul
      ((contDiff_straightWeight _ _).contDiffAt.comp z contDiffAt_snd))
  have hw' : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ =>
      w.1 * straightWeight (τ.legParam ℓ) W.ρ w.2) z :=
    contDiffAt_fst.mul ((contDiff_straightWeight _ _).contDiffAt.comp z contDiffAt_snd)
  exact ⟨(hw.mul hg.fst).prodMk ((contDiffAt_const.add (hw.mul
      ((hg.snd.fst).sub contDiffAt_const))).prodMk hg.snd.snd),
    ((hw.mul hμ.fst).add hw').prodMk ((hw.mul hμ.snd.fst).prodMk (hw.mul hμ.snd.snd))⟩

/-- The deformed cores are smooth. -/
theorem contDiff_moved (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (W.moved r) ∧ ContDiff ℝ ∞ (W.movedFraming r) := by
  have h : ∀ z, ContDiffAt ℝ ∞ (W.moved r) z ∧ ContDiffAt ℝ ∞ (W.movedFraming r) z := by
    intro z
    by_cases hex : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |z.2 - τ.legParam ℓ| < W.ρ
    · obtain ⟨ℓ, hr, hz⟩ := hex
      obtain ⟨hp, hf⟩ := W.contDiffAt_straight ℓ hz
      have he := W.eventually_moved_eq hr hz
      have hΦ := contDiff_frontTube (τ ℓ.coupon).chart_contDiff
      refine ⟨(hΦ.contDiffAt.comp z hp).congr_of_eventuallyEq (he.mono fun w hw => hw.1),
        (((hΦ.fderiv_right (m := ∞) (by simp)).contDiffAt.comp z hp).clm_apply hf)
          |>.congr_of_eventuallyEq (he.mono fun w hw => hw.2)⟩
    · have he := W.eventually_moved (r := r) (z := z) fun ℓ hr => by
        have := not_lt.1 fun hlt => hex ⟨ℓ, hr, hlt⟩
        linarith [W.ρ_pos]
      exact ⟨((D.strand_contDiff r).contDiffAt.comp z contDiffAt_snd).congr_of_eventuallyEq
          (he.mono fun w hw => hw.1),
        ((D.framing_contDiff r).contDiffAt.comp z contDiffAt_snd).congr_of_eventuallyEq
          (he.mono fun w hw => hw.2)⟩
  exact ⟨contDiff_iff_contDiffAt.2 fun z => (h z).1, contDiff_iff_contDiffAt.2 fun z => (h z).2⟩

/-- The velocity of a deformed core in a window. -/
theorem deriv_moved {ℓ : D.graph.Leg} {r : Fin D.graph.ribbons} (hr : (D.graph.legEnd ℓ).1 = r)
    {t s : ℝ} (hs : |s - τ.legParam ℓ| < W.ρ) :
    deriv (fun s' => W.moved r (t, s')) s =
      fderiv ℝ (frontTube (τ ℓ.coupon).chart) (straightPoint (D.legX ℓ)
          (t * straightWeight (τ.legParam ℓ) W.ρ s) (W.point ℓ s))
        (deriv (fun s' => straightPoint (D.legX ℓ) (t * straightWeight (τ.legParam ℓ) W.ρ s')
          (W.point ℓ s')) s) := by
  have he : (fun s' => W.moved r (t, s')) =ᶠ[𝓝 s] fun s' =>
      frontTube (τ ℓ.coupon).chart (straightPoint (D.legX ℓ)
        (t * straightWeight (τ.legParam ℓ) W.ρ s') (W.point ℓ s')) :=
    ((Continuous.prodMk continuous_const continuous_id).tendsto s).eventually
      ((W.eventually_moved_eq hr (z := (t, s)) hs).mono fun w hw => hw.1)
  rw [he.deriv_eq, deriv_comp_space
    ((contDiff_frontTube (τ ℓ.coupon).chart_contDiff).differentiable (by simp) _)]
  exact (((W.contDiffAt_straight ℓ (z := (t, s)) hs).1.comp s
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))

/-- A point of a deformed ribbon either is in the tube of a coupon at a place given by the
coordinates of a leg, or it is in no tube and has not moved. -/
theorem exists_coordinates_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : Fin D.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (c : Fin D.graph.coupons)
    (hm : W.moved r (t, s) ∈ frontTube (τ c).chart '' τ.pushTube W.η c) :
    ∃ (ℓ : D.graph.Leg) (v : ℝ × ℝ × ℝ), ℓ.coupon = c ∧ (D.graph.legEnd ℓ).1 = r ∧
      |s - τ.legParam ℓ| < W.ρa ∧ v ∈ τ.pushTube W.η c ∧
      W.moved r (t, s) = frontTube (τ c).chart v ∧ v.2.2 = (W.point ℓ s).2.2 ∧
      |v.2.1 - D.legX ℓ| < W.gap := by
  by_cases hex : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |s - τ.legParam ℓ| < W.ρ
  · obtain ⟨ℓ, hr, hz⟩ := hex
    have hcb : s ∈ Metric.closedBall (τ.legParam ℓ) W.ρ := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hz.le
    obtain ⟨hv, hy, -, -⟩ := W.straight ℓ t ht s hcb
    have he := W.moved_eq hr (z := (t, s)) hz
    rcases eq_or_ne ℓ.coupon c with hc | hc
    · subst hc
      exact ⟨ℓ, _, rfl, hr, hz.trans_le W.ρ_le, hv, he, rfl, hy⟩
    · exact absurd hm (Set.disjoint_left.1 (W.radius.disjoint _ _ hc) ⟨_, hv, he.symm⟩)
  · have he : W.moved r (t, s) = D.strand r s := by
      rw [moved, dif_neg hex]
    rw [he] at hm
    obtain ⟨ℓ, hc, hr, hlt⟩ := W.strand_mem c r s hs hm
    subst hc
    obtain ⟨v, hv, hve⟩ := hm
    have hcb : s ∈ Metric.closedBall (τ.legParam ℓ) W.ρa := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hlt.le
    have hv' := W.eq_point ℓ s hcb v hv (hve.trans (by rw [hr]))
    exact ⟨ℓ, v, rfl, hr, hlt, hv, he.trans hve.symm, by rw [hv'],
      by rw [hv']; exact W.near ℓ s hcb⟩

/-- In its window a leg is at the height of its base in the chart at its end, and strictly
outside the square on the side of that base elsewhere on the unit interval. -/
theorem point_height_injective (ℓ : D.graph.Leg) {s s' : ℝ}
    (hs : |s - τ.legParam ℓ| ≤ W.ρa) (hs' : |s' - τ.legParam ℓ| ≤ W.ρa)
    (h : (W.point ℓ s).2.2 = (W.point ℓ s').2.2) : s = s' := by
  set k := -outward (D.graph.legEnd ℓ).2 * outward ℓ.top
  have hcb : ∀ {u}, |u - τ.legParam ℓ| ≤ W.ρa → u ∈ Metric.closedBall (τ.legParam ℓ) W.ρa :=
    fun hu => by rwa [Metric.mem_closedBall, Real.dist_eq]
  have hm : StrictMonoOn (fun u => k * (W.point ℓ u).2.2) (Metric.closedBall (τ.legParam ℓ) W.ρa) :=
    strictMonoOn_of_deriv_pos (convex_closedBall _ _)
      (continuousOn_const.mul (W.point_contDiff ℓ).continuousOn.snd.snd) fun u hu => by
        show 0 < deriv (fun x => k * (W.point ℓ x).2.2) u
        rw [deriv_const_mul_field']
        exact W.mono ℓ u (interior_subset hu)
  exact hm.injOn (hcb hs) (hcb hs') (by simp only [h])

/-- On the unit interval a leg in its window lies outside the square or on its base. -/
theorem point_height_side (ℓ : D.graph.Leg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : |s - τ.legParam ℓ| ≤ W.ρa) :
    0 ≤ outward ℓ.top * ((W.point ℓ s).2.2 - level ℓ.top) := by
  set k := -outward (D.graph.legEnd ℓ).2 * outward ℓ.top with hk
  have hcb : ∀ {u}, |u - τ.legParam ℓ| ≤ W.ρa → u ∈ Metric.closedBall (τ.legParam ℓ) W.ρa :=
    fun hu => by rwa [Metric.mem_closedBall, Real.dist_eq]
  have hm : MonotoneOn (fun u => k * (W.point ℓ u).2.2) (Metric.closedBall (τ.legParam ℓ) W.ρa) :=
    (strictMonoOn_of_deriv_pos (convex_closedBall _ _)
      (continuousOn_const.mul (W.point_contDiff ℓ).continuousOn.snd.snd) fun u hu => by
        show 0 < deriv (fun x => k * (W.point ℓ x).2.2) u
        rw [deriv_const_mul_field']
        exact W.mono ℓ u (interior_subset hu)).monotoneOn
  have hc : τ.legParam ℓ ∈ Metric.closedBall (τ.legParam ℓ) W.ρa :=
    hcb (by rw [sub_self, abs_zero]; exact W.ρ_pos.le.trans W.ρ_le)
  have h0 : (W.point ℓ (τ.legParam ℓ)).2.2 = level ℓ.top := by rw [W.point_param]
  cases he : (D.graph.legEnd ℓ).2
  · have := hm hc (hcb hw) (by simp only [legParam, he, level]; exact hs.1)
    simp only [h0, hk, he, outward, Bool.false_eq_true, if_false] at this
    simp only [outward]
    linarith
  · have := hm (hcb hw) hc (by simp only [legParam, he, level]; exact hs.2)
    simp only [h0, hk, he, outward, if_true] at this
    simp only [outward]
    linarith

/-- The deformed ribbons are embedded. -/
theorem moved_injective {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r r' : Fin D.graph.ribbons) (s s' : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : W.moved r (t, s) = W.moved r' (t, s')) :
    r = r' ∧ (s = s' ∨ D.graph.annular r = true ∧ |s - s'| = 1) := by
  by_cases hc : ∃ c, W.moved r (t, s) ∈ frontTube (τ c).chart '' τ.pushTube W.η c
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨ℓ, v, hℓ, hr, hsa, hv, hev, hz, hy⟩ := W.exists_coordinates_of_mem ht hs c hc
    obtain ⟨ℓ', v', hℓ', hr', hsa', hv', hev', hz', hy'⟩ :=
      W.exists_coordinates_of_mem ht hs' c (h ▸ hc)
    have hvv : v = v' := W.radius.injOn c hv hv' (hev.symm.trans (h.trans hev'))
    subst hvv
    have hll : ℓ = ℓ' := by
      by_contra hne
      by_cases htop : ℓ.top = ℓ'.top
      · have h1 := W.gap_lt_sub ℓ ℓ' (hℓ.trans hℓ'.symm) htop hne
        have h2 : |D.legX ℓ - D.legX ℓ'| ≤ |v.2.1 - D.legX ℓ| + |v.2.1 - D.legX ℓ'| := by
          rw [← abs_neg (v.2.1 - D.legX ℓ)]
          refine le_trans (le_of_eq ?_) (abs_add_le _ _)
          congr 1
          ring
        linarith [abs_nonneg (v.2.1 - D.legX ℓ)]
      · have h1 := W.point_height_side ℓ hs hsa.le
        have h2 := W.point_height_side ℓ' hs' hsa'.le
        rw [← hz] at h1
        rw [← hz'] at h2
        cases h3 : ℓ.top <;> cases h4 : ℓ'.top <;>
          simp only [h3, h4, outward, level, Bool.false_eq_true, if_false, if_true,
            not_true_eq_false] at h1 h2 htop <;> linarith
    subst hll
    exact ⟨hr.symm.trans hr',
      Or.inl (W.point_height_injective ℓ hsa.le hsa'.le (hz.symm.trans hz'))⟩
  · -- outside all tubes nothing has moved
    have hout : ∀ {u : Fin D.graph.ribbons} {w : ℝ}, w ∈ Icc (0 : ℝ) 1 →
        (∀ c, W.moved u (t, w) ∉ frontTube (τ c).chart '' τ.pushTube W.η c) →
        W.moved u (t, w) = D.strand u w := by
      intro u w hw hno
      refine (W.moved_of_weight (z := (t, w)) fun ℓ hu => ?_).1
      by_contra hne
      have hlt : |w - τ.legParam ℓ| < W.ρ := by
        by_contra hge
        exact hne (by rw [straightWeight_eq_zero W.ρ_pos (by linarith [not_lt.1 hge, W.ρ_pos]),
          mul_zero])
      have hcb : w ∈ Metric.closedBall (τ.legParam ℓ) W.ρ := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact hlt.le
      exact hno ℓ.coupon ⟨_, (W.straight ℓ t ht w hcb).1, (W.moved_eq hu (z := (t, w)) hlt).symm⟩
    push Not at hc
    have h' := hout hs' fun c => h ▸ hc c
    rw [hout hs hc, h'] at h
    exact D.strand_injective r r' s s' hs hs' h

/-- At the attached end of a leg the deformed ribbon is attached at the position of the leg. -/
theorem isLegAt_moved {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ℓ : D.graph.Leg) :
    IsLegAt (fun s => W.moved (D.graph.legEnd ℓ).1 (t, s))
      (fun s => W.movedFraming (D.graph.legEnd ℓ).1 (t, s)) (D.plaque ℓ.coupon)
      (D.graph.legEnd ℓ).2 ℓ.top (D.legX ℓ) := by
  set s₀ := τ.legParam ℓ with hs₀
  have hq : (D.legX ℓ, level ℓ.top) ∈ unitSquare := D.legBase_mem_unitSquare ℓ
  have hK := (τ ℓ.coupon).chart_contDiff
  have hdK : fderiv ℝ (τ ℓ.coupon).chart (D.legX ℓ, level ℓ.top) =
      fderiv ℝ (D.plaque ℓ.coupon) (D.legX ℓ, level ℓ.top) :=
    ((τ ℓ.coupon).chart_eventuallyEq hq).fderiv_eq
  have hz : |s₀ - s₀| < W.ρ := by rw [sub_self, abs_zero]; exact W.ρ_pos
  have hcb : s₀ ∈ Metric.closedBall (τ.legParam ℓ) W.ρ := Metric.mem_closedBall_self W.ρ_pos.le
  have hcba : s₀ ∈ Metric.closedBall (τ.legParam ℓ) W.ρa :=
    Metric.mem_closedBall_self (W.ρ_pos.le.trans W.ρ_le)
  have hp : straightPoint (D.legX ℓ) (t * straightWeight (τ.legParam ℓ) W.ρ s₀) (W.point ℓ s₀) =
      (0, D.legX ℓ, level ℓ.top) := by
    rw [hs₀, W.point_param]
    simp [straightPoint]
  have hhalf : |s₀ - τ.legParam ℓ| ≤ W.ρ / 2 := by
    rw [hs₀, sub_self, abs_zero]
    linarith [W.ρ_pos]
  have hwd : HasDerivAt (fun u => t * straightWeight (τ.legParam ℓ) W.ρ u) 0 s₀ := by
    refine (hasDerivAt_const s₀ t).congr_of_eventuallyEq ?_
    have hc : Continuous fun u : ℝ => |u - τ.legParam ℓ| := by fun_prop
    filter_upwards [(hc.tendsto s₀).eventually (eventually_lt_nhds (show |s₀ - τ.legParam ℓ| <
      W.ρ / 2 by rw [hs₀, sub_self, abs_zero]; linarith [W.ρ_pos]))] with u hu
    rw [straightWeight_eq_one W.ρ_pos hu.le, mul_one]
  have hgd : HasDerivAt (W.point ℓ) (deriv (W.point ℓ) s₀) s₀ :=
    (((W.point_contDiff ℓ).contDiffAt (Metric.closedBall_mem_nhds _
      (W.ρ_pos.trans_le W.ρ_le))).differentiableAt (by simp)).hasDerivAt
  have hd := (hasDerivAt_straightPoint (x := D.legX ℓ) hgd hwd).deriv
  rw [straightWeight_eq_one W.ρ_pos hhalf, mul_one] at hd
  -- the original velocity in coordinates
  obtain ⟨-, ⟨a, b, hb, hvel⟩, -⟩ := D.isLegAt_leg ℓ
  have horig : fderiv ℝ (frontTube (τ ℓ.coupon).chart) (0, D.legX ℓ, level ℓ.top)
      (deriv (W.point ℓ) s₀) = deriv (D.strand (D.graph.legEnd ℓ).1) s₀ := by
    rw [← W.point_param ℓ, ← hs₀, ← deriv_comp_space
      ((contDiff_frontTube hK).differentiable (by simp) _) hgd.differentiableAt]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (Metric.closedBall_mem_nhds _ (W.ρ_pos.trans_le W.ρ_le)) fun u hu => W.strand_eq ℓ u hu)
  have hinj := injective_of_det3_pos _
    (W.radius.det_pos ℓ.coupon _ (mem_pushTube W.radius.pos (Or.inl hq)))
  have hcoord : -outward (D.graph.legEnd ℓ).2 • deriv (W.point ℓ) s₀ =
      (0, a, b * outward ℓ.top) := by
    refine hinj ?_
    rw [map_smul, horig, fderiv_frontTube_zero hK, hdK, hs₀, legParam, hvel,
      ← TailExists.clm_apply_eq]
    simp
  refine ⟨?_, ⟨(1 - t) * a, b, hb, ?_⟩, ?_⟩
  · show W.moved _ (t, s₀) = _
    rw [W.moved_eq rfl (z := (t, s₀)) hz, hp, frontTube_zero, (τ ℓ.coupon).chart_eq_plaque hq]
  · show -outward (D.graph.legEnd ℓ).2 • deriv (fun s => W.moved _ (t, s)) s₀ = _
    rw [W.deriv_moved rfl hz, hd, hp, ← map_smul, ← hdK, ← TailExists.clm_apply_eq,
      fderiv_frontTube_zero hK]
    have e1 := congrArg Prod.fst hcoord
    have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hcoord
    have e3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hcoord
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
    rw [hs₀, W.point_param] at *
    simp only [smul_eq_mul, neg_zero, mul_zero, sub_self, zero_add, Prod.smul_mk]
    rw [show -outward (D.graph.legEnd ℓ).2 * ((1 - t) * (deriv (W.point ℓ) (τ.legParam ℓ)).1) = 0
        by linear_combination (1 - t) * e1,
      show -outward (D.graph.legEnd ℓ).2 * ((1 - t) * (deriv (W.point ℓ) (τ.legParam ℓ)).2.1) =
        (1 - t) * a by linear_combination (1 - t) * e2, e3]
    simp
  · show 0 < det3 _ _ (W.movedFraming _ (t, s₀))
    rw [W.movedFraming_eq rfl (z := (t, s₀)) hz, hp, ← hdK]
    have hN := (W.straight ℓ t ht s₀ hcb).2.2.1
    set N := straightFrame (t * straightWeight (τ.legParam ℓ) W.ρ s₀) (W.frame ℓ s₀)
    have h1 : ∀ w : ℝ × ℝ, fderiv ℝ (τ ℓ.coupon).chart (D.legX ℓ, level ℓ.top) w =
        fderiv ℝ (frontTube (τ ℓ.coupon).chart) (0, D.legX ℓ, level ℓ.top) (0, w) := fun w => by
      simp [fderiv_frontTube_zero hK]
    rw [h1, h1, det3_map]
    refine mul_pos (W.radius.det_pos ℓ.coupon _ (mem_pushTube W.radius.pos (Or.inl hq))) ?_
    simpa [det3] using hN

/-- A deformed ribbon meets a square only at an attached end. -/
theorem moved_eq_plaque {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r : Fin D.graph.ribbons)
    (c : Fin D.graph.coupons) (s : ℝ) (q : ℝ × ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : W.moved r (t, s) = D.plaque c q) :
    ∃ e top, (r, e) ∈ D.graph.legs c top ∧ s = level e ∧ q.2 = level top := by
  have hin : ((0 : ℝ), q) ∈ τ.pushTube W.η c := mem_pushTube W.radius.pos (Or.inl hq)
  have hpl : D.plaque c q = frontTube (τ c).chart (0, q) := by
    rw [frontTube_zero, (τ c).chart_eq_plaque hq]
  obtain ⟨ℓ, v, hℓ, hr, hsa, hv, hev, hz, -⟩ :=
    W.exists_coordinates_of_mem ht hs c ⟨_, hin, (h.trans hpl).symm⟩
  have hvq : v = (0, q) := W.radius.injOn c hv hin (hev.symm.trans (h.trans hpl))
  subst hvq hℓ
  have h1 := W.point_height_side ℓ hs hsa.le
  simp only at hz
  rw [← hz] at h1
  have h2 : q.2 = level ℓ.top := by
    cases h3 : ℓ.top <;> simp [h3, outward, level] at h1 ⊢ <;> linarith [hq.2.1, hq.2.2]
  refine ⟨(D.graph.legEnd ℓ).2, ℓ.top, ?_, ?_, h2⟩
  · rw [← hr]
    exact D.graph.legEnd_mem ℓ
  · refine W.point_height_injective ℓ hsa.le ?_ ?_
    · rw [legParam, sub_self, abs_zero]
      exact W.ρ_pos.le.trans W.ρ_le
    · rw [← hz, h2]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (W.point_param ℓ)).symm

/-- Near a free end nothing moves. -/
theorem eventually_moved_of_isFree {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b)
    (t : ℝ) : ∀ᶠ z in 𝓝 (t, level b.2),
      W.moved b.1 z = D.strand b.1 z.2 ∧ W.movedFraming b.1 z = D.framing b.1 z.2 :=
  W.eventually_moved fun ℓ hr => by
    have he : (D.graph.legEnd ℓ).2 ≠ b.2 := fun he =>
      hb.2 ℓ.coupon ℓ.top (Prod.ext hr he ▸ D.graph.legEnd_mem ℓ)
    have := W.ρa_lt
    have := W.ρ_le
    simp only [legParam]
    cases h1 : (D.graph.legEnd ℓ).2 <;> cases h2 : b.2 <;> simp [h1, h2, level] at he ⊢ <;>
      linarith

/-- An annulus does not move. -/
theorem moved_of_annular {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) (z : ℝ × ℝ) :
    W.moved r z = D.strand r z.2 ∧ W.movedFraming r z = D.framing r z.2 :=
  W.moved_of_weight fun ℓ hℓ => by
    have := D.graph.annular_legEnd ℓ
    rw [hℓ, hr] at this
    simp at this

/-- Along a deformed ribbon the framing is independent of the velocity. -/
theorem moved_independent {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun u => W.moved r (t, u)) s, W.movedFraming r (t, s)] := by
  by_cases hex : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |s - τ.legParam ℓ| < W.ρ
  · obtain ⟨ℓ, hr, hz⟩ := hex
    have hcb : s ∈ Metric.closedBall (τ.legParam ℓ) W.ρ := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hz.le
    obtain ⟨hv, -, -, hli⟩ := W.straight ℓ t ht s hcb
    rw [W.deriv_moved hr hz, W.movedFraming_eq hr (z := (t, s)) hz]
    have hinj := injective_of_det3_pos _ (W.radius.det_pos _ _ hv)
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro p q hpq
    rw [← map_smul, ← map_smul, ← map_add] at hpq
    exact hli p q (hinj (hpq.trans (map_zero _).symm))
  · have he := W.eventually_moved (r := r) (z := (t, s)) fun ℓ hr => by
      have := not_lt.1 fun hlt => hex ⟨ℓ, hr, hlt⟩
      simp only at this ⊢
      linarith [W.ρ_pos]
    have he' : (fun u => W.moved r (t, u)) =ᶠ[𝓝 s] D.strand r :=
      ((Continuous.prodMk continuous_const continuous_id).tendsto s).eventually
        (he.mono fun z hz => hz.1)
    rw [he'.deriv_eq, he.self_of_nhds.2]
    exact D.framing_independent r s hs

/-- The data of the diagram at the time `t` of the deformation. -/
def shapeAt (W : τ.LegWindows) (t : ℝ) : Shape C :=
  ⟨D.graph, D.colouring, fun r s => W.moved r (t, s), fun r s => W.movedFraming r (t, s), D.plaque⟩

/-- The diagram at the time `t ∈ [0, 1]` of the deformation. -/
def straightened {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := W.moved r (t, s)
  framing r s := W.movedFraming r (t, s)
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, (W.eventually_moved_of_isFree hb t).self_of_nhds.1.trans hb'⟩
  plaque_upward := D.plaque_upward
  strand_contDiff r := (W.contDiff_moved r).1.comp (contDiff_const.prodMk contDiff_id)
  framing_contDiff r := (W.contDiff_moved r).2.comp (contDiff_const.prodMk contDiff_id)
  plaque_contDiff := D.plaque_contDiff
  framing_independent r s hs := W.moved_independent ht r hs
  plaque_immersion := D.plaque_immersion
  annular_periodic r hr :=
    ⟨fun s => by
      simp only [(W.moved_of_annular hr _).1, (D.annular_periodic r hr).1 s],
    fun s => by
      simp only [(W.moved_of_annular hr _).2, (D.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h := W.moved_injective ht r r' s s' hs hs' h
  plaque_injective := D.plaque_injective
  strand_plaque r c s q hs hq h := W.moved_eq_plaque ht r c s q hs hq h
  legs_attached c top := by
    refine ⟨D.legPos c top, D.legPos_sortedLT c top, fun x hx => D.legPos_mem_Ioo c top hx,
      List.forall₂_iff_get.2 ⟨(D.length_legPos c top).symm, fun i hi hi' => ?_⟩⟩
    have h := W.isLegAt_moved ht ⟨c, top, ⟨i, hi⟩⟩
    rw [D.legX_eq_get] at h
    exact h
  strand_mem_openCube r s hs h := by
    by_cases hex : ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ |s - τ.legParam ℓ| < W.ρ
    · obtain ⟨ℓ, hr, hz⟩ := hex
      have hcb : s ∈ Metric.closedBall (τ.legParam ℓ) W.ρ := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact hz.le
      rw [W.moved_eq hr (z := (t, s)) hz]
      exact W.radius.mem_openCube _ _ (W.straight ℓ t ht s hcb).1
    · rw [moved, dif_neg hex]
      exact D.strand_mem_openCube r s hs h
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := D.free_end b hb
    have he := W.eventually_moved_of_isFree hb t
    have hl :=
      ((Continuous.prodMk continuous_const continuous_id).tendsto (level b.2)).eventually he
    refine ⟨top, a, ha, h1, h2, (he.self_of_nhds.1).trans h3, (he.self_of_nhds.2).trans h4, ?_⟩
    filter_upwards [h5, nhdsWithin_le_nhds hl] with s hs hs'
    simp only [id] at hs'
    rw [hs'.1, hs'.2, he.self_of_nhds.2]
    exact hs

/-- **The straightening is a deformation** through ribbon diagrams on the graph of the diagram,
from the diagram, with the squares fixed. -/
theorem exists_straightFamily :
    ∃ F : Family A B (Icc (0 : ℝ) 1),
      F.diagram 0 (left_mem_Icc.2 zero_le_one) = D ∧
      ∀ t (ht : t ∈ Icc (0 : ℝ) 1), F.diagram t ht = W.straightened ht := by
  let F : Family A B (Icc (0 : ℝ) 1) :=
    { graph := D.graph
      colouring := D.colouring
      strand := W.moved
      framing := W.movedFraming
      plaque := fun c z => D.plaque c z.2
      strand_contDiffOn := fun r => (W.contDiff_moved r).1.contDiffOn
      framing_contDiffOn := fun r => (W.contDiff_moved r).2.contDiffOn
      plaque_contDiffOn := fun c => ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn
      exists_diagram := fun t ht => ⟨W.straightened ht, rfl⟩ }
  refine ⟨F, ?_, fun t ht => (F.eq_diagram ht rfl).symm⟩
  refine (F.eq_diagram (D := D) (left_mem_Icc.2 zero_le_one) ?_).symm
  simp only [shape, Family.shapeAt, F, W.moved_zero]

end LegWindows

end TailSystem

end Diagram

end RibbonGraphB

end
