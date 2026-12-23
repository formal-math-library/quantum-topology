/-
Coordinates of the open Whitney disc and the balls along its frontier.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.FullModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Balls along the frontier of the Whitney disc

The open disc is the whole plane in coordinates in which a height, going to zero at the frontier,
is `1 / (1 + ‖w‖ ^ 2)`.  The points of `ℂ × ℂ` over the open disc with `h ^ 2 + ‖y‖ ^ 2 < δ * h`
form, in the coordinates of height and `y`, a round ball tangent to the sheets at the frontier,
times the circle of directions.  Its complement is a manifold with boundary, and over a small
disc of `y` the part beyond it is the product of the disc of radius one with that small disc.

## Main definitions

* `SimplyConnectedFour.discCoordinate`, `SimplyConnectedFour.discPoint`: the coordinates.
* `SimplyConnectedFour.discHeight`: the height.
* `SimplyConnectedFour.modelDisc`: the open disc of a model, parametrised by the plane.
* `SimplyConnectedFour.wedge`, `SimplyConnectedFour.closedWedge`: the balls.
* `SimplyConnectedFour.upperHeight`, `SimplyConnectedFour.beyondWedge`: the part beyond.

## Main results

* `SimplyConnectedFour.continuousOn_discHeight`: the height is continuous on the closed disc.
* `SimplyConnectedFour.exists_closedWedge_subset`: small balls are near the frontier.
* `SimplyConnectedFour.isLocalDiffeomorphAt_beyondWedge`: the product coordinates.
-/

open Set Function Filter Topology Metric HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-! ### The open disc as a plane -/

/-- The open interval as a line. -/
private def unbound (u : ℝ) : ℝ := u / √(1 - u ^ 2)

/-- The line as an open interval. -/
private def bound (t : ℝ) : ℝ := t / √(1 + t ^ 2)

/-- The square of the inverse is less than one. -/
private theorem bound_sq_lt (t : ℝ) : bound t ^ 2 < 1 := by
  rw [bound, div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
  linarith

/-- The inverse inverts. -/
private theorem bound_unbound {u : ℝ} (h : u ^ 2 < 1) : bound (unbound u) = u := by
  have h1 : 0 < 1 - u ^ 2 := sub_pos.2 h
  have h2 : 1 + unbound u ^ 2 = 1 / (1 - u ^ 2) := by
    rw [unbound, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [bound, h2, Real.sqrt_div zero_le_one, Real.sqrt_one, unbound, div_div,
    mul_one_div_cancel (Real.sqrt_ne_zero'.2 h1), div_one]

/-- It is inverted. -/
private theorem unbound_bound (t : ℝ) : unbound (bound t) = t := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : 1 - bound t ^ 2 = 1 / (1 + t ^ 2) := by
    rw [bound, div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [unbound, h2, Real.sqrt_div zero_le_one, Real.sqrt_one, bound, div_div,
    mul_one_div_cancel (Real.sqrt_ne_zero'.2 h1), div_one]

/-- The height over the interval. -/
private theorem one_add_unbound_sq {u : ℝ} (h : u ^ 2 < 1) :
    1 + unbound u ^ 2 = 1 / (1 - u ^ 2) := by
  have h1 : 0 < 1 - u ^ 2 := sub_pos.2 h
  rw [unbound, div_pow, Real.sq_sqrt h1.le]
  field_simp
  ring

/-- The coordinates of the open disc. -/
def discCoordinate (x : ℂ) : ℂ :=
  ⟨unbound x.re, unbound (2 * x.im / (1 - x.re ^ 2) - 1)⟩

/-- The point with given coordinates. -/
def discPoint (w : ℂ) : ℂ :=
  ⟨bound w.re, (bound w.im + 1) / 2 * (1 - bound w.re ^ 2)⟩

/-- The two numbers of a point of the open disc are in the interval. -/
private theorem sq_lt_of_mem {x : ℂ} (hx : x ∈ whitneyInterior) :
    x.re ^ 2 < 1 ∧ (2 * x.im / (1 - x.re ^ 2) - 1) ^ 2 < 1 := by
  have h1 : x.re ^ 2 < 1 := by linarith [hx.1, hx.2]
  have h2 : 0 < 1 - x.re ^ 2 := sub_pos.2 h1
  refine ⟨h1, ?_⟩
  have h3 : 0 < 2 * x.im / (1 - x.re ^ 2) := div_pos (by linarith [hx.1]) h2
  have h4 : 2 * x.im / (1 - x.re ^ 2) < 2 := (div_lt_iff₀ h2).2 (by linarith [hx.2])
  nlinarith

/-- The point is in the open disc. -/
theorem discPoint_mem (w : ℂ) : discPoint w ∈ whitneyInterior := by
  have h1 := sub_pos.2 (bound_sq_lt w.re)
  have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (bound_sq_lt w.im))
  constructor <;> simp only [discPoint]
  · nlinarith
  · nlinarith

/-- The coordinates of the point. -/
theorem discCoordinate_discPoint (w : ℂ) : discCoordinate (discPoint w) = w := by
  have h1 := (sub_pos.2 (bound_sq_lt w.re)).ne'
  refine Complex.ext ?_ ?_ <;> simp only [discCoordinate, discPoint]
  · exact unbound_bound _
  · rw [show 2 * ((bound w.im + 1) / 2 * (1 - bound w.re ^ 2)) / (1 - bound w.re ^ 2) - 1 =
      bound w.im by field_simp; ring]
    exact unbound_bound _

/-- The point with the coordinates of a point. -/
theorem discPoint_discCoordinate {x : ℂ} (hx : x ∈ whitneyInterior) :
    discPoint (discCoordinate x) = x := by
  obtain ⟨h1, h2⟩ := sq_lt_of_mem hx
  have h3 := (sub_pos.2 h1).ne'
  refine Complex.ext ?_ ?_ <;> simp only [discCoordinate, discPoint]
  · exact bound_unbound h1
  · rw [bound_unbound h1, bound_unbound h2]
    field_simp
    ring

/-- The inverse interval is smooth. -/
private theorem contDiff_bound : ContDiff ℝ ∞ bound :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t =>
    (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne') fun t =>
      Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 1 + t ^ 2 by positivity)

/-- The interval is smooth. -/
private theorem contDiffAt_unbound {u : ℝ} (h : u ^ 2 < 1) : ContDiffAt ℝ ∞ unbound u :=
  contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (sub_pos.2 h).ne')
    (Real.sqrt_ne_zero'.2 (sub_pos.2 h))

/-- The point is smooth in the coordinates. -/
theorem contDiff_discPoint : ContDiff ℝ ∞ discPoint := by
  have hr : ContDiff ℝ ∞ fun w : ℂ => bound w.re := contDiff_bound.comp Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ fun w : ℂ => bound w.im := contDiff_bound.comp Complex.imCLM.contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hr.prodMk
    (((hi.add contDiff_const).div_const 2).mul (contDiff_const.sub (hr.pow 2))))

/-- The coordinates are smooth on the open disc. -/
theorem contDiffAt_discCoordinate {x : ℂ} (hx : x ∈ whitneyInterior) :
    ContDiffAt ℝ ∞ discCoordinate x := by
  obtain ⟨h1, h2⟩ := sq_lt_of_mem hx
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    (((contDiffAt_unbound h1).comp x Complex.reCLM.contDiff.contDiffAt).prodMk
      ((contDiffAt_unbound h2).comp x (((contDiffAt_const.mul
        Complex.imCLM.contDiff.contDiffAt).div (contDiffAt_const.sub
          (Complex.reCLM.contDiff.contDiffAt.pow 2)) (sub_pos.2 h1).ne').sub contDiffAt_const)))

/-- The derivative of the point is one to one. -/
theorem injective_fderiv_discPoint (w : ℂ) : Injective (fderiv ℝ discPoint w) := by
  have h := ((contDiffAt_discCoordinate (discPoint_mem w)).differentiableAt (by simp)).hasFDerivAt
    |>.comp w ((contDiff_discPoint.differentiable (by simp)) w).hasFDerivAt
  have hid := (h.congr_of_eventuallyEq
    (Eventually.of_forall fun v => (discCoordinate_discPoint v).symm)).unique (hasFDerivAt_id w)
  intro u v e
  have hu := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hid
  have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hu hv
  rw [← hu, ← hv, e]

/-! ### The height -/

/-- The height: zero off the open disc. -/
def discHeight (x : ℂ) : ℝ := by
  classical
  exact if x ∈ whitneyInterior then (1 + ‖discCoordinate x‖ ^ 2)⁻¹ else 0

/-- The height in coordinates. -/
theorem discHeight_of_mem {x : ℂ} (hx : x ∈ whitneyInterior) :
    discHeight x = (1 + ‖discCoordinate x‖ ^ 2)⁻¹ :=
  if_pos hx

/-- The height of a point given by coordinates. -/
theorem discHeight_discPoint (w : ℂ) : discHeight (discPoint w) = (1 + ‖w‖ ^ 2)⁻¹ := by
  rw [discHeight_of_mem (discPoint_mem w), discCoordinate_discPoint]

/-- The height vanishes off the open disc. -/
theorem discHeight_of_notMem {x : ℂ} (hx : x ∉ whitneyInterior) : discHeight x = 0 :=
  if_neg hx

/-- The height is positive exactly inside. -/
theorem discHeight_pos_iff {x : ℂ} : 0 < discHeight x ↔ x ∈ whitneyInterior := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hx
    rw [discHeight_of_notMem hx] at h
    exact lt_irrefl 0 h
  · rw [discHeight_of_mem h]
    positivity

/-- The height is not negative. -/
theorem discHeight_nonneg (x : ℂ) : 0 ≤ discHeight x := by
  by_cases h : x ∈ whitneyInterior
  · exact (discHeight_pos_iff.2 h).le
  · exact (discHeight_of_notMem h).ge

/-- The height is smooth on the open disc. -/
theorem contDiffAt_discHeight {x : ℂ} (hx : x ∈ whitneyInterior) :
    ContDiffAt ℝ ∞ discHeight x :=
  ((contDiffAt_const.add ((contDiffAt_discCoordinate hx).norm_sq ℝ)).inv
    (show (0 : ℝ) < 1 + ‖discCoordinate x‖ ^ 2 by positivity).ne').congr_of_eventuallyEq
    (eventually_of_mem (isOpen_whitneyInterior.mem_nhds hx) fun _ hy => discHeight_of_mem hy)

/-- Bounds on the height by the distances from the frontier. -/
private theorem discHeight_le {x : ℂ} (hx : x ∈ whitneyDisc) :
    discHeight x ≤ 1 - x.re ^ 2 ∧ (1 - x.re ^ 2) * discHeight x ≤ 4 * x.im ∧
      (1 - x.re ^ 2) * discHeight x ≤ 4 * (1 - x.re ^ 2 - x.im) := by
  have h0 : 0 ≤ 1 - x.re ^ 2 := by linarith [hx.1, hx.2]
  by_cases h : x ∈ whitneyInterior
  swap
  · rw [discHeight_of_notMem h, mul_zero]
    exact ⟨h0, by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨h1, h2⟩ := sq_lt_of_mem h
  have h1' : 0 < 1 - x.re ^ 2 := sub_pos.2 h1
  set U := unbound x.re
  set V := unbound (2 * x.im / (1 - x.re ^ 2) - 1)
  have hn : ‖discCoordinate x‖ ^ 2 = U ^ 2 + V ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [discCoordinate, U, V]
    ring
  have hU : discHeight x ≤ 1 - x.re ^ 2 := by
    rw [discHeight_of_mem h, hn]
    refine (inv_anti₀ (by positivity) (by nlinarith : 1 + U ^ 2 ≤ 1 + (U ^ 2 + V ^ 2))).trans_eq ?_
    rw [one_add_unbound_sq h1, one_div, inv_inv]
  have hV : discHeight x ≤ 1 - (2 * x.im / (1 - x.re ^ 2) - 1) ^ 2 := by
    rw [discHeight_of_mem h, hn]
    refine (inv_anti₀ (by positivity) (by nlinarith : 1 + V ^ 2 ≤ 1 + (U ^ 2 + V ^ 2))).trans_eq ?_
    rw [one_add_unbound_sq h2, one_div, inv_inv]
  have he : (1 - x.re ^ 2) * (2 * x.im / (1 - x.re ^ 2)) = 2 * x.im :=
    mul_div_cancel₀ _ h1'.ne'
  set m := 2 * x.im / (1 - x.re ^ 2)
  have hm : 0 ≤ m := div_nonneg (by linarith [h.1]) h1'.le
  have hm2 : m ≤ 2 := (div_le_iff₀ h1').2 (by linarith [h.2])
  refine ⟨hU, ?_, ?_⟩
  · calc (1 - x.re ^ 2) * discHeight x ≤ (1 - x.re ^ 2) * (2 * m) :=
          mul_le_mul_of_nonneg_left (hV.trans (by nlinarith)) h1'.le
      _ = 4 * x.im := by linear_combination 2 * he
  · calc (1 - x.re ^ 2) * discHeight x ≤ (1 - x.re ^ 2) * (2 * (2 - m)) :=
          mul_le_mul_of_nonneg_left (hV.trans (by nlinarith)) h1'.le
      _ = 4 * (1 - x.re ^ 2 - x.im) := by linear_combination -2 * he

/-- **The height is continuous on the closed disc.** -/
theorem continuousOn_discHeight : ContinuousOn discHeight whitneyDisc := by
  intro x hx
  by_cases h : x ∈ whitneyInterior
  · exact (contDiffAt_discHeight h).continuousAt.continuousWithinAt
  rw [ContinuousWithinAt, discHeight_of_notMem h]
  have he : x ∈ whitneyEdge := (mem_edge_or_mem_interior hx).resolve_right h
  have hsq : ∀ g : ℂ → ℝ, ContinuousAt g x → g x = 0 →
      (∀ᶠ y in 𝓝[whitneyDisc] x, discHeight y ≤ g y) →
      Tendsto discHeight (𝓝[whitneyDisc] x) (𝓝 0) :=
    fun g hg hg0 hle => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hg0 ▸ hg.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall discHeight_nonneg) hle
  rcases eq_or_lt_of_le (show 0 ≤ 1 - x.re ^ 2 by linarith [hx.1, hx.2]) with h0 | h0
  · exact hsq (fun y => 1 - y.re ^ 2) (by fun_prop) h0.symm
      (eventually_nhdsWithin_of_forall fun y hy => (discHeight_le hy).1)
  have hev : ∀ᶠ y : ℂ in 𝓝[whitneyDisc] x, 0 < 1 - y.re ^ 2 := eventually_nhdsWithin_of_eventually_nhds
    ((show ContinuousAt (fun y : ℂ => 1 - y.re ^ 2) x by fun_prop).eventually_const_lt h0)
  rcases he.2 with hb | hb
  · refine hsq (fun y => 4 * y.im / (1 - y.re ^ 2))
      (ContinuousAt.div (by fun_prop) (by fun_prop) h0.ne') (by simp [hb]) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hyD
    rw [le_div_iff₀ hy, mul_comm]
    exact (discHeight_le hyD).2.1
  · refine hsq (fun y => 4 * (1 - y.re ^ 2 - y.im) / (1 - y.re ^ 2))
      (ContinuousAt.div (by fun_prop) (by fun_prop) h0.ne') (by simp [hb]) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hyD
    rw [le_div_iff₀ hy, mul_comm]
    exact (discHeight_le hyD).2.2

/-! ### The balls -/

/-- The ball of size `δ` along the frontier. -/
def wedge (δ : ℝ) : Set (ℂ × ℂ) :=
  {z | z.1 ∈ whitneyInterior ∧ discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 < δ * discHeight z.1}

/-- The closed ball, which contains the frontier. -/
def closedWedge (δ : ℝ) : Set (ℂ × ℂ) :=
  {z | z.1 ∈ whitneyDisc ∧ discHeight z.1 ^ 2 + ‖z.2‖ ^ 2 ≤ δ * discHeight z.1}

/-- The ball is open. -/
theorem isOpen_wedge (δ : ℝ) : IsOpen (wedge δ) := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hlt⟩ => ?_
  have hc : ContinuousAt (fun z : ℂ × ℂ => discHeight z.1) z :=
    (contDiffAt_discHeight hz).continuousAt.comp continuousAt_fst
  filter_upwards [(isOpen_whitneyInterior.preimage continuous_fst).mem_nhds hz,
    ((hc.pow 2).add (continuous_snd.norm.pow 2).continuousAt).eventually_lt
      (continuousAt_const.mul hc) hlt] with y hy hy'
  exact ⟨hy, hy'⟩

/-- The ball lies in the closed ball. -/
theorem wedge_subset_closedWedge (δ : ℝ) : wedge δ ⊆ closedWedge δ :=
  fun _ hz => ⟨whitneyInterior_subset hz.1, hz.2.le⟩

/-- The size bounds height and distance. -/
theorem le_of_mem_closedWedge {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ × ℂ} (hz : z ∈ closedWedge δ) :
    discHeight z.1 ≤ δ ∧ ‖z.2‖ ≤ δ := by
  have h0 := discHeight_nonneg z.1
  have hp : discHeight z.1 ≤ δ := by
    rcases eq_or_lt_of_le h0 with h | h
    · rwa [← h]
    · nlinarith [hz.2, sq_nonneg ‖z.2‖]
  exact ⟨hp, by nlinarith [hz.2, norm_nonneg z.2, sq_nonneg (discHeight z.1)]⟩

/-- The closed ball is compact. -/
theorem isCompact_closedWedge {δ : ℝ} (hδ : 0 ≤ δ) : IsCompact (closedWedge δ) := by
  have hc : ContinuousOn (fun z : ℂ × ℂ => discHeight z.1)
      (whitneyDisc ×ˢ closedBall (0 : ℂ) δ) :=
    continuousOn_discHeight.comp continuousOn_fst fun z hz => hz.1
  have h : closedWedge δ = (whitneyDisc ×ˢ closedBall (0 : ℂ) δ) ∩
      (fun z : ℂ × ℂ => δ * discHeight z.1 - (discHeight z.1 ^ 2 + ‖z.2‖ ^ 2)) ⁻¹' Ici 0 := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, mem_closedBall_zero_iff.2 (le_of_mem_closedWedge hδ hz).2⟩,
      sub_nonneg.2 hz.2⟩, fun hz => ⟨hz.1.1, sub_nonneg.1 hz.2⟩⟩
  have hK : IsCompact (whitneyDisc ×ˢ closedBall (0 : ℂ) δ) :=
    DiscEmbedding.isCompact_whitneyDisc.prod (isCompact_closedBall _ _)
  rw [h]
  exact hK.of_isClosed_subset (((continuousOn_const.mul hc).sub
    ((hc.pow 2).add (continuous_snd.norm.pow 2).continuousOn)).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Ici) inter_subset_left

/-- Near the frontier is where the height and `y` are small. -/
theorem exists_low_subset {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (he : whitneyEdge ×ˢ {0} ⊆ V) :
    ∃ δ > 0, {z : ℂ × ℂ | z.1 ∈ whitneyDisc ∧ discHeight z.1 ≤ δ ∧ ‖z.2‖ ≤ δ} ⊆ V := by
  let D : Set (ℂ × ℂ) := whitneyDisc ×ˢ closedBall (0 : ℂ) 1
  have hD : IsCompact (D \ V) :=
    (DiscEmbedding.isCompact_whitneyDisc.prod (isCompact_closedBall _ _)).diff hV
  have hc : ContinuousOn (fun z : ℂ × ℂ => max (discHeight z.1) ‖z.2‖) (D \ V) :=
    ((continuousOn_discHeight.comp (t := whitneyDisc) continuousOn_fst fun z (hz : z ∈ D \ V) =>
      hz.1.1).sup
      continuous_snd.norm.continuousOn :)
  rcases (D \ V).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z ⟨hz, _, h2⟩ =>
      sdiff_eq_empty.1 h ⟨hz, mem_closedBall_zero_iff.2 h2⟩⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hD.exists_isMinOn h hc
  have hpos : 0 < max (discHeight z₀.1) ‖z₀.2‖ := by
    by_contra hle
    rw [not_lt, max_le_iff] at hle
    have h2 : z₀.2 = 0 := norm_le_zero_iff.1 hle.2
    refine hz₀.2 (he ⟨(mem_edge_or_mem_interior hz₀.1.1).resolve_right fun hi => ?_, h2⟩)
    exact hle.1.not_gt (discHeight_pos_iff.2 hi)
  refine ⟨min (max (discHeight z₀.1) ‖z₀.2‖ / 2) 1, by positivity, fun z ⟨hz, h1, h2⟩ => ?_⟩
  by_contra hzV
  have h3 : max (discHeight z₀.1) ‖z₀.2‖ ≤ max (discHeight z.1) ‖z.2‖ :=
    hmin ⟨⟨hz, mem_closedBall_zero_iff.2 (h2.trans (min_le_right _ _))⟩, hzV⟩
  have h4 := max_le h1 h2
  have h5 := min_le_left (max (discHeight z₀.1) ‖z₀.2‖ / 2) 1
  linarith

/-- **Small balls are near the frontier.** -/
theorem exists_closedWedge_subset {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (he : whitneyEdge ×ˢ {0} ⊆ V) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → closedWedge δ ⊆ V := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_low_subset hV he
  exact ⟨δ₀, hδ₀, fun δ h0 hle z hz => h ⟨hz.1, (le_of_mem_closedWedge h0 hz).1.trans hle,
    (le_of_mem_closedWedge h0 hz).2.trans hle⟩⟩

/-- The open disc of a model, parametrised by the plane through the coordinates. -/
def modelDisc {X : Type*} (Φ : ℂ × ℂ → X) (v : EuclideanSpace ℝ (Fin 2)) : X :=
  Φ (discPoint (Complex.orthonormalBasisOneI.repr.symm v), 0)

/-! ### Beyond the ball -/

/-- The upper height of the ball over `y`. -/
def upperHeight (δ : ℝ) (y : ℂ) : ℝ := (δ + √(δ ^ 2 - 4 * ‖y‖ ^ 2)) / 2

/-- The lower height of the ball over `y`. -/
def lowerHeight (δ : ℝ) (y : ℂ) : ℝ := (δ - √(δ ^ 2 - 4 * ‖y‖ ^ 2)) / 2

variable {δ : ℝ} {y : ℂ}

/-- The discriminant is positive over a small disc. -/
theorem discrim_pos (hy : ‖y‖ < δ / 2) : 0 < δ ^ 2 - 4 * ‖y‖ ^ 2 := by
  nlinarith [norm_nonneg y]

/-- The upper height is at least half the size and at most the size. -/
theorem upperHeight_mem (hδ : 0 ≤ δ) (y : ℂ) : upperHeight δ y ∈ Icc (δ / 2) δ := by
  have h1 := Real.sqrt_nonneg (δ ^ 2 - 4 * ‖y‖ ^ 2)
  have h2 : √(δ ^ 2 - 4 * ‖y‖ ^ 2) ≤ δ :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])).trans_eq (Real.sqrt_sq hδ)
  unfold upperHeight
  constructor <;> linarith

/-- The upper height at zero. -/
theorem upperHeight_zero (hδ : 0 ≤ δ) : upperHeight δ 0 = δ := by
  simp [upperHeight, Real.sqrt_sq hδ]

/-- The lower height at zero. -/
theorem lowerHeight_zero (hδ : 0 ≤ δ) : lowerHeight δ 0 = 0 := by
  simp [lowerHeight, Real.sqrt_sq hδ]

/-- Over `y` the ball is between the heights. -/
theorem sq_add_sub_eq (hy : ‖y‖ < δ / 2) (h : ℝ) :
    h ^ 2 + ‖y‖ ^ 2 - δ * h = (h - upperHeight δ y) * (h - lowerHeight δ y) := by
  have hs := Real.sq_sqrt (discrim_pos hy).le
  unfold upperHeight lowerHeight
  linear_combination (1 / 4 : ℝ) * hs

/-- The lower height is below the upper one. -/
theorem lowerHeight_lt_upperHeight (hy : ‖y‖ < δ / 2) : lowerHeight δ y < upperHeight δ y := by
  have h := Real.sqrt_pos.2 (discrim_pos hy)
  unfold upperHeight lowerHeight
  linarith

/-- The radius of the part beyond the ball over `y`. -/
def beyondRadius (δ : ℝ) (y : ℂ) : ℝ := √((upperHeight δ y)⁻¹ - 1)

/-- It is positive. -/
theorem beyondRadius_pos (hδ : 0 < δ) (hδ1 : δ < 1) (y : ℂ) : 0 < beyondRadius δ y := by
  obtain ⟨h1, h2⟩ := upperHeight_mem hδ.le y
  exact Real.sqrt_pos.2 (sub_pos.2 ((one_lt_inv₀ (by linarith)).2 (by linarith)))

/-- It is smooth over a small disc. -/
theorem contDiffAt_beyondRadius (hδ : 0 < δ) (hδ1 : δ < 1) (hy : ‖y‖ < δ / 2) :
    ContDiffAt ℝ ∞ (beyondRadius δ) y := by
  obtain ⟨h1, -⟩ := upperHeight_mem hδ.le y
  have hG : ContDiffAt ℝ ∞ (upperHeight δ) y :=
    (contDiffAt_const.add ((contDiffAt_const.sub (contDiffAt_const.mul
      (contDiff_norm_sq ℝ).contDiffAt)).sqrt (discrim_pos hy).ne')).div_const 2
  refine ((hG.inv (by linarith)).sub contDiffAt_const).sqrt (Real.sqrt_pos.1
    (beyondRadius_pos hδ hδ1 y)).ne'

/-- The point beyond the ball over `y` with coordinate `w` in the disc of radius one. -/
def beyondWedge (δ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (discPoint (beyondRadius δ p.2 • p.1), p.2)

/-- Its height is at least the upper height exactly over the closed disc of radius one. -/
theorem upperHeight_le_discHeight_iff (hδ : 0 < δ) (hδ1 : δ < 1) (p : ℂ × ℂ) :
    (upperHeight δ p.2 ≤ discHeight (beyondWedge δ p).1 ↔ ‖p.1‖ ≤ 1) ∧
      (discHeight (beyondWedge δ p).1 = upperHeight δ p.2 ↔ ‖p.1‖ = 1) := by
  obtain ⟨h1, h2⟩ := upperHeight_mem hδ.le p.2
  have hG : 0 < upperHeight δ p.2 := by linarith
  have hR : 0 < (upperHeight δ p.2)⁻¹ - 1 := Real.sqrt_pos.1 (beyondRadius_pos hδ hδ1 p.2)
  have hn : ‖beyondRadius δ p.2 • p.1‖ ^ 2 = ((upperHeight δ p.2)⁻¹ - 1) * ‖p.1‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, beyondRadius, Real.sq_sqrt hR.le]
  simp only [beyondWedge, discHeight_discPoint, hn]
  have hp : 0 < 1 + ((upperHeight δ p.2)⁻¹ - 1) * ‖p.1‖ ^ 2 := by positivity
  constructor
  · rw [le_inv_comm₀ hG hp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hlt
      nlinarith [mul_pos hR (sub_pos.2 (one_lt_pow₀ (not_le.1 hlt) two_ne_zero))]
    · nlinarith [norm_nonneg p.1, pow_le_one₀ (norm_nonneg p.1) h (n := 2)]
  · rw [inv_eq_iff_eq_inv]
    refine ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    have h' : ((upperHeight δ p.2)⁻¹ - 1) * (‖p.1‖ ^ 2 - 1) = 0 := by linarith
    have h'' : ‖p.1‖ ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hR.ne')
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h''

/-- The product coordinates are one to one. -/
theorem injective_beyondWedge (hδ : 0 < δ) (hδ1 : δ < 1) : Injective (beyondWedge δ) := by
  rintro ⟨w, y⟩ ⟨w', y'⟩ h
  obtain rfl : y = y' := congrArg Prod.snd h
  have h' := congrArg discCoordinate (congrArg Prod.fst h)
  simp only [beyondWedge, discCoordinate_discPoint] at h'
  rw [smul_right_injective ℂ (beyondRadius_pos hδ hδ1 y).ne' h']

/-- Every point over the open disc has product coordinates. -/
theorem beyondWedge_surjective (hδ : 0 < δ) (hδ1 : δ < 1) {z : ℂ × ℂ}
    (hz : z.1 ∈ whitneyInterior) :
    beyondWedge δ ((beyondRadius δ z.2)⁻¹ • discCoordinate z.1, z.2) = z := by
  refine Prod.ext ?_ rfl
  show discPoint (beyondRadius δ z.2 • (beyondRadius δ z.2)⁻¹ • discCoordinate z.1) = z.1
  rw [smul_smul, mul_inv_cancel₀ (beyondRadius_pos hδ hδ1 z.2).ne', one_smul,
    discPoint_discCoordinate hz]

/-- The product coordinates are smooth over a small disc. -/
theorem contDiffAt_beyondWedge (hδ : 0 < δ) (hδ1 : δ < 1) {p : ℂ × ℂ} (hy : ‖p.2‖ < δ / 2) :
    ContDiffAt ℝ ∞ (beyondWedge δ) p :=
  (contDiff_discPoint.contDiffAt.comp p
    (((contDiffAt_beyondRadius hδ hδ1 hy).comp p contDiffAt_snd).smul contDiffAt_fst)).prodMk
      contDiffAt_snd

/-- **The product coordinates** are a local diffeomorphism over a small disc. -/
theorem isLocalDiffeomorphAt_beyondWedge (hδ : 0 < δ) (hδ1 : δ < 1) {p : ℂ × ℂ}
    (hy : ‖p.2‖ < δ / 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (beyondWedge δ) p := by
  have hR : ∀ q : ℂ × ℂ, ‖q.2‖ < δ / 2 → ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => ((beyondRadius δ q.2)⁻¹ • discCoordinate q.1, q.2))
        (beyondWedge δ q) := fun q hq =>
    ((((contDiffAt_beyondRadius hδ hδ1 hq).comp (f := Prod.snd) (beyondWedge δ q)
      contDiffAt_snd).inv (beyondRadius_pos hδ hδ1 _).ne').smul
        ((contDiffAt_discCoordinate (discPoint_mem _)).comp (f := Prod.fst) (beyondWedge δ q)
          contDiffAt_fst)).prodMk contDiffAt_snd
  refine isLocalDiffeomorphAt_of_injective_fderiv
    (((continuous_snd.norm.continuousAt).eventually_lt_const hy).mono fun q hq =>
      contDiffAt_beyondWedge hδ hδ1 hq) ?_
  have hcomp := ((hR p hy).differentiableAt (by simp)).hasFDerivAt.comp p
    ((contDiffAt_beyondWedge hδ hδ1 hy).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun q : ℂ × ℂ => ((beyondRadius δ q.2)⁻¹ • discCoordinate q.1, q.2)) ∘
      beyondWedge δ = id := funext fun q => Prod.ext (by
    show (beyondRadius δ q.2)⁻¹ • discCoordinate (discPoint (beyondRadius δ q.2 • q.1)) = q.1
    rw [discCoordinate_discPoint, smul_smul, inv_mul_cancel₀ (beyondRadius_pos hδ hδ1 _).ne',
      one_smul]) rfl
  rw [heq] at hcomp
  have hid := hcomp.unique (hasFDerivAt_id p)
  intro u v e
  have hu := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L u) hid
  have hv := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hu hv
  rw [← hu, ← hv, e]

end SimplyConnectedFour
