/-
The positive side of a sheet of the projection.
-/
import Canon.Lemmas.SurfaceKnot.Sheet
import Mathlib.Topology.Order.IntermediateValue

/-!
# The positive side of a sheet

For an immersed point of the surface the points of three-space near its projection lie on the
sheet, on its positive side, to which the normal points, or on its negative side.  The side does
not depend on the point of the sheet from which it is judged.

## Main definitions

* `SurfaceKnot.Family.positiveSide`: whether a point is on the positive side of a sheet.

## Main results

* `SurfaceKnot.Family.SheetData.eventually_positiveSide_iff`: the sides seen from nearby points of
  one sheet agree.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- Two functions that increase along one vector near a point and have the same zeros there have
the same sign near it. -/
theorem eventually_pos_iff_of_zero_imp {f g : E3 → ℝ} {p η : E3}
    (hf : ∀ᶠ q : E3 × ℝ in 𝓝 (p, 0), 0 < q.2 → f q.1 < f (q.1 + q.2 • η))
    (hg : ∀ᶠ q : E3 × ℝ in 𝓝 (p, 0), 0 < q.2 → g q.1 < g (q.1 + q.2 • η))
    (hfc : ∀ᶠ x in 𝓝 p, ContinuousAt f x) (hf0 : f p = 0)
    (hzero : ∀ᶠ x in 𝓝 p, f x = 0 → g x = 0) :
    ∀ᶠ x in 𝓝 p, (0 < f x ↔ 0 < g x) := by
  have hline : Continuous fun q : E3 × ℝ => q.1 + q.2 • η := by fun_prop
  have hT : Tendsto (fun q : E3 × ℝ => q.1 + q.2 • η) (𝓝 (p, 0)) (𝓝 p) := by
    simpa using hline.tendsto (p, 0)
  have hneg : Tendsto (fun q : E3 × ℝ => (q.1 + q.2 • η, -q.2)) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
    hT.prodMk_nhds (by
      simpa [Function.comp_def] using (tendsto_neg (0 : ℝ)).comp (continuous_snd.tendsto (p, (0 : ℝ))))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ : ∃ P : E3 → Prop, (∀ᶠ x in 𝓝 p, P x) ∧
      ∃ Q : ℝ → Prop, (∀ᶠ s in 𝓝 0, Q s) ∧ ∀ {x}, P x → ∀ {s}, Q s →
        (0 < s → f x < f (x + s • η) ∧ g x < g (x + s • η)) ∧
        (s < 0 → f (x + s • η) < f x ∧ g (x + s • η) < g x) ∧
        ContinuousAt f (x + s • η) ∧ (f (x + s • η) = 0 → g (x + s • η) = 0) := by
    refine (Filter.eventually_prod_iff (p := fun q : E3 × ℝ =>
      (0 < q.2 → f q.1 < f (q.1 + q.2 • η) ∧ g q.1 < g (q.1 + q.2 • η)) ∧
        (q.2 < 0 → f (q.1 + q.2 • η) < f q.1 ∧ g (q.1 + q.2 • η) < g q.1) ∧
        ContinuousAt f (q.1 + q.2 • η) ∧ (f (q.1 + q.2 • η) = 0 → g (q.1 + q.2 • η) = 0))).1 ?_
    rw [← nhds_prod_eq]
    filter_upwards [hf, hg, hneg.eventually hf, hneg.eventually hg, hT.eventually hfc,
      hT.eventually hzero] with q h1 h2 h3 h4 h5 h6
    have hcancel : q.1 + q.2 • η + (-q.2) • η = q.1 := by rw [neg_smul]; abel
    refine ⟨fun hs => ⟨h1 hs, h2 hs⟩, fun hs => ?_, h5, h6⟩
    have h3' := h3 (neg_pos.2 hs)
    have h4' := h4 (neg_pos.2 hs)
    rw [hcancel] at h3' h4'
    exact ⟨h3', h4'⟩
  obtain ⟨r, hr, hrQ⟩ := Metric.eventually_nhds_iff.1 hQ
  have hQ' : ∀ s ∈ Icc (-(r / 2)) (r / 2), Q s := fun s hs => hrQ (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  have hr2 : r / 2 ∈ Icc (-(r / 2)) (r / 2) := ⟨by linarith, le_rfl⟩
  have hr2' : -(r / 2) ∈ Icc (-(r / 2)) (r / 2) := ⟨le_rfl, by linarith⟩
  have hp := hP.self_of_nhds
  have hup : 0 < f (p + (r / 2) • η) := hf0 ▸ ((hPQ hp (hQ' _ hr2)).1 (by linarith)).1
  have hdown : f (p + (-(r / 2)) • η) < 0 :=
    hf0 ▸ ((hPQ hp (hQ' _ hr2')).2.1 (by linarith)).1
  have hat : ∀ s : ℝ, Q s → ContinuousAt (fun x => f (x + s • η)) p := fun s hs =>
    (hPQ hp hs).2.2.1.comp_of_eq (continuous_id.add continuous_const).continuousAt rfl
  filter_upwards [hP, continuousAt_const.eventually_lt (hat _ (hQ' _ hr2)) hup,
    (hat _ (hQ' _ hr2')).eventually_lt continuousAt_const hdown] with x hx hx1 hx2
  have hcont : ContinuousOn (fun s : ℝ => f (x + s • η)) (Icc (-(r / 2)) (r / 2)) :=
    fun s hs => ((hPQ hx (hQ' s hs)).2.2.1.comp_of_eq (g := f) (f := fun s : ℝ => x + s • η)
      (by fun_prop) rfl).continuousWithinAt
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (-(r / 2)) (r / 2), f (x + s • η) = 0 :=
    intermediate_value_Icc (by linarith) hcont ⟨hx2.le, hx1.le⟩
  obtain ⟨hpos, hnegs, -, hz⟩ := hPQ hx (hQ' s hs)
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact iff_of_true (hs0 ▸ (hnegs h).1) (hz hs0 ▸ (hnegs h).2)
  · rw [zero_smul, add_zero] at hs0 hz
    rw [hs0, hz hs0]
  · exact iff_of_false (not_lt.2 (hs0 ▸ (hpos h).1.le)) (not_lt.2 (hz hs0 ▸ (hpos h).2.le))

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ} {d : M}

/-- Near an immersed point the normals make an acute angle with a vector with which the normal
there makes one. -/
theorem eventually_inner_normal_pos {η : E3} (hη : 0 < ⟪e.normal t d, η⟫) :
    ∀ᶠ b in 𝓝 d, 0 < ⟪e.normal t b, η⟫ := by
  obtain ⟨c₀, hc₀, h₀⟩ := e.exists_normal_eq_smul (a := d) (A.mem_source d) t
  rw [h₀, real_inner_smul_left] at hη
  have hc : ContinuousAt (fun b => ⟪e.chartNormal d (t, A.chart d b), η⟫) d := by
    have h1 : ContinuousAt (fun b => (t, A.chart d b)) d :=
      continuousAt_const.prodMk ((A.chart d).continuousAt (A.mem_source d))
    exact (((e.continuousOn_chartNormal d).continuousAt
      ((isOpen_univ.prod (A.chart d).open_target).mem_nhds
        ⟨mem_univ _, (A.chart d).map_source (A.mem_source d)⟩)).comp
      (f := fun b => (t, A.chart d b)) h1).inner continuousAt_const
  filter_upwards [continuousAt_const.eventually_lt hc ((pos_iff_pos_of_mul_pos hη).1 hc₀),
    (A.chart d).open_source.mem_nhds (A.mem_source d)] with b hb hbs
  obtain ⟨c, hc', h⟩ := e.exists_normal_eq_smul (a := d) hbs t
  rw [h, real_inner_smul_left]
  exact mul_pos hc' hb

/-- The points at which the projection is an immersion form an open set. -/
theorem eventually_isImmersedAt (hd : e.IsImmersedAt t d) :
    ∀ᶠ b in 𝓝 d, e.IsImmersedAt t b := by
  have h : 0 < ⟪e.normal t d, e.normal t d⟫ := real_inner_self_nonneg.lt_of_ne fun h0 =>
    (e.isImmersedAt_iff t d).1 hd (inner_self_eq_zero.1 h0.symm)
  filter_upwards [eventually_inner_normal_pos h] with b hb
  exact (e.isImmersedAt_iff t b).2 fun h0 => by simp [h0] at hb

/-- The side increases along every vector with which the normal makes an acute angle. -/
theorem SheetData.eventually_side_lt (S : e.SheetData t d) {η : E3}
    (hη : 0 < ⟪e.normal t d, η⟫) :
    ∀ᶠ q : E3 × ℝ in 𝓝 (e.shadow t d, 0),
      0 < q.2 → S.side (t, q.1) < S.side (t, q.1 + q.2 • η) := by
  obtain ⟨D, c, hc, hD, hDη⟩ := S.side_deriv
  have hk : (0 : ℝ) < c * ⟪e.normal t d, η⟫ / (2 * (‖η‖ + 1)) := by positivity
  have h := (hasStrictFDerivAt_iff_isLittleO.1 hD).def hk
  have hT : Tendsto (fun q : E3 × ℝ => ((t, q.1 + q.2 • η), (t, q.1))) (𝓝 (e.shadow t d, 0))
      (𝓝 ((t, e.shadow t d), (t, e.shadow t d))) := by
    have hcont : Continuous fun q : E3 × ℝ => ((t, q.1 + q.2 • η), (t, q.1)) := by fun_prop
    simpa using hcont.tendsto (e.shadow t d, 0)
  filter_upwards [hT.eventually h] with q hq hs
  have hDq : D ((t, q.1 + q.2 • η) - (t, q.1)) = q.2 * (c * ⟪e.normal t d, η⟫) := by
    rw [Prod.mk_sub_mk, sub_self, add_sub_cancel_left, hDη, real_inner_smul_right]
    ring
  have hn : ‖((t, q.1 + q.2 • η) - (t, q.1) : ℝ × E3)‖ = q.2 * ‖η‖ := by
    simp [Prod.norm_def, norm_smul, abs_of_pos hs, mul_nonneg hs.le (norm_nonneg η)]
  simp only [hDq, hn, Real.norm_eq_abs] at hq
  have h1 : c * ⟪e.normal t d, η⟫ / (2 * (‖η‖ + 1)) * (q.2 * ‖η‖) <
      q.2 * (c * ⟪e.normal t d, η⟫) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg η, mul_pos hs (mul_pos hc hη)]
  linarith [(abs_le.1 hq).1]

variable (e t) in
/-- The equations of the sheet through an immersed point, chosen once. -/
def sheetData {d : M} (hd : e.IsImmersedAt t d) : e.SheetData t d :=
  Classical.choice (e.exists_sheetData hd)

open Classical in
variable (e t) in
/-- The side of a point of three-space for the sheet through a point; negative when the projection
is no immersion there. -/
def sideAt (d : M) (x : E3) : ℝ :=
  if h : e.IsImmersedAt t d then (e.sheetData t h).side (t, x) else -1

theorem sideAt_eq (hd : e.IsImmersedAt t d) (x : E3) :
    e.sideAt t d x = (e.sheetData t hd).side (t, x) := by rw [sideAt, dif_pos hd]

variable (e t) in
/-- Whether a point of three-space is on the positive side of the sheet through a point; false
when the projection is no immersion there. -/
def positiveSide (d : M) (x : E3) : Bool := decide (0 < e.sideAt t d x)

theorem positiveSide_eq_true_iff (hd : e.IsImmersedAt t d) {x : E3} :
    e.positiveSide t d x = true ↔ 0 < (e.sheetData t hd).side (t, x) := by
  simp [positiveSide, sideAt_eq hd]

theorem positiveSide_of_not_isImmersedAt (hd : ¬ e.IsImmersedAt t d) (x : E3) :
    e.positiveSide t d x = false := by simp [positiveSide, sideAt, hd]

/-- A point is not on the positive side of its own sheet. -/
theorem positiveSide_self (d : M) : e.positiveSide t d (e.shadow t d) = false := by
  by_cases hd : e.IsImmersedAt t d
  · simp [positiveSide, sideAt_eq hd, (e.sheetData t hd).side_self]
  · exact positiveSide_of_not_isImmersedAt hd _

variable [CompactSpace M] [T2Space M]

/-- The side computed from the data of an immersed point agrees, near the projection of any
nearby point of the sheet, with the side chosen for that point. -/
theorem SheetData.eventually_positiveSide_iff (hd : e.IsImmersedAt t d) (S : e.SheetData t d) :
    ∀ᶠ b in 𝓝 d, ∀ᶠ x in 𝓝 (e.shadow t b), (e.positiveSide t b x = true ↔ 0 < S.side (t, x)) := by
  have hn : 0 < ⟪e.normal t d, e.normal t d⟫ := real_inner_self_nonneg.lt_of_ne fun h0 =>
    (e.isImmersedAt_iff t d).1 hd (inner_self_eq_zero.1 h0.symm)
  have hsh : Tendsto (e.shadow t) (𝓝 d) (𝓝 (e.shadow t d)) :=
    (proj.continuous.comp (e.continuous_toFun t)).tendsto d
  have hpair : Tendsto (fun b => (e.shadow t b, (0 : ℝ))) (𝓝 d) (𝓝 (e.shadow t d, 0)) :=
    hsh.prodMk_nhds tendsto_const_nhds
  have hpt : Tendsto (fun a : M => (t, a)) (𝓝 d) (𝓝 (t, d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [eventually_isImmersedAt hd, eventually_inner_normal_pos hn,
    (hpt.eventually S.eventually_point).eventually_nhds,
    hpair.eventually (S.eventually_side_lt hn).eventually_nhds] with b hb hbn hbS hbmono
  set S' := e.sheetData t hb
  have hin : Tendsto (fun x : E3 => (t, x)) (𝓝 (e.shadow t b)) (𝓝 (t, e.shadow t b)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hL : Tendsto (fun x : E3 => (t, lift x (S'.sheetLevel (t, x)))) (𝓝 (e.shadow t b))
      (𝓝 (t, e.toFun t b)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h1 : ContinuousAt (fun x : E3 => lift x (S'.sheetLevel (t, x))) (e.shadow t b) :=
      continuous_lift.continuousAt.comp (f := fun x : E3 => (x, S'.sheetLevel (t, x)))
        (continuousAt_id.prodMk (S'.sheetLevel_continuous.self_of_nhds.comp
          (f := fun x : E3 => (t, x)) hin))
    have h2 := h1.tendsto
    rwa [S'.sheetLevel_self, shadow, level, lift_proj_lastCoord] at h2
  have hzero : ∀ᶠ x in 𝓝 (e.shadow t b), S'.side (t, x) = 0 → S.side (t, x) = 0 := by
    filter_upwards [hL.eventually (e.eventually_mem_of_toFun_eq hbS),
      hin.eventually S'.eventually_shadow] with x hx hx' h0
    obtain ⟨h1, h2⟩ := hx' h0
    obtain ⟨-, h3, -⟩ := hx (S'.point (t, x))
      (eq_of_proj_lastCoord (h1.trans (proj_lift _ _).symm) (h2.trans (lastCoord_lift _ _).symm))
    rwa [h1] at h3
  refine (eventually_pos_iff_of_zero_imp (f := fun x => S'.side (t, x))
    (g := fun x => S.side (t, x)) (S'.eventually_side_lt hbn) hbmono
    ((hin.eventually S'.side_continuous).mono fun x hx =>
      hx.comp (f := fun x : E3 => (t, x)) (continuousAt_const.prodMk continuousAt_id))
    S'.side_self hzero).mono fun x hx => ?_
  rw [positiveSide_eq_true_iff hb]
  exact hx

end Family

end SurfaceKnot
