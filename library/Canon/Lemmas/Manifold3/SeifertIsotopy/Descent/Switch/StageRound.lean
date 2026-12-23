/-
The two ovals and the outer oval about the holes of the pants, made round along rays.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Profile
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Profiles
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageSlab
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Support
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Plane
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The round stage

The curves on which the product of the distances to the two holes is `9/64 * exp (± 5/2)` are an
oval about both holes and two small ovals about each of them. A ray from a hole, or from the
origin beyond the second hole, meets each of them once. An isotopy along these rays carries them
to circles of the parameters of the ends.

## Main results

* `Manifold3.SeifertBlocks.exists_ovalRadius`, `Manifold3.SeifertBlocks.exists_holeRadius`
* `Manifold3.SeifertBlocks.exists_stage_round`
-/

open Set Function Filter Topology Metric unitInterval
open scoped Manifold ContDiff Real
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

theorem exp_five_halves_bounds : (11 : ℝ) < Real.exp (5 / 2) ∧ Real.exp (5 / 2) < 16 := by
  have h := Real.exp_one_gt_d9
  have h' := Real.exp_one_lt_d9
  have e : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h1 : (11 : ℝ) ^ 2 < Real.exp (5 / 2) ^ 2 :=
    e ▸ lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h.le 5)
  have h2 : Real.exp (5 / 2) ^ 2 < (16 : ℝ) ^ 2 :=
    e ▸ lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le h'.le 5) (by norm_num)
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le h1,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2⟩

theorem exp_neg_five_halves_bounds :
    (49 / 625 : ℝ) < Real.exp (-(5 / 2)) ∧ Real.exp (-(5 / 2)) < 1 / 12 := by
  have e : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h1 : (12 : ℝ) ^ 2 < Real.exp (5 / 2) ^ 2 :=
    e ▸ lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
  have h2 : Real.exp (5 / 2) ^ 2 < (625 / 49 : ℝ) ^ 2 :=
    e ▸ lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5) (by norm_num)
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _),
    inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2, lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le h1⟩

theorem le_ovalLog_iff {z : ℂ} (hz : z ∈ domain) (a : ℝ) :
    (a ≤ ovalLog z ↔ 9 / 64 * Real.exp a ≤ ‖z‖ * ‖z - Sweep.hole‖) ∧
      (ovalLog z ≤ a ↔ ‖z‖ * ‖z - Sweep.hole‖ ≤ 9 / 64 * Real.exp a) := by
  obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hz
  rw [ovalLog, Real.le_log_iff_exp_le (by positivity), Real.log_le_iff_le_exp (by positivity)]
  constructor <;> constructor <;> intro h <;> linarith

/-- On a ray from the origin the squared product of the distances to the holes increases up to
the radius `1/4` and from the radius `3/4` on. -/
theorem norm_mul_norm_ray_lt (w : Circle) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (h : s ≤ 1 / 4 ∨ 3 / 4 ≤ r) :
    r * ‖(r : ℂ) * w - Sweep.hole‖ < s * ‖(s : ℂ) * w - Sweep.hole‖ := by
  have hw : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  set c := (w : ℂ).re with hc
  have hc1 : c ≤ 1 := by nlinarith
  have hsq : ∀ x : ℝ, ‖(x : ℂ) * w - Sweep.hole‖ ^ 2 = x ^ 2 - 3 / 2 * x * c + 9 / 16 := fun x => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Sweep.hole, ← hc]
    linear_combination x ^ 2 * hw
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (hr.trans hrs.le) (norm_nonneg _)) ?_
  rw [mul_pow, mul_pow, hsq, hsq]
  have hd : 0 < s - r := sub_pos.2 hrs
  have hA : 0 ≤ s ^ 2 + s * r + r ^ 2 := by nlinarith
  suffices hb : 0 < (s + r) * (s ^ 2 + r ^ 2) - 3 / 2 * (s ^ 2 + s * r + r ^ 2) +
      9 / 16 * (s + r) by
    nlinarith [mul_pos hd hb, mul_nonneg hd.le (mul_nonneg hA (sub_nonneg.2 hc1))]
  rcases h with h | h
  · nlinarith [mul_nonneg (hr.trans hrs.le) hr, mul_self_nonneg (s - r),
      mul_nonneg (add_nonneg (hr.trans hrs.le) hr) (add_nonneg (sq_nonneg s) (sq_nonneg r)),
      mul_le_mul_of_nonneg_left h (hr.trans hrs.le),
      mul_le_mul_of_nonneg_left (hrs.le.trans h) hr]
  · obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ 3 / 4 + a = r := ⟨r - 3 / 4, by linarith, by ring⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ 3 / 4 + b = s := ⟨s - 3 / 4, by linarith, by ring⟩
    nlinarith [mul_nonneg ha hb.le, add_pos_of_nonneg_of_pos ha hb,
      mul_nonneg (add_nonneg ha hb.le) (add_nonneg (sq_nonneg a) (sq_nonneg b)),
      mul_self_nonneg (a - b)]

/-- The radius at which the product of the distances to the holes takes a value on the rays, when
it is below the value at one end of an interval and above it at the other. -/
theorem exists_rayRadius {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hmono : b ≤ 1 / 4 ∨ 3 / 4 ≤ a)
    (hlo : ∀ w : Circle, a * ‖(a : ℂ) * w - Sweep.hole‖ < C)
    (hhi : ∀ w : Circle, C < b * ‖(b : ℂ) * w - Sweep.hole‖) :
    ∃ l : Circle → ℝ, Continuous l ∧ (∀ w : Circle, l w ∈ Ioo a b) ∧ ∀ w : Circle, ∀ r ∈ Icc a b,
      (C ≤ r * ‖(r : ℂ) * w - Sweep.hole‖ ↔ l w ≤ r) ∧
        (r * ‖(r : ℂ) * w - Sweep.hole‖ ≤ C ↔ r ≤ l w) := by
  let P : Circle → ℝ → ℝ := fun w r => r * ‖(r : ℂ) * w - Sweep.hole‖
  have hex : ∀ w, ∃ r ∈ Ioo a b, P w r = C := fun w =>
    intermediate_value_Ioo hab (by fun_prop) ⟨hlo w, hhi w⟩
  choose l hl hlC using hex
  have hmonoOn : ∀ w, StrictMonoOn (P w) (Icc a b) := fun w r hr s hs hrs =>
    norm_mul_norm_ray_lt w (ha.trans hr.1) hrs (hmono.imp (hs.2.trans ·) (·.trans hr.1))
  refine ⟨l, ?_, hl, fun w r hr => ?_⟩
  · refine continuous_iff_continuousAt.2 fun w => tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases lt_or_ge x a with h | h
      · exact Eventually.of_forall fun v => h.trans (hl v).1
      have hxI : x ∈ Icc a b := ⟨h, (hx.trans (hl w).2).le⟩
      have hlt : P w x < C := hlC w ▸ hmonoOn w hxI (Ioo_subset_Icc_self (hl w)) hx
      have hc : Continuous fun v : Circle => P v x := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with v hv
      refine lt_of_not_ge fun hle => hv.not_ge ?_
      rw [← hlC v]
      exact (hmonoOn v).monotoneOn (Ioo_subset_Icc_self (hl v)) hxI hle
    · rcases lt_or_ge b x with h | h
      · exact Eventually.of_forall fun v => (hl v).2.trans h
      have hxI : x ∈ Icc a b := ⟨((hl w).1.trans hx).le, h⟩
      have hlt : C < P w x := hlC w ▸ hmonoOn w (Ioo_subset_Icc_self (hl w)) hxI hx
      have hc : Continuous fun v : Circle => P v x := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with v hv
      refine lt_of_not_ge fun hle => hv.not_ge ?_
      rw [← hlC v]
      exact (hmonoOn v).monotoneOn hxI (Ioo_subset_Icc_self (hl v)) hle
  · rw [← hlC w]
    exact ⟨(hmonoOn w).le_iff_le (Ioo_subset_Icc_self (hl w)) hr,
      (hmonoOn w).le_iff_le hr (Ioo_subset_Icc_self (hl w))⟩

/-- **The outer oval.** The points of level at least `5/2` are those beyond a radius that depends
continuously on the direction. -/
theorem exists_ovalRadius :
    ∃ l : Circle → ℝ, Continuous l ∧ (∀ w, 7 / 8 < l w ∧ l w < 2) ∧ ∀ z ∈ domain,
      (5 / 2 ≤ ovalLog z ↔ 7 / 8 < ‖z‖ ∧ l (dir z) ≤ ‖z‖) ∧
      (ovalLog z = 5 / 2 ↔ 7 / 8 < ‖z‖ ∧ l (dir z) = ‖z‖) := by
  obtain ⟨e1, e2⟩ := exp_five_halves_bounds
  set C := 9 / 64 * Real.exp (5 / 2) with hC
  have hn : ∀ (r : ℝ) (w : Circle), 0 ≤ r →
      r * (r - 3 / 4) ≤ r * ‖(r : ℂ) * w - Sweep.hole‖ ∧
        r * ‖(r : ℂ) * w - Sweep.hole‖ ≤ r * (r + 3 / 4) := fun r w hr => by
    have h1 := norm_sub_norm_le ((r : ℂ) * w) Sweep.hole
    have h2 := norm_sub_le ((r : ℂ) * w) Sweep.hole
    rw [Jordan.norm_ofReal_mul_circle hr, Sweep.norm_hole] at h1 h2
    exact ⟨mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 hr⟩
  have hhi : ∀ r : ℝ, 2 ≤ r → ∀ w : Circle, C < r * ‖(r : ℂ) * w - Sweep.hole‖ := fun r hr w => by
    nlinarith [(hn r w (by linarith)).1]
  have hlo : ∀ w : Circle, (7 / 8 : ℝ) * ‖((7 / 8 : ℝ) : ℂ) * w - Sweep.hole‖ < C := fun w =>
    lt_of_le_of_lt (hn _ w (by norm_num)).2 (by linarith)
  obtain ⟨l, hlc, hl, hspec⟩ :=
    exists_rayRadius (C := C) (by norm_num) (show (7 / 8 : ℝ) ≤ 2 by norm_num)
      (Or.inr (by norm_num)) hlo (hhi 2 le_rfl)
  refine ⟨l, hlc, fun w => hl w, fun z hz => ?_⟩
  obtain ⟨h0, -, -⟩ := Sweep.pos_of_mem_domain hz
  obtain ⟨hge, hle⟩ := le_ovalLog_iff hz (5 / 2)
  have hz' : ‖z‖ * ‖z - Sweep.hole‖ = ‖z‖ * ‖(‖z‖ : ℂ) * dir z - Sweep.hole‖ := by
    rw [Jordan.norm_mul_dir (norm_pos_iff.1 h0)]
  rw [← hC, hz'] at hge hle
  rw [le_antisymm_iff (a := ovalLog z), hge, hle]
  rcases le_or_gt ‖z‖ (7 / 8) with h | h
  · have hlt : ‖z‖ * ‖(‖z‖ : ℂ) * dir z - Sweep.hole‖ < C :=
      lt_of_le_of_lt (hn _ _ h0.le).2 (by nlinarith)
    simp [h.not_gt, hlt.not_ge]
  rcases le_or_gt ‖z‖ 2 with h' | h'
  · obtain ⟨g1, g2⟩ := hspec (dir z) ‖z‖ ⟨h.le, h'⟩
    rw [g1, g2, le_antisymm_iff (a := l (dir z))]
    simp [h, and_comm]
  · have hgt := hhi ‖z‖ h'.le (dir z)
    simp [h, hgt.le, hgt.not_ge, ((hl (dir z)).2.trans h').le, ((hl (dir z)).2.trans h').ne]

/-- **The small ovals.** The points of level at most `-5/2` are those within radii from the two
holes that depend continuously on the direction. -/
theorem exists_holeRadius :
    ∃ m : Circle → ℝ, Continuous m ∧ (∀ w, 1 / 80 < m w ∧ m w < 1 / 32) ∧ ∀ z ∈ domain,
      (ovalLog z ≤ -(5 / 2) ↔ (‖z‖ < 3 / 64 ∧ ‖z‖ ≤ m (dir z)) ∨
        (‖z - Sweep.hole‖ < 3 / 64 ∧ ‖z - Sweep.hole‖ ≤ m (dir (Sweep.hole - z)))) ∧
      (ovalLog z = -(5 / 2) ↔ (‖z‖ < 3 / 64 ∧ ‖z‖ = m (dir z)) ∨
        (‖z - Sweep.hole‖ < 3 / 64 ∧ ‖z - Sweep.hole‖ = m (dir (Sweep.hole - z)))) := by
  obtain ⟨e1, e2⟩ := exp_neg_five_halves_bounds
  set C := 9 / 64 * Real.exp (-(5 / 2)) with hC
  have hn : ∀ (r : ℝ) (w : Circle), 0 ≤ r →
      r * (3 / 4 - r) ≤ r * ‖(r : ℂ) * w - Sweep.hole‖ ∧
        r * ‖(r : ℂ) * w - Sweep.hole‖ ≤ r * (r + 3 / 4) := fun r w hr => by
    have h1 := norm_sub_norm_le Sweep.hole ((r : ℂ) * w)
    have h2 := norm_sub_le ((r : ℂ) * w) Sweep.hole
    rw [norm_sub_rev] at h1
    rw [Jordan.norm_ofReal_mul_circle hr, Sweep.norm_hole] at h1 h2
    exact ⟨mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 hr⟩
  have hfar : ∀ r, 1 / 32 ≤ r → r ≤ 3 / 8 → C < r * (3 / 4 - r) := fun r h h' => by nlinarith
  obtain ⟨m, hmc, hm, hspec⟩ :=
    exists_rayRadius (C := C) (by norm_num) (show (1 / 80 : ℝ) ≤ 1 / 32 by norm_num)
      (Or.inl (by norm_num))
      (fun w => lt_of_le_of_lt (hn _ w (by norm_num)).2 (by linarith))
      fun w => lt_of_lt_of_le (hfar _ le_rfl (by norm_num)) (hn _ w (by norm_num)).1
  refine ⟨m, hmc, fun w => hm w, fun z hz => ?_⟩
  obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hz
  obtain ⟨hge, hle⟩ := le_ovalLog_iff hz (-(5 / 2))
  rw [← hC] at hge hle
  rw [le_antisymm_iff (a := ovalLog z), hge, hle]
  have key : ∀ v : ℂ, 0 < ‖v‖ → ‖v‖ < 3 / 64 →
      (‖v‖ * ‖v - Sweep.hole‖ ≤ C ↔ ‖v‖ ≤ m (dir v)) ∧
        (C ≤ ‖v‖ * ‖v - Sweep.hole‖ ↔ m (dir v) ≤ ‖v‖) := by
    intro v hv hv'
    have hvv : ‖v‖ * ‖v - Sweep.hole‖ = ‖v‖ * ‖(‖v‖ : ℂ) * dir v - Sweep.hole‖ := by
      rw [Jordan.norm_mul_dir (norm_pos_iff.1 hv)]
    obtain ⟨g1, g2⟩ := hn ‖v‖ (dir v) hv.le
    rw [hvv]
    rcases lt_or_ge ‖v‖ (1 / 80) with h | h
    · have hlt : ‖v‖ * ‖(‖v‖ : ℂ) * dir v - Sweep.hole‖ < C :=
        lt_of_le_of_lt g2 (by nlinarith)
      simp [hlt.le, hlt.not_ge, (h.trans (hm (dir v)).1).le, (h.trans (hm (dir v)).1).not_ge]
    rcases lt_or_ge (1 / 32) ‖v‖ with h' | h'
    · have hgt := (hfar _ h'.le (by linarith)).trans_le g1
      simp [hgt.le, hgt.not_ge, ((hm (dir v)).2.trans h').le, ((hm (dir v)).2.trans h').not_ge]
    · exact ⟨(hspec _ _ ⟨h, h'⟩).2, (hspec _ _ ⟨h, h'⟩).1⟩
  rcases lt_or_ge ‖z‖ (3 / 64) with h | h
  · have hb : ¬‖z - Sweep.hole‖ < 3 / 64 := by linarith [Sweep.three_quarters_le z]
    obtain ⟨k1, k2⟩ := key z h0 h
    simp [h, hb, k1, k2, le_antisymm_iff (a := ‖z‖)]
  rcases lt_or_ge ‖z - Sweep.hole‖ (3 / 64) with h' | h'
  · obtain ⟨k1, k2⟩ := key (Sweep.hole - z) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
    have e : ‖z‖ * ‖z - Sweep.hole‖ =
        ‖Sweep.hole - z‖ * ‖Sweep.hole - z - Sweep.hole‖ := by
      rw [sub_sub_cancel_left, norm_neg, norm_sub_rev, mul_comm]
    rw [← e, norm_sub_rev Sweep.hole z] at k1 k2
    simp [h.not_gt, h', k1, k2, le_antisymm_iff (a := ‖z - Sweep.hole‖)]
  · have hgt : C < ‖z‖ * ‖z - Sweep.hole‖ := by
      nlinarith [Sweep.three_quarters_le z, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    simp [h.not_gt, h'.not_gt, hgt.not_ge]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- An isotopy along the rays from a puncture, supported on an annulus about it, carries the graph
of a radius over the directions to a circle. -/
theorem exists_isotopic_radial {c : ℂ} (hc : c ∉ domain) {A R q : ℝ} (hA : 0 < A)
    (hann : ∀ z, ‖z - c‖ ∈ Icc A R → z ∈ domain) {p : Circle → ℝ} (hpc : Continuous p)
    (hp : ∀ w, p w ∈ Ioo A R) (hq : q ∈ Ioo A R) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0)) ∧
      ∀ φ, ∀ z ∈ domain, ∃ z' ∈ domain, k (B.pants (φ, z)) = B.pants (φ, z') ∧
        (‖z - c‖ ∉ Icc A R → z' = z) ∧ (‖z - c‖ ∈ Icc A R → ‖z' - c‖ ∈ Icc A R) ∧
        (∃ μ : ℝ, 0 < μ ∧ z' - c = (μ : ℂ) * (z - c)) ∧
        (q ≤ ‖z' - c‖ ↔ p (dir (z - c)) ≤ ‖z - c‖) ∧
        (‖z' - c‖ ≤ q ↔ ‖z - c‖ ≤ p (dir (z - c))) := by
  let rad : ℝ → ℝ → ℝ → ℝ := fun p q r => A + shiftProfile (p - A) (q - A) (R - A) (r - A)
  let G : (Circle → ℝ) → (Circle → ℝ) → ℂ → ℂ := fun p q z =>
    c + ((rad (p (dir (z - c))) (q (dir (z - c))) ‖z - c‖ / ‖z - c‖ : ℝ) : ℂ) * (z - c)
  have hI : ∀ {x : ℝ}, x ∈ Ioo A R → x - A ∈ Ioo 0 (R - A) := fun hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne : ∀ z ∈ domain, z - c ≠ 0 := fun z hz h => hc (sub_eq_zero.1 h ▸ hz)
  have hout : ∀ {x y r : ℝ}, x ∈ Ioo A R → r ∉ Icc A R → rad x y r = r := by
    intro x y r hx hr
    simp only [mem_Icc, not_and_or, not_le] at hr
    simp only [rad]
    rw [shiftProfile_of_notMem (hI hx) (hr.imp (fun h => by linarith) fun h => by linarith)]
    ring
  have hin : ∀ {x y r : ℝ}, x ∈ Ioo A R → y ∈ Ioo A R → r ∈ Icc A R → rad x y r ∈ Icc A R := by
    intro x y r hx hy hr
    obtain ⟨h1, h2⟩ := shiftProfile_mem (hI hx) (hI hy) (s := r - A)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    constructor <;> simp only [rad] <;> linarith
  have hpos : ∀ {x y r : ℝ}, x ∈ Ioo A R → y ∈ Ioo A R → 0 < r → 0 < rad x y r := by
    intro x y r hx hy hr
    by_cases h : r ∈ Icc A R
    · exact hA.trans_le (hin hx hy h).1
    · rwa [hout hx h]
  have hnorm : ∀ {p q : Circle → ℝ}, (∀ w, p w ∈ Ioo A R) → (∀ w, q w ∈ Ioo A R) → ∀ z ∈ domain,
      ‖G p q z - c‖ = rad (p (dir (z - c))) (q (dir (z - c))) ‖z - c‖ ∧
        dir (G p q z - c) = dir (z - c) := by
    intro p q hp hq z hz
    have hn := norm_pos_iff.2 (hne z hz)
    have h : G p q z - c = ((rad (p (dir (z - c))) (q (dir (z - c))) ‖z - c‖ : ℝ) : ℂ) *
        (dir (z - c) : ℂ) := by
      simp only [G, add_sub_cancel_left]
      conv_lhs => arg 2; rw [← Jordan.norm_mul_dir (hne z hz)]
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn.ne']
    have hr := hpos (hp (dir (z - c))) (hq (dir (z - c))) hn
    rw [h]
    exact ⟨Jordan.norm_ofReal_mul_circle hr.le _, Jordan.dir_ofReal_mul hr _⟩
  have hid : ∀ {p q : Circle → ℝ}, (∀ w, p w ∈ Ioo A R) → ∀ z ∈ domain, ‖z - c‖ ∉ Icc A R →
      G p q z = z := fun {p q} hp z hz h => by
    simp [G, hout (hp _) h, norm_ne_zero_iff.2 (hne z hz)]
  have hmem : ∀ {p q : Circle → ℝ}, (∀ w, p w ∈ Ioo A R) → (∀ w, q w ∈ Ioo A R) →
      ∀ z ∈ domain, G p q z ∈ domain := fun {p q} hp hq z hz => by
    by_cases h : ‖z - c‖ ∈ Icc A R
    · exact hann _ ((hnorm hp hq z hz).1 ▸ hin (hp _) (hq _) h)
    · rwa [hid hp z hz h]
  have hinv : ∀ {p q : Circle → ℝ}, (∀ w, p w ∈ Ioo A R) → (∀ w, q w ∈ Ioo A R) →
      ∀ z ∈ domain, G q p (G p q z) = z := by
    intro p q hp hq z hz
    obtain ⟨h1, h2⟩ := hnorm hp hq z hz
    obtain ⟨h3, h4⟩ := hnorm hq hp _ (hmem hp hq z hz)
    rw [h1, h2] at h3
    simp only [rad, add_sub_cancel_left, shiftProfile_shiftProfile (hI (hp _)) (hI (hq _)),
      add_sub_cancel] at h3
    have e := Jordan.norm_mul_dir (hne _ (hmem hq hp _ (hmem hp hq z hz)))
    rw [h3, h4, h2, Jordan.norm_mul_dir (hne z hz)] at e
    exact sub_left_injective e.symm
  let P : I → Circle → ℝ := fun t w => (1 - (t : ℝ)) * p w + (t : ℝ) * q
  have hP : ∀ t w, P t w ∈ Ioo A R := fun t w =>
    (convex_Ioo A R) (hp w) hq (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  set K : Set ℂ := {z | ‖z - c‖ ∈ Icc A R} with hKdef
  have hK : IsCompact K := (isCompact_closedBall c R).of_isClosed_subset
    (isClosed_Icc.preimage (by fun_prop)) fun z hz => mem_closedBall_iff_norm.2 hz.2
  obtain ⟨k, hk, hkp, hko⟩ := B.exists_isotopic_of_family
    (F := fun t x => (x.1, G p (P t) x.2)) (by
      rintro ⟨t, φ, z⟩ ⟨-, -, hz⟩
      refine ContinuousAt.continuousWithinAt ?_
      have hd : ContinuousAt (fun x : I × ℝ × ℂ => dir (x.2.2 - c)) (t, φ, z) :=
        ContinuousAt.comp (g := dir)
          (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds (hne z hz)))
          (by fun_prop)
      have hpd : ContinuousAt (fun x : I × ℝ × ℂ => p (dir (x.2.2 - c))) (t, φ, z) :=
        hpc.continuousAt.comp hd
      have hn : ContinuousAt (fun x : I × ℝ × ℂ => ‖x.2.2 - c‖) (t, φ, z) := by fun_prop
      have ht : ContinuousAt (fun x : I × ℝ × ℂ => (x.1 : ℝ)) (t, φ, z) := by fun_prop
      have hs : ContinuousAt (fun x : I × ℝ × ℂ => rad (p (dir (x.2.2 - c)))
          (P x.1 (dir (x.2.2 - c))) ‖x.2.2 - c‖) (t, φ, z) := by
        refine continuousAt_const.add ((hn.sub continuousAt_const).add
          ((((((continuousAt_const.sub ht).mul hpd).add (ht.mul continuousAt_const)).sub
            continuousAt_const).sub (hpd.sub continuousAt_const)).mul (continuousAt_const.max ?_)))
        exact ((hn.sub continuousAt_const).div (hpd.sub continuousAt_const) (hI (hp _)).1.ne').min
          ((continuousAt_const.sub (hn.sub continuousAt_const)).div
            (continuousAt_const.sub (hpd.sub continuousAt_const)) (sub_pos.2 (hI (hp _)).2).ne')
      exact (continuousAt_fst.comp continuousAt_snd).prodMk (continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt.comp (hs.div hn
          (norm_ne_zero_iff.2 (hne z hz)))).mul (by fun_prop))))
    (fun t => BijOn.mk (fun x hx => ⟨mem_univ _, hmem hp (hP t) _ hx.2⟩)
      (fun x hx y hy h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine Prod.ext h1 ?_
        rw [← hinv hp (hP t) _ hx.2, ← hinv hp (hP t) _ hy.2]
        exact congrArg _ h2)
      fun x hx => ⟨(x.1, G (P t) p x.2), ⟨mem_univ _, hmem (hP t) hp _ hx.2⟩,
        Prod.ext rfl (hinv (hP t) hp _ hx.2)⟩)
    (fun t φ z _ n => rfl)
    (fun φ z hz => by
      simp [G, P, rad, shiftProfile_self, norm_ne_zero_iff.2 (hne z hz)])
    hK (fun z hz => hann z hz) fun t φ z hz hzK => by simp [hid hp z hz hzK]
  refine ⟨k, hk, fun i t => hko _ ?_, fun φ z hz => ?_⟩
  · rintro ⟨⟨φ, z⟩, ⟨-, hz⟩, he⟩
    exact B.torus_zero_ne i t φ z (hann z hz) he.symm
  have hn := norm_pos_iff.2 (hne z hz)
  obtain ⟨h1, -⟩ := hnorm hp (hP 1) z hz
  have hP1 : P 1 (dir (z - c)) = q := by simp [P]
  rw [hP1] at h1
  refine ⟨G p (P 1) z, hmem hp (hP 1) z hz, hkp φ z hz, hid hp z hz,
    fun h => h1 ▸ hin (hp _) hq h,
    ⟨rad (p (dir (z - c))) q ‖z - c‖ / ‖z - c‖, div_pos (hpos (hp _) hq hn) hn, by
      simp [G, hP1]⟩, ?_, ?_⟩
  · rw [h1, ← not_lt, ← not_lt (a := ‖z - c‖), not_iff_not]
    simp only [rad]
    rw [← sub_lt_sub_iff_right A, add_sub_cancel_left, shiftProfile_lt_iff (hI (hp _)) (hI hq),
      sub_lt_sub_iff_right]
  · rw [h1]
    simp only [rad]
    rw [← sub_le_sub_iff_right A, add_sub_cancel_left, shiftProfile_le_iff (hI (hp _)) (hI hq),
      sub_le_sub_iff_right]

/-- **The round stage.** An isotopy along rays carries the ovals to circles about the ends. -/
theorem exists_stage_round {u : ℝ} (hu : u ≤ -4) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0)) ∧
      ∀ φ, ∀ z ∈ domain, ∃ z' ∈ domain, k (B.pants (φ, z)) = B.pants (φ, z') ∧
        (5 / 2 ≤ ovalLog z ↔ outerRadius u ≤ ‖z'‖) ∧
        (ovalLog z = 5 / 2 ↔ ‖z'‖ = outerRadius u) ∧
        (ovalLog z ≤ -(5 / 2) ↔
          ‖z'‖ ≤ innerRadius u ∨ ‖z' - Sweep.hole‖ ≤ innerRadius u) ∧
        (ovalLog z = -(5 / 2) ↔
          ‖z'‖ = innerRadius u ∨ ‖z' - Sweep.hole‖ = innerRadius u) ∧
        (5 / 2 ≤ ovalLog z → ∃ μ : ℝ, 0 < μ ∧ z' = (μ : ℂ) * z) ∧
        ((0 ≤ z.im ↔ 0 ≤ z'.im) ∧ (z.im ≤ 0 ↔ z'.im ≤ 0)) ∧
        (z.im = 0 → (z.re < 0 ↔ z'.re < 0) ∧ (3 / 4 < z.re ↔ 3 / 4 < z'.re) ∧
          (z.re ≤ 3 / 8 ↔ z'.re ≤ 3 / 8)) := by
  obtain ⟨l, hlc, hl, hlev⟩ := exists_ovalRadius
  obtain ⟨m, hmc, hm, hlow⟩ := exists_holeRadius
  obtain ⟨hρ0, -⟩ := innerRadius_mem u
  obtain ⟨-, hR4⟩ := outerRadius_mem u
  set Q := outerRadius u with hQ
  set ρ := innerRadius u with hρ
  have hρ80 : ρ < 1 / 80 := by
    have h1 : ρ ≤ innerRadius (-4) := strictMono_innerRadius.monotone hu
    have h2 := eight_mul_innerRadius_sq (-4)
    have he : Real.exp (-4) < 1 / 40 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
        show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
    have h3 : Real.exp (-4) ^ 2 / (1 + Real.exp (-4) ^ 2) ≤ Real.exp (-4) ^ 2 :=
      div_le_self (sq_nonneg _) (by nlinarith)
    have h4 : Real.exp (-4) ^ 2 ≤ (1 / 40) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le he.le 2
    nlinarith [(innerRadius_mem (-4)).1]
  have hQ2 : 2 ≤ Q := outerRadius_zero ▸ strictAnti_outerRadius.antitone (hu.trans (by norm_num))
  have hdom : ∀ z : ℂ, z ≠ 0 → z ≠ Sweep.hole → ‖z‖ < 4 → z ∈ domain := fun z h0 h1 h4 =>
    ⟨mem_ball_zero_iff.2 h4, fun h => h.elim h0 h1⟩
  -- the three stages
  obtain ⟨k₁, hk₁, hf₁, hs₁⟩ := B.exists_isotopic_radial (c := 0) (fun h => h.2 (Or.inl rfl))
    (A := 7 / 8) (R := (Q + 4) / 2) (q := Q) (by norm_num)
    (fun z hz => by
      rw [sub_zero] at hz
      exact hdom z (norm_pos_iff.1 (by linarith [hz.1]))
        (fun h => by rw [h, Sweep.norm_hole] at hz; linarith [hz.1]) (by linarith [hz.2]))
    hlc (fun w => ⟨(hl w).1, by linarith [(hl w).2]⟩) ⟨by linarith, by linarith⟩
  obtain ⟨k₂, hk₂, hf₂, hs₂⟩ := B.exists_isotopic_radial (c := 0) (fun h => h.2 (Or.inl rfl))
    (A := ρ / 2) (R := 3 / 64) (q := ρ) (half_pos hρ0)
    (fun z hz => by
      rw [sub_zero] at hz
      exact hdom z (norm_pos_iff.1 (by linarith [hz.1]))
        (fun h => by rw [h, Sweep.norm_hole] at hz; linarith [hz.2]) (by linarith [hz.2]))
    hmc (fun w => ⟨by linarith [(hm w).1], by linarith [(hm w).2]⟩) ⟨by linarith, by linarith⟩
  have hnegc : Continuous fun w : Circle => m (dir (-(w : ℂ))) :=
    hmc.comp (Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun w => by simp)
  obtain ⟨k₃, hk₃, hf₃, hs₃⟩ := B.exists_isotopic_radial (c := Sweep.hole)
    (fun h => h.2 (Or.inr rfl)) (A := ρ / 2) (R := 3 / 64) (q := ρ) (half_pos hρ0)
    (fun z hz => by
      refine hdom z (fun h => ?_) (fun h => ?_) ?_
      · rw [h, zero_sub, norm_neg, Sweep.norm_hole] at hz
        linarith [hz.2]
      · rw [h, sub_self, norm_zero] at hz
        linarith [hz.1]
      · have := norm_sub_norm_le z Sweep.hole
        rw [Sweep.norm_hole] at this
        linarith [hz.2])
    hnegc (fun w => ⟨by linarith [(hm (dir (-(w : ℂ)))).1], by linarith [(hm (dir (-(w : ℂ)))).2]⟩)
    ⟨by linarith, by linarith⟩
  refine ⟨k₃ * k₂ * k₁, (hk₃.mul_one hk₂).mul_one hk₁, fun i t => ?_, fun φ z hz => ?_⟩
  · show k₃ (k₂ (k₁ _)) = _
    rw [hf₁, hf₂, hf₃]
  obtain ⟨z₁, hz₁, e₁, fix₁, in₁, ⟨μ₁, hμ₁, hz₁e⟩, ge₁, le₁⟩ := hs₁ φ z hz
  obtain ⟨z₂, hz₂, e₂, fix₂, in₂, ⟨μ₂, hμ₂, hz₂e⟩, ge₂, le₂⟩ := hs₂ φ z₁ hz₁
  obtain ⟨z₃, hz₃, e₃, fix₃, in₃, ⟨μ₃, hμ₃, hz₃e⟩, ge₃, le₃⟩ := hs₃ φ z₂ hz₂
  refine ⟨z₃, hz₃, ?_, ?_⟩
  · show k₃ (k₂ (k₁ _)) = _
    rw [e₁, e₂, e₃]
  simp only [sub_zero] at fix₁ in₁ hz₁e ge₁ le₁ fix₂ in₂ hz₂e ge₂ le₂
  have himz : (0 ≤ z.im ↔ 0 ≤ z₃.im) ∧ (z.im ≤ 0 ↔ z₃.im ≤ 0) := by
    have h₃ : z₃.im = μ₃ * z₂.im := by simpa [Sweep.hole] using congrArg Complex.im hz₃e
    rw [h₃, hz₂e, hz₁e, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← mul_assoc, ← mul_assoc]
    have hp := mul_pos (mul_pos hμ₃ hμ₂) hμ₁
    exact ⟨(mul_nonneg_iff_of_pos_left hp).symm, ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
  obtain ⟨L1, L2⟩ := hlev z hz
  obtain ⟨M1, M2⟩ := hlow z hz
  obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hz
  have htri := Sweep.three_quarters_le z
  have hre : ∀ x : ℂ, x.im = 0 → ‖x‖ = |x.re| := fun x hx =>
    ((Complex.abs_re_eq_norm).2 hx).symm
  have hmulre : ∀ (μ : ℝ) (x : ℂ), x.im = 0 →
      ((μ : ℂ) * x).im = 0 ∧ ((μ : ℂ) * x).re = μ * x.re :=
    fun μ x hx => ⟨by simp [hx], Complex.re_ofReal_mul μ x⟩
  rcases le_or_gt (7 / 8) ‖z‖ with ha | ha
  · -- beyond both holes
    have hz₁n : 7 / 8 ≤ ‖z₁‖ := by
      by_cases h : ‖z‖ ∈ Icc (7 / 8) ((Q + 4) / 2)
      · exact (in₁ h).1
      · rwa [fix₁ h]
    obtain rfl : z₂ = z₁ := fix₂ fun h => by linarith [h.2]
    have hh : 1 / 8 ≤ ‖z₂ - Sweep.hole‖ := by
      have := norm_sub_norm_le z₂ Sweep.hole
      rw [Sweep.norm_hole] at this
      linarith
    obtain rfl : z₃ = z₂ := fix₃ fun h => by linarith [h.2]
    have hA : 5 / 2 ≤ ovalLog z ↔ Q ≤ ‖z₃‖ :=
      L1.trans (Iff.trans ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le (hl _).1 h, h⟩⟩ ge₁.symm)
    have hB : ovalLog z = 5 / 2 ↔ ‖z₃‖ = Q := by
      rw [L2, le_antisymm_iff, le_antisymm_iff (a := ‖z₃‖), ge₁, le₁]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨lt_of_lt_of_le (hl _).1 h.2, h.2, h.1⟩⟩
    have hh' : 1 / 8 ≤ ‖z - Sweep.hole‖ := by
      have := norm_sub_norm_le z Sweep.hole
      rw [Sweep.norm_hole] at this
      linarith
    refine ⟨hA, hB, ?_, ?_, fun _ => ⟨μ₁, hμ₁, hz₁e⟩, himz, fun him => ?_⟩
    · exact iff_of_false (fun h => (M1.1 h).elim (fun h => by linarith [h.1])
        fun h => by linarith [h.1]) fun h => h.elim (fun h => by linarith) fun h => by linarith
    · exact iff_of_false (fun h => (M2.1 h).elim (fun h => by linarith [h.1])
        fun h => by linarith [h.1]) fun h => h.elim (fun h => by linarith) fun h => by linarith
    · obtain ⟨i1, r1⟩ := hmulre μ₁ z him
      rw [← hz₁e] at i1 r1
      rw [hre z him] at ha
      rw [hre z₃ i1] at hz₁n
      rcases lt_or_ge z.re 0 with hs | hs
      · have : z₃.re < 0 := r1 ▸ mul_neg_of_pos_of_neg hμ₁ hs
        exact ⟨iff_of_true hs this, iff_of_false (by linarith) (by linarith),
          iff_of_true (by linarith) (by linarith)⟩
      · have h' : 0 ≤ z₃.re := r1 ▸ mul_nonneg hμ₁.le hs
        rw [abs_of_nonneg hs] at ha
        rw [abs_of_nonneg h'] at hz₁n
        exact ⟨iff_of_false hs.not_gt h'.not_gt, iff_of_true (by linarith) (by linarith),
          iff_of_false (by linarith) (by linarith)⟩
  obtain rfl : z₁ = z := fix₁ fun h => ha.not_ge h.1
  have hnoL : ¬5 / 2 ≤ ovalLog z₁ := fun h => by linarith [(L1.1 h).1]
  suffices H : ‖z₃‖ < Q ∧ (ovalLog z₁ ≤ -(5 / 2) ↔ ‖z₃‖ ≤ ρ ∨ ‖z₃ - Sweep.hole‖ ≤ ρ) ∧
      (ovalLog z₁ = -(5 / 2) ↔ ‖z₃‖ = ρ ∨ ‖z₃ - Sweep.hole‖ = ρ) ∧
      (z₁.im = 0 → (z₁.re < 0 ↔ z₃.re < 0) ∧ (3 / 4 < z₁.re ↔ 3 / 4 < z₃.re) ∧
        (z₁.re ≤ 3 / 8 ↔ z₃.re ≤ 3 / 8)) from
    ⟨iff_of_false hnoL H.1.not_ge, iff_of_false (fun h => hnoL h.ge) H.1.ne, H.2.1, H.2.2.1,
      fun h => absurd h hnoL, himz, H.2.2.2⟩
  rcases le_or_gt ‖z₁‖ (3 / 64) with hb | hb
  · -- at the first hole
    have hz₂n : ‖z₂‖ ≤ 3 / 64 := by
      by_cases h : ‖z₁‖ ∈ Icc (ρ / 2) (3 / 64)
      · exact (in₂ h).2
      · rwa [fix₂ h]
    have hh := Sweep.three_quarters_le z₂
    obtain rfl : z₃ = z₂ := fix₃ fun h => by linarith [h.2]
    have hlt : ‖z₁‖ ≤ m (dir z₁) → ‖z₁‖ < 3 / 64 := fun h => by linarith [(hm (dir z₁)).2]
    refine ⟨by linarith, ?_, ?_, fun him => ?_⟩
    · rw [M1, le₂]
      exact ⟨fun h => h.elim (fun h => Or.inl h.2) fun h => by linarith [h.1],
        fun h => h.elim (fun h => Or.inl ⟨hlt h, h⟩) fun h => by linarith⟩
    · rw [M2, le_antisymm_iff (a := ‖z₁‖), le_antisymm_iff (a := ‖z₃‖), ge₂, le₂]
      exact ⟨fun h => h.elim (fun h => Or.inl h.2) fun h => by linarith [h.1],
        fun h => h.elim (fun h => Or.inl ⟨hlt h.1, h⟩) fun h => by linarith⟩
    · obtain ⟨i2, r2⟩ := hmulre μ₂ z₁ him
      rw [← hz₂e] at i2 r2
      have b1 := (abs_le.1 (Complex.abs_re_le_norm z₁)).2
      have b2 := (abs_le.1 (Complex.abs_re_le_norm z₃)).2
      refine ⟨?_, iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
      rw [r2]
      exact ⟨mul_neg_of_pos_of_neg hμ₂, fun h => by nlinarith⟩
  obtain rfl : z₂ = z₁ := fix₂ fun h => hb.not_ge h.2
  have hdir : dir (-(dir (z₂ - Sweep.hole) : ℂ)) = dir (Sweep.hole - z₂) := by
    set w : Circle := dir (z₂ - Sweep.hole) with hw
    have hw0 : -(w : ℂ) ≠ 0 := neg_ne_zero.2 (Circle.coe_ne_zero w)
    rw [← Jordan.dir_ofReal_mul h1 (dir (-(w : ℂ)))]
    congr 1
    rw [Jordan.coe_dir hw0, norm_neg, Circle.norm_coe, Complex.ofReal_one, div_one, mul_neg,
      hw, Jordan.norm_mul_dir (norm_pos_iff.1 h1), neg_sub]
  rw [hdir] at le₃ ge₃
  rcases le_or_gt ‖z₂ - Sweep.hole‖ (3 / 64) with hcc | hcc
  · -- at the second hole
    have hz₃n : ‖z₃ - Sweep.hole‖ ≤ 3 / 64 := by
      by_cases h : ‖z₂ - Sweep.hole‖ ∈ Icc (ρ / 2) (3 / 64)
      · exact (in₃ h).2
      · rwa [fix₃ h]
    have hh := Sweep.three_quarters_le z₃
    have hup : ‖z₃‖ ≤ 3 / 4 + 3 / 64 := by
      have := norm_sub_norm_le z₃ Sweep.hole
      rw [Sweep.norm_hole] at this
      linarith
    have hlt : ‖z₂ - Sweep.hole‖ ≤ m (dir (Sweep.hole - z₂)) → ‖z₂ - Sweep.hole‖ < 3 / 64 :=
      fun h => by linarith [(hm (dir (Sweep.hole - z₂))).2]
    refine ⟨by linarith, ?_, ?_, fun him => ?_⟩
    · rw [M1, le₃]
      exact ⟨fun h => h.elim (fun h => by linarith [h.1]) fun h => Or.inr h.2,
        fun h => h.elim (fun h => by linarith) fun h => Or.inr ⟨hlt h, h⟩⟩
    · rw [M2, le_antisymm_iff (a := ‖z₂ - Sweep.hole‖),
        le_antisymm_iff (a := ‖z₃ - Sweep.hole‖), ge₃, le₃]
      exact ⟨fun h => h.elim (fun h => by linarith [h.1]) fun h => Or.inr h.2,
        fun h => h.elim (fun h => by linarith) fun h => Or.inr ⟨hlt h.1, h⟩⟩
    · have hz3 : z₃ = (μ₃ : ℂ) * (z₂ - Sweep.hole) + Sweep.hole := by rw [← hz₃e, sub_add_cancel]
      have i3 : z₃.im = 0 := by rw [hz3]; simp [him, Sweep.hole]
      have r3 : z₃.re - 3 / 4 = μ₃ * (z₂.re - 3 / 4) := by rw [hz3]; simp [Sweep.hole]
      have b2 := abs_le.1 (Complex.abs_re_le_norm (z₂ - Sweep.hole))
      have b3 := abs_le.1 (Complex.abs_re_le_norm (z₃ - Sweep.hole))
      simp only [Complex.sub_re, Sweep.hole, Complex.ofReal_re] at b2 b3 hcc hz₃n
      refine ⟨iff_of_false (by linarith) (by linarith), ⟨fun h => ?_, fun h => ?_⟩,
        iff_of_false (by linarith) (by linarith)⟩
      · linarith [mul_pos hμ₃ (sub_pos.2 h)]
      · by_contra hh'
        nlinarith [mul_nonneg hμ₃.le (sub_nonneg.2 (not_lt.1 hh'))]
  obtain rfl : z₃ = z₂ := fix₃ fun h => hcc.not_ge h.2
  refine ⟨by linarith, ?_, ?_, fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
  · exact iff_of_false (fun h => (M1.1 h).elim (fun h => by linarith [h.1])
      fun h => by linarith [h.1]) fun h => h.elim (fun h => by linarith) fun h => by linarith
  · exact iff_of_false (fun h => (M2.1 h).elim (fun h => by linarith [h.1])
      fun h => by linarith [h.1]) fun h => h.elim (fun h => by linarith) fun h => by linarith

end Manifold3.SeifertBlocks

end
