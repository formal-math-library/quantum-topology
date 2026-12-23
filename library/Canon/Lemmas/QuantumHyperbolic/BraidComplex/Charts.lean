/-
Charts of the faces of a closed braid diagram on the 2-sphere.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Columns
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Slots
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Strips
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The faces of the diagram as discs

A face between two neighbouring slots runs from a crossing of the two to their next crossing; the
two other faces are around the points `± e₃`.  Each is the image of the unit disc, one-to-one
inside, and the insides are disjoint.

## Main definitions

* `QuantumHyperbolic.BraidComplex.diagramPoint`: a point of the equator from time and colatitude.
* `QuantumHyperbolic.BraidComplex.chart`: the disc of a face.

## Main results

* `QuantumHyperbolic.BraidComplex.continuousOn_chart`: a chart is continuous.
* `QuantumHyperbolic.BraidComplex.chart_eq_of_norm_lt`: the insides of the faces are disjoint.
* `QuantumHyperbolic.BraidComplex.exists_chart_eq`: the faces cover the equator.
-/

noncomputable section

open Metric Set Real Filter
open scoped Topology

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The faces of the diagram: the face after each crossing, between its slots, and the outer and
inner ones. -/
abbrev DFace : Type := Fin w.length ⊕ Bool

/-- The point of the equator at a time and a colatitude. -/
def diagramPoint (τ c : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  suspensionPoint (timeAngle w τ) c 0

/-- The time in a face between slots. -/
def stripTime (c : Fin w.length) (X : ℝ) : ℝ := c.val + 1 / 2 + (X + 1) / 2 * stripLength w c

/-- The colatitude in a face between slots. -/
def stripColat (c : Fin w.length) (v : ℂ) : ℝ :=
  let hi := slotColat w (gen w c) (stripTime w c v.re)
  let lo := slotColat w (gen w c + 1) (stripTime w c v.re)
  (hi + lo) / 2 + v.im / √(1 - v.re ^ 2) * ((hi - lo) / 2)

/-- The sign of the centre of a face around an axis point. -/
def polarSign (b : Bool) : ℝ := bif b then -1 else 1

/-- The slot next to a face around an axis point. -/
def polarSlot (b : Bool) : ℕ := bif b then n - 1 else 0

/-- The time of a direction. -/
def polarTime (v : ℂ) : ℝ := w.length * v.arg / (2 * π)

/-- The colatitude in a face around an axis point. -/
def polarColat (b : Bool) (v : ℂ) : ℝ :=
  polarSign b * (1 - ‖v‖ * (1 - polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w v)))

/-- The disc of a face. -/
def chart : DFace w → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  | .inl c => fun v => diagramPoint w (stripTime w c v.re) (stripColat w c v)
  | .inr b => fun v => diagramPoint w (polarTime w v) (polarColat w b v)

variable {w}

/-- The equator is where `x₂ = 0`. -/
theorem diagramPoint_apply_two (τ c : ℝ) : (diagramPoint w τ c).1 2 = 0 := by
  simp [diagramPoint, suspensionPoint, suspensionVec]

/-- A chart goes to the equator. -/
theorem chart_apply_two (F : DFace w) (v : ℂ) : (chart w F v).1 2 = 0 := by
  cases F <;> exact diagramPoint_apply_two _ _

/-- **Equal points of the equator.** -/
theorem diagramPoint_eq_iff (hw : 0 < w.length) {τ τ' c c' : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) :
    diagramPoint w τ c = diagramPoint w τ' c' ↔
      c = c' ∧ (|c| = 1 ∨ ∃ j : ℤ, τ = τ' + j * w.length) := by
  obtain ⟨a, b⟩ := abs_le.1 hc
  obtain ⟨a', b'⟩ := abs_le.1 hc'
  constructor
  · intro h
    have h' := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1) h
    simp only [diagramPoint, suspensionPoint, min_eq_left b, min_eq_left b', max_eq_right a,
      max_eq_right a'] at h'
    have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h'
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h'
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h'
    simp [suspensionVec] at e3 e0 e1
    subst e3
    refine ⟨rfl, or_iff_not_imp_left.2 fun h1 => ?_⟩
    have hp : √(1 - c ^ 2) ≠ 0 := (sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one c).2
      (lt_of_le_of_ne hc h1)))).ne'
    replace e0 := mul_left_cancel₀ hp e0
    replace e1 := mul_left_cancel₀ hp e1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e0 e1)
    refine ⟨k, ?_⟩
    have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    unfold timeAngle at hk
    field_simp at hk
    nlinarith [pi_pos]
  · rintro ⟨rfl, h | ⟨j, rfl⟩⟩
    · refine Subtype.ext ?_
      simp [diagramPoint, suspensionPoint, suspensionVec, min_eq_left b, max_eq_right a,
        ← sq_abs c, h]
    · exact suspensionPoint_timeAngle_add _ _ _ _

/-- A point of the equator moves continuously. -/
theorem continuous_diagramPoint : Continuous fun p : ℝ × ℝ => diagramPoint w p.1 p.2 := by
  have hf : Continuous fun p : ℝ × ℝ => (timeAngle w p.1, p.2, (0 : ℝ)) := by
    unfold timeAngle; fun_prop
  exact Continuous.comp (g := fun x : ℝ × ℝ × ℝ => suspensionPoint x.1 x.2.1 x.2.2)
    continuous_suspensionPoint hf

/-- A slot is strictly inside the band. -/
theorem abs_slotColat_lt_one {m : ℕ} (hm : m < n) (τ : ℝ) : |slotColat w m τ| < 1 :=
  abs_colat_lt_one (lt_of_lt_of_le (by norm_num) (slotRadius_pos hm τ)) _

/-- Neighbouring slots meet only at their crossings. -/
theorem exists_crossing_of_eq {m : ℕ} (hm : m + 1 < n) {τ : ℝ}
    (h : slotColat w m τ ≤ slotColat w (m + 1) τ) :
    ∃ c : Fin w.length, gen w c = m ∧ ∃ k : ℤ, τ = c.val + 1 / 2 + k * w.length := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  exact (slotColat_succ_lt hm fun c hc k e => hne c hc k (by linarith)).not_ge h

/-- The slots are in order, also at crossings. -/
theorem slotColat_le {m m' : ℕ} (h : m ≤ m') (hm : m' < n) (τ : ℝ) :
    slotColat w m' τ ≤ slotColat w m τ := by
  induction h with
  | refl => rfl
  | @step k hk ih =>
    refine le_trans ?_ (ih (by omega))
    by_cases hx : slotColat w k τ ≤ slotColat w (k + 1) τ
    · obtain ⟨c, rfl, j, rfl⟩ := exists_crossing_of_eq hm hx
      exact (slotColat_crossing c j).le
    · exact (not_le.1 hx).le

/-- Inside a face between slots its two slots are apart. -/
theorem strip_lt (c : Fin w.length) {u : ℝ} (h0 : 0 < u) (h1 : u < stripLength w c) :
    slotColat w (gen w c + 1) (c.val + 1 / 2 + u) < slotColat w (gen w c) (c.val + 1 / 2 + u) := by
  by_contra h
  obtain ⟨c', hc', k, hk⟩ := exists_crossing_of_eq (gen_succ_lt c) (not_lt.1 h)
  obtain ⟨-, h'⟩ := (isGap_strip w rfl).unique (isGap_strip w hc') h0 h1 (u' := 0) le_rfl
    (by positivity) k (by linarith)
  linarith

/-- At the two crossings of a face its two slots meet. -/
theorem strip_eq (c : Fin w.length) {u : ℝ} (h : u = 0 ∨ u = stripLength w c) :
    slotColat w (gen w c + 1) (c.val + 1 / 2 + u) = slotColat w (gen w c) (c.val + 1 / 2 + u) := by
  rcases h with rfl | rfl
  · simpa using slotColat_crossing c 0
  · obtain ⟨j, hj⟩ := later_time (w := w) c (stripLength w c)
    have hg : gen w (later w c (stripLength w c)) = gen w c := (isGap_strip w rfl).mark_end
    have := slotColat_crossing (later w c (stripLength w c)) j
    rw [hg, hj] at this
    convert this using 2 <;> ring

/-- The time in a face is in its gap. -/
theorem stripTime_eq (c : Fin w.length) {X : ℝ} (hX : |X| ≤ 1) :
    0 ≤ (X + 1) / 2 * stripLength w c ∧ (X + 1) / 2 * stripLength w c ≤ stripLength w c := by
  obtain ⟨a, b⟩ := abs_le.1 hX
  constructor <;> nlinarith [(Nat.cast_nonneg (stripLength w c) : (0 : ℝ) ≤ stripLength w c)]

/-- The disc coordinate of the colatitude is at most one. -/
theorem abs_im_div_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) : |v.im / √(1 - v.re ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_one_of_le₀ (le_sqrt_of_sq_le ?_) (sqrt_nonneg _)
  rw [sq_abs]
  have : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  nlinarith

/-- Inside the disc it is less than one. -/
theorem abs_im_div_lt_one {v : ℂ} (hv : ‖v‖ < 1) :
    |v.re| < 1 ∧ |v.im / √(1 - v.re ^ 2)| < 1 := by
  have h : ‖v‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg v) hv two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  refine ⟨(Complex.abs_re_le_norm v).trans_lt hv, ?_⟩
  rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_lt_one (sqrt_pos.2 (by nlinarith))]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith)

/-- The colatitude of a face is between those of its slots. -/
theorem stripColat_mem (c : Fin w.length) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    stripColat w c v ∈ Icc (slotColat w (gen w c + 1) (stripTime w c v.re))
      (slotColat w (gen w c) (stripTime w c v.re)) := by
  have h := slotColat_le (w := w) (Nat.le_succ (gen w c)) (gen_succ_lt c) (stripTime w c v.re)
  obtain ⟨a, b⟩ := abs_le.1 (abs_im_div_le_one hv)
  simp only [stripColat]
  constructor <;> nlinarith

/-- Inside the disc the colatitude is strictly between. -/
theorem stripColat_mem_Ioo (c : Fin w.length) {v : ℂ} (hv : ‖v‖ < 1) :
    stripColat w c v ∈ Ioo (slotColat w (gen w c + 1) (stripTime w c v.re))
      (slotColat w (gen w c) (stripTime w c v.re)) := by
  obtain ⟨hr, hy⟩ := abs_im_div_lt_one hv
  obtain ⟨a, b⟩ := abs_lt.1 hr
  obtain ⟨a', b'⟩ := abs_lt.1 hy
  have hD : (1 : ℝ) ≤ stripLength w c := by exact_mod_cast (isGap_strip (m := gen w c) w rfl).pos
  have h : slotColat w (gen w c + 1) (stripTime w c v.re) <
      slotColat w (gen w c) (stripTime w c v.re) :=
    strip_lt c (by nlinarith) (by nlinarith)
  simp only [stripColat]
  constructor <;> nlinarith

/-- The colatitude of a face around an axis point is beyond its slot. -/
theorem polarColat_mem (hn : 0 < n) (b : Bool) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w v) ≤ polarSign b * polarColat w b v ∧
      polarSign b * polarColat w b v ≤ 1 ∧
      (‖v‖ < 1 → polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w v) <
        polarSign b * polarColat w b v) := by
  have hm : polarSlot (n := n) b < n := by cases b <;> simp [polarSlot] <;> omega
  obtain ⟨a, a'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) hm (polarTime w v))
  have h0 := norm_nonneg v
  cases b <;> simp only [polarColat, polarSign, cond_true, cond_false] <;>
    refine ⟨?_, ?_, fun h => ?_⟩ <;> nlinarith

/-- Every colatitude in a chart is in `[-1, 1]`. -/
theorem abs_polarColat_le_one (hn : 0 < n) (b : Bool) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |polarColat w b v| ≤ 1 := by
  have hm : polarSlot (n := n) b < n := by cases b <;> simp [polarSlot] <;> omega
  obtain ⟨a, a'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) hm (polarTime w v))
  obtain ⟨h1, h2, -⟩ := polarColat_mem (w := w) hn b hv
  rw [abs_le]
  cases b <;> simp only [polarSign, cond_true, cond_false] at h1 h2 <;> constructor <;> linarith

/-- Every colatitude in a chart is in the band. -/
theorem abs_stripColat_lt_one (c : Fin w.length) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |stripColat w c v| < 1 := by
  obtain ⟨h1, h2⟩ := stripColat_mem c hv
  have := gen_succ_lt c
  exact abs_lt.2 ⟨(abs_lt.1 (abs_slotColat_lt_one (gen_succ_lt c) _)).1.trans_le h1,
    h2.trans_lt (abs_lt.1 (abs_slotColat_lt_one (by omega) _)).2⟩

/-- Each face around an axis point is on its side of all slots. -/
theorem polarColat_beyond (b : Bool) {m : ℕ} (hm : m < n) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    polarSign b * slotColat w m (polarTime w v) ≤ polarSign b * polarColat w b v ∧
      (‖v‖ < 1 → polarSign b * slotColat w m (polarTime w v) < polarSign b * polarColat w b v) := by
  obtain ⟨h1, -, h3⟩ := polarColat_mem (w := w) (by omega) b hv
  have h : polarSign b * slotColat w m (polarTime w v) ≤
      polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w v) := by
    cases b
    · simpa [polarSign, polarSlot] using slotColat_le (w := w) (Nat.zero_le m) hm (polarTime w v)
    · simpa [polarSign, polarSlot] using
        slotColat_le (w := w) (show m ≤ n - 1 by omega) (by omega) (polarTime w v)
  exact ⟨h.trans h1, fun hv' => h.trans_lt (h3 hv')⟩

/-- Colatitudes at times that differ by turns. -/
theorem slotColat_of_time_eq {τ τ' : ℝ} {j : ℤ} (h : τ = τ' + j * w.length) (m : ℕ) :
    slotColat w m τ = slotColat w m τ' := by rw [h, slotColat_add_length]

/-- **The insides of the faces are disjoint**, and a chart is one-to-one inside. -/
theorem chart_eq_of_norm_lt (hn : 0 < n) (hw : 0 < w.length) {F F' : DFace w} {v v' : ℂ}
    (hv : ‖v‖ < 1) (hv' : ‖v'‖ ≤ 1) (h : chart w F v = chart w F' v') : F = F' ∧ v = v' := by
  rcases F with c | b <;> rcases F' with c' | b'
  · obtain ⟨hc, hj⟩ := (diagramPoint_eq_iff hw (abs_stripColat_lt_one c hv.le).le
      (abs_stripColat_lt_one c' hv').le).1 h
    obtain ⟨j, hj⟩ := hj.resolve_left (abs_stripColat_lt_one c hv.le).ne
    obtain ⟨l1, l2⟩ := stripColat_mem_Ioo c hv
    obtain ⟨r1, r2⟩ := stripColat_mem c' hv'
    rw [slotColat_of_time_eq hj] at l1 l2
    rcases lt_trichotomy (gen w c) (gen w c') with hlt | heq | hlt
    · have := slotColat_le (w := w) (show gen w c + 1 ≤ gen w c' by omega)
        (by have := gen_succ_lt c'; omega) (stripTime w c' v'.re)
      linarith
    · obtain ⟨hr, hy⟩ := abs_im_div_lt_one hv
      obtain ⟨a, b⟩ := abs_lt.1 hr
      have hD : (1 : ℝ) ≤ stripLength w c := by
        exact_mod_cast (isGap_strip (m := gen w c) w rfl).pos
      obtain ⟨u0, u1⟩ := stripTime_eq c' ((Complex.abs_re_le_norm v').trans hv')
      obtain ⟨rfl, hu⟩ := (isGap_strip w rfl).unique (isGap_strip w heq.symm)
        (u := (v.re + 1) / 2 * stripLength w c) (by nlinarith) (by nlinarith) u0 u1 j
        (by unfold stripTime at hj; linarith)
      have hX : v.re = v'.re := by nlinarith
      refine ⟨rfl, Complex.ext hX ?_⟩
      simp only [stripColat, ← hX, add_right_inj] at hc
      have hs : stripTime w c v'.re = stripTime w c v.re := by rw [hX]
      rw [hs] at l1 l2
      exact div_left_inj' (sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hr))).ne' |>.1
        (mul_right_cancel₀ (ne_of_gt (by linarith)) hc)
    · have := slotColat_le (w := w) (show gen w c' + 1 ≤ gen w c by omega)
        (by have := gen_succ_lt c; omega) (stripTime w c' v'.re)
      linarith
  · obtain ⟨hc, hj⟩ := (diagramPoint_eq_iff hw (abs_stripColat_lt_one c hv.le).le
      (abs_polarColat_le_one hn b' hv')).1 h
    obtain ⟨j, hj⟩ := hj.resolve_left (abs_stripColat_lt_one c hv.le).ne
    obtain ⟨l1, l2⟩ := stripColat_mem_Ioo c hv
    rw [slotColat_of_time_eq hj, hc] at l1 l2
    have h0 := (polarColat_beyond (w := w) b' (show gen w c < n by
      have := gen_succ_lt c; omega) hv').1
    have h1 := (polarColat_beyond (w := w) b' (gen_succ_lt c) hv').1
    cases b' <;> simp only [polarSign, cond_true, cond_false] at h0 h1 <;> linarith
  · obtain ⟨hc, hj⟩ := (diagramPoint_eq_iff hw (abs_polarColat_le_one hn b hv.le)
      (abs_stripColat_lt_one c' hv').le).1 h
    obtain ⟨j, hj⟩ := hj.resolve_left (by rw [hc]; exact (abs_stripColat_lt_one c' hv').ne)
    obtain ⟨r1, r2⟩ := stripColat_mem c' hv'
    rw [← slotColat_of_time_eq hj, ← hc] at r1 r2
    have h0 := (polarColat_beyond (w := w) b (show gen w c' < n by
      have := gen_succ_lt c'; omega) hv.le).2 hv
    have h1 := (polarColat_beyond (w := w) b (gen_succ_lt c') hv.le).2 hv
    cases b <;> simp only [polarSign, cond_true, cond_false] at h0 h1 <;> linarith
  · obtain ⟨hc, hj⟩ := (diagramPoint_eq_iff hw (abs_polarColat_le_one hn b hv.le)
      (abs_polarColat_le_one hn b' hv')).1 h
    have hm : ∀ b, polarSlot (n := n) b < n := fun b => by cases b <;> simp [polarSlot] <;> omega
    obtain ⟨p1, p2, p3⟩ := polarColat_mem (w := w) hn b hv.le
    obtain ⟨q1, q2, -⟩ := polarColat_mem (w := w) hn b' hv'
    obtain ⟨a, a'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) (hm b) (polarTime w v))
    obtain ⟨c₁, c₁'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) (hm b') (polarTime w v'))
    have hbb : b = b' := by
      rcases hj with hone | ⟨j, hj⟩
      · rcases (abs_eq zero_le_one).1 hone with e | e <;> cases b <;> cases b' <;>
          simp only [polarSign, cond_true, cond_false] at p1 q1 <;> first | rfl | linarith
      · have := (polarColat_beyond (w := w) b (hm b') hv.le).2 hv
        rw [slotColat_of_time_eq hj] at this
        cases b <;> cases b' <;> simp only [polarSign, cond_true, cond_false] at this q1 <;>
          first | rfl | linarith
    subst hbb
    refine ⟨rfl, ?_⟩
    have hs : polarSign b * polarSign b = 1 := by cases b <;> simp [polarSign]
    have key : ∀ z : ℂ, 1 - polarSign b * polarColat w b z =
        ‖z‖ * (1 - polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w z)) := fun z => by
      rw [polarColat, ← mul_assoc, hs]; ring
    have hpos : ∀ z, 0 < 1 - polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w z) :=
      fun z => by
        obtain ⟨e, e'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) (hm b) (polarTime w z))
        cases b <;> simp only [polarSign, cond_true, cond_false] <;> linarith
    rcases hj with hone | ⟨j, hj⟩
    · have hzero : ∀ z : ℂ, polarSign b * polarColat w b z = 1 → z = 0 := fun z hz => by
        have := key z
        rw [hz, sub_self, eq_comm, mul_eq_zero] at this
        exact norm_eq_zero.1 (this.resolve_right (hpos z).ne')
      have hp : polarSign b * polarColat w b v = 1 := by
        rcases (abs_eq zero_le_one).1 hone with e | e <;> cases b <;>
          simp only [polarSign, cond_true, cond_false, e] at p1 ⊢ <;> linarith
      rw [hzero v hp, hzero v' (by rwa [← hc])]
    · have h1 := key v
      rw [hc, key v', ← slotColat_of_time_eq (w := w) hj (polarSlot (n := n) b)] at h1
      have hnorm : ‖v'‖ = ‖v‖ := mul_right_cancel₀ (hpos v).ne' h1
      have hangle : ((v.arg : ℝ) : Real.Angle) = v'.arg := by
        refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨j, ?_⟩
        have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
        unfold polarTime at hj
        field_simp at hj
        nlinarith
      have e := congrArg Real.Angle.toReal hangle
      rw [Real.Angle.toReal_coe_eq_self_iff.2 (Complex.arg_mem_Ioc v),
        Real.Angle.toReal_coe_eq_self_iff.2 (Complex.arg_mem_Ioc v')] at e
      exact Complex.ext_norm_arg hnorm.symm e

/-- The disc of a face between slots is continuous. -/
theorem continuousOn_stripColat (c : Fin w.length) :
    ContinuousOn (stripColat w c) (closedBall 0 1) := by
  have := gen_succ_lt c
  have hhi := continuous_slotColat (w := w) (show gen w c < n by omega)
  have hlo := continuous_slotColat (w := w) (gen_succ_lt c)
  have ht : Continuous fun v : ℂ => stripTime w c v.re := by unfold stripTime; fun_prop
  refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) fun v hv => ?_
  rw [mem_closedBall_zero_iff] at hv
  by_cases h1 : 1 - v.re ^ 2 = 0
  · have hz : slotColat w (gen w c) (stripTime w c v.re) -
        slotColat w (gen w c + 1) (stripTime w c v.re) = 0 := by
      rw [sub_eq_zero, stripTime]
      refine (strip_eq c ?_).symm
      rcases mul_self_eq_one_iff.1 (show v.re * v.re = 1 by linarith) with e | e <;> simp [e]
    refine continuousWithinAt_of_norm_le
      (g := fun v : ℂ => |(slotColat w (gen w c) (stripTime w c v.re) -
        slotColat w (gen w c + 1) (stripTime w c v.re)) / 2|)
      (show Continuous _ by fun_prop).continuousWithinAt (by simp [hz]) (by simp [hz]) fun u hu => ?_
    rw [mem_closedBall_zero_iff] at hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_im_div_le_one hu)
  · refine ContinuousWithinAt.mul (ContinuousWithinAt.div
      Complex.continuous_im.continuousWithinAt
      (show Continuous fun v : ℂ => √(1 - v.re ^ 2) by fun_prop).continuousWithinAt ?_)
      (show Continuous _ by fun_prop).continuousWithinAt
    have : v.re ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).2 ((Complex.abs_re_le_norm v).trans hv)
    exact (sqrt_pos.2 (lt_of_le_of_ne (by linarith) (Ne.symm h1))).ne'

/-- A continuous function of period the length is continuous in a direction. -/
theorem continuousAt_comp_polarTime (hw : 0 < w.length) {g : ℝ → ℝ} (hg : Continuous g)
    (hp : ∀ (τ : ℝ) (j : ℤ), g (τ + j * w.length) = g τ) {v : ℂ} (hv : v ≠ 0) :
    ContinuousAt (fun v => g (polarTime w v)) v := by
  have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hper : Function.Periodic (fun θ => g (w.length * θ / (2 * π))) (2 * π) := fun θ => by
    have e : (w.length : ℝ) * (θ + 2 * π) / (2 * π) =
        w.length * θ / (2 * π) + ((1 : ℤ) : ℝ) * w.length := by
      field_simp; push_cast; ring
    simp only [e, hp]
  have hc : Continuous hper.lift := Continuous.quotient_liftOn' (by fun_prop) _
  exact (hc.continuousAt.comp (Complex.continuousAt_arg_coe_angle hv)).congr
    (Eventually.of_forall fun u => hper.lift_coe _)

/-- **A chart is continuous** on the disc. -/
theorem continuousOn_chart (hn : 0 < n) (hw : 0 < w.length) (F : DFace w) :
    ContinuousOn (chart w F) (closedBall 0 1) := by
  rcases F with c | b
  · have h1 : ContinuousOn (fun v : ℂ => stripTime w c v.re) (closedBall 0 1) :=
      (show Continuous fun v : ℂ => stripTime w c v.re by unfold stripTime; fun_prop).continuousOn
    have h2 : ContinuousOn (fun v : ℂ => (stripTime w c v.re, stripColat w c v)) (closedBall 0 1) :=
      h1.prodMk (continuousOn_stripColat c)
    refine ((continuous_diagramPoint (w := w)).comp_continuousOn h2).congr fun v _ => ?_
    simp only [Function.comp_apply, chart]
  · have hm : polarSlot (n := n) b < n := by cases b <;> simp [polarSlot] <;> omega
    intro v hv
    rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    set C : ℂ → ℝ := fun u => max (-1) (min (polarColat w b u) 1) with hC
    have hco : (fun u => (chart w (.inr b) u).1) = fun u => WithLp.toLp 2
        ![√(1 - C u ^ 2) * cos (timeAngle w (polarTime w u)),
          √(1 - C u ^ 2) * sin (timeAngle w (polarTime w u)), 0, C u] := by
      funext u
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [chart, diagramPoint, suspensionPoint, suspensionVec, hC]
    simp only [Function.comp_def]
    rw [hco]
    rcases eq_or_ne v 0 with rfl | hne
    · have hz : polarColat w b 0 = polarSign b := by simp [polarColat]
      have hp : max (-1) (min (polarSign b) 1) = polarSign b := by cases b <;> simp [polarSign]
      have hs : polarSign b ^ 2 = 1 := by cases b <;> simp [polarSign]
      suffices hcol : ContinuousWithinAt (polarColat w b) (closedBall 0 1) 0 by
        have hclamp : ContinuousWithinAt (fun v => max (-1) (min (polarColat w b v) 1))
            (closedBall 0 1) 0 := continuousWithinAt_const.max (hcol.min continuousWithinAt_const)
        have hr : ContinuousWithinAt (fun v => √(1 - max (-1) (min (polarColat w b v) 1) ^ 2))
            (closedBall 0 1) 0 := (continuousWithinAt_const.sub (hclamp.pow 2)).sqrt
        refine (PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
          (continuousWithinAt_pi.2 fun i => ?_)
        fin_cases i
        · refine continuousWithinAt_of_norm_le hr (by simp [hz, hp, hs]) (by simp [hC, hz, hp, hs])
            fun u _ => ?_
          show |√(1 - C u ^ 2) * cos _| ≤ √(1 - C u ^ 2)
          rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
        · refine continuousWithinAt_of_norm_le hr (by simp [hz, hp, hs]) (by simp [hC, hz, hp, hs])
            fun u _ => ?_
          show |√(1 - C u ^ 2) * sin _| ≤ √(1 - C u ^ 2)
          rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
        · exact continuousWithinAt_const
        · exact hclamp
      refine continuousWithinAt_const.mul (continuousWithinAt_const.sub ?_)
      refine continuousWithinAt_of_norm_le (g := fun v : ℂ => 2 * ‖v‖)
        (show Continuous _ by fun_prop).continuousWithinAt (by simp) (by simp) fun u _ => ?_
      obtain ⟨e, e'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) hm (polarTime w u))
      rw [norm_mul, norm_norm, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (norm_nonneg u)
      cases b <;> simp only [polarSign, cond_true, cond_false] <;> constructor <;> linarith
    · have hG := continuousAt_comp_polarTime hw (continuous_slotColat (w := w) hm)
        (fun τ j => slotColat_add_length _ τ j) hne
      have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
      have hcs : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * π) →
          ContinuousAt (fun u => f (timeAngle w (polarTime w u))) v := fun f hf hper =>
        continuousAt_comp_polarTime hw (hf.comp (by unfold timeAngle; fun_prop))
          (fun τ j => by
            have : timeAngle w (τ + j * w.length) = timeAngle w τ + j * (2 * π) := by
              unfold timeAngle; field_simp
            simpa [Function.comp_apply, this] using hper.int_mul j (timeAngle w τ)) hne
      have hcol : ContinuousAt (fun u => max (-1) (min (polarColat w b u) 1)) v :=
        continuousAt_const.max ((continuousAt_const.mul (continuousAt_const.sub
          (continuous_norm.continuousAt.mul
            (continuousAt_const.sub (continuousAt_const.mul hG))))).min continuousAt_const)
      refine ContinuousAt.continuousWithinAt ((PiLp.continuous_toLp 2 _).continuousAt.comp
        (continuousAt_pi.2 fun i => ?_))
      fin_cases i
      · exact (continuousAt_const.sub (hcol.pow 2)).sqrt.mul
          (hcs cos continuous_cos cos_periodic)
      · exact (continuousAt_const.sub (hcol.pow 2)).sqrt.mul
          (hcs sin continuous_sin sin_periodic)
      · exact continuousAt_const
      · exact hcol

/-- **The faces cover the equator** when every two neighbouring slots have a crossing. -/
theorem exists_chart_eq (hw : 0 < w.length) (hgen : ∀ m, m + 1 < n → ∃ c, gen w c = m)
    (hn : 0 < n) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p.1 2 = 0) :
    ∃ F v, ‖v‖ ≤ 1 ∧ chart w F v = p := by
  have hnorm : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 3 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [Fin.sum_univ_four, hp] using h
  set col := p.1 3 with hcol
  set z : ℂ := ⟨p.1 0, p.1 1⟩
  have hcol1 : |col| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)])
  have hz : ‖z‖ = √(1 - col ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    show p.1 0 * p.1 0 + p.1 1 * p.1 1 = _
    linarith
  have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hta : timeAngle w (polarTime w z) = z.arg := by
    unfold timeAngle polarTime
    field_simp
  have hpt : diagramPoint w (polarTime w z) col = p := by
    obtain ⟨a, b⟩ := abs_le.1 hcol1
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have e0 := Complex.norm_mul_cos_arg z
    have e1 := Complex.norm_mul_sin_arg z
    rw [hz] at e0 e1
    fin_cases i <;>
      simp [diagramPoint, suspensionPoint, suspensionVec, hta, min_eq_left b, max_eq_right a, hp] <;>
      first | exact e0 | exact e1 | exact hcol
  have polar : ∀ b, polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w z) ≤
      polarSign b * col → ∃ F v, ‖v‖ ≤ 1 ∧ chart w F v = p := fun b hb => by
    have hm : polarSlot (n := n) b < n := by cases b <;> simp [polarSlot] <;> omega
    obtain ⟨e, e'⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) hm (polarTime w z))
    obtain ⟨a, a'⟩ := abs_le.1 hcol1
    have hpos : 0 < 1 - polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w z) := by
      cases b <;> simp only [polarSign, cond_true, cond_false] <;> linarith
    set r := (1 - polarSign b * col) /
      (1 - polarSign b * slotColat w (polarSlot (n := n) b) (polarTime w z)) with hr
    have hr0 : 0 ≤ r := div_nonneg (by cases b <;> simp [polarSign] <;> linarith) hpos.le
    have hr1 : r ≤ 1 := (div_le_one hpos).2 (by linarith)
    rcases hr0.eq_or_lt with h0 | h0
    · refine ⟨.inr b, 0, by simp, hpt ▸ ?_⟩
      have h1 : col = polarSign b := by
        rw [hr, eq_comm, div_eq_zero_iff] at h0
        rcases h0.resolve_right hpos.ne' with h
        cases b <;> simp only [polarSign, cond_true, cond_false] at h ⊢ <;> linarith
      refine (diagramPoint_eq_iff hw ?_ hcol1).2 ⟨?_, Or.inl ?_⟩ <;>
        simp [polarColat, h1] <;> cases b <;> simp [polarSign]
    · have harg : polarTime w (r • Complex.exp (z.arg * Complex.I)) = polarTime w z := by
        rw [polarTime, polarTime, Complex.real_smul, Complex.exp_mul_I,
          Complex.arg_mul_cos_add_sin_mul_I h0 (Complex.arg_mem_Ioc z)]
      have hn1 : ‖r • Complex.exp (z.arg * Complex.I)‖ = r := by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos h0]
      refine ⟨.inr b, r • Complex.exp (z.arg * Complex.I), hn1.le.trans hr1, ?_⟩
      show diagramPoint w _ _ = p
      rw [polarColat, hn1, harg, hr, div_mul_cancel₀ _ hpos.ne', sub_sub_cancel, ← mul_assoc,
        show polarSign b * polarSign b = 1 by cases b <;> simp [polarSign], one_mul, hpt]
  by_cases h0 : slotColat w 0 (polarTime w z) ≤ col
  · exact polar false (by simpa [polarSign, polarSlot] using h0)
  by_cases h1 : col ≤ slotColat w (n - 1) (polarTime w z)
  · exact polar true (by simpa [polarSign, polarSlot] using h1)
  classical
  have hex : ∃ m, slotColat w m (polarTime w z) ≤ col ∨ n ≤ m + 1 := ⟨n, Or.inr (by omega)⟩
  have hM : slotColat w (Nat.find hex) (polarTime w z) ≤ col := by
    rcases Nat.find_spec hex with h | h
    · exact h
    · rw [le_antisymm (Nat.find_min' hex (Or.inr (by omega))) (by omega : n - 1 ≤ Nat.find hex)]
      exact (not_le.1 h1).le
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
    rw [e] at hM; exact h0 hM
  have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
  simp only [not_or, not_le] at hmin
  obtain ⟨c₀, k₀, a0, a1⟩ := exists_letter hw (polarTime w z - 1 / 2)
  obtain ⟨c, k, hc, hk, hlater⟩ := exists_gap (fun c => stripLength w c)
    (fun c hc => isGap_strip w hc) (hgen m hmin.2) c₀
  obtain ⟨j, hj⟩ := later_time (w := w) c k
  rw [hlater] at hj
  set u := (k : ℝ) + (polarTime w z - 1 / 2 - k₀ * w.length - c₀.val) with hu
  have hk1 : (k : ℝ) + 1 ≤ stripLength w c := by exact_mod_cast hk
  have hu0 : 0 ≤ u := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hu1 : u < stripLength w c := by linarith
  set hi := slotColat w (gen w c) (polarTime w z)
  set lo := slotColat w (gen w c + 1) (polarTime w z)
  have hhi : col ≤ hi := by simp only [hi, hc]; exact hmin.1.le
  have hlo : lo ≤ col := by simp only [lo, hc, ← hm]; exact hM
  set X := 2 * u / stripLength w c - 1 with hX
  have hX0 : |X| ≤ 1 := abs_le.2 ⟨by
      have : 0 ≤ 2 * u / stripLength w c := by positivity
      linarith, by
      have : 2 * u / stripLength w c ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith⟩
  have hτ : stripTime w c X = polarTime w z + ((j - k₀ : ℤ) : ℝ) * w.length := by
    have hXu : (X + 1) / 2 * stripLength w c = u := by
      have hD : (stripLength w c : ℝ) ≠ 0 := by linarith
      rw [hX, sub_add_cancel]; field_simp
    rw [stripTime, hXu]; push_cast; linarith
  set y := if hi = lo then 0 else (col - (hi + lo) / 2) / ((hi - lo) / 2) with hy
  have hy1 : |y| ≤ 1 := by
    rw [hy]; split_ifs with e
    · simp
    · have : lo < hi := lt_of_le_of_ne (hlo.trans hhi) (Ne.symm e)
      rw [abs_div, abs_of_pos (show 0 < (hi - lo) / 2 by linarith), div_le_one (by linarith), abs_le]
      constructor <;> linarith
  have hX2 : 0 ≤ 1 - X ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one X).2 hX0)
  refine ⟨.inl c, ⟨X, y * √(1 - X ^ 2)⟩, ?_, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only
    have := mul_le_of_le_one_left hX2
      (abs_mul_abs_self y ▸ mul_le_one₀ hy1 (abs_nonneg y) hy1 : y * y ≤ 1)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hX2, ← sq]
    linarith
  · have hcolat : stripColat w c ⟨X, y * √(1 - X ^ 2)⟩ = col := by
      have e1 : slotColat w (gen w c) (stripTime w c X) = hi := slotColat_of_time_eq hτ _
      have e2 : slotColat w (gen w c + 1) (stripTime w c X) = lo := slotColat_of_time_eq hτ _
      unfold stripColat
      dsimp only
      rw [e1, e2]
      by_cases e : hi = lo
      · simp only [e, sub_self, zero_div, mul_zero, add_zero]; linarith
      · have hs : √(1 - X ^ 2) ≠ 0 := by
          refine (sqrt_pos.2 (lt_of_le_of_ne hX2 fun h2 => e ?_)).ne'
          have h3 := strip_eq c (u := (X + 1) / 2 * stripLength w c) (by
            rcases mul_self_eq_one_iff.1 (show X * X = 1 by linarith) with e1 | e1 <;> simp [e1])
          rw [← e1, ← e2]
          exact h3.symm
        rw [mul_div_cancel_right₀ _ hs, hy, if_neg e,
          div_mul_cancel₀ _ (div_ne_zero (sub_ne_zero.2 e) two_ne_zero)]
        ring
    show diagramPoint w _ _ = p
    rw [hcolat, ← hpt]
    exact (diagramPoint_eq_iff hw hcol1 hcol1).2 ⟨rfl, Or.inr ⟨_, hτ⟩⟩

end QuantumHyperbolic.BraidComplex

end
