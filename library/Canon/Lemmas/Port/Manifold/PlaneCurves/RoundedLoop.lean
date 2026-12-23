import Canon.Lemmas.Port.Manifold.PlaneCurves.Polygon
import Canon.Lemmas.Port.Analysis.RoundedPolygon

/-!
# Closed polygons with knots and rounded corners

A closed polygon whose vertices are reached at given times, increasing and periodic, is rounded at
a scale `κ` in time. The curve so obtained is smooth, also in the vertices and times, and does not
see a vertex at which the velocity does not change.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology ContDiff

namespace Port.PlanePolygon

/-- The times of the vertices: strictly increasing, with one period for `n` steps, the steps at
least `4κ` long, and `κ` positive. -/
structure IsKnots (n : ℕ) (T : ℤ → ℝ) (κ : ℝ) : Prop where
  pos : 0 < κ
  npos : 0 < n
  period : ∀ i, T (i + n) = T i + 1
  gap : ∀ i, 4 * κ ≤ T (i + 1) - T i

/-- The velocity along the edge `i`. -/
def slope (P : ℤ → ℂ) (T : ℤ → ℝ) (i : ℤ) : ℂ :=
  ((T (i + 1) - T i)⁻¹ : ℝ) • (P (i + 1) - P i)

/-- The rounded corner at the vertex `j`. -/
def knotCorner (P : ℤ → ℂ) (T : ℤ → ℝ) (κ : ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  P j + (t - T j) • slope P T (j - 1) +
    (κ * edgeRamp ((t - T j) / κ)) • (slope P T j - slope P T (j - 1))

/-- The knots that remain when the vertex `0` is removed. -/
def removeKnot (n : ℕ) (T : ℤ → ℝ) (i : ℤ) : ℝ :=
  T (1 + i % ((n : ℤ) - 1)) + ((i / ((n : ℤ) - 1) : ℤ) : ℝ)

open Classical in
/-- The vertex nearest before or after the time `t`. -/
def knotIndex (T : ℤ → ℝ) (t : ℝ) : ℤ :=
  if h : ∃ i, T i ≤ t ∧ t < T (i + 1) then
    (if t - T h.choose ≤ T (h.choose + 1) - t then h.choose else h.choose + 1)
  else 0

/-- The closed polygon rounded at the scale `κ`. -/
def roundedLoop (P : ℤ → ℂ) (T : ℤ → ℝ) (κ : ℝ) (t : ℝ) : ℂ :=
  knotCorner P T κ (knotIndex T t) t

/-- Before the corner the rounded corner follows the incoming line. -/
lemma knotCorner_of_le {P : ℤ → ℂ} {T : ℤ → ℝ} {κ : ℝ} (hκ : 0 < κ) (j : ℤ) {t : ℝ}
    (h : t - T j ≤ -κ) : knotCorner P T κ j t = P j + (t - T j) • slope P T (j - 1) := by
  rw [knotCorner, edgeRamp_of_le ?_]
  · simp
  · rw [div_le_iff₀ hκ]; linarith

/-- After the corner the rounded corner follows the outgoing line. -/
lemma knotCorner_of_ge {P : ℤ → ℂ} {T : ℤ → ℝ} {κ : ℝ} (hκ : 0 < κ) (j : ℤ) {t : ℝ}
    (h : κ ≤ t - T j) : knotCorner P T κ j t = P j + (t - T j) • slope P T j := by
  rw [knotCorner, edgeRamp_of_ge ?_, mul_div_cancel₀ _ hκ.ne']
  · module
  · rw [le_div_iff₀ hκ]; linarith

namespace IsKnots

variable {n : ℕ} {T : ℤ → ℝ} {κ : ℝ} (h : IsKnots n T κ)
include h

/-- Successive knots increase. -/
lemma lt_succ (i : ℤ) : T i < T (i + 1) := by linarith [h.gap i, h.pos]

/-- The knots increase strictly. -/
lemma strictMono : StrictMono T := strictMono_int_of_lt_succ h.lt_succ

/-- The knots move by one over each period. -/
lemma period_mul (i k : ℤ) : T (i + k * n) = T i + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, h.period, ih]
    push_cast; ring
  | pred k ih =>
    have := h.period (i + (-(k : ℤ) - 1) * n)
    rw [show i + (-(k : ℤ) - 1) * n + n = i + -(k : ℤ) * n by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- Each time lies between two successive knots. -/
lemma exists_index (t : ℝ) : ∃ i, T i ≤ t ∧ t < T (i + 1) := by
  have hb : ∀ z : ℤ, T z ≤ t → z ≤ (⌈t - T 0⌉ + 1) * n := fun z hz => by
    by_contra hc
    push Not at hc
    have h1 := h.strictMono hc
    rw [show (⌈t - T 0⌉ + 1) * (n : ℤ) = 0 + (⌈t - T 0⌉ + 1) * n by ring, h.period_mul] at h1
    push_cast at h1
    linarith [Int.le_ceil (t - T 0)]
  have he : ∃ z, T z ≤ t := ⟨0 + ⌊t - T 0⌋ * n, by
    rw [h.period_mul]; linarith [Int.floor_le (t - T 0)]⟩
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd ⟨_, hb⟩ he
  exact ⟨i, hi, lt_of_not_ge fun hc => by linarith [hmax _ hc]⟩

/-- The chosen vertex is near. -/
lemma knotIndex_spec (t : ℝ) :
    T (knotIndex T t - 1) + 2 * κ ≤ t ∧ t ≤ T (knotIndex T t + 1) - 2 * κ := by
  rw [knotIndex, dif_pos (h.exists_index t)]
  obtain ⟨h1, h2⟩ := (h.exists_index t).choose_spec
  set i := (h.exists_index t).choose
  have g0 := h.gap (i - 1)
  rw [sub_add_cancel] at g0
  have g1 := h.gap i
  have g2 := h.gap (i + 1)
  have := h.pos
  split_ifs with hc
  · constructor <;> linarith
  · push Not at hc
    rw [add_sub_cancel_right]
    constructor <;> linarith

variable (P : ℤ → ℂ)

/-- Two vertices in reach of one time give the same point. -/
lemma knotCorner_succ {j : ℤ} {t : ℝ} (h1 : T j + κ ≤ t) (h2 : t ≤ T (j + 1) - κ) :
    knotCorner P T κ (j + 1) t = knotCorner P T κ j t := by
  have hne : T (j + 1) - T j ≠ 0 := (sub_pos.2 (h.lt_succ j)).ne'
  rw [knotCorner_of_ge h.pos j (by linarith), knotCorner_of_le h.pos (j + 1) (by linarith),
    add_sub_cancel_right]
  simp only [slope, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub]
  have hne' : (T (j + 1) : ℂ) - T j ≠ 0 := by exact_mod_cast hne
  field_simp
  ring

/-- In the reach of a vertex the loop is its corner. -/
lemma roundedLoop_eq {j : ℤ} {t : ℝ} (h1 : T (j - 1) + κ ≤ t) (h2 : t ≤ T (j + 1) - κ) :
    roundedLoop P T κ t = knotCorner P T κ j t := by
  obtain ⟨g1, g2⟩ := h.knotIndex_spec t
  rw [roundedLoop]
  set i := knotIndex T t
  have hκ := h.pos
  have hlo : j - 1 ≤ i := by
    by_contra hc
    push Not at hc
    have := h.strictMono.monotone (show i + 1 ≤ j - 1 by omega)
    linarith
  have hhi : i ≤ j + 1 := by
    by_contra hc
    push Not at hc
    have := h.strictMono.monotone (show j + 1 ≤ i - 1 by omega)
    linarith
  clear_value i
  obtain rfl | rfl | rfl : i = j - 1 ∨ i = j ∨ i = j + 1 := by omega
  · have := h.knotCorner_succ P (j := j - 1) h1 (by rw [sub_add_cancel] at g2 ⊢; linarith)
    rw [sub_add_cancel] at this
    exact this.symm
  · rfl
  · exact h.knotCorner_succ P (by rw [add_sub_cancel_right] at g1; linarith) h2

/-- Each time is within reach of some corner. -/
lemma exists_reach (t : ℝ) : ∃ j, T (j - 1) + κ < t ∧ t < T (j + 1) - κ :=
  ⟨knotIndex T t, by linarith [(h.knotIndex_spec t).1, h.pos],
    by linarith [(h.knotIndex_spec t).2, h.pos]⟩

/-- A rounded loop has period one. -/
lemma roundedLoop_periodic (hP : ∀ i, P (i + n) = P i) :
    Function.Periodic (roundedLoop P T κ) 1 := fun t => by
  obtain ⟨j, h1, h2⟩ := h.exists_reach t
  have hk : ∀ i, slope P T (i + n) = slope P T i := fun i => by
    simp only [slope, show i + (n : ℤ) + 1 = i + 1 + n by ring, hP, h.period,
      add_sub_add_right_eq_sub]
  rw [h.roundedLoop_eq P h1.le h2.le, h.roundedLoop_eq P (j := j + n)
    (by rw [show j + (n : ℤ) - 1 = j - 1 + n by ring, h.period]; linarith)
    (by rw [show j + (n : ℤ) + 1 = j + 1 + n by ring, h.period]; linarith)]
  simp only [knotCorner, show j + (n : ℤ) - 1 = j - 1 + n by ring, hk, hP, h.period,
    add_sub_add_right_eq_sub]

/-- The velocity of a rounded loop is a convex combination of the velocities of two edges. -/
lemma hasDerivAt_roundedLoop {j : ℤ} {t : ℝ} (h1 : T (j - 1) + κ < t) (h2 : t < T (j + 1) - κ) :
    HasDerivAt (roundedLoop P T κ) ((1 - cornerWeight ((t - T j) / κ)) • slope P T (j - 1) +
      cornerWeight ((t - T j) / κ) • slope P T j) t := by
  have hκ := h.pos
  have hs : HasDerivAt (fun u : ℝ => u - T j) 1 t := (hasDerivAt_id t).sub_const _
  have hr : HasDerivAt (fun u : ℝ => κ * edgeRamp ((u - T j) / κ))
      (cornerWeight ((t - T j) / κ)) t := by
    have := ((hasDerivAt_edgeRamp ((t - T j) / κ)).comp t (hs.div_const κ)).const_mul κ
    exact this.congr_deriv (by field_simp)
  have hd := ((hs.smul_const (slope P T (j - 1))).const_add (P j)).add
    (hr.smul_const (slope P T j - slope P T (j - 1)))
  refine (hd.congr_deriv (by module)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with u hu using h.roundedLoop_eq P hu.1.le hu.2.le

/-- Renumbering does not change the loop. -/
lemma roundedLoop_shift (c : ℤ) (t : ℝ) :
    roundedLoop (fun i => P (i + c)) (fun i => T (i + c)) κ t = roundedLoop P T κ t := by
  have h' : IsKnots n (fun i => T (i + c)) κ :=
    ⟨h.pos, h.npos, fun i => by simp only [add_right_comm i (n : ℤ) c]; exact h.period _,
      fun i => by simp only [add_right_comm i 1 c]; exact h.gap _⟩
  obtain ⟨j, h1, h2⟩ := h'.exists_reach t
  rw [h'.roundedLoop_eq _ h1.le h2.le, h.roundedLoop_eq P (j := j + c)
    (by rw [add_sub_right_comm]; exact h1.le) (by rw [add_right_comm]; exact h2.le)]
  simp only [knotCorner, slope, add_sub_right_comm, add_right_comm _ (1 : ℤ) c]

/-- A loop does not see a vertex at which the velocity does not change. -/
lemma roundedLoop_remove (hP : ∀ i, P (i + n) = P i) (hn : 3 ≤ n)
    (hstraight : slope P T 0 = slope P T (-1)) :
    IsKnots (n - 1) (removeKnot n T) κ ∧
      roundedLoop (cut P 1 (n - 2)) (removeKnot n T) κ = roundedLoop P T κ := by
  set T' := removeKnot n T with hT'
  set Q := cut P 1 (n - 2) with hQ
  have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
  have hk2 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hPall : ∀ i m : ℤ, P (i + m * n) = P i := fun i m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_mul, one_mul, ← add_assoc, hP, ih]
    | pred k ih => rw [← ih, ← hP (i + (-(k : ℤ) - 1) * n)]; congr 1; ring
  have hmap : ∀ (i : ℤ) (m : ℤ), 0 ≤ i → i < (n : ℤ) - 1 →
      T' (i + m * ((n : ℤ) - 1)) = T (1 + i + m * n) ∧
        Q (i + m * ((n : ℤ) - 1)) = P (1 + i + m * n) := by
    intro i m h0 h1
    have hPm : P (1 + i + m * n) = P (1 + i) := hPall _ m
    have e1 : (i + m * ((n : ℤ) - 1)) % ((n : ℤ) - 1) = i := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
    have e2 : (i + m * ((n : ℤ) - 1)) / ((n : ℤ) - 1) = m := by
      rw [Int.add_mul_ediv_right _ _ hn1.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    refine ⟨?_, ?_⟩
    · simp only [hT', removeKnot, e1, e2]
      rw [h.period_mul]
    · simp only [hQ, cut, hk2, e1]
      exact hPm.symm
  have hwrap : ∀ i m, i = (n : ℤ) - 1 ∨ i = -1 → T' (i + m * ((n : ℤ) - 1)) =
      (if i = -1 then T (-1 + m * n) else T (1 + (n : ℤ) + m * n)) ∧
      Q (i + m * ((n : ℤ) - 1)) = (if i = -1 then P (-1 + m * n) else P (1 + (n : ℤ) + m * n)) := by
    rintro i m (rfl | rfl)
    · have := hmap 0 (m + 1) le_rfl hn1
      rw [if_neg (by omega), if_neg (by omega)]
      rw [show 0 + (m + 1) * ((n : ℤ) - 1) = (n : ℤ) - 1 + m * ((n : ℤ) - 1) by ring,
        show 1 + 0 + (m + 1) * (n : ℤ) = 1 + n + m * n by ring] at this
      exact this
    · have := hmap ((n : ℤ) - 2) (m - 1) (by omega) (by omega)
      rw [if_pos rfl, if_pos rfl]
      rw [show (n : ℤ) - 2 + (m - 1) * ((n : ℤ) - 1) = -1 + m * ((n : ℤ) - 1) by ring,
        show 1 + ((n : ℤ) - 2) + (m - 1) * (n : ℤ) = -1 + m * n by ring] at this
      exact this
  have h' : IsKnots (n - 1) T' κ := by
    refine ⟨h.pos, by omega, fun i => ?_, fun i => ?_⟩
    · simp only [hT', removeKnot, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn1.ne']
      push_cast; ring
    · obtain ⟨r, m, hr0, hr1, rfl⟩ : ∃ r m, 0 ≤ r ∧ r < (n : ℤ) - 1 ∧ r + m * ((n : ℤ) - 1) = i :=
        ⟨i % ((n : ℤ) - 1), i / ((n : ℤ) - 1), Int.emod_nonneg _ hn1.ne',
          Int.emod_lt_of_pos _ hn1, Int.emod_add_ediv_mul _ _⟩
      rw [(hmap r m hr0 hr1).1, add_right_comm r]
      by_cases hlast : r + 1 < (n : ℤ) - 1
      · rw [(hmap (r + 1) m (by omega) hlast).1,
          show 1 + (r + 1) + m * n = 1 + r + m * n + 1 by ring]
        exact h.gap _
      · obtain rfl : r = (n : ℤ) - 2 := by omega
        rw [show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by ring, (hwrap _ m (.inl rfl)).1, if_neg (by omega)]
        have g1 := h.gap (1 + ((n : ℤ) - 2) + m * n)
        have g2 := h.gap (1 + ((n : ℤ) - 2) + m * n + 1)
        rw [show 1 + ((n : ℤ) - 2) + m * n + 1 + 1 = 1 + n + m * n by ring] at g2
        linarith [h.pos]
  refine ⟨h', funext fun t => ?_⟩
  obtain ⟨j, h1, h2⟩ := h.exists_reach t
  obtain ⟨r, m, hr0, hr1, rfl⟩ : ∃ r m, 0 ≤ r ∧ r < (n : ℤ) ∧ r + m * n = j :=
    ⟨j % n, j / n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      Int.emod_add_ediv_mul _ _⟩
  have hsl : ∀ i, slope P T (i + m * n) = slope P T i := fun i => by
    have hPm : ∀ i, P (i + m * n) = P i := fun i => hPall i m
    simp only [slope, add_right_comm i (m * (n : ℤ)) 1, hPm, h.period_mul,
      add_sub_add_right_eq_sub]
  have hchord : slope Q T' (-1 + m * ((n : ℤ) - 1)) = slope P T (-1) := by
    have a := hwrap (-1) m (.inr rfl)
    have b := hmap 0 m le_rfl hn1
    rw [← hsl (-1)]
    simp only [slope, show -1 + m * ((n : ℤ) - 1) + 1 = 0 + m * ((n : ℤ) - 1) by ring,
      a.1, a.2, b.1, b.2, if_true, add_zero]
    have e0 : slope P T (0 + m * n) = slope P T (-1 + m * n) := by rw [hsl, hsl, hstraight]
    rw [zero_add] at e0
    simp only [slope, show -1 + m * (n : ℤ) + 1 = m * n by ring] at e0 ⊢
    have g1 := h.lt_succ (-1 + m * n)
    have g2 := h.lt_succ (m * n)
    rw [show -1 + m * (n : ℤ) + 1 = m * n by ring] at g1
    rw [show (1 : ℤ) + m * n = m * n + 1 by ring]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub] at e0 ⊢
    have n1 : (T (m * n) : ℂ) - T (-1 + m * n) ≠ 0 :=
      sub_ne_zero.2 fun e => g1.ne' (Complex.ofReal_inj.1 e)
    have n2 : (T (m * n + 1) : ℂ) - T (m * n) ≠ 0 :=
      sub_ne_zero.2 fun e => g2.ne' (Complex.ofReal_inj.1 e)
    have n3 : (T (m * n + 1) : ℂ) - T (-1 + m * n) ≠ 0 :=
      sub_ne_zero.2 fun e => (g1.trans g2).ne' (Complex.ofReal_inj.1 e)
    field_simp at e0 ⊢
    linear_combination e0
  have hedge : ∀ i, 0 ≤ i → i < (n : ℤ) - 2 →
      slope Q T' (i + m * ((n : ℤ) - 1)) = slope P T (1 + i) := fun i h0 h1 => by
    have a := hmap i m h0 (by omega)
    have b := hmap (i + 1) m (by omega) (by omega)
    rw [← hsl (1 + i)]
    simp only [slope, add_right_comm i _ (1 : ℤ), a.1, a.2, b.1, b.2]
    rw [show 1 + (i + 1) + m * (n : ℤ) = 1 + i + m * n + 1 by ring]
  rw [h.roundedLoop_eq P h1.le h2.le]
  rcases hr0.eq_or_lt with rfl | hr0
  · -- within reach of the invisible vertex both are straight
    have b := hmap 0 m le_rfl hn1
    have a := hwrap (-1) m (.inr rfl)
    have c := hmap 1 m zero_le_one (by omega)
    simp only [zero_add, add_zero] at b h1 h2 ⊢
    have g2 := h.lt_succ (m * n + 1)
    rw [h'.roundedLoop_eq Q (j := m * ((n : ℤ) - 1))]
    rotate_left
    · rw [show m * ((n : ℤ) - 1) - 1 = -1 + m * ((n : ℤ) - 1) by ring, a.1, if_pos rfl,
        show -1 + m * (n : ℤ) = m * n - 1 by ring]
      exact h1.le
    · rw [show m * ((n : ℤ) - 1) + 1 = 1 + m * ((n : ℤ) - 1) by ring, c.1,
        show 1 + 1 + m * (n : ℤ) = m * n + 1 + 1 by ring]
      linarith
    rw [knotCorner_of_le h'.pos _ (by rw [b.1, show 1 + m * (n : ℤ) = m * n + 1 by ring]; linarith),
      b.1, b.2, show m * ((n : ℤ) - 1) - 1 = -1 + m * ((n : ℤ) - 1) by ring, hchord]
    have e1 := hsl (-1)
    have e2 := hsl 0
    rw [zero_add] at e2
    simp only [knotCorner, show m * (n : ℤ) - 1 = -1 + m * n by ring, e1, e2, hstraight,
      sub_self, smul_zero, add_zero]
    rw [← hstraight, ← e2, slope, show 1 + m * (n : ℤ) = m * n + 1 by ring]
    have n2 : (T (m * n + 1) : ℂ) - T (m * n) ≠ 0 :=
      sub_ne_zero.2 fun e => (h.lt_succ _).ne' (Complex.ofReal_inj.1 e)
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub]
    field_simp
    ring
  · -- elsewhere the reaches correspond
    have a := hmap (r - 1) m (by omega) (by omega)
    rw [show 1 + (r - 1) + m * (n : ℤ) = r + m * n by ring] at a
    have hprev : T' (r - 1 - 1 + m * ((n : ℤ) - 1)) ≤ T (r + m * n - 1) := by
      by_cases hr : r = 1
      · subst hr
        rw [show (1 : ℤ) - 1 - 1 = -1 by ring, (hwrap _ m (.inr rfl)).1, if_pos rfl]
        exact h.strictMono.monotone (by omega)
      · rw [(hmap (r - 1 - 1) m (by omega) (by omega)).1]
        exact (congrArg T (by ring)).le
    have hnext : T (r + m * n + 1) ≤ T' (r + m * ((n : ℤ) - 1)) := by
      by_cases hr : r = (n : ℤ) - 1
      · subst hr
        rw [(hwrap _ m (.inl rfl)).1, if_neg (by omega)]
        exact h.strictMono.monotone (by omega)
      · rw [(hmap r m hr0.le (by omega)).1]
        exact (congrArg T (by ring)).le
    rw [h'.roundedLoop_eq Q (j := r - 1 + m * ((n : ℤ) - 1))
      (by rw [add_sub_right_comm]; linarith)
      (by rw [show r - 1 + m * ((n : ℤ) - 1) + 1 = r + m * ((n : ℤ) - 1) by ring]; linarith)]
    simp only [knotCorner, a.1, a.2, add_sub_right_comm _ (m * _), hsl]
    have s1 : slope Q T' (r - 1 - 1 + m * ((n : ℤ) - 1)) = slope P T (r - 1) := by
      by_cases hr : r = 1
      · subst hr
        simpa [hstraight] using hchord
      · rw [hedge _ (by omega) (by omega)]; congr 1; ring
    have s2 : slope Q T' (r - 1 + m * ((n : ℤ) - 1)) = slope P T r := by
      by_cases hr : r = (n : ℤ) - 1
      · subst hr
        have e : slope Q T' ((n : ℤ) - 1 - 1 + m * ((n : ℤ) - 1)) = slope P T ((n : ℤ) - 1) := by
          have a' := hmap ((n : ℤ) - 2) m (by omega) (by omega)
          have b' := hwrap ((n : ℤ) - 1) m (.inl rfl)
          have e0 : slope P T (n + m * n) = slope P T ((n : ℤ) - 1 + m * n) := by
            rw [hsl, hsl, show slope P T n = slope P T 0 by
              simp only [slope]
              rw [add_comm (n : ℤ) 1, hP, show P n = P 0 by simpa using hP 0, h.period,
                show T n = T 0 + 1 by simpa using h.period 0, add_sub_add_right_eq_sub, zero_add],
              hstraight]
            simp only [slope]
            rw [show (n : ℤ) - 1 + 1 = -1 + 1 + n by ring, show (n : ℤ) - 1 = -1 + n by ring, hP,
              hP, h.period, h.period, add_sub_add_right_eq_sub]
          rw [← hsl ((n : ℤ) - 1)]
          simp only [slope, show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring,
            show (n : ℤ) - 2 + m * ((n : ℤ) - 1) + 1 = (n : ℤ) - 1 + m * ((n : ℤ) - 1) by ring,
            a'.1, a'.2, b'.1, b'.2]
          rw [if_neg (by omega : ¬(n : ℤ) - 1 = -1), if_neg (by omega : ¬(n : ℤ) - 1 = -1)]
          simp only [slope,
            show (n : ℤ) - 1 + m * n + 1 = n + m * n by ring,
            show 1 + ((n : ℤ) - 2) + m * n = (n : ℤ) - 1 + m * n by ring,
            show (n : ℤ) + m * n + 1 = 1 + n + m * n by ring] at e0 ⊢
          have g1 := h.lt_succ ((n : ℤ) - 1 + m * n)
          have g2 := h.lt_succ ((n : ℤ) + m * n)
          rw [show (n : ℤ) - 1 + m * n + 1 = n + m * n by ring] at g1
          rw [show (n : ℤ) + m * n + 1 = 1 + n + m * n by ring] at g2
          simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub] at e0 ⊢
          have n1 : (T (n + m * n) : ℂ) - T ((n : ℤ) - 1 + m * n) ≠ 0 :=
            sub_ne_zero.2 fun e => g1.ne' (Complex.ofReal_inj.1 e)
          have n2 : (T (1 + n + m * n) : ℂ) - T ((n : ℤ) + m * n) ≠ 0 :=
            sub_ne_zero.2 fun e => g2.ne' (Complex.ofReal_inj.1 e)
          have n3 : (T (1 + n + m * n) : ℂ) - T ((n : ℤ) - 1 + m * n) ≠ 0 :=
            sub_ne_zero.2 fun e => (g1.trans g2).ne' (Complex.ofReal_inj.1 e)
          field_simp at e0 ⊢
          linear_combination e0
        exact e
      · rw [hedge _ (by omega) (by omega)]; congr 1; ring
    rw [s1, s2]

end IsKnots

/-- A rounded loop depends smoothly on the time, the vertices, the knots and the scale. -/
lemma contDiff_roundedLoop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {P : X → ℤ → ℂ} {T : X → ℤ → ℝ} {κ : X → ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun x => P x i)
    (hT : ∀ i, ContDiff ℝ ∞ fun x => T x i) (hκ : ContDiff ℝ ∞ κ)
    (h : ∀ x, IsKnots n (T x) (κ x)) :
    ContDiff ℝ ∞ fun p : X × ℝ => roundedLoop (P p.1) (T p.1) (κ p.1) p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨j, h1, h2⟩ := (h p.1).exists_reach p.2
  have hv : ∀ i, ContDiff ℝ ∞ fun q : X × ℝ => P q.1 i := fun i => (hP i).comp contDiff_fst
  have ht : ∀ i, ContDiff ℝ ∞ fun q : X × ℝ => T q.1 i := fun i => (hT i).comp contDiff_fst
  have hs : ∀ i, ContDiff ℝ ∞ fun q : X × ℝ => slope (P q.1) (T q.1) i := fun i =>
    (((ht (i + 1)).sub (ht i)).inv fun q => (sub_pos.2 ((h q.1).lt_succ i)).ne').smul
      ((hv (i + 1)).sub (hv i))
  have hd : ContDiff ℝ ∞ fun q : X × ℝ => q.2 - T q.1 j := contDiff_snd.sub (ht j)
  have hk : ContDiff ℝ ∞ fun q : X × ℝ => κ q.1 := hκ.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun q : X × ℝ => knotCorner (P q.1) (T q.1) (κ q.1) j q.2 :=
    ((hv j).add (hd.smul (hs (j - 1)))).add
      ((hk.mul (contDiff_edgeRamp.comp (hd.div hk fun q => (h q.1).pos.ne'))).smul
        ((hs j).sub (hs (j - 1))))
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  have o1 : ∀ᶠ q : X × ℝ in 𝓝 p, T q.1 (j - 1) + κ q.1 < q.2 :=
    (isOpen_lt (f := fun q : X × ℝ => T q.1 (j - 1) + κ q.1)
      ((ht _).continuous.add hk.continuous) continuous_snd).mem_nhds h1
  have o2 : ∀ᶠ q : X × ℝ in 𝓝 p, q.2 < T q.1 (j + 1) - κ q.1 :=
    (isOpen_lt (g := fun q : X × ℝ => T q.1 (j + 1) - κ q.1) continuous_snd
      ((ht _).continuous.sub hk.continuous)).mem_nhds h2
  filter_upwards [o1, o2] with q q1 q2 using (h q.1).roundedLoop_eq _ q1.le q2.le

end Port.PlanePolygon

end
