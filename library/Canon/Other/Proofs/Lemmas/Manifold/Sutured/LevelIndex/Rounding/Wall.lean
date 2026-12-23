import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCut

/-!
# The walls in the window

In the window the gauge of the edge is a function of the parameter across the rim alone. The wall
of a gauge is the parameter at which it is reached.

## Main definitions

* `Canon.Sutured.CutCollar.wall`, `Canon.Sutured.CutCollar.crossAt`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The parameter of the window at which the gauge is `γ`. -/
def wall (γ : ℝ) : ℝ := Real.sqrt (γ * (1 - γ / 4)) / C.width

/-- The level of comparison of the suture function at the parameter `s` of the window. -/
def crossAt (ε s : ℝ) : ℝ :=
  ε * (C.width * s) / (2 * (1 - Real.sqrt (1 - (C.width * s) ^ 2))) ^ 2

/-- On the window the imaginary part and the gauge determine each other. -/
theorem gauge_window (hφ : P.IsSheet φ) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    cutGauge φ (C.window (l, s)).1 = 2 * (1 - Real.sqrt (1 - (C.width * s) ^ 2)) := by
  have hn := CutCollar.norm_eq_one hφ (C.window (l, s))
  have e : (φ (C.window (l, s)).1).re * (φ (C.window (l, s)).1).re +
      (φ (C.window (l, s)).1).im * (φ (C.window (l, s)).1).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [cutGauge, normSq_sub_one_eq hn, ← C.im_window l s,
    show 1 - (φ (C.window (l, s)).1).im ^ 2 = (φ (C.window (l, s)).1).re ^ 2 by linarith [e],
    Real.sqrt_sq (C.re_window_pos l s).le]

/-- Over the window the level of comparison is read from the parameter. -/
theorem crossLevel_window (hφ : P.IsSheet φ) (ε : ℝ) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1)
    {t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    Bounds.crossLevel φ ε (C.collar (C.window (l, s), t)) = C.crossAt ε s := by
  rw [Bounds.crossLevel_eq_of_mem ⟨_, rfl⟩ ht, C.im_window, C.gauge_window hφ, crossAt]

/-- The level of comparison is odd. -/
theorem crossAt_neg (ε s : ℝ) : C.crossAt ε (-s) = -C.crossAt ε s := by
  simp only [crossAt, mul_neg, neg_sq, neg_div]

/-- The level of comparison is continuous off the rim. -/
theorem continuousAt_crossAt (ε : ℝ) {s : ℝ} (h0 : s ≠ 0) :
    ContinuousAt (C.crossAt ε) s := by
  have hlt : Real.sqrt (1 - (C.width * s) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [mul_pos (pow_pos C.width_pos 2) (abs_pos.2 h0), sq_abs s,
      mul_pos C.width_pos (abs_pos.2 h0)]
  have hne : (2 * (1 - Real.sqrt (1 - (C.width * s) ^ 2))) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by linarith [sub_pos.2 hlt])
  unfold crossAt
  fun_prop (disch := assumption)

variable {γ : ℝ} (hγ : 0 < γ) (hγw : γ ≤ C.width ^ 2 / 64)
include hγ hγw

/-- The wall of a small gauge is near the rim. -/
theorem wall_pos_lt : 0 < C.wall γ ∧ C.wall γ ≤ 1 / 8 := by
  have hw := C.width_pos
  have hw1 := C.width_lt_one
  have hγ1 : 0 < 1 - γ / 4 := by nlinarith
  refine ⟨div_pos (Real.sqrt_pos.2 (mul_pos hγ hγ1)) hw, ?_⟩
  rw [wall, div_le_iff₀ hw, Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - γ / 4 ≤ 1 by linarith) hγ.le]

/-- The gauge is below `γ` exactly within the wall. -/
theorem gauge_window_le_iff (hφ : P.IsSheet φ) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    cutGauge φ (C.window (l, s)).1 ≤ γ ↔ |s.1| ≤ C.wall γ := by
  have hw := C.width_pos
  have hws : (C.width * |s.1|) ^ 2 < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ two_ne_zero
    nlinarith [C.width_lt_one, abs_lt.2 ⟨s.2.1, s.2.2⟩, abs_nonneg s.1]
  rw [mul_pow, sq_abs] at hws
  have hγ1 : 0 ≤ 1 - γ / 2 := by nlinarith [pow_lt_one₀ hw.le C.width_lt_one two_ne_zero]
  rw [C.gauge_window hφ, wall, le_div_iff₀ hw, Real.le_sqrt (by positivity) (by nlinarith),
    show (|s.1| * C.width) ^ 2 = (C.width * s) ^ 2 by rw [mul_pow, sq_abs]; ring]
  constructor
  · intro h
    have h' : 1 - γ / 2 ≤ Real.sqrt (1 - (C.width * s) ^ 2) := by linarith
    rw [Real.le_sqrt hγ1 (by rw [mul_pow]; linarith)] at h'
    nlinarith
  · intro h
    have h' : 1 - γ / 2 ≤ Real.sqrt (1 - (C.width * s) ^ 2) := by
      rw [Real.le_sqrt hγ1 (by rw [mul_pow]; linarith)]
      nlinarith
    linarith

/-- The gauge is `γ` exactly on the wall. -/
theorem gauge_window_eq_iff (hφ : P.IsSheet φ) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    cutGauge φ (C.window (l, s)).1 = γ ↔ |s.1| = C.wall γ := by
  obtain ⟨hp, hl⟩ := C.wall_pos_lt hγ hγw
  set a : Ioo (-1 : ℝ) 1 := ⟨C.wall γ, by linarith, by linarith⟩
  have ha : |a.1| = C.wall γ := abs_of_pos hp
  have hga : cutGauge φ (C.window (l, a)).1 = γ := by
    refine le_antisymm ((C.gauge_window_le_iff hγ hγw hφ l a).2 ha.le) ?_
    have hγ1 : 0 ≤ 1 - γ / 2 := by
      nlinarith [pow_lt_one₀ C.width_pos.le C.width_lt_one two_ne_zero]
    rw [C.gauge_window hφ, show (C.width * a.1) ^ 2 = γ * (1 - γ / 4) by
      show (C.width * C.wall γ) ^ 2 = _
      rw [wall, mul_div_cancel₀ _ C.width_pos.ne', Real.sq_sqrt (by nlinarith)],
      show 1 - γ * (1 - γ / 4) = (1 - γ / 2) ^ 2 by ring, Real.sqrt_sq hγ1]
    linarith
  have heq : ∀ u : Ioo (-1 : ℝ) 1, |u.1| = |a.1| → cutGauge φ (C.window (l, u)).1 = γ :=
    fun u hu => by
      rw [← hga, C.gauge_window hφ, C.gauge_window hφ, mul_pow, mul_pow,
        (sq_eq_sq_iff_abs_eq_abs u.1 a.1).2 hu]
  refine ⟨fun h => ?_, fun h => heq s (h.trans ha.symm)⟩
  refine ((C.gauge_window_le_iff hγ hγw hφ l s).1 h.le).antisymm ?_
  by_contra hlt
  have h1 := not_le.1 hlt
  have := sq_im_sub_le_normSq_sub (CutCollar.norm_eq_one hφ (C.window (l, s)))
    (CutCollar.norm_eq_one hφ (C.window (l, a))) (C.re_window_pos l s) (C.re_window_pos l a) (by
      rw [C.im_window, C.im_window, abs_mul, abs_mul, ha]
      exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _))
  rw [show Complex.normSq (φ (C.window (l, a)).1 - 1) = γ from hga,
    show Complex.normSq (φ (C.window (l, s)).1 - 1) = γ from h, C.im_window, C.im_window] at this
  nlinarith [mul_lt_mul_of_pos_left (show s.1 ^ 2 < a.1 ^ 2 from sq_lt_sq.2 (ha.symm ▸ h1))
    (pow_pos C.width_pos 2)]

/-- The gauge is below `γ` exactly strictly within the wall. -/
theorem gauge_window_lt_iff (hφ : P.IsSheet φ) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    cutGauge φ (C.window (l, s)).1 < γ ↔ |s.1| < C.wall γ := by
  rw [lt_iff_le_and_ne, C.gauge_window_le_iff hγ hγw hφ, ne_eq,
    C.gauge_window_eq_iff hγ hγw hφ, ← ne_eq, ← lt_iff_le_and_ne]

end Canon.Sutured.CutCollar

end
