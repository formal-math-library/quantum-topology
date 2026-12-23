/-
The long trefoil inside the ball of twist spinning.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Partner
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A long trefoil

The polynomial long trefoil `(t³ - 3t, t⁴ - 4t², t⁵ - 10t)`, unchanged for `|t| ≤ 9/4` and bent to
the axis `(9t, 0, 0)` for `|t| ≥ 3`, and its copy `trefoilArc` in the open unit ball, which is the
first axis outside `|v| < 27/64` and has the second and third coordinate exchanged.

## Main results

* `SurfaceKnot.TwistSpun.injective_trefoilArc`, `SurfaceKnot.TwistSpun.deriv_trefoilArc_ne_zero`,
  `SurfaceKnot.TwistSpun.contDiff_trefoilArc`: it is a long knot;
* `SurfaceKnot.TwistSpun.trefoilY_sub`, `SurfaceKnot.TwistSpun.trefoilZ_sub`: its chords in the
  planes orthogonal to the axis.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace SurfaceKnot.TwistSpun

/-- One for `|t| ≤ 9/4`, zero for `|t| ≥ 3`. -/
def bend (t : ℝ) : ℝ := smoothTransition ((9 - t ^ 2) / (9 - 81 / 16))

/-- The first coordinate of the long trefoil. -/
def trefoilX (t : ℝ) : ℝ := 9 * t + bend t * (t ^ 3 - 12 * t)

/-- The second coordinate of the long trefoil. -/
def trefoilY (t : ℝ) : ℝ := bend t * (t ^ 4 - 4 * t ^ 2)

/-- The third coordinate of the long trefoil. -/
def trefoilZ (t : ℝ) : ℝ := bend t * (t ^ 5 - 10 * t)

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem bend_eq_one {t : ℝ} (ht : |t| ≤ 9 / 4) : bend t = 1 := by
  refine smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [sq_abs t, abs_nonneg t]

theorem bend_eq_zero {t : ℝ} (ht : 3 ≤ |t|) : bend t = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith [sq_abs t]

theorem bend_mem (t : ℝ) : bend t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem contDiff_trefoilX : ContDiff ℝ ∞ trefoilX :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_bend.mul ((contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)))

theorem contDiff_trefoilY : ContDiff ℝ ∞ trefoilY :=
  contDiff_bend.mul ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem contDiff_trefoilZ : ContDiff ℝ ∞ trefoilZ :=
  contDiff_bend.mul ((contDiff_id.pow 5).sub (contDiff_const.mul contDiff_id))

theorem trefoilX_eq {t : ℝ} (ht : |t| ≤ 9 / 4) : trefoilX t = cubic t := by
  simp only [trefoilX, cubic, bend_eq_one ht]; ring

theorem trefoilY_eq {t : ℝ} (ht : |t| ≤ 9 / 4) : trefoilY t = t ^ 4 - 4 * t ^ 2 := by
  simp only [trefoilY, bend_eq_one ht, one_mul]

theorem trefoilZ_eq {t : ℝ} (ht : |t| ≤ 9 / 4) : trefoilZ t = t ^ 5 - 10 * t := by
  simp only [trefoilZ, bend_eq_one ht, one_mul]

theorem eventually_abs_le {t : ℝ} (ht : |t| < 9 / 4) : ∀ᶠ s in nhds t, |s| ≤ 9 / 4 :=
  (continuous_abs.tendsto t).eventually (Iic_mem_nhds ht)

theorem hasDerivAt_trefoilX {t : ℝ} (ht : |t| < 9 / 4) :
    HasDerivAt trefoilX (3 * t ^ 2 - 3) t := by
  have h := (hasDerivAt_pow 3 t).sub ((hasDerivAt_id' t).const_mul 3)
  exact (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
    ((eventually_abs_le ht).mono fun s hs => trefoilX_eq hs)

theorem hasDerivAt_trefoilY {t : ℝ} (ht : |t| < 9 / 4) :
    HasDerivAt trefoilY (4 * t ^ 3 - 8 * t) t := by
  have h := (hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 2 t).const_mul 4)
  exact (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
    ((eventually_abs_le ht).mono fun s hs => trefoilY_eq hs)

theorem hasDerivAt_trefoilZ {t : ℝ} (ht : |t| < 9 / 4) :
    HasDerivAt trefoilZ (5 * t ^ 4 - 10) t := by
  have h := (hasDerivAt_pow 5 t).sub ((hasDerivAt_id' t).const_mul 10)
  exact (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
    ((eventually_abs_le ht).mono fun s hs => trefoilZ_eq hs)

theorem deriv_trefoilX_pos {t : ℝ} (ht : 2 ≤ |t|) : 0 < deriv trefoilX t := by
  have hs := (smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have hd := ((hasDerivAt_id' t).const_mul 9).add
    (((hs ((9 - t ^ 2) / (9 - 81 / 16))).hasDerivAt.comp t
        (((hasDerivAt_pow 2 t).const_sub 9).div_const _)).mul
      ((hasDerivAt_pow 3 t).sub ((hasDerivAt_id' t).const_mul 12)))
  have he : deriv trefoilX t = _ := hd.deriv
  rw [he]
  simp only [Function.comp_apply, Pi.sub_apply, mul_one, Nat.cast_ofNat]
  have h4 : 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
  have hb := smoothTransition.nonneg ((9 - t ^ 2) / (9 - 81 / 16))
  have hd0 := smoothTransition.monotone.deriv_nonneg (x := (9 - t ^ 2) / (9 - 81 / 16))
  have h2 : 0 ≤ deriv smoothTransition ((9 - t ^ 2) / (9 - 81 / 16)) * (t ^ 2 * (12 - t ^ 2)) := by
    rcases le_or_gt (t ^ 2) 12 with h | h
    · exact mul_nonneg hd0 (mul_nonneg (sq_nonneg t) (sub_nonneg.2 h))
    · have hneg : (9 - t ^ 2) / (9 - 81 / 16) < (0 : ℝ) :=
        div_neg_of_neg_of_pos (by linarith) (by norm_num)
      have : smoothTransition =ᶠ[nhds ((9 - t ^ 2) / (9 - 81 / 16))] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hneg] with x hx
        exact smoothTransition.zero_of_nonpos (le_of_lt hx)
      rw [this.deriv_eq, deriv_const, zero_mul]
  norm_num at h2 hb ⊢
  nlinarith [mul_nonneg hb (sub_nonneg.2 h4)]

theorem strictMonoOn_trefoilX_Ici : StrictMonoOn trefoilX (Ici 2) :=
  strictMonoOn_of_deriv_pos (convex_Ici 2) contDiff_trefoilX.continuous.continuousOn fun t ht => by
    rw [interior_Ici, mem_Ioi] at ht
    exact deriv_trefoilX_pos (ht.le.trans (le_abs_self t))

theorem strictMonoOn_trefoilX_Iic : StrictMonoOn trefoilX (Iic (-2)) :=
  strictMonoOn_of_deriv_pos (convex_Iic (-2)) contDiff_trefoilX.continuous.continuousOn
    fun t ht => by
    rw [interior_Iic, mem_Iio] at ht
    exact deriv_trefoilX_pos ((le_neg.1 ht.le).trans (neg_le_abs t))

theorem abs_cubic_le {t : ℝ} (ht : |t| ≤ 2) : |cubic t| ≤ 2 := by
  have h1 := abs_le.1 ht
  rw [abs_le, cubic]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (t - 1)) (show (0 : ℝ) ≤ t + 2 by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg (t + 1)) (show (0 : ℝ) ≤ 2 - t by linarith)]

theorem two_lt_trefoilX {t : ℝ} (ht : 2 < t) : 2 < trefoilX t := by
  have := strictMonoOn_trefoilX_Ici self_mem_Ici ht.le ht
  rw [trefoilX_eq (by norm_num)] at this
  norm_num [cubic] at this
  exact this

theorem trefoilX_lt_neg_two {t : ℝ} (ht : t < -2) : trefoilX t < -2 := by
  have := strictMonoOn_trefoilX_Iic (mem_Iic.2 ht.le) self_mem_Iic ht
  rw [trefoilX_eq (t := -2) (by norm_num)] at this
  norm_num [cubic] at this
  exact this

theorem two_lt_abs_trefoilX {t : ℝ} (ht : 2 < |t|) : 2 < |trefoilX t| := by
  rcases lt_abs.1 ht with h | h
  · exact (two_lt_trefoilX h).trans_le (le_abs_self _)
  · exact (lt_neg.1 (trefoilX_lt_neg_two (lt_neg.1 h))).trans_le (neg_le_abs _)

/-- Points with the same first coordinate are equal or lie in one plane of the polynomial
trefoil. -/
theorem eq_or_of_trefoilX_eq {s t : ℝ} (h : trefoilX s = trefoilX t) :
    s = t ∨ |s| ≤ 2 ∧ |t| ≤ 2 ∧ cubic s = cubic t := by
  rcases le_or_gt |t| 2 with ht | ht
  · rcases le_or_gt |s| 2 with hs | hs
    · refine Or.inr ⟨hs, ht, ?_⟩
      rwa [trefoilX_eq (by linarith), trefoilX_eq (by linarith)] at h
    · have := two_lt_abs_trefoilX hs
      rw [h, trefoilX_eq (by linarith)] at this
      linarith [abs_cubic_le ht]
  · rcases le_or_gt |s| 2 with hs | hs
    · have := two_lt_abs_trefoilX ht
      rw [← h, trefoilX_eq (by linarith)] at this
      linarith [abs_cubic_le hs]
    · left
      rcases lt_abs.1 ht with ht' | ht' <;> rcases lt_abs.1 hs with hs' | hs'
      · exact strictMonoOn_trefoilX_Ici.injOn hs'.le ht'.le h
      · linarith [two_lt_trefoilX ht', trefoilX_lt_neg_two (lt_neg.1 hs')]
      · linarith [two_lt_trefoilX hs', trefoilX_lt_neg_two (lt_neg.1 ht')]
      · exact strictMonoOn_trefoilX_Iic.injOn (le_neg.1 hs'.le) (le_neg.1 ht'.le) h

theorem trefoilY_sub {s t : ℝ} (hs : |s| ≤ 9 / 4) (ht : |t| ≤ 9 / 4)
    (h : s ^ 2 + s * t + t ^ 2 = 3) :
    trefoilY t - trefoilY s = (t - s) * chordP (-t - s) := by
  rw [trefoilY_eq hs, trefoilY_eq ht, chordP]
  linear_combination (2 * (t - s) * (t + s)) * h

theorem trefoilZ_sub {s t : ℝ} (hs : |s| ≤ 9 / 4) (ht : |t| ≤ 9 / 4)
    (h : s ^ 2 + s * t + t ^ 2 = 3) :
    trefoilZ t - trefoilZ s = -((t - s) * chordQ (-t - s)) := by
  rw [trefoilZ_eq hs, trefoilZ_eq ht, chordQ]
  linear_combination ((t - s) * (2 * s ^ 2 + 3 * s * t + 2 * t ^ 2 + 3)) * h

theorem injective_trefoil :
    Function.Injective fun t => (trefoilX t, trefoilY t, trefoilZ t) := fun s t e => by
  simp only [Prod.mk.injEq] at e
  obtain ⟨hX, hY, hZ⟩ := e
  by_contra hne
  obtain ⟨hs, ht, hc⟩ := (eq_or_of_trefoilX_eq hX).resolve_left hne
  have hq : s ^ 2 + s * t + t ^ 2 = 3 := by
    have := cubic_sub s t
    rw [hc, sub_self] at this
    linarith [(mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 hne)]
  have h1 := trefoilY_sub (s := s) (t := t) (by linarith) (by linarith) hq
  have h2 := trefoilZ_sub (s := s) (t := t) (by linarith) (by linarith) hq
  rw [hY, sub_self, eq_comm, mul_eq_zero] at h1
  rw [hZ, sub_self, eq_comm, neg_eq_zero, mul_eq_zero] at h2
  have hts : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have := chordNormSq_pos (-t - s)
  simp [chordNormSq, h1.resolve_left hts, h2.resolve_left hts] at this

/-- The long trefoil in the unit ball about the origin, the first axis outside `|v| < 27/64`. -/
def trefoilArc (v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[trefoilX (64 * v / 9) / 64, trefoilZ (64 * v / 9) / 1024, trefoilY (64 * v / 9) / 1024]

theorem contDiff_trefoilArc : ContDiff ℝ ∞ trefoilArc := by
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  have h : ContDiff ℝ ∞ fun v : ℝ => 64 * v / 9 :=
    (contDiff_const.mul contDiff_id).div_const _
  fin_cases i
  · exact (contDiff_trefoilX.comp h).div_const _
  · exact (contDiff_trefoilZ.comp h).div_const _
  · exact (contDiff_trefoilY.comp h).div_const _

theorem trefoilArc_eq_axis {v : ℝ} (hv : 27 / 64 ≤ |v|) :
    trefoilArc v = EuclideanSpace.single 0 v := by
  have h : bend (64 * v / 9) = 0 := bend_eq_zero (by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
      abs_of_pos (by norm_num : (0 : ℝ) < 9), le_div_iff₀ (by norm_num)]
    linarith)
  ext i
  fin_cases i <;> simp [trefoilArc, trefoilX, trefoilY, trefoilZ, h]; ring

theorem injective_trefoilArc : Function.Injective trefoilArc := fun v w e => by
  have h := injective_trefoil (a₁ := 64 * v / 9) (a₂ := 64 * w / 9) (by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp [trefoilArc] at h0 h1 h2
    simp only [Prod.mk.injEq]
    exact ⟨h0, h2, h1⟩)
  linarith

/-- The velocity of the long trefoil has a non-zero first or second coordinate. -/
theorem deriv_trefoil_ne_zero (t : ℝ) : deriv trefoilX t ≠ 0 ∨ deriv trefoilY t ≠ 0 := by
  rcases le_or_gt 2 |t| with h | h
  · exact Or.inl (deriv_trefoilX_pos h).ne'
  · rw [(hasDerivAt_trefoilX (by linarith)).deriv, (hasDerivAt_trefoilY (by linarith)).deriv]
    by_contra hc
    push Not at hc
    have : t = 0 := by linear_combination (-1 / 4 : ℝ) * hc.2 + (t / 3) * hc.1
    rw [this] at hc
    norm_num at hc

theorem deriv_trefoilArc_ne_zero (v : ℝ) : deriv trefoilArc v ≠ 0 := fun e => by
  have h := ((contDiff_trefoilArc.differentiable (by simp)) v).hasDerivAt
  rw [e] at h
  have hs : HasDerivAt (fun v : ℝ => 64 * v / 9) (64 * 1 / 9) v :=
    ((hasDerivAt_id' v).const_mul 64).div_const 9
  have hzero : ∀ (i : Fin 3) (f : ℝ → ℝ) (c : ℝ), c ≠ 0 → Differentiable ℝ f →
      (∀ w, trefoilArc w i = f (64 * w / 9) / c) → deriv f (64 * v / 9) = 0 :=
    fun i f c hc hf hi => by
    have hp := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt v h
    have hq := (((hf _).hasDerivAt.comp v hs).div_const c)
    have := (hp.congr_of_eventuallyEq (f₁ := fun w => f (64 * w / 9) / c)
      (Filter.Eventually.of_forall fun w => (hi w).symm)).unique hq
    simpa [hc] using this.symm
  rcases deriv_trefoil_ne_zero (64 * v / 9) with h' | h'
  · exact h' (hzero 0 trefoilX 64 (by norm_num) (contDiff_trefoilX.differentiable (by simp))
      fun w => by simp [trefoilArc])
  · exact h' (hzero 2 trefoilY 1024 (by norm_num) (contDiff_trefoilY.differentiable (by simp))
      fun w => by simp [trefoilArc])

theorem norm_trefoilArc_lt {v : ℝ} (hv : |v| < 1) : ‖trefoilArc v‖ < 1 := by
  rcases le_or_gt (27 / 64) |v| with h | h
  · rw [trefoilArc_eq_axis h]
    simpa using hv
  · set t := 64 * v / 9 with ht
    have ht3 : t ∈ Icc (-3) 3 := by
      have := abs_lt.1 h
      constructor <;> linarith
    obtain ⟨b0, b1⟩ := bend_mem t
    have hX : |trefoilX t| ≤ 27 := by
      rcases le_or_gt |t| 2 with h2 | h2
      · rw [trefoilX_eq (by linarith)]
        linarith [abs_cubic_le h2]
      · have e3 : trefoilX 3 = 27 := by
          simp [trefoilX, bend_eq_zero (t := 3) (by norm_num)]; norm_num
        have e3' : trefoilX (-3) = -27 := by
          simp [trefoilX, bend_eq_zero (t := -3) (by norm_num)]; norm_num
        rcases lt_abs.1 h2 with h2 | h2
        · rw [abs_of_pos (by linarith [two_lt_trefoilX h2])]
          exact e3 ▸ strictMonoOn_trefoilX_Ici.monotoneOn h2.le (by norm_num) ht3.2
        · rw [abs_of_neg (by linarith [trefoilX_lt_neg_two (lt_neg.1 h2)])]
          linarith [e3' ▸ strictMonoOn_trefoilX_Iic.monotoneOn (by norm_num : (-3 : ℝ) ∈ Iic (-2))
            (le_neg.1 h2.le) ht3.1]
    have hY : |trefoilY t| ≤ 81 := by
      rw [trefoilY, abs_mul, abs_of_nonneg b0]
      refine (mul_le_of_le_one_left (abs_nonneg _) b1).trans (abs_le.2 ?_)
      have : t ^ 2 ≤ 9 := by nlinarith [ht3.1, ht3.2]
      constructor <;> nlinarith [sq_nonneg (t ^ 2 - 2), sq_nonneg t]
    have hZ : |trefoilZ t| ≤ 273 := by
      rw [trefoilZ, abs_mul, abs_of_nonneg b0]
      refine (mul_le_of_le_one_left (abs_nonneg _) b1).trans ?_
      have := abs_le.2 ⟨ht3.1, ht3.2⟩
      calc |t ^ 5 - 10 * t| ≤ |t ^ 5| + |10 * t| := abs_sub _ _
        _ = |t| ^ 5 + 10 * |t| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        _ ≤ 3 ^ 5 + 10 * 3 := by gcongr
        _ = 273 := by norm_num
    rw [EuclideanSpace.norm_eq, sqrt_lt' one_pos]
    simp [trefoilArc, Fin.sum_univ_three, ← ht]
    nlinarith [abs_le.1 hX, abs_le.1 hY, abs_le.1 hZ]

end SurfaceKnot.TwistSpun
