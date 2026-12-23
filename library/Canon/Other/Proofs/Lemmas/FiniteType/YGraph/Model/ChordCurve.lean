import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Fingers
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chords beside an ellipse and their images under a slam-dunk

In the plane of an ellipse the outside of the tube is the punctured disc coordinate, `u` going to
the point at ellipse radius `√v K v` in the direction of `u`, with `v = ‖u‖²`. A chord is the
image of a graph `u = Ξ t + t i` which is `c` far out, blended to the line farther out.

## Main definitions

* `Canon.YGraphModel.ringFactor`: the factor `K`.
* `Canon.YGraphModel.chordAt`, `Canon.YGraphModel.chord`: the curves.

## Main results

* `Canon.YGraphModel.IsChordProfile.injective_chord`,
  `Canon.YGraphModel.IsChordProfile.deriv_chord_ne_zero`
* `Canon.YGraphModel.exists_chordSize`: small constants for which a chord and a finger are graphs.
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Canon.YGraphModel

open UnknotTube (V)

/-! ### The factor -/

/-- The factor by which a point of the disc with squared radius `v` is scaled. -/
def ringFactor (v : ℝ) : ℝ := (√v)⁻¹ + 25 / 4 / √(49 + 576 * v)

/-- The derivative of the factor. -/
def ringSlope (v : ℝ) : ℝ :=
  -(1 / (2 * v * √v)) - 1800 / ((49 + 576 * v) * √(49 + 576 * v))

theorem ringFactor_pos {v : ℝ} (h : 0 < v) : 0 < ringFactor v := by
  rw [ringFactor]; positivity

theorem hasDerivAt_ringFactor {v : ℝ} (h : 0 < v) :
    HasDerivAt ringFactor (ringSlope v) v := by
  have hS : 0 < 49 + 576 * v := by linarith
  have h1 := (hasDerivAt_inv (sqrt_pos.2 h).ne').comp v (hasDerivAt_sqrt h.ne')
  have h2 := ((hasDerivAt_inv (sqrt_pos.2 hS).ne').comp v
    ((((hasDerivAt_id v).const_mul 576).const_add 49).sqrt hS.ne')).const_mul (25 / 4 : ℝ)
  refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun w => by simp [ringFactor, div_eq_mul_inv])
  have e := sq_sqrt h.le
  have e' := sq_sqrt hS.le
  simp only [ringSlope, id, e, e', mul_one]
  field_simp
  ring

theorem ringSlope_neg {v : ℝ} (h : 0 < v) : ringSlope v < 0 := by
  have : 0 < 1 / (2 * v * √v) := by positivity
  have : 0 < 1800 / ((49 + 576 * v) * √(49 + 576 * v)) := by positivity
  rw [ringSlope]; linarith

theorem ringFactor_add_slope {v : ℝ} (h : 0 < v) :
    0 < ringFactor v / 2 + v * ringSlope v := by
  have hS : 0 < 49 + 576 * v := by linarith
  have e : ringFactor v / 2 + v * ringSlope v =
      25 / 8 * 49 / ((49 + 576 * v) * √(49 + 576 * v)) := by
    rw [ringFactor, ringSlope]
    field_simp
    ring
  rw [e]; positivity

theorem contDiffAt_ringFactor {v : ℝ} (h : 0 < v) : ContDiffAt ℝ ∞ ringFactor v :=
  ((contDiffAt_id.sqrt h.ne').inv (sqrt_pos.2 h).ne').add
    (contDiffAt_const.div ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt
      (show 0 < 49 + 576 * v by linarith).ne')
      (sqrt_pos.2 (show 0 < 49 + 576 * v by linarith)).ne')

/-- The ellipse radius of a point of the disc with squared radius `v`. -/
def ringRadius (v : ℝ) : ℝ := √v * ringFactor v

theorem ringRadius_eq {v : ℝ} (h : 0 < v) :
    ringRadius v = 1 + 25 / 4 * √(v / (49 + 576 * v)) := by
  rw [ringRadius, ringFactor, sqrt_div h.le, mul_add, mul_inv_cancel₀ (sqrt_pos.2 h).ne']
  ring

theorem ringRadius_bounds {v : ℝ} (h : 0 < v) : 1 < ringRadius v ∧ ringRadius v < 121 / 96 := by
  rw [ringRadius_eq h]
  have h₀ : 0 < √(v / (49 + 576 * v)) := sqrt_pos.2 (by positivity)
  have h₁ : √(v / (49 + 576 * v)) < 1 / 24 := by
    rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]
    linarith
  constructor <;> linarith

theorem ringRadius_lt {v w : ℝ} (h : 0 < v) (hw : v < w) : ringRadius v < ringRadius w := by
  rw [ringRadius_eq h, ringRadius_eq (h.trans hw)]
  have : √(v / (49 + 576 * v)) < √(w / (49 + 576 * w)) :=
    sqrt_lt_sqrt (by positivity)
      ((div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith))
  linarith

theorem ringRadius_le {v w : ℝ} (h : 0 < v) (hw : v ≤ w) : ringRadius v ≤ ringRadius w :=
  (eq_or_lt_of_le hw).elim (fun e => e ▸ le_rfl) fun e => (ringRadius_lt h e).le

theorem abs_mul_ringFactor_le {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    |y| * ringFactor (x ^ 2 + y ^ 2) ≤ ringRadius (x ^ 2 + y ^ 2) :=
  mul_le_mul_of_nonneg_right (abs_le_sqrt (by nlinarith)) (ringFactor_pos h).le

theorem ringFactor_le_one {v : ℝ} (h : 4 ≤ v) : ringFactor v ≤ 1 := by
  have h2 : 2 ≤ √v := le_sqrt_of_sq_le (by linarith)
  have := (ringRadius_bounds (v := v) (by linarith)).2
  rw [ringRadius] at this
  nlinarith [ringFactor_pos (show 0 < v by linarith)]

/-- Along a graph which is constant the height rises. -/
theorem hasDerivAt_mul_ringFactor {c t : ℝ} (h : 0 < c ^ 2 + t ^ 2) :
    HasDerivAt (fun s => s * ringFactor (c ^ 2 + s ^ 2))
      (ringFactor (c ^ 2 + t ^ 2) + 2 * t ^ 2 * ringSlope (c ^ 2 + t ^ 2)) t ∧
      0 < ringFactor (c ^ 2 + t ^ 2) + 2 * t ^ 2 * ringSlope (c ^ 2 + t ^ 2) := by
  refine ⟨(((hasDerivAt_id t).mul (HasDerivAt.comp t (h₂ := ringFactor) (h := fun s => c ^ 2 + s ^
      2)
    (hasDerivAt_ringFactor h) (((hasDerivAt_id t).pow 2).const_add (c ^ 2)))).congr_deriv
      (by simp; ring)), ?_⟩
  nlinarith [ringFactor_add_slope h, ringSlope_neg h, sq_nonneg c]

/-! ### The curves -/

/-- The height of a chord at a time. -/
def chordHeight (T x t : ℝ) : ℝ :=
  t * (bump (t / (2 * T)) * ringFactor (x ^ 2 + t ^ 2) + (1 - bump (t / (2 * T))))

/-- The distance of a chord along its row at a time. -/
def chordSide (T x t : ℝ) : ℝ :=
  bump (t / T) * (2 * (ringFactor (x ^ 2 + t ^ 2) * x)) + (1 - bump (t / T)) * (7 / 3)

/-- A point of a chord. -/
def chordAt (j : Fin 3) (T x t : ℝ) : V := planar j (chordSide T x t) (chordHeight T x t)

/-- The chord with a given profile. -/
def chord (j : Fin 3) (T : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) : V := chordAt j T (Ξ t) t

theorem chord_middle {T : ℝ} (hT : 0 < T) (x : ℝ) {t : ℝ} (ht : |t| ≤ T) :
    chordSide T x t = 2 * (ringFactor (x ^ 2 + t ^ 2) * x) ∧
      chordHeight T x t = t * ringFactor (x ^ 2 + t ^ 2) := by
  have h₁ : bump (t / T) = 1 :=
    bump_eq_one (by rw [abs_div, abs_of_pos hT, div_le_one hT]; exact ht)
  have h₂ : bump (t / (2 * T)) = 1 := bump_eq_one (by
    rw [abs_div, abs_of_pos (show 0 < 2 * T by linarith), div_le_one (by linarith)]
    linarith)
  simp [chordSide, chordHeight, h₁, h₂]

theorem chordSide_far {T : ℝ} (hT : 0 < T) (x : ℝ) {t : ℝ} (ht : 3 / 2 * T ≤ |t|) :
    chordSide T x t = 7 / 3 := by
  rw [chordSide, bump_eq_zero (by rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; exact ht)]
  ring

theorem chordHeight_far {T : ℝ} (hT : 0 < T) (x : ℝ) {t : ℝ} (ht : 3 * T ≤ |t|) :
    chordHeight T x t = t := by
  rw [chordHeight, bump_eq_zero (by
    rw [abs_div, abs_of_pos (show 0 < 2 * T by linarith), le_div_iff₀ (by linarith)]
    linarith)]
  ring

/-- Either the chord is beyond its row's blend or it is no higher than the tube. -/
theorem chordSide_eq_or {T : ℝ} (hT : 0 < T) (x t : ℝ) (h : 0 < x ^ 2 + t ^ 2) :
    chordSide T x t = 7 / 3 ∨ |chordHeight T x t| < 121 / 96 := by
  rcases le_or_gt (2 * T) |t| with ht | ht
  · exact .inl (chordSide_far hT x (by linarith))
  · right
    rw [chordHeight, bump_eq_one (by
      rw [abs_div, abs_of_pos (show 0 < 2 * T by linarith), div_le_one (by linarith)]
      exact ht.le),
      sub_self, add_zero, one_mul, abs_mul, abs_of_pos (ringFactor_pos h)]
    exact (abs_mul_ringFactor_le h).trans_lt (ringRadius_bounds h).2

theorem chordHeight_eq_zero {T x t : ℝ} (h : 0 < x ^ 2 + t ^ 2) :
    chordHeight T x t = 0 ↔ t = 0 := by
  have hb := bump_mem (t / (2 * T))
  have hk := ringFactor_pos h
  have : 0 < bump (t / (2 * T)) * ringFactor (x ^ 2 + t ^ 2) + (1 - bump (t / (2 * T))) := by
    rcases eq_or_lt_of_le hb.1 with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_pos e hk, hb.2]
  simp [chordHeight, this.ne']

theorem chordSide_pos {T c t : ℝ} (hc : 0 < c) : 0 < chordSide T c t := by
  have hb := bump_mem (t / T)
  have hk := ringFactor_pos (show 0 < c ^ 2 + t ^ 2 by positivity)
  rw [chordSide]
  rcases eq_or_lt_of_le hb.1 with e | e
  · rw [← e]; norm_num
  · nlinarith [mul_pos e (mul_pos hk hc), hb.2]

theorem chord_zero {T : ℝ} (hT : 0 < T) (x : ℝ) :
    chordSide T x 0 = 2 * (ringFactor (x ^ 2) * x) := by
  simpa using (chord_middle hT x (t := 0) (by simpa using hT.le)).1

/-- At time zero the curves are beyond the ends of the ellipse. -/
theorem chord_zero_bounds {T : ℝ} (hT : 0 < T) {x : ℝ} :
    (0 < x → 2 < chordSide T x 0) ∧ (x < 0 → chordSide T x 0 < -2) ∧
      (0 < x → x < 1 → chordSide T x 0 < 5 / 2) := by
  rw [chord_zero hT]
  refine ⟨fun h => ?_, fun h => ?_, fun h h1 => ?_⟩
  · have := (ringRadius_bounds (pow_pos h 2)).1
    rw [ringRadius, sqrt_sq h.le] at this
    linarith
  · have hv : 0 < x ^ 2 := sq_pos_of_ne_zero h.ne
    have := (ringRadius_bounds hv).1
    rw [ringRadius, sqrt_sq_eq_abs, abs_of_neg h] at this
    linarith
  · have := ringRadius_lt (pow_pos h 2) (show x ^ 2 < 1 by nlinarith)
    have e : ringRadius 1 = 5 / 4 := by
      rw [ringRadius_eq one_pos, show (1 : ℝ) / (49 + 576 * 1) = (1 / 25) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
      norm_num
    rw [ringRadius, sqrt_sq h.le, e] at this
    linarith

theorem contDiffAt_chord {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {p : X} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (h : 0 < f p ^ 2 + g p ^ 2) :
    ContDiffAt ℝ ∞ (fun q => chordSide T (f q) (g q)) p ∧
      ContDiffAt ℝ ∞ (fun q => chordHeight T (f q) (g q)) p := by
  have hk : ContDiffAt ℝ ∞ (fun q => ringFactor (f q ^ 2 + g q ^ 2)) p :=
    ContDiffAt.comp p (g := ringFactor) (f := fun q => f q ^ 2 + g q ^ 2)
      (contDiffAt_ringFactor h) ((hf.pow 2).add (hg.pow 2))
  have hb : ∀ a : ℝ, ContDiffAt ℝ ∞ (fun q => bump (g q / a)) p := fun a =>
    contDiff_bump.contDiffAt.comp p (hg.div_const a)
  exact ⟨((hb T).mul (contDiffAt_const.mul (hk.mul hf))).add
      ((contDiffAt_const.sub (hb T)).mul contDiffAt_const),
    hg.mul (((hb _).mul hk).add (contDiffAt_const.sub (hb _)))⟩

/-- The height of a constant chord rises. -/
theorem deriv_chordHeight_pos {T c t : ℝ} (hT : 2 ≤ T) (hc : 0 < c ^ 2 + t ^ 2) :
    0 < deriv (chordHeight T c) t := by
  obtain ⟨hk, hk₀⟩ := hasDerivAt_mul_ringFactor hc
  have hb := (contDiff_bump.differentiable (by simp) (t / (2 * T))).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const (2 * T))
  have hY : HasDerivAt (chordHeight T c)
      (deriv bump (t / (2 * T)) * (1 / (2 * T)) * (t * ringFactor (c ^ 2 + t ^ 2) - t) +
        (bump (t / (2 * T)) * (ringFactor (c ^ 2 + t ^ 2) +
          2 * t ^ 2 * ringSlope (c ^ 2 + t ^ 2)) + (1 - bump (t / (2 * T))))) t := by
    refine (((hb.mul hk).add ((hb.const_sub 1).mul (hasDerivAt_id t))).congr_deriv ?_)
      |>.congr_of_eventuallyEq (.of_forall fun s => by simp [chordHeight]; ring)
    simp; ring
  rw [hY.deriv]
  have hb01 := bump_mem (t / (2 * T))
  have h1 : 0 < bump (t / (2 * T)) * (ringFactor (c ^ 2 + t ^ 2) +
      2 * t ^ 2 * ringSlope (c ^ 2 + t ^ 2)) + (1 - bump (t / (2 * T))) := by
    rcases eq_or_lt_of_le hb01.1 with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_pos e hk₀, hb01.2]
  have h2 : 0 ≤ deriv bump (t / (2 * T)) * (1 / (2 * T)) *
      (t * ringFactor (c ^ 2 + t ^ 2) - t) := by
    rcases lt_or_ge |t / (2 * T)| 1 with h | h
    · simp [deriv_bump_eq_zero (.inl h)]
    · rw [abs_div, abs_of_pos (show 0 < 2 * T by linarith), le_div_iff₀ (by linarith)] at h
      have hle := ringFactor_le_one (v := c ^ 2 + t ^ 2) (by nlinarith [sq_abs t])
      have hs : deriv bump (t / (2 * T)) * t ≤ 0 := by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · have hm : MonotoneOn bump (Iic 0) := fun a ha b hb hab =>
            bump_le_bump (by
              rw [abs_of_nonpos (show a ≤ 0 from ha), abs_of_nonpos (show b ≤ 0 from hb)]; linarith)
          have hq : t / (2 * T) < 0 := div_neg_of_neg_of_pos ht (by linarith)
          have := hm.derivWithin_nonneg (x := t / (2 * T))
          rw [derivWithin_of_mem_nhds (Iic_mem_nhds hq)] at this
          nlinarith
        · simp
        · have hm : AntitoneOn bump (Ici 0) := fun a ha b hb hab =>
            bump_le_bump (by
              rw [abs_of_nonneg (show 0 ≤ a from ha), abs_of_nonneg (show 0 ≤ b from hb)]; linarith)
          have hq : 0 < t / (2 * T) := by positivity
          have := hm.derivWithin_nonpos (x := t / (2 * T))
          rw [derivWithin_of_mem_nhds (Ici_mem_nhds hq)] at this
          nlinarith
      rw [show t * ringFactor (c ^ 2 + t ^ 2) - t = t * (ringFactor (c ^ 2 + t ^ 2) - 1) by ring]
      have : 0 < 1 / (2 * T) := by positivity
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hs this.le]
  linarith

/-- The constants of a chord: `c` is small and `T` large. -/
structure IsChordSize (c R T : ℝ) : Prop where
  pos : 0 < c
  lt_one : c < 1
  two_le : 2 ≤ R
  le : R + 3 ≤ T
  clear : ringRadius ((R + 2) ^ 2) < T * ringFactor (c ^ 2 + T ^ 2)

/-- A profile which is `c` from `R` on. -/
structure IsChordProfile (c R : ℝ) (Ξ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Ξ
  eq_far : ∀ t, R ≤ |t| → Ξ t = c
  bound : ∀ t, |Ξ t| ≤ 2
  ne_zero : Ξ 0 ≠ 0

theorem isChordProfile_const {c R : ℝ} (hc : 0 < c) (hc' : c ≤ 2) :
    IsChordProfile c R fun _ => c :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ => by rw [abs_of_pos hc]; exact hc', hc.ne'⟩

namespace IsChordProfile

variable {c R T : ℝ} {Ξ : ℝ → ℝ} (hΞ : IsChordProfile c R Ξ)

include hΞ

theorem sq_pos (t : ℝ) : 0 < Ξ t ^ 2 + t ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have := hΞ.ne_zero; positivity
  · positivity

theorem combine {Ξ' : ℝ → ℝ} (hΞ' : IsChordProfile c R Ξ') (h0 : 0 < Ξ 0 * Ξ' 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsChordProfile c R fun t => (1 - s) * Ξ t + s * Ξ' t where
  contDiff := (contDiff_const.mul hΞ.contDiff).add (contDiff_const.mul hΞ'.contDiff)
  eq_far t ht := by rw [hΞ.eq_far t ht, hΞ'.eq_far t ht]; ring
  bound t := by
    obtain ⟨hs₀, hs₁⟩ := hs
    have := abs_le.1 (hΞ.bound t)
    have := abs_le.1 (hΞ'.bound t)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  ne_zero h := by
    obtain ⟨hs₀, hs₁⟩ := hs
    have e : (1 - s) * Ξ 0 ^ 2 + s * (Ξ 0 * Ξ' 0) = 0 := by linear_combination Ξ 0 * h
    rcases eq_or_lt_of_le hs₀ with rfl | hp
    · simp [hΞ.ne_zero] at e
    · nlinarith [mul_pos hp h0, mul_nonneg (sub_nonneg.2 hs₁) (sq_nonneg (Ξ 0))]

theorem contDiff_chord (j : Fin 3) : ContDiff ℝ ∞ (chord j T Ξ) :=
  contDiff_planar j
    (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_chord hΞ.contDiff.contDiffAt contDiffAt_id (hΞ.sq_pos t)).1)
    (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_chord hΞ.contDiff.contDiffAt contDiffAt_id (hΞ.sq_pos t)).2)

variable (hS : IsChordSize c R T)

include hS

omit hΞ in
theorem strictMono_chordHeight : StrictMono (chordHeight T c) :=
  strictMono_of_deriv_pos fun _ =>
    deriv_chordHeight_pos (by linarith [hS.two_le, hS.le]) (by have := hS.pos; positivity)

omit hΞ in
/-- From `T` on the chord is above everything nearer. -/
theorem clear_far {t : ℝ} (ht : T < |t|) :
    ringRadius ((R + 2) ^ 2) < |chordHeight T c t| := by
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  have hm := strictMono_chordHeight hS
  have e := (chord_middle hT c (t := T) (by rw [abs_of_pos hT])).2
  have e' := (chord_middle hT c (t := -T) (by rw [abs_neg, abs_of_pos hT])).2
  rw [neg_sq] at e'
  rcases lt_abs.1 ht with h | h
  · exact lt_abs.2 (.inl ((e ▸ hS.clear).trans (hm h)))
  · refine lt_abs.2 (.inr ?_)
    have := hm (show t < -T by linarith)
    rw [e'] at this
    linarith [hS.clear]

theorem clear_near {t : ℝ} (ht : |t| ≤ R) :
    |chordHeight T (Ξ t) t| ≤ ringRadius ((R + 2) ^ 2) := by
  have hp := hΞ.sq_pos t
  rw [(chord_middle (by linarith [hS.two_le, hS.le]) _ (by linarith [hS.le])).2, abs_mul,
    abs_of_pos (ringFactor_pos hp)]
  refine (abs_mul_ringFactor_le hp).trans (ringRadius_le hp ?_)
  nlinarith [hΞ.bound t, sq_abs (Ξ t), sq_abs t, abs_nonneg (Ξ t), abs_nonneg t, hS.two_le]

/-- A chord is outside the ellipse. -/
theorem one_lt (t : ℝ) :
    1 < (chordSide T (Ξ t) t / 2) ^ 2 + chordHeight T (Ξ t) t ^ 2 := by
  have hp := hΞ.sq_pos t
  have hr := hS.two_le
  rcases le_or_gt |t| T with ht | ht
  · obtain ⟨e, e'⟩ := chord_middle (by linarith [hS.le]) (Ξ t) ht
    have := (ringRadius_bounds hp).1
    rw [ringRadius] at this
    have hq := sq_sqrt hp.le
    rw [e, e']
    calc (1 : ℝ) < (√(Ξ t ^ 2 + t ^ 2) * ringFactor (Ξ t ^ 2 + t ^ 2)) ^ 2 :=
          one_lt_pow₀ this two_ne_zero
      _ = _ := by rw [mul_pow, hq]; ring
  · rw [hΞ.eq_far t (by linarith [hS.le])]
    have := clear_far hS ht
    have := (ringRadius_bounds (v := (R + 2) ^ 2) (by positivity)).1
    nlinarith [sq_abs (chordHeight T c t), sq_nonneg (chordSide T c t / 2)]

theorem injective_chord (j : Fin 3) : Injective (chord j T Ξ) := by
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  intro t u h
  obtain ⟨ha, hb⟩ := planar_inj h
  by_cases hin : |t| ≤ T ∧ |u| ≤ T
  · obtain ⟨e₁, e₂⟩ := chord_middle hT (Ξ t) hin.1
    obtain ⟨e₁', e₂'⟩ := chord_middle hT (Ξ u) hin.2
    rw [e₁, e₁'] at ha
    rw [e₂, e₂'] at hb
    set v := Ξ t ^ 2 + t ^ 2 with hv
    set w := Ξ u ^ 2 + u ^ 2 with hw
    have hv0 : 0 < v := hΞ.sq_pos t
    have hw0 : 0 < w := hΞ.sq_pos u
    have hr : ringRadius v = ringRadius w := by
      refine (pow_left_inj₀ ?_ ?_ two_ne_zero).1 ?_
      · exact (mul_nonneg (sqrt_nonneg _) (ringFactor_pos hv0).le)
      · exact (mul_nonneg (sqrt_nonneg _) (ringFactor_pos hw0).le)
      rw [ringRadius, ringRadius, mul_pow, mul_pow, sq_sqrt hv0.le, sq_sqrt hw0.le]
      calc v * ringFactor v ^ 2 = (ringFactor v * Ξ t) ^ 2 + (t * ringFactor v) ^ 2 := by
            rw [hv]; ring
        _ = (ringFactor w * Ξ u) ^ 2 + (u * ringFactor w) ^ 2 := by
            rw [mul_left_cancel₀ two_ne_zero ha, hb]
        _ = _ := by rw [hw]; ring
    have hvw : v = w := by
      rcases lt_trichotomy v w with e | e | e
      · exact absurd hr (ringRadius_lt hv0 e).ne
      · exact e
      · exact absurd hr (ringRadius_lt hw0 e).ne'
    rw [hvw] at hb
    exact mul_right_cancel₀ (ringFactor_pos hw0).ne' hb
  · have hfar : R ≤ |t| ∧ R ≤ |u| := by
      by_contra hc
      rcases not_and_or.1 hc with hc | hc <;> rcases not_and_or.1 hin with hi | hi
      · linarith [hS.le]
      · have := hΞ.clear_near hS (le_of_not_ge hc)
        rw [hb, hΞ.eq_far u (by linarith [hS.le])] at this
        linarith [clear_far hS (not_le.1 hi)]
      · have := hΞ.clear_near hS (le_of_not_ge hc)
        rw [← hb, hΞ.eq_far t (by linarith [hS.le])] at this
        linarith [clear_far hS (not_le.1 hi)]
      · linarith [hS.le]
    rw [hΞ.eq_far t hfar.1, hΞ.eq_far u hfar.2] at hb
    exact (strictMono_chordHeight hS).injective hb

theorem deriv_chord_ne_zero (j : Fin 3) (t : ℝ) : deriv (chord j T Ξ) t ≠ 0 := by
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  have hX := (((contDiffAt_chord (T := T) hΞ.contDiff.contDiffAt contDiffAt_id
    (hΞ.sq_pos t)).1).differentiableAt (by simp)).hasDerivAt
  have hY := (((contDiffAt_chord (T := T) hΞ.contDiff.contDiffAt contDiffAt_id
    (hΞ.sq_pos t)).2).differentiableAt (by simp)).hasDerivAt
  intro e
  rw [show chord j T Ξ = fun s => planar j (chordSide T (Ξ s) (id s)) (chordHeight T (Ξ s) (id s))
    from rfl, (hasDerivAt_planar j hX hY).deriv] at e
  obtain ⟨eX, eY⟩ := planar_eq_zero e
  rcases lt_or_ge |t| T with ht | ht
  · have hev : ∀ᶠ s in 𝓝 t, |s| ≤ T :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono fun s hs => hs.le
    have hΞd := (hΞ.contDiff.differentiable (by simp) t).hasDerivAt
    have hv : HasDerivAt (fun s => Ξ s ^ 2 + s ^ 2) (2 * (Ξ t * deriv Ξ t + t)) t :=
      ((hΞd.pow 2).add ((hasDerivAt_id t).pow 2)).congr_deriv (by simp; ring)
    have hk := (hasDerivAt_ringFactor (hΞ.sq_pos t)).comp t hv
    have e₁ := ((hk.mul hΞd).const_mul 2).congr_of_eventuallyEq
      (f₁ := fun s => chordSide T (Ξ s) (id s))
      (hev.mono fun s hs => (chord_middle hT (Ξ s) hs).1)
    have e₂ := ((hasDerivAt_id t).mul hk).congr_of_eventuallyEq
      (f₁ := fun s => chordHeight T (Ξ s) (id s))
      (hev.mono fun s hs => (chord_middle hT (Ξ s) hs).2)
    rw [e₁.deriv] at eX
    rw [e₂.deriv] at eY
    simp only [comp_apply, id, one_mul] at eX eY
    have hpos := ringFactor_add_slope (hΞ.sq_pos t)
    set v := Ξ t ^ 2 + t ^ 2 with hv'
    have hzero : Ξ t * deriv Ξ t + t = 0 := by
      have : (Ξ t * deriv Ξ t + t) * (2 * (ringFactor v / 2 + v * ringSlope v)) = 0 := by
        rw [hv'] at eX eY ⊢
        linear_combination Ξ t / 2 * eX + t * eY
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    rw [hzero] at eY
    linarith [ringFactor_pos (hΞ.sq_pos t)]
  · have hev : (fun s => chordHeight T (Ξ s) (id s)) =ᶠ[𝓝 t] chordHeight T c :=
      (continuous_abs.continuousAt.eventually
        (lt_mem_nhds (show R < |t| by linarith [hS.le]))).mono fun s hs => by
          simp [hΞ.eq_far s (le_of_lt hs)]
    rw [hev.deriv_eq] at eY
    linarith [deriv_chordHeight_pos (t := t) (T := T) (c := c) (by linarith [hS.two_le, hS.le])
      (by have := hS.pos; positivity)]

end IsChordProfile

/-! ### Small constants -/

/-- The profile of the finger: `-c` in the middle, `c` from `3/2` on. -/
def fingerProfile (c t : ℝ) : ℝ := c * (1 - 2 * bump t)

theorem contDiff_fingerProfile : ContDiff ℝ ∞ fun x : ℝ × ℝ => fingerProfile x.1 x.2 :=
  contDiff_fst.mul (contDiff_const.sub (contDiff_const.mul (contDiff_bump.comp contDiff_snd)))

theorem isChordProfile_fingerProfile {c R : ℝ} (hc : 0 < c) (hc' : c ≤ 2) (hR : 2 ≤ R) :
    IsChordProfile c R (fingerProfile c) where
  contDiff := contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_bump))
  eq_far t ht := by rw [fingerProfile, bump_eq_zero (by linarith)]; ring
  bound t := by
    obtain ⟨h₀, h₁⟩ := bump_mem t
    rw [fingerProfile, abs_mul, abs_of_pos hc]
    have : |1 - 2 * bump t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - 2 * bump t)]
  ne_zero := by
    rw [fingerProfile, bump_eq_one (by norm_num)]
    norm_num [hc.ne']

/-- For small `c` the chord of the finger is a graph over the height. -/
theorem eventually_deriv_finger_pos {T : ℝ} (hT : 2 ≤ T) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t, 0 < deriv (fun s => chordHeight T (fingerProfile c s) s) t := by
  let F : ℝ × ℝ → ℝ := fun x => chordHeight T (fingerProfile x.1 x.2) x.2
  have hO : IsOpen {x : ℝ × ℝ | x.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hF : ContDiffOn ℝ ∞ F {x | x.2 ≠ 0} := fun x hx =>
    (contDiffAt_chord contDiff_fingerProfile.contDiffAt contDiffAt_snd
      (by have : x.2 ≠ 0 := hx; positivity)).2.contDiffWithinAt
  have hd : ∀ x : ℝ × ℝ, x.2 ≠ 0 →
      deriv (fun s => chordHeight T (fingerProfile x.1 s) s) x.2 = fderiv ℝ F x (0, 1) := by
    intro x hx
    have := ((hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt x.2 (f := fun s : ℝ => ((x.1, s) : ℝ × ℝ)) (l := F) this
      (HasDerivAt.prodMk (f₁ := fun _ : ℝ => x.1) (f₂ := fun s : ℝ => s)
        (hasDerivAt_const x.2 x.1) (hasDerivAt_id x.2))).deriv
  have hcont : ContinuousOn (fun x => fderiv ℝ F x (0, 1)) {x | x.2 ≠ 0} :=
    (hF.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  let K : Set ℝ := Icc (-(3 / 2)) (-1) ∪ Icc 1 (3 / 2)
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hmid : ∀ᶠ c in 𝓝 (0 : ℝ),
      ∀ t ∈ K, 0 < deriv (fun s => chordHeight T (fingerProfile c s) s) t := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    have ht0 : t ≠ 0 := by rcases ht with ⟨_, h⟩ | ⟨h, _⟩ <;> intro e <;> linarith
    have h0 : 0 < fderiv ℝ F (0, t) (0, 1) := by
      rw [← hd (0, t) ht0]
      have : (fun s => chordHeight T (fingerProfile 0 s) s) = chordHeight T 0 := by
        funext s; simp [fingerProfile]
      simp only
      rw [this]
      exact deriv_chordHeight_pos hT (by positivity)
    filter_upwards [(hcont.continuousAt (hO.mem_nhds ht0)).eventually (lt_mem_nhds h0),
      hO.mem_nhds ht0] with x hx hx2
    rwa [hd x hx2]
  filter_upwards [hmid.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with c hc hc0 t
  have hne : 0 < c ^ 2 + t ^ 2 := by have : (0 : ℝ) < c := hc0; positivity
  by_cases ht : t ∈ K
  · exact hc t ht
  have hsq : ∀ s, chordHeight T (-c) s = chordHeight T c s := fun s => by simp [chordHeight]
  have hev : (fun s => chordHeight T (fingerProfile c s) s) =ᶠ[𝓝 t] chordHeight T c := by
    rcases lt_or_ge |t| 1 with h | h
    · refine (continuous_abs.continuousAt.eventually (gt_mem_nhds h)).mono fun s hs => ?_
      simp only [fingerProfile, bump_eq_one hs.le]
      rw [← hsq s]
      ring_nf
    · have h' : 3 / 2 < |t| := by
        by_contra h'
        push Not at h'
        rcases le_abs.1 h with e | e
        · exact ht (.inr ⟨e, (le_abs_self t).trans h'⟩)
        · exact ht (.inl ⟨by linarith [neg_le_abs t], by linarith⟩)
      refine (continuous_abs.continuousAt.eventually (lt_mem_nhds h')).mono fun s hs => ?_
      simp only [fingerProfile, bump_eq_zero hs.le]
      ring_nf
  rw [hev.deriv_eq]
  exact deriv_chordHeight_pos hT hne

/-- Constants for which a chord and the chord of the finger are graphs. -/
theorem exists_chordSize {R : ℝ} (hR : 2 ≤ R) :
    ∃ c T, IsChordSize c R T ∧
      ∀ t, 0 < deriv (fun s => chordHeight T (fingerProfile c s) s) t := by
  set T := R + 3 with hT
  have hT0 : 0 < T := by linarith
  have h0 : ringRadius ((R + 2) ^ 2) < T * ringFactor (0 ^ 2 + T ^ 2) := by
    have := ringRadius_lt (show 0 < (R + 2) ^ 2 by positivity)
      (show (R + 2) ^ 2 < T ^ 2 by rw [hT]; nlinarith)
    simpa [ringRadius, sqrt_sq hT0.le] using this
  have hc : ContinuousAt (fun c : ℝ => T * ringFactor (c ^ 2 + T ^ 2)) 0 :=
    continuousAt_const.mul (ContinuousAt.comp (g := ringFactor) (f := fun c : ℝ => c ^ 2 + T ^ 2)
      (contDiffAt_ringFactor (show 0 < (0 : ℝ) ^ 2 + T ^ 2 by positivity)).continuousAt
      ((continuous_pow 2).add continuous_const).continuousAt)
  obtain ⟨c, hder, hclear, hc01⟩ := ((eventually_deriv_finger_pos (T := T) (by linarith)).and
    (((hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT one_pos))).exists
  exact ⟨c, T, ⟨hc01.1, hc01.2, hR, le_rfl, hclear⟩, hder⟩

end Canon.YGraphModel
