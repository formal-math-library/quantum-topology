import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodyProfile

/-!
# A push towards the inner circle along the sides of the model knot

On the pairs of complex numbers the shears of the levels turn either number by an angle that
depends on the other one and on the distance from the inner circle. Conjugated by them, the changes
of the distance push space off the outer circle towards the inner circle along the lines that are
vertical in straight coordinates.

## Main definitions

* `Canon.PretzelTwoThree.straightenPair`
* `Canon.PretzelTwoThree.pushPair`
* `Canon.PretzelTwoThree.spaceDomain`
* `Canon.PretzelTwoThree.pushMap`

## Main results

* `Canon.PretzelTwoThree.pushPair_torusPair`
* `Canon.PretzelTwoThree.contDiffAt_pushMap`
* `Canon.PretzelTwoThree.pullMap_pushMap`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

lemma unitLoop_add (a b : ℝ) : unitLoop (a + b) = unitLoop a * unitLoop b := by
  rw [unitLoop_eq, unitLoop_eq, unitLoop_eq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma unitLoop_zero : unitLoop 0 = 1 := by simp [unitLoop_eq]

/-! ### Amplitudes and turns -/

/-- A smooth amplitude that vanishes up to the distance `1/5`. -/
def IsAmplitude (a : ℝ → ℝ) : Prop := ContDiff ℝ ∞ a ∧ ∀ r ≤ 1 / 5, a r = 0

lemma IsAmplitude.neg {a : ℝ → ℝ} (h : IsAmplitude a) : IsAmplitude (-a) :=
  ⟨h.1.neg, fun r hr => by simp [h.2 r hr]⟩

lemma isAmplitude_levelAmp {a b : ℝ} (ha : 22 / 100 ≤ a) (hab : a < b) (hb : b < 1 / 2) (c : ℝ) :
    IsAmplitude fun r => c * levelAmp a b r :=
  ⟨contDiff_const.mul (contDiff_levelAmp (by linarith) hab hb),
    fun r hr => by simp [levelAmp_of_le ha hab hr]⟩

lemma IsAmplitude.contDiff_norm {a : ℝ → ℝ} (h : IsAmplitude a) :
    ContDiff ℝ ∞ fun z : ℂ => a ‖z‖ := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.isOpen_preimage _ (isOpen_Iio (a := (1 / 5 : ℝ)))).mem_nhds
      (show ‖(0 : ℂ)‖ ∈ Iio (1 / 5 : ℝ) by simp)] with y hy
    exact h.2 _ (le_of_lt hy)
  · exact h.1.contDiffAt.comp z (contDiffAt_norm ℝ hz)

/-- One in the direction `i`, zero in the direction `-i`. -/
def phaseStep (z : ℂ) : ℝ := step (-1 / 2) (1 / 2) (z.im / ‖z‖)

lemma contDiffAt_phaseStep {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ phaseStep z :=
  (contDiff_step _ _).contDiffAt.comp z
    ((Complex.imCLM.contDiff.contDiffAt).div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz))

/-- The first number turned by the amplitude at the second one times its step. -/
def alongTurn (a : ℝ → ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 * unitLoop (a ‖z.2‖ * phaseStep z.2), z.2)

/-- The second number turned by the amplitude at it times the step of the first one. -/
def aroundTurn (a : ℝ → ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1, z.2 * unitLoop (a ‖z.2‖ * phaseStep (-z.1)))

/-- The pairs off the outer circle. -/
def pairDomain : Set (ℂ × ℂ) := {z | z.1 ≠ 0 ∧ ‖z.2‖ < 1}

variable {a : ℝ → ℝ} {z : ℂ × ℂ}

lemma norm_alongTurn (z : ℂ × ℂ) :
    ‖(alongTurn a z).1‖ = ‖z.1‖ ∧ ‖(alongTurn a z).2‖ = ‖z.2‖ := by
  simp [alongTurn, norm_unitLoop]

lemma norm_aroundTurn (z : ℂ × ℂ) :
    ‖(aroundTurn a z).1‖ = ‖z.1‖ ∧ ‖(aroundTurn a z).2‖ = ‖z.2‖ := by
  simp [aroundTurn, norm_unitLoop]

lemma alongTurn_neg (z : ℂ × ℂ) : alongTurn (-a) (alongTurn a z) = z := by
  simp [alongTurn, mul_assoc, ← unitLoop_add, unitLoop_zero]

lemma aroundTurn_neg (z : ℂ × ℂ) : aroundTurn (-a) (aroundTurn a z) = z := by
  simp [aroundTurn, norm_unitLoop, mul_assoc, ← unitLoop_add, unitLoop_zero]

lemma contDiffAt_alongTurn (ha : IsAmplitude a) (z : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (alongTurn a) z := by
  refine (ContDiffAt.mul contDiffAt_fst (contDiff_unitLoop.contDiffAt.comp z ?_)).prodMk
    contDiffAt_snd
  rcases eq_or_ne z.2 0 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_norm.comp continuous_snd).isOpen_preimage _
      (isOpen_Iio (a := (1 / 5 : ℝ)))).mem_nhds
      (show ‖z.2‖ ∈ Iio (1 / 5 : ℝ) by simp [h])] with y hy
    simp [ha.2 _ (le_of_lt (mem_preimage.1 hy) : ‖y.2‖ ≤ 1 / 5)]
  · exact (ha.contDiff_norm.contDiffAt.comp z contDiffAt_snd).mul
      ((contDiffAt_phaseStep h).comp z contDiffAt_snd)

lemma contDiffAt_aroundTurn (ha : IsAmplitude a) (hz : z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (aroundTurn a) z :=
  contDiffAt_fst.prodMk (contDiffAt_snd.mul (contDiff_unitLoop.contDiffAt.comp z
    ((ha.contDiff_norm.contDiffAt.comp z contDiffAt_snd).mul
      ((contDiffAt_phaseStep (neg_ne_zero.2 hz)).comp z
        (f := fun y : ℂ × ℂ => -y.1) contDiffAt_fst.neg))))

/-- The shears of the levels at every distance, on pairs. -/
def straightenPair (n : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  aroundTurn (fun r => 1 * levelAmp (34 / 100) (37 / 100) r)
    (alongTurn (fun r => n * levelAmp (30 / 100) (33 / 100) r)
      (aroundTurn (fun r => 1 * levelAmp (26 / 100) (29 / 100) r)
        (alongTurn (fun r => 1 * levelAmp (22 / 100) (25 / 100) r) z)))

/-- The opposite shears, on pairs. -/
def unstraightenPair (n : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  alongTurn (-fun r => 1 * levelAmp (22 / 100) (25 / 100) r)
    (aroundTurn (-fun r => 1 * levelAmp (26 / 100) (29 / 100) r)
      (alongTurn (-fun r => n * levelAmp (30 / 100) (33 / 100) r)
        (aroundTurn (-fun r => 1 * levelAmp (34 / 100) (37 / 100) r) z)))

variable {n : ℤ}

lemma norm_straightenPair (z : ℂ × ℂ) :
    ‖(straightenPair n z).1‖ = ‖z.1‖ ∧ ‖(straightenPair n z).2‖ = ‖z.2‖ := by
  simp only [straightenPair, (norm_alongTurn _).1, (norm_alongTurn _).2, (norm_aroundTurn _).1,
    (norm_aroundTurn _).2, and_self]

lemma norm_unstraightenPair (z : ℂ × ℂ) :
    ‖(unstraightenPair n z).1‖ = ‖z.1‖ ∧ ‖(unstraightenPair n z).2‖ = ‖z.2‖ := by
  simp only [unstraightenPair, (norm_alongTurn _).1, (norm_alongTurn _).2, (norm_aroundTurn _).1,
    (norm_aroundTurn _).2, and_self]

lemma unstraightenPair_straightenPair (z : ℂ × ℂ) :
    unstraightenPair n (straightenPair n z) = z := by
  rw [unstraightenPair, straightenPair, aroundTurn_neg, alongTurn_neg, aroundTurn_neg,
    alongTurn_neg]

lemma straightenPair_unstraightenPair (z : ℂ × ℂ) :
    straightenPair n (unstraightenPair n z) = z := by
  have h : ∀ {b : ℝ → ℝ} (y : ℂ × ℂ),
      alongTurn b (alongTurn (-b) y) = y ∧ aroundTurn b (aroundTurn (-b) y) = y := fun {b} y =>
    ⟨by simpa using alongTurn_neg (a := -b) y, by simpa using aroundTurn_neg (a := -b) y⟩
  rw [unstraightenPair, straightenPair, (h _).1, (h _).2, (h _).1, (h _).2]

lemma contDiffAt_straightenPair (hz : z.1 ≠ 0) : ContDiffAt ℝ ∞ (straightenPair n) z := by
  have h1 := isAmplitude_levelAmp (a := 22 / 100) (b := 25 / 100) le_rfl (by norm_num)
    (by norm_num) 1
  have h2 := isAmplitude_levelAmp (a := 26 / 100) (b := 29 / 100) (by norm_num) (by norm_num)
    (by norm_num) 1
  have h3 := isAmplitude_levelAmp (a := 30 / 100) (b := 33 / 100) (by norm_num) (by norm_num)
    (by norm_num) n
  have h4 := isAmplitude_levelAmp (a := 34 / 100) (b := 37 / 100) (by norm_num) (by norm_num)
    (by norm_num) 1
  refine (contDiffAt_aroundTurn h4 ?_).comp z ((contDiffAt_alongTurn h3 _).comp z
    ((contDiffAt_aroundTurn h2 ?_).comp z (contDiffAt_alongTurn h1 z)))
  · refine norm_ne_zero_iff.1 ?_
    rw [(norm_alongTurn _).1, (norm_aroundTurn _).1, (norm_alongTurn _).1]
    exact norm_ne_zero_iff.2 hz
  · refine norm_ne_zero_iff.1 ?_
    rw [(norm_alongTurn _).1]
    exact norm_ne_zero_iff.2 hz

lemma contDiffAt_unstraightenPair (hz : z.1 ≠ 0) : ContDiffAt ℝ ∞ (unstraightenPair n) z := by
  have h1 := (isAmplitude_levelAmp (a := 22 / 100) (b := 25 / 100) le_rfl (by norm_num)
    (by norm_num) 1).neg
  have h2 := (isAmplitude_levelAmp (a := 26 / 100) (b := 29 / 100) (by norm_num) (by norm_num)
    (by norm_num) 1).neg
  have h3 := (isAmplitude_levelAmp (a := 30 / 100) (b := 33 / 100) (by norm_num) (by norm_num)
    (by norm_num) n).neg
  have h4 := (isAmplitude_levelAmp (a := 34 / 100) (b := 37 / 100) (by norm_num) (by norm_num)
    (by norm_num) 1).neg
  refine (contDiffAt_alongTurn h1 _).comp z ((contDiffAt_aroundTurn h2 ?_).comp z
    ((contDiffAt_alongTurn h3 _).comp z (contDiffAt_aroundTurn h4 hz)))
  refine norm_ne_zero_iff.1 ?_
  rw [(norm_alongTurn _).1, (norm_aroundTurn _).1]
  exact norm_ne_zero_iff.2 hz

/-! ### The change of the distance -/

/-- The pair whose distance from the inner circle is changed by `φ`, with the same two angles. -/
def radialScale (φ : ℝ → ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 * ((√(1 - φ ‖z.2‖ ^ 2) / √(1 - ‖z.2‖ ^ 2) : ℝ) : ℂ), z.2 * ((φ ‖z.2‖ / ‖z.2‖ : ℝ) : ℂ))

lemma contDiffAt_radialScale {Φ : ℝ → ℝ → ℝ} (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 p.2)
    (hΦ0 : ∀ t, ∀ r ≤ 1 / 5, Φ t r = r) {x : ℝ × ℂ × ℂ} (hz : x.2 ∈ pairDomain)
    (h1 : Φ x.1 ‖x.2.2‖ ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => radialScale (Φ x.1) x.2) x := by
  have hr : 0 < 1 - ‖x.2.2‖ ^ 2 := by nlinarith [hz.2, norm_nonneg x.2.2]
  rcases eq_or_ne x.2.2 0 with h | h
  · refine (contDiffAt_snd : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => x.2) x).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_norm.comp (continuous_snd.comp continuous_snd)).isOpen_preimage _
      (isOpen_Iio (a := (1 / 5 : ℝ)))).mem_nhds
      (show ‖x.2.2‖ ∈ Iio (1 / 5 : ℝ) by simp [h])] with y hy
    replace hy : ‖y.2.2‖ < 1 / 5 := hy
    have hy0 := norm_nonneg y.2.2
    rw [radialScale, hΦ0 _ _ hy.le, div_self (sqrt_pos.2 (by nlinarith)).ne']
    refine Prod.ext (by simp) ?_
    rcases eq_or_ne y.2.2 0 with e | e
    · simp [e]
    · simp [norm_ne_zero_iff.2 e]
  · have hn : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => ‖x.2.2‖) x :=
      (contDiffAt_snd.snd).norm ℝ h
    have hφ : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => Φ x.1 ‖x.2.2‖) x :=
      hΦ.contDiffAt.comp x (contDiffAt_fst.prodMk hn)
    exact (contDiffAt_snd.fst.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (((contDiffAt_const.sub (hφ.pow 2)).sqrt (sub_pos.2 h1).ne').div
          ((contDiffAt_const.sub (hn.pow 2)).sqrt hr.ne') (sqrt_pos.2 hr).ne'))).prodMk
      (contDiffAt_snd.snd.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (hφ.div hn (norm_ne_zero_iff.2 h))))

lemma norm_radialScale {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hφ : 0 ≤ φ ‖z.2‖) :
    ‖(radialScale φ z).2‖ = φ ‖z.2‖ ∧
      ‖(radialScale φ z).1‖ = ‖z.1‖ * (√(1 - φ ‖z.2‖ ^ 2) / √(1 - ‖z.2‖ ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rw [radialScale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ‖z.2‖ 0 with e | e
    · rw [e, h0, zero_mul]
    · field_simp
  · rw [radialScale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The push of the time `t`, on pairs. -/
def pushPair (n : ℤ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  straightenPair n (radialScale (pushRadius t) (unstraightenPair n z))

/-- The inverse of the push, on pairs. -/
def pullPair (n : ℤ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  straightenPair n (radialScale (pullRadius t) (unstraightenPair n z))

lemma pushRadius_sq_lt_one (t : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : pushRadius t r ^ 2 < 1 := by
  have h := pushRadius_le t r
  have h' : 0 ≤ pushRadius t r := by
    rcases h0.eq_or_lt with rfl | hr
    · rw [pushRadius_of_le t (by norm_num)]
    · exact (pushRadius_pos t hr).le
  nlinarith

lemma norm_pushPair (t : ℝ) (z : ℂ × ℂ) : ‖(pushPair n t z).2‖ = pushRadius t ‖z.2‖ ∧
    ‖(pushPair n t z).1‖ = ‖z.1‖ * (√(1 - pushRadius t ‖z.2‖ ^ 2) / √(1 - ‖z.2‖ ^ 2)) := by
  have h0 : pushRadius t 0 = 0 := pushRadius_of_le t (by norm_num)
  have hnn : 0 ≤ pushRadius t ‖(unstraightenPair n z).2‖ := by
    rcases (norm_nonneg (unstraightenPair n z).2).eq_or_lt with e | e
    · rw [← e, h0]
    · exact (pushRadius_pos t e).le
  obtain ⟨a, b⟩ := norm_radialScale h0 hnn
  rw [pushPair, (norm_straightenPair _).1, (norm_straightenPair _).2, a, b,
    (norm_unstraightenPair _).1,
    (norm_unstraightenPair _).2]
  exact ⟨rfl, rfl⟩

lemma pushPair_fst_ne_zero (t : ℝ) (hz : z ∈ pairDomain) : (pushPair n t z).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, (norm_pushPair t z).2]
  have h1 := pushRadius_sq_lt_one t (norm_nonneg z.2) hz.2
  have h2 : ‖z.2‖ ^ 2 < 1 := by nlinarith [hz.2, norm_nonneg z.2]
  exact mul_ne_zero (norm_ne_zero_iff.2 hz.1) (div_pos (sqrt_pos.2 (by linarith))
    (sqrt_pos.2 (by linarith))).ne'

lemma pushPair_sphere (t : ℝ) (hz : z ∈ pairDomain) (hS : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    ‖(pushPair n t z).1‖ ^ 2 + ‖(pushPair n t z).2‖ ^ 2 = 1 := by
  have h1 := pushRadius_sq_lt_one t (norm_nonneg z.2) hz.2
  have h2 : 0 < 1 - ‖z.2‖ ^ 2 := by nlinarith [hz.2, norm_nonneg z.2]
  rw [(norm_pushPair t z).1, (norm_pushPair t z).2, mul_pow, div_pow, sq_sqrt h2.le,
    sq_sqrt (by linarith), show ‖z.1‖ ^ 2 = 1 - ‖z.2‖ ^ 2 by linarith,
    mul_div_cancel₀ _ h2.ne', sub_add_cancel]

lemma pullPair_pushPair (t : ℝ) (hz : z ∈ pairDomain) :
    pullPair n t (pushPair n t z) = z := by
  rw [pullPair, pushPair, unstraightenPair_straightenPair]
  set y := unstraightenPair n z with hy
  have hy2 : ‖y.2‖ < 1 := by rw [hy, (norm_unstraightenPair z).2]; exact hz.2
  have h0 : pushRadius t 0 = 0 := pushRadius_of_le t (by norm_num)
  have hnn : 0 ≤ pushRadius t ‖y.2‖ := by
    rcases (norm_nonneg y.2).eq_or_lt with e | e
    · rw [← e, h0]
    · exact (pushRadius_pos t e).le
  have hn : ‖(radialScale (pushRadius t) y).2‖ = pushRadius t ‖y.2‖ :=
    (norm_radialScale h0 hnn).1
  have h1 := sqrt_pos.2 (sub_pos.2 (pushRadius_sq_lt_one t (norm_nonneg y.2) hy2))
  have h2 : 0 < √(1 - ‖y.2‖ ^ 2) := sqrt_pos.2 (by nlinarith [norm_nonneg y.2])
  have key : radialScale (pullRadius t) (radialScale (pushRadius t) y) = y := by
    conv_lhs => rw [radialScale]
    rw [hn, pullRadius_pushRadius]
    refine Prod.ext ?_ ?_
    · show (y.1 * _) * _ = _
      rw [mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ h2.ne',
        div_self h1.ne', Complex.ofReal_one, mul_one]
    · rcases (norm_nonneg y.2).eq_or_lt with e | e
      · simp [radialScale, norm_eq_zero.1 e.symm]
      · show (y.2 * _) * _ = _
        rw [mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ e.ne',
          div_self (pushRadius_pos t e).ne', Complex.ofReal_one, mul_one]
  rw [key, hy, straightenPair_unstraightenPair]

lemma contDiffAt_pushPair {x : ℝ × ℂ × ℂ} (hx : x.2 ∈ pairDomain) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => pushPair n x.1 x.2) x := by
  have hu : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => (x.1, unstraightenPair n x.2)) x :=
    contDiffAt_fst.prodMk ((contDiffAt_unstraightenPair hx.1).comp x contDiffAt_snd)
  have hy : unstraightenPair n x.2 ∈ pairDomain :=
    ⟨by rw [← norm_ne_zero_iff, (norm_unstraightenPair _).1, norm_ne_zero_iff]; exact hx.1,
      by rw [(norm_unstraightenPair _).2]; exact hx.2⟩
  have hrad := (contDiffAt_radialScale contDiff_pushRadius (fun t r hr => pushRadius_of_le t hr)
    (x := (x.1, unstraightenPair n x.2)) hy (pushRadius_sq_lt_one _ (norm_nonneg _) hy.2)).comp x hu
  refine (contDiffAt_straightenPair ?_).comp x hrad
  have := pushPair_fst_ne_zero (n := n) x.1 hx
  rwa [pushPair, ← norm_ne_zero_iff, (norm_straightenPair _).1, norm_ne_zero_iff] at this

lemma contDiffAt_pullPair (t : ℝ) (hz : z ∈ pairDomain) :
    ContDiffAt ℝ ∞ (pullPair n t) (pushPair n t z) := by
  set w := pushPair n t z with hw
  have hw1 : w.1 ≠ 0 := pushPair_fst_ne_zero t hz
  have hw2 : ‖w.2‖ < 1 := by
    rw [hw, (norm_pushPair t z).1]
    exact (pushRadius_le _ _).trans_lt hz.2
  have hy : unstraightenPair n w ∈ pairDomain :=
    ⟨by rw [← norm_ne_zero_iff, (norm_unstraightenPair _).1, norm_ne_zero_iff]; exact hw1,
      by rw [(norm_unstraightenPair _).2]; exact hw2⟩
  have hpull : pullRadius t ‖(unstraightenPair n w).2‖ = ‖z.2‖ := by
    rw [(norm_unstraightenPair _).2, hw, (norm_pushPair t z).1, pullRadius_pushRadius]
  have hrad : ContDiffAt ℝ ∞ (radialScale (pullRadius t)) (unstraightenPair n w) :=
    (contDiffAt_radialScale (Φ := fun _ => pullRadius t)
      ((contDiff_pullRadius t).comp contDiff_snd) (fun _ r hr => pullRadius_of_le t hr)
      (x := (t, unstraightenPair n w)) hy (by rw [hpull]; nlinarith [hz.2, norm_nonneg z.2])).comp
      (unstraightenPair n w) (contDiffAt_const.prodMk contDiffAt_id)
  refine (contDiffAt_straightenPair ?_).comp w (hrad.comp w (contDiffAt_unstraightenPair hw1))
  rw [radialScale, hpull]
  refine mul_ne_zero hy.1 (Complex.ofReal_ne_zero.2 (div_pos (sqrt_pos.2 ?_) (sqrt_pos.2 ?_)).ne')
  · nlinarith [hz.2, norm_nonneg z.2]
  · nlinarith [hy.2, norm_nonneg (unstraightenPair n w).2]

/-! ### The pairs of the tori -/

/-- The pair at the two angles and the distance `r`. -/
def torusPair (x : ℝ × ℝ) (r : ℝ) : ℂ × ℂ :=
  ((√(1 - r ^ 2) : ℂ) * unitLoop x.1, (r : ℂ) * unitLoop x.2)

lemma torusPair_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (x : ℝ × ℝ) :
    torusPair x r ∈ pairDomain := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_pos.2 (by nlinarith)).ne')
    (by rw [← norm_ne_zero_iff, norm_unitLoop]; norm_num), ?_⟩
  simp [torusPair, norm_unitLoop, abs_of_nonneg h0, h1]

lemma phaseStep_ofReal_mul_unitLoop {r : ℝ} (h : 0 < r) (w : ℝ) :
    phaseStep ((r : ℂ) * unitLoop w) = shortBump w := by
  simp [phaseStep, shortBump, unitLoop_eq, Complex.exp_im, abs_of_pos h,
    Complex.norm_exp]
  congr 1
  field_simp

lemma phaseStep_neg_ofReal_mul_unitLoop {r : ℝ} (h : 0 < r) (u : ℝ) :
    phaseStep (-((r : ℂ) * unitLoop u)) = longBump u := by
  simp [phaseStep, longBump, unitLoop_eq, Complex.exp_im, abs_of_pos h,
    Complex.norm_exp]
  congr 1
  field_simp

lemma alongTurn_torusPair (a : ℝ → ℝ) {r : ℝ} (h : 0 < r) (x : ℝ × ℝ) :
    alongTurn a (torusPair x r) = torusPair (alongShear (a r) x) r := by
  simp [alongTurn, torusPair, alongShear, phaseStep_ofReal_mul_unitLoop h, norm_unitLoop,
    abs_of_pos h, unitLoop_add, mul_assoc]

lemma aroundTurn_torusPair (a : ℝ → ℝ) {r : ℝ} (h : 0 < r) (h1 : r < 1) (x : ℝ × ℝ) :
    aroundTurn a (torusPair x r) = torusPair (aroundShear (a r) x) r := by
  simp [aroundTurn, torusPair, aroundShear,
    phaseStep_neg_ofReal_mul_unitLoop (sqrt_pos.2 (show (0 : ℝ) < 1 - r ^ 2 by nlinarith)),
    norm_unitLoop, abs_of_pos h, unitLoop_add, mul_assoc]

/-- In the angles the push is the change of the time between the shears. -/
theorem pushPair_torusPair (t : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ × ℝ) :
    pushPair n t (torusPair x r) = torusPair (levelShear n (levelTime (pushRadius t r))
      (levelShearInv n (levelTime r) x)) (pushRadius t r) := by
  have hun : unstraightenPair n (torusPair x r) =
      torusPair (levelShearInv n (levelTime r) x) r := by
    simp only [unstraightenPair, alongTurn_torusPair _ h0, aroundTurn_torusPair _ h0 h1,
      levelShearInv, levelAmp, Pi.neg_apply, one_mul]
  have hp := pushRadius_pos t h0
  have hrad : ∀ y, radialScale (pushRadius t) (torusPair y r) = torusPair y (pushRadius t r) :=
    fun y => by
    have hs : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith)
    have hn : ‖(torusPair y r).2‖ = r := by simp [torusPair, norm_unitLoop, abs_of_pos h0]
    rw [radialScale, hn]
    refine Prod.ext ?_ ?_ <;>
    · simp only [torusPair]
      rw [mul_right_comm, ← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity)]
  rw [pushPair, hun, hrad]
  simp only [straightenPair, alongTurn_torusPair _ hp,
    aroundTurn_torusPair _ hp ((pushRadius_le t r).trans_lt h1), levelShear, levelAmp, one_mul]

/-! ### In space -/

/-- A vector as a pair of complex numbers. -/
def pairCoord : E4 →L[ℝ] ℂ × ℂ :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 4)).prod (EuclideanSpace.proj (1 : Fin 4)))).prod
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))))

/-- A pair of complex numbers as a vector. -/
def pairVector (z : ℂ × ℂ) : E4 := !₂[z.1.re, z.1.im, z.2.re, z.2.im]

lemma pairCoord_pairVector (z : ℂ × ℂ) : pairCoord (pairVector z) = z := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [pairCoord, pairVector]

lemma pairVector_pairCoord (q : E4) : pairVector (pairCoord q) = q := by
  ext i; fin_cases i <;> simp [pairCoord, pairVector]

lemma pairCoord_torusVector (u w r : ℝ) : pairCoord (torusVector u w r) = torusPair (u, w) r := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [pairCoord, torusVector, torusPair, unitLoop_eq, Complex.exp_re, Complex.exp_im]

/-- The pair of a point of space. -/
def spacePair (p : E) : ℂ × ℂ := pairCoord (toSphereThree p).1

/-- The point of space of a pair on the unit sphere. -/
def pairPoint (z : ℂ × ℂ) : E := stereographicExtension (pairVector z)

lemma norm_sq_spacePair (p : E) : ‖(spacePair p).1‖ ^ 2 + ‖(spacePair p).2‖ ^ 2 = 1 := by
  simp [spacePair, pairCoord, Complex.sq_norm, Complex.normSq_apply]
  linarith [SphereThree.sq_sum_eq_one (toSphereThree p)]

lemma contDiff_spacePair : ContDiff ℝ ∞ spacePair :=
  pairCoord.contDiff.comp contDiff_coe_toSphereThree

/-- Space less the outer circle, which passes through the point at infinity. -/
def spaceDomain : TopologicalSpace.Opens E :=
  ⟨{p | (spacePair p).1 ≠ 0}, isOpen_ne_fun contDiff_spacePair.continuous.fst continuous_const⟩

lemma spacePair_mem {p : E} (hp : p ∈ spaceDomain) : spacePair p ∈ pairDomain := by
  refine ⟨hp, ?_⟩
  have h := norm_sq_spacePair p
  have : 0 < ‖(spacePair p).1‖ := norm_pos_iff.2 hp
  nlinarith [norm_nonneg (spacePair p).2]

lemma pairVector_three_ne_one {z : ℂ × ℂ} (hz : z.1 ≠ 0) (hS : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    pairVector z 3 ≠ 1 := fun e => by
  have h : 0 < ‖z.1‖ := norm_pos_iff.2 hz
  have h' : |z.2.im| ≤ ‖z.2‖ := Complex.abs_im_le_norm _
  rw [show z.2.im = 1 from e, abs_one] at h'
  nlinarith

lemma spacePair_pairPoint {z : ℂ × ℂ} (hz : z.1 ≠ 0) (hS : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    spacePair (pairPoint z) = z := by
  have hsq : pairVector z 0 ^ 2 + pairVector z 1 ^ 2 + pairVector z 2 ^ 2 +
      pairVector z 3 ^ 2 = 1 := by
    simp [pairVector, Complex.sq_norm, Complex.normSq_apply] at hS ⊢
    linarith
  rw [spacePair, pairPoint, show (toSphereThree (stereographicExtension (pairVector z))).1 =
      pairVector z from congrArg Subtype.val (toSphereThree_ofSphereThree
        (q := SphereThree.mk' _ hsq) fun h =>
          pairVector_three_ne_one hz hS ((SphereThree.eq_northPole_iff _).1 h)),
    pairCoord_pairVector]

lemma pairPoint_spacePair (p : E) : pairPoint (spacePair p) = p := by
  rw [pairPoint, spacePair, pairVector_pairCoord]
  exact ofSphereThree_toSphereThree p

lemma contDiffAt_pairPoint {z : ℂ × ℂ} (h : pairVector z 3 ≠ 1) :
    ContDiffAt ℝ ∞ pairPoint z := by
  refine (contDiffAt_stereographicExtension h).comp z (contDiff_euclidean.2 fun i => ?_).contDiffAt
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The push of the time `t` in space. -/
def pushMap (n : ℤ) (t : ℝ) (p : E) : E := pairPoint (pushPair n t (spacePair p))

/-- The inverse of the push in space. -/
def pullMap (n : ℤ) (t : ℝ) (p : E) : E := pairPoint (pullPair n t (spacePair p))

lemma spacePair_pushMap (t : ℝ) {p : E} (hp : p ∈ spaceDomain) :
    spacePair (pushMap n t p) = pushPair n t (spacePair p) :=
  spacePair_pairPoint (pushPair_fst_ne_zero t (spacePair_mem hp))
    (pushPair_sphere t (spacePair_mem hp) (norm_sq_spacePair p))

lemma contDiffAt_pushMap {x : ℝ × E} (hx : x.2 ∈ spaceDomain) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E => pushMap n x.1 x.2) x :=
  (contDiffAt_pairPoint (pairVector_three_ne_one (pushPair_fst_ne_zero x.1 (spacePair_mem hx))
      (pushPair_sphere x.1 (spacePair_mem hx) (norm_sq_spacePair x.2)))).comp x
    ((contDiffAt_pushPair (x := (x.1, spacePair x.2)) (spacePair_mem hx)).comp x
      (f := fun x : ℝ × E => (x.1, spacePair x.2))
      (contDiffAt_fst.prodMk (contDiff_spacePair.contDiffAt.comp x contDiffAt_snd)))

theorem pullMap_pushMap (t : ℝ) {p : E} (hp : p ∈ spaceDomain) :
    pullMap n t (pushMap n t p) = p := by
  rw [pullMap, spacePair_pushMap t hp, pullPair_pushPair t (spacePair_mem hp), pairPoint_spacePair]

lemma contDiffAt_pullMap (t : ℝ) {p : E} (hp : p ∈ spaceDomain) :
    ContDiffAt ℝ ∞ (pullMap n t) (pushMap n t p) := by
  have hz := spacePair_mem hp
  refine (contDiffAt_pairPoint ?_).comp _ ((spacePair_pushMap (n := n) t hp ▸
    contDiffAt_pullPair t hz).comp _ contDiff_spacePair.contDiffAt)
  rw [spacePair_pushMap t hp, pullPair_pushPair t hz]
  exact pairVector_three_ne_one hz.1 (norm_sq_spacePair p)

lemma pushPair_of_eq {t : ℝ} {z : ℂ × ℂ} (hz : z ∈ pairDomain)
    (h : pushRadius t ‖z.2‖ = ‖z.2‖) : pushPair n t z = z := by
  set y := unstraightenPair n z with hy
  have hy2 : ‖y.2‖ = ‖z.2‖ := (norm_unstraightenPair _).2
  have hs : 0 < √(1 - ‖y.2‖ ^ 2) := sqrt_pos.2 (by nlinarith [norm_nonneg y.2, hz.2, hy2])
  have hrad : radialScale (pushRadius t) y = y := by
    rw [← hy2] at h
    refine Prod.ext ?_ ?_
    · simp [radialScale, h, div_self hs.ne']
    · rcases eq_or_ne y.2 0 with e | e <;> simp [radialScale, h, e]
  rw [pushPair, ← hy, hrad, hy, straightenPair_unstraightenPair]

lemma pushMap_zero {p : E} (hp : p ∈ spaceDomain) : pushMap n 0 p = p := by
  rw [pushMap, pushPair_of_eq (spacePair_mem hp) (pushRadius_zero _), pairPoint_spacePair]

end Canon.PretzelTwoThree

end
