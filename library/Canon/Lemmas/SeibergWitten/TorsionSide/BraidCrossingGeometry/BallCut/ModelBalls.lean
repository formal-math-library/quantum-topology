/-
The balls, shells and turns of the sum model.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelCurve
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelShell
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelSum

/-!
# The balls of the sum model

In the charts at the poles scaled by twice the inverse of the radius of the shells, one period is
the complement of the first closed and the second open unit ball, the domain contains the
complement of the balls of half the size, and the inversion of the shells keeps the map.  In the
domain exactly the turns go to the straight strands.

## Main results

* `SeibergWitten.TorsionSide.BallCut.compl_onePeriod`,
  `SeibergWitten.TorsionSide.BallCut.exists_poleChart_of_notMem_sumDomain`: the balls.
* `SeibergWitten.TorsionSide.BallCut.sumMap_invertBall`: the shells.
* `SeibergWitten.TorsionSide.BallCut.sumMap_mem_iff`: the turns.
-/

open Set Filter Kirby.CrossingCircle
open scoped ContDiff Topology Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The radius of a ball in the chart at a pole. -/
def ballScale (R : ℝ) : ℝ :=
  2 / shellRadius R

theorem four_mul_le_shellRadius {R : ℝ} (hR : 0 < R) : 4 * R ≤ shellRadius R := by
  rw [shellRadius, mul_comm 4 R]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith [Real.exp_le_exp.2 (show (3 : ℝ) / 2 ≤ Real.pi / 2 by linarith [Real.pi_gt_three])]

theorem shellRadius_pos {R : ℝ} (hR : 0 < R) : 0 < shellRadius R :=
  lt_of_lt_of_le (by linarith) (four_mul_le_shellRadius hR)

theorem ballScale_pos {R : ℝ} (hR : 0 < R) : 0 < ballScale R :=
  div_pos two_pos (shellRadius_pos hR)

theorem ballScale_le {R : ℝ} (hR : 8 ≤ R) : ballScale R ≤ 1 / 16 := by
  rw [ballScale, div_le_iff₀ (shellRadius_pos (by linarith))]
  linarith [four_mul_le_shellRadius (R := R) (by linarith)]

/-- Up to twice the radius of the shells the angle is within two periods. -/
theorem abs_turnAngle_lt {R f : ℝ} (hR : 0 < R) (hf : |f| ≤ 2 * shellRadius R) :
    |turnAngle R f| < 2 * Real.pi := by
  have h2 : turnAngle R (2 * shellRadius R) < 2 * Real.pi := by
    have hF := shellRadius_pos hR
    rw [turnAngle_of_ge hR (by linarith [two_mul_le_shellRadius hR]),
      Real.log_mul two_ne_zero hF.ne', shellRadius, Real.log_mul hR.ne' (Real.exp_ne_zero _),
      Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2), Real.two_le_pi]
  obtain ⟨h1, h3⟩ := abs_le.1 hf
  have hup := (strictMono_turnAngle hR).monotone h3
  have hlow := (strictMono_turnAngle hR).monotone h1
  rw [turnAngle_neg] at hlow
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem eq_poleChart_zero {p : ℝ × ℂ} (hp : poleDist (toBall p) = 0) {s : ℝ} :
    p = poleChart 1 s 0 ∨ p = poleChart (-1) s 0 := by
  rw [poleDist, Real.sqrt_eq_zero (by positivity)] at hp
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hp
  have hη : (toBall p).2 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  have hre : (toBall p).1.re = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
  have hsq := sq_norm_toBall p
  rw [hη, norm_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre] at hsq
  have him : (toBall p).1.im = 1 ∨ (toBall p).1.im = -1 := mul_self_eq_one_iff.1 (by linarith)
  have hpt : ∀ τ : ℝ, (toBall p).1.im = τ → p = poleChart τ s 0 := fun τ hτ => by
    have hb : toBall p = polePoint τ s 0 := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [polePoint, sizeSq, hre, hη, hτ]
    rw [poleChart, ← hb, ofBall_toBall]
  exact him.imp (hpt 1) (hpt (-1))

variable {R : ℝ} {s : ℝ}

theorem sqrt_sizeSq_scale (hR : 0 < R) (X : ℝ × ℂ) :
    √(sizeSq (ballScale R • X)) = ballScale R * √(sizeSq X) :=
  sqrt_sizeSq_smul (ballScale_pos hR).le X

theorem exists_scaled_poleChart (hR : 4 ≤ R) (hs : s = 1 ∨ s = -1) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) {p : ℝ × ℂ} {c : ℝ} (hc : shellRadius R ≤ c)
    (hp : c ≤ τ * modelLatitude p) :
    ∃ X : ℝ × ℂ, √(sizeSq X) ≤ shellRadius R / c ∧ p = poleChart τ s (ballScale R • X) := by
  have hR0 : 0 < R := by linarith
  have hF := shellRadius_pos hR0
  have hc16 : 16 ≤ c := by linarith [four_mul_le_shellRadius hR0]
  obtain ⟨X, -, hle, rfl⟩ := exists_poleChart_of_le_modelLatitude hτ hs hc16 hp
  refine ⟨(ballScale R)⁻¹ • X, ?_, by
    rw [smul_smul, mul_inv_cancel₀ (ballScale_pos hR0).ne', one_smul]⟩
  rw [sqrt_sizeSq_smul (inv_nonneg.2 (ballScale_pos hR0).le), ballScale, inv_div]
  calc shellRadius R / 2 * √(sizeSq X) ≤ shellRadius R / 2 * (2 / c) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = shellRadius R / c := by field_simp

/-- **Off the balls of half the size the angle is within two periods.** -/
theorem exists_poleChart_of_notMem_sumDomain (hR : 4 ≤ R) (hs : s = 1 ∨ s = -1) {p : ℝ × ℂ}
    (hp : p ∉ sumDomain R) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ X, sizeSq X ≤ 1 / 4 ∧ p = poleChart τ s (ballScale R • X) := by
  have hR0 : 0 < R := by linarith
  by_cases h0 : poleDist (toBall p) = 0
  · rcases eq_poleChart_zero h0 (s := s) with h | h
    · exact ⟨1, Or.inl rfl, 0, by simp [sizeSq], by rwa [smul_zero]⟩
    · exact ⟨-1, Or.inr rfl, 0, by simp [sizeSq], by rwa [smul_zero]⟩
  have hlat : 2 * shellRadius R < |modelLatitude p| := by
    by_contra! h
    exact hp ⟨lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0), abs_turnAngle_lt hR0 h⟩
  have hF := shellRadius_pos hR0
  obtain ⟨τ, hτ, hτf⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ τ * modelLatitude p = |modelLatitude p| := by
    rcases le_or_gt 0 (modelLatitude p) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  obtain ⟨X, hX, hpX⟩ := exists_scaled_poleChart hR hs hτ (c := 2 * shellRadius R)
    (by linarith) (by rw [hτf]; exact hlat.le)
  rw [div_mul_cancel_right₀ hF.ne', Real.sqrt_le_iff] at hX
  exact ⟨τ, hτ, X, by linarith [hX.2], hpX⟩

/-- **One period is the complement of the first closed and the second open ball.** -/
theorem compl_onePeriod (hR : 8 ≤ R) (hs : s = 1 ∨ s = -1) :
    (onePeriod R)ᶜ = (fun X => poleChart 1 s (ballScale R • X)) '' {X | sizeSq X ≤ 1} ∪
      (fun X => poleChart (-1) s (ballScale R • X)) '' {X | sizeSq X < 1} := by
  have hR0 : 0 < R := by linarith
  have hF := shellRadius_pos hR0
  have hpi : turnAngle R (shellRadius R) = Real.pi := turnAngle_shellRadius hR0
  have hneg : turnAngle R (-shellRadius R) = -Real.pi := by rw [turnAngle_neg, hpi]
  ext p
  constructor
  · intro hp
    by_cases h0 : poleDist (toBall p) = 0
    · rcases eq_poleChart_zero h0 (s := s) with h | h
      · exact Or.inl ⟨0, by simp [sizeSq], by simp [smul_zero, h]⟩
      · exact Or.inr ⟨0, by simp [sizeSq], by simp [smul_zero, h]⟩
    have hσ : ¬(turnAngle R (modelLatitude p) ∈ Ico (-Real.pi) Real.pi) := fun h =>
      hp ⟨lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0), h⟩
    rw [mem_Ico, not_and_or, not_le, not_lt, ← hneg, ← hpi] at hσ
    rcases hσ with h | h
    · rw [(strictMono_turnAngle hR0).lt_iff_lt] at h
      obtain ⟨X, hX, hpX⟩ := exists_scaled_poleChart (R := R) (by linarith) hs
        (τ := -1) (Or.inr rfl) (c := -modelLatitude p) (by linarith) (by linarith)
      refine Or.inr ⟨X, ?_, hpX.symm⟩
      have hlt : √(sizeSq X) < 1 :=
        hX.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
      exact (Real.sqrt_lt (by simp only [sizeSq]; positivity) zero_le_one).1 hlt |>.trans_eq
        (one_pow 2)
    · rw [(strictMono_turnAngle hR0).le_iff_le] at h
      obtain ⟨X, hX, hpX⟩ := exists_scaled_poleChart (R := R) (by linarith) hs
        (τ := 1) (Or.inl rfl) (c := modelLatitude p) h (by linarith)
      refine Or.inl ⟨X, ?_, hpX.symm⟩
      exact Real.sqrt_le_one.1 (hX.trans (by rw [div_le_one (by linarith)]; exact h))
  · rintro (⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩) ⟨hd, hσ⟩
    all_goals
      have hr : 0 < √(sizeSq (ballScale R • X)) := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => hd.ne' ?_
        rw [toBall_poleChart (by simp) hs, poleDist_polePoint (by simp) hs, ← h, mul_zero]
      have hrX : 0 < √(sizeSq X) := by
        rw [sqrt_sizeSq_scale hR0] at hr
        exact pos_of_mul_pos_right hr (ballScale_pos hR0).le
    · have hle : √(sizeSq X) ≤ 1 := Real.sqrt_le_one.2 hX
      have hsmall : √(sizeSq (ballScale R • X)) ≤ 1 / 8 := by
        rw [sqrt_sizeSq_scale hR0]
        nlinarith [ballScale_le hR, ballScale_pos hR0]
      rw [modelLatitude_poleChart (Or.inl rfl) hs hr hsmall, sqrt_sizeSq_scale hR0] at hσ
      have : shellRadius R ≤ 1 * 2 / (ballScale R * √(sizeSq X)) := by
        rw [le_div_iff₀ (mul_pos (ballScale_pos hR0) hrX), ballScale, ← mul_assoc,
          mul_div_cancel₀ _ hF.ne']
        linarith
      linarith [hσ.2, (strictMono_turnAngle hR0).monotone this]
    · have hle : √(sizeSq X) < 1 := by
        rw [Real.sqrt_lt' one_pos, one_pow]
        exact hX
      have hsmall : √(sizeSq (ballScale R • X)) ≤ 1 / 8 := by
        rw [sqrt_sizeSq_scale hR0]
        nlinarith [ballScale_le hR, ballScale_pos hR0]
      rw [modelLatitude_poleChart (Or.inr rfl) hs hr hsmall, sqrt_sizeSq_scale hR0] at hσ
      have : -1 * 2 / (ballScale R * √(sizeSq X)) < -shellRadius R := by
        rw [div_lt_iff₀ (mul_pos (ballScale_pos hR0) hrX), ballScale, neg_mul (shellRadius R),
          ← mul_assoc, mul_div_cancel₀ _ hF.ne']
        linarith
      linarith [hσ.1, strictMono_turnAngle hR0 this]

variable {e : ℝ} {α : Type*} {E c : ℝ × ℂ → α} {s₁ : ℤˣ}

/-- **The inversion of the shells keeps the map.** -/
theorem sumMap_invertBall (hc : ∀ t w, c (t + 2 * Real.pi, w) = c (t, w)) {B : ℝ}
    (hB : ∀ f, B ≤ |f| → modelRatio e R f = lineSlope (turnAngle R f) * (32 / 65))
    (hBR : B ≤ R) (hR : 8 ≤ R) (hs : s = 1 ∨ s = -1) {X : ℝ × ℂ} (h1 : 1 / 4 < sizeSq X)
    (h4 : sizeSq X < 4) :
    sumMap E c e R ((s₁ : ℤ) : ℝ) (poleChart 1 s (ballScale R • X)) =
      sumMap E c e R ((s₁ : ℤ) : ℝ) (poleChart (-1) s (ballScale R • invertBall X)) := by
  have hR0 : 0 < R := by linarith
  have hX : X ≠ 0 := by rintro rfl; simp [sizeSq] at h1; linarith
  set r := √(sizeSq X)
  have hr1 : 1 / 2 < r := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hr2 : r < 2 := by rw [Real.sqrt_lt' two_pos]; linarith
  have hd := ballScale_pos hR0
  have hF := shellRadius_pos hR0
  have h4R := four_mul_le_shellRadius hR0
  obtain ⟨hP, hQ⟩ := modelLatitude_poleChart_invertBall (d := ballScale R) hs hd hX
    (by nlinarith [ballScale_le hR]) (by rw [div_le_iff₀ (by linarith)]; nlinarith [ballScale_le hR])
  have hPf : modelLatitude (poleChart 1 s (ballScale R • X)) = shellRadius R / r := by
    rw [hP, ballScale, ← show r = √(sizeSq X) from rfl]
    field_simp
  have hQf : modelLatitude (poleChart (-1) s (ballScale R • invertBall X)) =
      -(shellRadius R ^ 2 / (shellRadius R / r)) := by
    rw [hQ, ballScale, ← show r = √(sizeSq X) from rfl]
    field_simp
  have hf1 : 2 * R ≤ shellRadius R / r := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hf2 : 2 * R ≤ shellRadius R ^ 2 / (shellRadius R / r) := by
    rw [show shellRadius R ^ 2 / (shellRadius R / r) = shellRadius R * r by field_simp]
    nlinarith
  have hσ := turnAngle_inversion hR0 hf1 hf2
  rw [← hQf, ← hPf] at hσ
  set P := poleChart 1 s (ballScale R • X)
  set Q := poleChart (-1) s (ballScale R • invertBall X)
  have hnorth := poleChart_mem_modelNorth_invertBall (d := ballScale R) hs hd hX
  by_cases hn : P ∈ modelNorth
  · have hn' : Q ∈ modelNorth := hnorth.1 hn
    rw [sumMap, sumMap, if_pos hn, if_pos hn']
    have hM : modelRatio e R (modelLatitude Q) = modelRatio e R (modelLatitude P) := by
      rw [hB _ (by rw [hQf, abs_neg, abs_of_pos (by positivity)]; linarith),
        hB _ (by rw [hPf, abs_of_pos (by positivity)]; linarith), hσ]
      simp only [lineSlope, lineRadius, Real.cos_sub_two_pi]
    have hW : (gainMap (latLong (toBall Q))).2 = (gainMap (latLong (toBall P))).2 := by
      simp only [gainMap, P, Q, latLong_poleChart_invertBall hs hd hX]
    have hexp : ∀ W : ℂ, aimPoint (turnAngle R (modelLatitude P) - 2 * Real.pi) W =
        aimPoint (turnAngle R (modelLatitude P)) W := fun W => by
      have := Complex.exp_two_pi_mul_I
      simp only [aimPoint]
      push_cast
      rw [sub_mul, Complex.exp_sub, this, div_one]
    simp only [modelMap, gainMap_latLong_fst hn, gainMap_latLong_fst hn', hM, hW, hσ, hexp]
  · have hn' : Q ∉ modelNorth := fun h => hn (hnorth.2 h)
    rw [sumMap, sumMap, if_neg hn, if_neg hn', hσ, mul_sub, neg_mul, neg_mul, sub_neg_eq_add]
    have hper : Function.Periodic (fun t => c (t, (0 : ℂ))) (2 * Real.pi) := fun t => hc t 0
    exact ((hper.int_mul (s₁ : ℤ)) _).symm

/-- The turns pass the southern meridian at the poles alone. -/
theorem notMem_modelTurns (he : 0 < e) (he5 : e ≤ 1 / 5) {p : ℝ × ℂ}
    (hd : 0 < poleDist (toBall p)) (hη : (toBall p).2 = 0) : p ∉ modelTurns e := by
  rintro ⟨τ, v, hτ, rfl⟩
  set D := turnSq e (v ^ 2)
  obtain ⟨hD, hWD⟩ := turnSq_ge (e := e) (v ^ 2) (sq_nonneg v)
  have hD0 : 0 < D := by linarith
  have hne : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  rw [toBall_turn hD0 rfl (by linarith) hτ] at hη hd
  simp only [Complex.ofReal_eq_zero, mul_eq_zero, hne, div_eq_zero_iff, false_or,
    (Real.sqrt_pos.2 hD0).ne', or_false, Real.sqrt_eq_zero', OfNat.ofNat_ne_zero] at hη
  rcases hη with h | h
  · rw [div_le_iff₀ (by positivity)] at h
    nlinarith
  · have h1 : turnSq e (v ^ 2) = 1 := by
      rw [turnSq_of_le he he5 (by rw [h]; simpa using he.le), h]
      norm_num
    norm_num [poleDist, D, h1, h] at hd

/-- **In the domain exactly the turns go to the straight strands.** -/
theorem sumMap_mem_iff (he : 0 < e) (he5 : e ≤ 1 / 5)
    (hdec : ∀ W, 0 ≤ W → deriv (turnHeightSq e) W < 0) (hR : 1 ≤ R) {A : Set α}
    (hA : ∀ q ∉ crossingCircle, E q ∈ A ↔ q.2 = 1 ∨ q.2 = -1) (hcA : ∀ t, c (t, 0) ∉ A)
    (hM : ∀ f, |turnAngle R f| < 2 * Real.pi → modelRatio e R f ≠ 0) {p : ℝ × ℂ}
    (hp : p ∈ sumDomain R) :
    sumMap E c e R ((s₁ : ℤ) : ℝ) p ∈ A ↔ p ∈ modelTurns e := by
  rw [sumMap]
  split_ifs with hn
  · have hσ : |turnAngle R (gainMap (latLong (toBall p))).1| < 2 * Real.pi := by
      rw [gainMap_latLong_fst hn]; exact hp.2
    rw [hA _ (modelMap_notMem_crossingCircle (by linarith) hn hp.2 (hM _ hp.2))]
    exact ofBall_aimPoint_eq_one_or_iff he he5 hdec hR hn hσ
  · refine iff_of_false (hcA _) (notMem_modelTurns he he5 hp.1 ?_)
    obtain ⟨hc, h0⟩ := south_of_notMem_modelNorth hp.1 hn
    simp only [southDirection, latLong, smul_eq_zero, inv_eq_zero] at h0
    exact h0.resolve_left (flipNorth_pos hc).ne'

end SeibergWitten.TorsionSide.BallCut

end
