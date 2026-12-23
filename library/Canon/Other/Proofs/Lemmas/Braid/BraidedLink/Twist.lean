import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Raise

/-!
# Twisting a braided component to the blackboard framing

A raised free arc is pushed round the axis a number of extra turns under a fixed horizontal
field. The component stays braided and its blackboard framing gains one turn, of either sign,
for each new turn round the axis.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.BraidTwist

open SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {δ : ℝ} {N : ℕ} {γ : ℝ → E}

/-- First coordinate of the shadow of the arc curled by the share `u`. -/
def curledX (δ : ℝ) (N : ℕ) (γ : ℝ → E) (u t : ℝ) : ℝ :=
  (1 - u) * coord γ 0 t + u * curlX δ N (coord γ 0) (coord γ 1) t

/-- Second coordinate of the shadow of the arc curled by the share `u`. -/
def curledY (δ : ℝ) (N : ℕ) (γ : ℝ → E) (u t : ℝ) : ℝ :=
  (1 - u) * coord γ 1 t + u * curlY δ N (coord γ 0) (coord γ 1) t

lemma contDiff_curled (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => curledX δ N γ p.1 p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => curledY δ N γ p.1 p.2 :=
  have hx := contDiff_coord hγ 0
  have hy := contDiff_coord hγ 1
  ⟨((contDiff_const.sub contDiff_fst).mul (hx.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_curl hx hy).1.comp contDiff_snd)),
    ((contDiff_const.sub contDiff_fst).mul (hy.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_curl hx hy).2.comp contDiff_snd))⟩

lemma contDiff_curled_slice (hγ : ContDiff ℝ ∞ γ) (u : ℝ) :
    ContDiff ℝ ∞ (curledX δ N γ u) ∧ ContDiff ℝ ∞ (curledY δ N γ u) :=
  ⟨(contDiff_curled hγ).1.comp (contDiff_const.prodMk contDiff_id),
    (contDiff_curled hγ).2.comp (contDiff_const.prodMk contDiff_id)⟩

lemma curled_eq {t : ℝ} (h : 3 / 20 ≤ |t - round t|) (u : ℝ) :
    curledX δ N γ u t = coord γ 0 t ∧ curledY δ N γ u t = coord γ 1 t := by
  have hc := curl_eq (δ := δ) (N := N) (x := coord γ 0) (y := coord γ 1) (round t)
    (outer_of_abs _ h (abs_sub_round t))
  simp only [curledX, curledY, hc.1, hc.2.1]
  constructor <;> ring

lemma deriv_curled_eq (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (h : 3 / 20 < |t - round t|) (u : ℝ) :
    deriv (curledX δ N γ u) t = deriv (coord γ 0) t ∧
      deriv (curledY δ N γ u) t = deriv (coord γ 1) t := by
  have hx := contDiff_coord hγ 0
  have hy := contDiff_coord hγ 1
  have hc := contDiff_curl (δ := δ) (N := N) hx hy
  have he := deriv_curl_eq (δ := δ) (N := N) (x := coord γ 0) (y := coord γ 1) (round t) h
    (abs_sub_round t)
  have hd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      deriv (fun t => (1 - u) * f t + u * g t) t = (1 - u) * deriv f t + u * deriv g t :=
    fun hf hg => (((hf.differentiable (by simp) t).hasDerivAt.const_mul _).add
      ((hg.differentiable (by simp) t).hasDerivAt.const_mul _)).deriv
  unfold curledX curledY
  rw [hd hx hc.1, hd hy hc.2, he.1, he.2]
  constructor <;> ring

/-- Inside the window the cross product with the centre of the arc stays between its values at
the two ends. -/
lemma axisCross_curled_mem (hp : Periodic γ 1)
    (hmono : StrictMonoOn (fun t => axisCross γ (coord γ 0 t) (coord γ 1 t))
      (Icc (-(2 / 5)) (2 / 5))) {M : ℝ} (hM : ∀ t l, |coord γ l t| ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℝ} (ha : a = axisCross γ (coord γ 0 (-(3 / 20))) (coord γ 1 (-(3 / 20))))
    (hb : b = axisCross γ (coord γ 0 (3 / 20)) (coord γ 1 (3 / 20)))
    (hδC : δ * ((|coord γ 0 0| + |coord γ 1 0|) * (2 * M)) ≤ min (-a) b)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : |t - round t| ≤ 3 / 20) :
    axisCross γ (curledX δ N γ u t) (curledY δ N γ u t) ∈ Icc a b := by
  set x := coord γ 0
  set y := coord γ 1
  set r := t - round t with hr
  have hper : x t = x r ∧ y t = y r := by
    constructor
    · simpa [hr] using ((periodic_coord hp 0).sub_int_mul_eq (round t) (x := t)).symm
    · simpa [hr] using ((periodic_coord hp 1).sub_int_mul_eq (round t) (x := t)).symm
  have hm := hmono.monotoneOn
  have habs := abs_le.1 ht
  have h0 : axisCross γ (x t) (y t) ∈ Icc a b := by
    rw [hper.1, hper.2, ha, hb]
    exact ⟨hm ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ habs.1,
      hm ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ habs.2⟩
  have hz : axisCross γ (x 0) (y 0) = 0 := by simp [axisCross, x, y]; ring
  have ha0 : a ≤ 0 := ha ▸ hz ▸ hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)
  have hb0 : 0 ≤ b := hb ▸ hz ▸ hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)
  have h1 : axisCross γ (curlX δ N x y t) (curlY δ N x y t) ∈ Icc a b := by
    rcases le_or_gt (1 / 10) |r| with h' | h'
    · obtain ⟨hc, hs⟩ := cos_angle_eq (N := N) h' (by linarith)
      rw [← (cos_angle_add_int (N := N) r (round t)).1, hr, sub_add_cancel] at hc
      rw [← (cos_angle_add_int (N := N) r (round t)).2, hr, sub_add_cancel] at hs
      have e : axisCross γ (curlX δ N x y t) (curlY δ N x y t) =
          pull δ t * axisCross γ (x t) (y t) := by
        simp [axisCross, curlX, curlY, hc, hs]; ring
      have hp0 := pull_pos hδ t
      have hp1 : pull δ t ≤ 1 := by
        have := mul_nonneg (sub_nonneg.2 hδ1)
          (cutoff_mem (a := 1 / 10) (b := 3 / 20) (t := t)).1
        simp only [pull]; linarith
      rw [e]
      constructor <;> nlinarith [h0.1, h0.2]
    · have hpull : pull δ t = δ := by
        have := cutoff_eq_one (a := 1 / 10) (b := 3 / 20) (by norm_num) (by norm_num)
          (by norm_num) (t := r) h'.le
        rw [hr, cutoff_sub_int] at this
        simp only [pull, this]; ring
      have hrot : ∀ c d, |c| ≤ 1 → |d| ≤ 1 → |c * x t + d * y t| ≤ 2 * M := fun c d hc hd => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        nlinarith [hM t 0, hM t 1, abs_nonneg c, abs_nonneg d, abs_nonneg (x t), abs_nonneg (y t)]
      set θ := angle N t with hθ
      have hX := hrot (cos θ) (-sin θ) (abs_cos_le_one _)
        (by rw [abs_neg]; exact abs_sin_le_one _)
      have hY := hrot (sin θ) (cos θ) (abs_sin_le_one _) (abs_cos_le_one _)
      have hl : |axisCross γ (curlX δ N x y t) (curlY δ N x y t)| ≤
          δ * ((|x 0| + |y 0|) * (2 * M)) := by
        have hh : axisCross γ (curlX δ N x y t) (curlY δ N x y t) =
            δ * (x 0 * (sin θ * x t + cos θ * y t) - y 0 * (cos θ * x t + -sin θ * y t)) := by
          simp only [axisCross, curlX, curlY, hpull, hθ, x, y]; ring
        rw [hh, abs_mul, abs_of_pos hδ]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hδ.le
        rw [abs_mul, abs_mul, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
      have hl' := abs_le.1 (hl.trans hδC)
      exact ⟨by linarith [hl'.1, min_le_left (-a) b], hl'.2.trans (min_le_right _ _)⟩
  have e : axisCross γ (curledX δ N γ u t) (curledY δ N γ u t) =
      (1 - u) * axisCross γ (x t) (y t) + u * axisCross γ (curlX δ N x y t) (curlY δ N x y t) := by
    simp only [axisCross, curledX, curledY, x, y]; ring
  rw [e]
  exact (convex_Icc _ _) h0 h1 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)

variable {F : SpatialFramedLink} {i : Fin F.numComponents} {M ε : ℝ}

/-- The raised arc with its shadow curled by the share `u`. -/
def curled (γ : ℝ → E) (M ε δ : ℝ) (N : ℕ) (u : ℝ) : ℝ → E :=
  vec (curledX δ N γ u) (curledY δ N γ u) (liftHeight M ε (coord γ 2) 1)

lemma curled_zero : curled γ M ε δ N 0 = raised γ M ε 1 := funext fun t => by
  simp [curled, raised, vec, curledX, curledY]

lemma deriv_curled (F : SpatialFramedLink) (i : Fin F.numComponents) (u t : ℝ) :
    deriv (curled (F.curve i) M ε δ N u) t = !₂[deriv (curledX δ N (F.curve i) u) t,
      deriv (curledY δ N (F.curve i) u) t,
      deriv (liftHeight M ε (coord (F.curve i) 2) 1) t] :=
  deriv_vec (contDiff_curled_slice (F.smooth i) u).1 (contDiff_curled_slice (F.smooth i) u).2
    (contDiff_liftHeight_slice (contDiff_coord (F.smooth i) 2) 1) t

lemma deriv_curled_two_ne_zero_or (F : SpatialFramedLink) (i : Fin F.numComponents)
    (hε : ε = 1 ∨ ε = -1) (u t : ℝ) :
    deriv (curled (F.curve i) M ε δ N u) t 2 ≠ 0 ∨ 3 / 20 < |t - round t| := by
  rcases lt_or_ge (3 / 20) |t - round t| with h | h
  · exact .inr h
  · rw [deriv_curled]
    have := mul_deriv_liftHeight_pos (M := M) (z := coord (F.curve i) 2) (t := t) hε (round t)
      (by linarith)
    exact .inl (by simpa using right_ne_zero_of_mul this.ne')

/-- The field `rotField` is a framing all through the curling. -/
lemma isFraming_curled (hb : F.toLink.IsBraided) (i : Fin F.numComponents)
    (hε : ε = 1 ∨ ε = -1) (u : ℝ) :
    IsFraming (curled (F.curve i) M ε δ N u)
      (rotField (angle N) (deriv (coord (F.curve i) 0)) (deriv (coord (F.curve i) 1))) := by
  refine isFraming_rotField contDiff_angle
    (contDiff_infty_iff_deriv.mp (contDiff_coord (F.smooth i) 0)).2
    (contDiff_infty_iff_deriv.mp (contDiff_coord (F.smooth i) 1)).2
    (periodic_deriv (periodic_coord (F.periodic i) 0))
    (periodic_deriv (periodic_coord (F.periodic i) 1))
    (fun t => by simpa using cos_angle_add_int (N := N) t 1) (sq_pos hb i) fun t =>
    (deriv_curled_two_ne_zero_or F i hε u t).imp_right fun h => ?_
  obtain ⟨-, -, hc, hs⟩ := curl_eq (δ := δ) (N := N) (x := coord (F.curve i) 0)
    (y := coord (F.curve i) 1) (round t) (outer_of_abs _ h.le (abs_sub_round t))
  rw [deriv_curled]
  simpa [hc, hs] using deriv_curled_eq (δ := δ) (N := N) (F.smooth i) h u

/-- On the curled arc the rotated field is deformed to the blackboard field. -/
lemma areFramingsHomotopic_blackboard (hb : F.toLink.IsBraided) (i : Fin F.numComponents)
    (hpq : ∀ t, 0 < coord (F.curve i) 0 t *
        curlVelY δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t -
      coord (F.curve i) 1 t * curlVelX δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t)
    (hdc : ∀ t, deriv (curled (F.curve i) M ε δ N 1) t =
      !₂[cos (angle N t) * curlVelX δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t -
          sin (angle N t) * curlVelY δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t,
        sin (angle N t) * curlVelX δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t +
          cos (angle N t) * curlVelY δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t,
        deriv (liftHeight M ε (coord (F.curve i) 2) 1) t])
    (hε : ε = 1 ∨ ε = -1) :
    AreFramingsHomotopic (curled (F.curve i) M ε δ N 1)
      (rotField (angle N) (deriv (coord (F.curve i) 0)) (deriv (coord (F.curve i) 1)))
      (blackboardField (curled (F.curve i) M ε δ N 1)) := by
  set x := coord (F.curve i) 0
  set y := coord (F.curve i) 1
  set p := curlVelX δ N x y with hp_def
  set q := curlVelY δ N x y with hq_def
  set σ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hx := contDiff_coord (F.smooth i) 0
  have hy := contDiff_coord (F.smooth i) 1
  have hdxs := (contDiff_infty_iff_deriv.mp hx).2
  have hdys := (contDiff_infty_iff_deriv.mp hy).2
  have hps : ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q := by
    have h1 := (contDiff_infty_iff_deriv.mp (contDiff_pull (δ := δ))).2
    have h2 := (contDiff_infty_iff_deriv.mp (contDiff_angle (N := N))).2
    exact ⟨((h1.mul hx).add (contDiff_pull.mul hdxs)).sub ((contDiff_pull.mul h2).mul hy),
      ((h1.mul hy).add (contDiff_pull.mul hdys)).add ((contDiff_pull.mul h2).mul hx)⟩
  have hxp := periodic_coord (F.periodic i) 0
  have hyp := periodic_coord (F.periodic i) 1
  have hpp : Periodic p 1 ∧ Periodic q 1 := by
    have hpl : Periodic (pull δ) 1 := fun t => by simp [pull, periodic_cutoff t]
    have hang : ∀ t, deriv (angle N) (t + 1) = deriv (angle N) t := fun t => by
      rw [← deriv_comp_add_const, show (fun x => angle N (x + 1)) =
        fun x => angle N x + (N : ℤ) * (2 * π) from funext angle_add_one, deriv_add_const]
    constructor <;> intro t <;> simp [hp_def, hq_def, curlVelX, curlVelY, x, y, hxp t, hyp t,
      periodic_deriv hxp t, periodic_deriv hyp t, periodic_deriv hpl t, hpl t, hang t]
  set P : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * deriv x t + σ u * p t with hP
  set Q : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * deriv y t + σ u * q t with hQ
  have hang : ContDiff ℝ ∞ fun v : ℝ × ℝ => angle N v.2 := contDiff_angle.comp contDiff_snd
  have hPs : ContDiff ℝ ∞ fun v : ℝ × ℝ => P v.1 v.2 := ((contDiff_const.sub hσs).mul
    (hdxs.comp contDiff_snd)).add (hσs.mul (hps.1.comp contDiff_snd))
  have hQs : ContDiff ℝ ∞ fun v : ℝ × ℝ => Q v.1 v.2 := ((contDiff_const.sub hσs).mul
    (hdys.comp contDiff_snd)).add (hσs.mul (hps.2.comp contDiff_snd))
  refine ⟨fun u => rotField (angle N) (P u) (Q u),
    contDiff_vec ((hang.sin.mul hPs).add (hang.cos.mul hQs)).neg
      ((hang.cos.mul hPs).sub (hang.sin.mul hQs)) contDiff_const, fun u => ?_,
    by simp [P, Q, hσ, x, y], funext fun t => by
      ext j; fin_cases j <;> simp [rotField, vec, blackboardField, hdc, P, Q, hσ]⟩
  refine isFraming_rotField contDiff_angle
    ((contDiff_const.mul hdxs).add (contDiff_const.mul hps.1))
    ((contDiff_const.mul hdys).add (contDiff_const.mul hps.2))
    (fun t => by simp [P, x, periodic_deriv hxp t, hpp.1 t])
    (fun t => by simp [Q, y, periodic_deriv hyp t, hpp.2 t])
    (fun t => by simpa using cos_angle_add_int (N := N) t 1) (fun t => ?_) fun t => ?_
  · have hpos : 0 < x t * Q u t - y t * P u t := by
      have e : x t * Q u t - y t * P u t = (1 - σ u) * (x t * deriv y t - y t * deriv x t) +
          σ u * (x t * q t - y t * p t) := by simp only [hP, hQ]; ring
      rw [e]
      rcases (Real.smoothTransition.le_one u).eq_or_lt with h | h
      · simp [hσ, h, hpq t]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (cross_pos hb i t))
          (mul_nonneg (Real.smoothTransition.nonneg u) (hpq t).le)
    by_contra hn
    have h0 : P u t = 0 ∧ Q u t = 0 := by
      constructor <;> nlinarith [sq_nonneg (P u t), sq_nonneg (Q u t)]
    simp [h0] at hpos
  · refine (deriv_curled_two_ne_zero_or F i hε 1 t).imp_right fun h => ?_
    obtain ⟨-, -, hc, hs⟩ := curl_eq (δ := δ) (N := N) (x := x) (y := y) (round t)
      (outer_of_abs _ h.le (abs_sub_round t))
    have h1 := deriv_curled_eq (δ := δ) (N := N) (F.smooth i) h 1
    have h2 := hdc t
    rw [deriv_curled] at h2
    have e0 := congrArg (fun v : E => v 0) h2
    have e1 := congrArg (fun v : E => v 1) h2
    simp [hc, hs, h1.1, h1.2] at e0 e1
    refine ⟨hc, hs, ?_, ?_⟩ <;> simp [hdc, hc, hs, P, Q, x, y, ← e0, ← e1] <;> ring

section

variable (hb : F.toLink.IsBraided) (ha : HasFreeArc F.toLink i) (hε : ε = 1 ∨ ε = -1)
  (hM : ∀ j t l, |coord (F.curve j) l t| ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hδC : δ * ((|coord (F.curve i) 0 0| + |coord (F.curve i) 1 0|) * (2 * M)) ≤
    min (-axisCross (F.curve i) (coord (F.curve i) 0 (-(3 / 20)))
        (coord (F.curve i) 1 (-(3 / 20))))
      (axisCross (F.curve i) (coord (F.curve i) 0 (3 / 20)) (coord (F.curve i) 1 (3 / 20))))

include ha hε hM hδ hδ1 hδC in
/-- A moving point of the curled arc meets no other point of the component. -/
lemma eq_imp_curled {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ} (hs : |s - round s| ≤ 3 / 20)
    (e : curled (F.curve i) M ε δ N u s = curled (F.curve i) M ε δ N u t) :
    ∃ m : ℤ, t = s + m := by
  set γ := F.curve i with hγ
  set x := coord γ 0 with hx_def
  set y := coord γ 1 with hy_def
  have hmono : StrictMonoOn (fun t => axisCross γ (x t) (y t)) (Icc (-(2 / 5)) (2 / 5)) :=
    ha.strictMonoOn
  have hout : ∀ {t : ℝ}, 7 / 20 ≤ |t - round t| →
      liftHeight M ε (coord γ 2) 1 t ≤ M := fun {t} h => by
    rw [liftHeight_eq _ h (abs_sub_round t)]
    exact (abs_le.1 (hM i t 2)).2
  have e0 := congrArg (fun v : E => v 0) e
  have e1 := congrArg (fun v : E => v 1) e
  have e2 := congrArg (fun v : E => v 2) e
  simp [curled, vec] at e0 e1 e2
  refine ⟨round t - round s, ?_⟩
  push_cast
  rcases le_or_gt |t - round t| (1 / 5) with ht | ht
  · rw [liftHeight_one (round s) (by linarith), liftHeight_one (round t) ht] at e2
    have es : sin (2 * π * (s - round s)) = sin (2 * π * (t - round t)) :=
      mul_left_cancel₀ (by rcases hε with rfl | rfl <;> norm_num) (add_left_cancel e2)
    have hin : ∀ r : ℝ, |r| ≤ 1 / 5 → 2 * π * r ∈ Icc (-(π / 2)) (π / 2) := fun r hr => by
      have := pi_pos
      have := abs_le.1 hr
      constructor <;> nlinarith
    have := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0)
      (injOn_sin (hin _ (by linarith)) (hin _ ht) es)
    linarith
  rcases lt_or_ge |t - round t| (7 / 20) with ht' | ht'
  · exfalso
    have h := axisCross_curled_mem (N := N) (F.periodic i) hmono (hM i) hδ hδ1
      rfl rfl hδC hu hs
    obtain ⟨ex, ey⟩ := curled_eq (δ := δ) (N := N) (γ := γ) (t := t) (by linarith) u
    rw [e0, e1, ex, ey,
      show coord γ 0 t = x (t - round t) by
        simpa [hx_def] using ((periodic_coord (F.periodic i) 0).sub_int_mul_eq (round t)
          (x := t)).symm,
      show coord γ 1 t = y (t - round t) by
        simpa [hy_def] using ((periodic_coord (F.periodic i) 1).sub_int_mul_eq (round t)
          (x := t)).symm] at h
    have habs := abs_lt.1 ht'
    rcases lt_abs.1 ht with h' | h'
    · exact absurd h.2 (not_le.2 (hmono ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩ (by linarith)))
    · exact absurd h.1 (not_le.2 (hmono ⟨by linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ (by linarith)))
  · have h := lt_liftHeight_one (M := M) (z := coord γ 2) (t := s) hε (round s) (by linarith)
    linarith [hout ht']

include hb ha hε hM hδ hδ1 hδC in
/-- The curled arc, with the rotated field, fits in the place of the component. -/
lemma fitsAt_curled {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    FitsAt F i (curled (F.curve i) M ε δ N u)
      (rotField (angle N) (deriv (coord (F.curve i) 0)) (deriv (coord (F.curve i) 1))) :=
    { smooth := contDiff_vec (contDiff_curled_slice (F.smooth i) u).1
        (contDiff_curled_slice (F.smooth i) u).2
        (contDiff_liftHeight_slice (contDiff_coord (F.smooth i) 2) 1)
      periodic := fun t => by
        have hp := periodic_coord (F.periodic i)
        have hc := periodic_curl (δ := δ) (N := N) (hp 0) (hp 1)
        simp [curled, vec, curledX, curledY, hp 0 t, hp 1 t, hc.1 t, hc.2 t,
          periodic_liftHeight (hp 2) 1 t]
      deriv_ne_zero := fun t h0 => by
        rcases deriv_curled_two_ne_zero_or (M := M) (δ := δ) (N := N) F i hε u t with h | h
        · exact h (by rw [h0]; simp)
        · rw [deriv_curled] at h0
          have e0 := congrArg (fun v : E => v 0) h0
          have e1 := congrArg (fun v : E => v 1) h0
          simp [deriv_curled_eq (F.smooth i) h u] at e0 e1
          simpa [e0, e1] using sq_pos hb i t
      eq_imp := fun s t e => by
        rcases le_total |s - round s| (3 / 20) with h | h
        · exact eq_imp_curled ha hε hM hδ hδ1 hδC hu h e
        rcases le_total |t - round t| (3 / 20) with h' | h'
        · obtain ⟨m, hm⟩ := eq_imp_curled ha hε hM hδ hδ1 hδC hu h' e.symm
          exact ⟨-m, by push_cast; linarith⟩
        refine eq_imp_raised (M := M) (ε := ε) (u := 1) ha ?_
        simpa [curled, raised, vec, curled_eq h u, curled_eq h' u] using e
      ne_curve := fun j hj s t e => by
        rcases le_total |s - round s| (3 / 20) with h | h
        · have e2 : liftHeight M ε (coord (F.curve i) 2) 1 s = coord (F.curve j) 2 t := by
            simpa [curled, vec, coord] using congrArg (fun v : E => v 2) e
          linarith [lt_liftHeight_one (M := M) (z := coord (F.curve i) 2) (t := s) hε (round s)
            (by linarith), (abs_le.1 (hM j t 2)).2]
        · refine raised_ne_curve (M := M) (ε := ε) ha hj 1 s t ?_
          rw [← e]
          simp [curled, raised, vec, curled_eq h u]
      isFraming := isFraming_curled hb i hε u }

include hb hδ in
/-- The unrotated velocity of the curled arc has positive angular momentum. -/
lemma cross_curlVel_pos (t : ℝ) : 0 < coord (F.curve i) 0 t *
      curlVelY δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t -
    coord (F.curve i) 1 t * curlVelX δ N (coord (F.curve i) 0) (coord (F.curve i) 1) t := by
  set x := coord (F.curve i) 0
  set y := coord (F.curve i) 1
  have e : x t * curlVelY δ N x y t - y t * curlVelX δ N x y t =
      pull δ t * (x t * deriv y t - y t * deriv x t) +
        pull δ t * deriv (angle N) t * (x t ^ 2 + y t ^ 2) := by
    simp only [curlVelX, curlVelY]; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (pull_pos hδ t) (cross_pos hb i t))
    (mul_nonneg (mul_nonneg (pull_pos hδ t).le (deriv_angle_nonneg t)) (by positivity))

end

/-- A braided component with a free arc gets the blackboard framing by an isotopy of framed
links that keeps the link braided and the other components in place. Only points of the arc move,
and each of them keeps its shadow or is above the height `B`. -/
theorem exists_blackboard_of_hasFreeArc (hb : F.toLink.IsBraided)
    (ha : HasFreeArc F.toLink i) (B : ℝ) :
    ∃ (C : ℝ → ℝ → E) (h : FitsAt F i (C 1) (blackboardField (C 1))),
      F.IsIsotopicVia (replace h) (Equiv.refl _) ∧ (replace h).toLink.IsBraided ∧
      ContDiff ℝ ∞ (uncurry C) ∧ C 0 = F.curve i ∧ (∀ u, ∃ w, FitsAt F i (C u) w) ∧
      ∀ u t, C u t = F.curve i t ∨ |t - round t| ≤ 2 / 5 ∧
        ((C u t 0, C u t 1) = F.toLink.shadow i t ∨ B < C u t 2) := by
  obtain ⟨M₀, hM₀⟩ := F.toLink.isCompact_image.isBounded.exists_norm_le
  set M := max M₀ B
  have hbound : ∀ j t l, |coord (F.curve j) l t| ≤ M := fun j t l =>
    ((PiLp.norm_apply_le (F.curve j t) l).trans
      (hM₀ _ (mem_iUnion.2 ⟨j, t, rfl⟩))).trans (le_max_left M₀ B)
  have hsh : ∀ j t, deriv (F.toLink.shadow j) t ≠ 0 := fun j t h0 => by
    simpa [h0, Link.planeCross] using hb j t
  obtain ⟨k, hk⟩ := (F.toLink.isShadowImmersed hsh i).exists_areFramingsHomotopic_turnedField
    (F.isFraming i)
  obtain ⟨ε, N, hε, hN⟩ : ∃ (ε : ℝ) (N : ℕ), (ε = 1 ∨ ε = -1) ∧ (k : ℝ) = ε * N := by
    rcases Int.natAbs_eq k with e | e
    · refine ⟨1, k.natAbs, .inl rfl, ?_⟩
      conv_lhs => rw [e]
      simp
    · refine ⟨-1, k.natAbs, .inr rfl, ?_⟩
      conv_lhs => rw [e]
      simp
  have hθ : ContDiff ℝ ∞ fun t => ε * angle N t := contDiff_const.mul contDiff_angle
  have hθk : ∀ t, ε * angle N (t + 1) = ε * angle N t + k * (2 * π) := fun t => by
    rw [angle_add_one, hN]; push_cast; ring
  set γ := F.curve i with hγ
  set x := coord γ 0 with hx_def
  set y := coord γ 1 with hy_def
  set a := axisCross γ (x (-(3 / 20))) (y (-(3 / 20))) with ha_def
  set b := axisCross γ (x (3 / 20)) (y (3 / 20)) with hb_def
  have hmono : StrictMonoOn (fun t => axisCross γ (x t) (y t)) (Icc (-(2 / 5)) (2 / 5)) :=
    ha.strictMonoOn
  have hz0 : axisCross γ (x 0) (y 0) = 0 := by simp [axisCross, hx_def, hy_def]; ring
  have hm0 : 0 < min (-a) b := lt_min
    (neg_pos.2 (hz0 ▸ hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)))
    (hz0 ▸ hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
  set C := (|x 0| + |y 0|) * (2 * M) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity)
    (by linarith [(abs_nonneg _).trans (hbound i 0 0)])
  set δ := min 1 (min (-a) b / (C + 1)) with hδ_def
  have hδ : 0 < δ := lt_min one_pos (div_pos hm0 (by linarith))
  have hδC : δ * C ≤ min (-a) b := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).1 (min_le_right (1 : ℝ) _ : δ ≤ _)
    nlinarith
  set V := rotField (angle N) (deriv x) (deriv y) with hV
  have hfitB : ∀ u ∈ Icc (0 : ℝ) 1, FitsAt F i (curled γ M ε δ N u) V := fun u hu =>
    fitsAt_curled hb ha hε hbound hδ (min_le_left _ _) hδC hu
  set σ := Real.smoothTransition with hσ
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  -- the framing becomes a turned field and the arc is raised
  have hstart : FitsAt F i γ (turnedField γ fun t => ε * angle N t) :=
    { fitsAt_self F i with
      isFraming := (F.toLink.isShadowImmersed hsh i).isFraming_turnedField hθ hθk }
  have step1 : F.IsIsotopicVia (replace hstart) (Equiv.refl _) :=
    (isIsotopicVia_replace_self F i).trans
      (isIsotopicVia_replace_framing (fitsAt_self F i) hstart (hk _ hθ hθk))
  have hfitA := fun u => fitsAt_raised (M := M) (ε := ε) hb ha u hθ hθk
  have step2 : (replace hstart).IsIsotopicVia (replace (hfitA 1)) (Equiv.refl _) :=
    isIsotopicVia_replace (C := fun u => raised γ M ε (σ u))
      (W := fun _ => turnedField γ fun t => ε * angle N t)
      (contDiff_vec ((contDiff_coord (F.smooth i) 0).comp contDiff_snd)
        ((contDiff_coord (F.smooth i) 1).comp contDiff_snd)
        ((contDiff_liftHeight (contDiff_coord (F.smooth i) 2)).comp (hσs.prodMk contDiff_snd)))
      (hstart.isFraming.smooth.comp contDiff_snd) (fun u => hfitA _) _ _
      (by
        funext t; ext l
        fin_cases l <;> simp [raised, vec, coord, hσ, liftHeight])
      rfl (by simp [hσ, hγ]) rfl
  -- the turned field becomes horizontal and the arc is curled
  have hA1 : FitsAt F i (raised γ M ε 1) V := curled_zero (δ := δ) (N := N) ▸
    hfitB 0 ⟨le_rfl, zero_le_one⟩
  have step3 : (replace (hfitA 1)).IsIsotopicVia (replace hA1) (Equiv.refl _) :=
    isIsotopicVia_replace_framing _ _ (areFramingsHomotopic_rotField hb i hε N)
  have hB1 := hfitB 1 ⟨zero_le_one, le_rfl⟩
  have step4 : (replace hA1).IsIsotopicVia (replace hB1) (Equiv.refl _) :=
    isIsotopicVia_replace (C := fun u => curled γ M ε δ N (σ u)) (W := fun _ => V)
      (contDiff_vec ((contDiff_curled (F.smooth i)).1.comp (hσs.prodMk contDiff_snd))
        ((contDiff_curled (F.smooth i)).2.comp (hσs.prodMk contDiff_snd))
        ((contDiff_liftHeight_slice (contDiff_coord (F.smooth i) 2) 1).comp contDiff_snd))
      (hA1.isFraming.smooth.comp contDiff_snd) (fun u => hfitB _ (hσI u)) _ _
      (by simp [hσ, curled_zero]) rfl (by simp [hσ]) rfl
  -- the horizontal field becomes the blackboard field
  set p := curlVelX δ N x y with hp_def
  set q := curlVelY δ N x y with hq_def
  have hx := contDiff_coord (F.smooth i) 0
  have hy := contDiff_coord (F.smooth i) 1
  have hdc : ∀ t, deriv (curled γ M ε δ N 1) t =
      !₂[cos (angle N t) * p t - sin (angle N t) * q t,
        sin (angle N t) * p t + cos (angle N t) * q t,
        deriv (liftHeight M ε (coord γ 2) 1) t] := fun t => by
    have h1 : curledX δ N γ 1 = curlX δ N x y := by funext t; simp [curledX, hx_def, hy_def]
    have h2 : curledY δ N γ 1 = curlY δ N x y := by funext t; simp [curledY, hx_def, hy_def]
    rw [hγ, deriv_curled, ← hγ, h1, h2, (deriv_curl hx hy t).1, (deriv_curl hx hy t).2]
  have hpq : ∀ t, 0 < x t * q t - y t * p t := cross_curlVel_pos hb hδ
  have hfinal := areFramingsHomotopic_blackboard hb i hpq hdc hε
  have hlast : FitsAt F i (curled γ M ε δ N 1) (blackboardField (curled γ M ε δ N 1)) :=
    { hB1 with
      isFraming := by
        obtain ⟨W, -, hW, -, h1⟩ := hfinal
        exact h1 ▸ hW 1 }
  have hiso : F.IsIsotopicVia (replace hlast) (Equiv.refl _) :=
    (((step1.trans step2).trans step3).trans step4).trans
      (isIsotopicVia_replace_framing hB1 hlast hfinal)
  -- the curves that lead to the last one
  let C : ℝ → ℝ → E := fun u => vec (curledX δ N γ (σ (2 * u - 1)))
    (curledY δ N γ (σ (2 * u - 1))) (liftHeight M ε (coord γ 2) (σ (2 * u)))
  have hearly : ∀ {u}, u ≤ 1 / 2 → C u = raised γ M ε (σ (2 * u)) :=
      fun {u} hu => funext fun t => by
    simp [C, raised, vec, curledX, curledY, hσ,
      Real.smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith)]
  have hlate : ∀ {u}, 1 / 2 ≤ u → C u = curled γ M ε δ N (σ (2 * u - 1)) := fun {u} hu => by
    simp [C, curled, hσ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith)]
  have hC1 : C 1 = curled γ M ε δ N 1 := by
    rw [hlate (by norm_num)]; norm_num [hσ, Real.smoothTransition.one_of_one_le]
  have hσ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ (2 * p.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  have hσ3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ (2 * p.1 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  suffices hbr : (replace hlast).toLink.IsBraided by
    obtain ⟨h, hiso', hbr'⟩ : ∃ h : FitsAt F i (C 1) (blackboardField (C 1)),
        F.IsIsotopicVia (replace h) (Equiv.refl _) ∧ (replace h).toLink.IsBraided := by
      rw [hC1]; exact ⟨hlast, hiso, hbr⟩
    refine ⟨C, h, hiso', hbr',
      contDiff_vec ((contDiff_curled (F.smooth i)).1.comp (hσ3.prodMk contDiff_snd))
        ((contDiff_curled (F.smooth i)).2.comp (hσ3.prodMk contDiff_snd))
        ((contDiff_liftHeight (contDiff_coord (F.smooth i) 2)).comp (hσ2.prodMk contDiff_snd)),
      ?_, fun u => ?_, fun u t => ?_⟩
    · rw [hearly (by norm_num)]
      funext t; ext l
      fin_cases l <;> simp [raised, vec, coord, hσ, liftHeight, hγ]
    · rcases le_total u (1 / 2) with hu | hu
      · exact ⟨_, hearly hu ▸ hfitA _⟩
      · exact ⟨_, hlate hu ▸ hfitB _ (hσI _)⟩
    rcases le_or_gt (7 / 20) |t - round t| with ho | ho
    · left
      obtain ⟨ex, ey⟩ := curled_eq (δ := δ) (N := N) (γ := γ) (t := t) (by linarith)
        (σ (2 * u - 1))
      have ez := liftHeight_eq (M := M) (ε := ε) (z := coord γ 2) (u := σ (2 * u)) (round t) ho
        (abs_sub_round t)
      simp only [C, vec, ex, ey, ez]
      ext l; fin_cases l <;> simp [coord, hγ]
    refine .inr ⟨by linarith, ?_⟩
    rcases le_total u (1 / 2) with hu | hu
    · exact .inl (by simp [hearly hu, raised, vec, Link.shadow, coord, hγ])
    rcases le_or_gt (3 / 20) |t - round t| with ho' | ho'
    · obtain ⟨ex, ey⟩ := curled_eq (δ := δ) (N := N) (γ := γ) ho' (σ (2 * u - 1))
      left
      simp only [hlate hu, curled, vec, ex, ey]
      simp [Link.shadow, coord, hγ]
    · refine .inr ?_
      have := lt_liftHeight_one (M := M) (z := coord γ 2) (t := t) hε (round t) (by linarith)
      simpa [hlate hu, curled, vec] using (le_max_right M₀ B).trans_lt this
  intro j t
  rw [Link.deriv_shadow]
  change Fin F.numComponents at j
  rcases eq_or_ne j i with rfl | hj
  · simp only [Link.shadow, Link.planeCross, replace_curve_self, hdc]
    simp [curled, vec, curledX, curledY, curlX, curlY]
    have e : pull δ t * (cos (angle N t) * x t - sin (angle N t) * y t) *
          (sin (angle N t) * p t + cos (angle N t) * q t) -
        pull δ t * (sin (angle N t) * x t + cos (angle N t) * y t) *
          (cos (angle N t) * p t - sin (angle N t) * q t) =
        pull δ t * (x t * q t - y t * p t) := by
      linear_combination pull δ t * (x t * q t - y t * p t) * sin_sq_add_cos_sq (angle N t)
    simp only [hx_def, hy_def, hγ] at e ⊢
    linarith [e, mul_pos (pull_pos hδ t) (hpq t)]
  · have h := hb j t
    rw [Link.deriv_shadow] at h
    simpa [Link.shadow, Link.planeCross, replace_curve_of_ne _ hj] using h

end Canon.BraidTwist
