import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandleTarget
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The clasping loops are the ellipses of the handles

In each block the two loops of the midway stage are carried onto the two ellipses by four
families of loops, all blocks at once: the time of the shapes becomes even, a translation
proportional to the sine of the angle makes each loop planar, the factor across the plane becomes
constant, and the angle is turned linearly.

## Main definitions

* `Canon.HandleTarget.blockLoops`: loops about the centres of the blocks;
* `Canon.HandleTarget.timedLoop`, `Canon.HandleTarget.shiftedLoop`,
  `Canon.HandleTarget.planarLoop`: the stages.

## Main results

* `Canon.exists_isotopy_handlePattern`
-/

noncomputable section

open Real Set Function
open scoped ContDiff

namespace Canon.HandleTarget

variable {ι : Type*} {n : ℕ} {y : ι → ℂ} {ρ ε : ℝ} {c : Fin n → ι × Fin 2}

/-- Loops given relative to a point, about the points of the blocks. -/
def blockLoops (y : ι → ℂ) (c : Fin n → ι × Fin 2) (Q : Fin 2 → ℝ → ℝ × ℂ) (k : Fin n) (x : ℝ) :
    ℝ × ℂ :=
  (0, y (c k).1) + Q (c k).2 x

/-- A family of loops in the discs of their blocks gives an isotopy of all at once. -/
theorem chartIsotopic_loops (hy : IsBlockPlacing y ρ) (b : Fin n → ι)
    (Q : ℝ → Fin n → ℝ → ℝ × ℂ) (hQ : ∀ k, ContDiff ℝ ∞ (uncurry fun u => Q u k))
    (hper : ∀ u k, Periodic (Q u k) 1) (hn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k x, ‖(Q u k x).2‖ ≤ 2 * ρ)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k x, deriv (Q u k) x ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k l s t, b k = b l → ∀ m : ℤ, (Q u k s).2 = (Q u l t).2 →
      (Q u k s).1 = (Q u l t).1 + 2 * m → k = l ∧ ∃ i : ℤ, t = s + i) :
    ChartIsotopic (fun k x => (0, y (b k)) + Q 0 k x) fun k x => (0, y (b k)) + Q 1 k x := by
  refine chartIsotopic_of_family (fun u k x => (0, y (b k)) + Q u k x)
    (fun k => contDiff_const.add (hQ k)) fun u hu => ?_
  have hball : ∀ k x, ((0, y (b k)) + Q u k x).2 ∈ Metric.closedBall (y (b k)) (2 * ρ) :=
    fun k x => by simpa [mem_closedBall_iff_norm] using hn u hu k x
  have hsm : ∀ k, ContDiff ℝ ∞ (Q u k) := fun k =>
    (hQ k).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun k => contDiff_const.add (hsm _), fun k x => ?_, fun k x => ⟨?_, fun h => ?_⟩,
    fun k x => ?_, fun k l s t h1 h2 => ?_⟩
  · simp [hper u k x]
  · exact mem_ball_zero_iff.1 (hy.subset_ball _ (hball k x))
  · exact absurd (h ▸ hball k x) (hy.ne_zero _)
  · show deriv (fun x => (0, y (b k)) + Q u k x) x ≠ 0
    rw [deriv_const_add]
    exact hd u hu _ x
  · obtain hb : b k = b l := by
      by_contra hne
      exact Set.disjoint_left.1 (hy.disjoint hne) (hball k s) (h1 ▸ hball l t)
    simp only [Prod.snd_add, Prod.fst_add, zero_add, hb, add_right_inj] at h1 h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    exact hsep u hu k l s t hb m h1 (mul_left_cancel₀ pi_ne_zero (by linarith))

/-- A family of pairs of loops in the discs gives an isotopy in all blocks at once. -/
theorem chartIsotopic_blockLoops (hy : IsBlockPlacing y ρ) (hc : Injective c)
    (Q : ℝ → Fin 2 → ℝ → ℝ × ℂ) (hQ : ∀ j, ContDiff ℝ ∞ (uncurry fun u => Q u j))
    (hper : ∀ u j, Periodic (Q u j) 1) (hn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j x, ‖(Q u j x).2‖ ≤ 2 * ρ)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j x, deriv (Q u j) x ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, ∀ m : ℤ, (Q u i s).2 = (Q u j t).2 →
      (Q u i s).1 = (Q u j t).1 + 2 * m → i = j ∧ ∃ k : ℤ, t = s + k) :
    ChartIsotopic (blockLoops y c (Q 0)) (blockLoops y c (Q 1)) :=
  chartIsotopic_loops hy (fun k => (c k).1) (fun u k => Q u (c k).2) (fun _ => hQ _)
    (fun u _ => hper u _) (fun u hu _ => hn u hu _) (fun u hu _ => hd u hu _)
    fun u hu _ _ s t hb m h1 h2 =>
      (hsep u hu _ _ s t m h1 h2).imp (fun e => hc (Prod.ext hb e)) id

/-- Equal sines and cosines of `2πs` and `2πt` make the times differ by an integer. -/
theorem exists_int_eq_add {s t : ℝ} (h1 : sin (2 * π * s) = sin (2 * π * t))
    (h2 : cos (2 * π * s) = cos (2 * π * t)) : ∃ k : ℤ, t = s + k := by
  have e : Circle.exp (2 * π * t) = Circle.exp (2 * π * s) := Circle.ext (Complex.ext
    (by simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h2])
    (by simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h1]))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
  exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩

/-- A positive radius times a turning direction has no vanishing derivative. -/
theorem deriv_mul_exp_ne_zero {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (h : g x ≠ 0)
    {D : ℂ} (hD : HasDerivAt
      (fun z : ℝ => (g z : ℂ) * Complex.exp ((2 * π * z : ℝ) * Complex.I)) D x) : D ≠ 0 := by
  intro h0
  have hθ : HasDerivAt (fun z : ℝ => ((2 * π * z : ℝ) : ℂ) * Complex.I)
      (((2 * π : ℝ) : ℂ) * Complex.I) x := by
    simpa using (((hasDerivAt_id x).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
  have e := hD.unique (hg.ofReal_comp.mul hθ.cexp)
  rw [h0] at e
  have e' : ((g' : ℂ) + g x * ((2 * π : ℝ) * Complex.I)) *
      Complex.exp ((2 * π * x : ℝ) * Complex.I) = 0 := by
    linear_combination -e
  have him := congrArg Complex.im
    ((mul_eq_zero.1 e').resolve_right (Complex.exp_ne_zero _))
  simp at him
  exact h him

/-- Points of positive radius with equal offsets have equal radii and times up to an integer. -/
theorem eq_of_mul_exp_eq {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a : ℂ) * Complex.exp ((2 * π * s : ℝ) * Complex.I) =
      (b : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) : a = b ∧ ∃ k : ℤ, t = s + k := by
  have hab : a = b := by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos ha, abs_of_pos hb, -Complex.ofReal_mul]
      using this
  subst hab
  have e := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h
  exact ⟨rfl, exists_int_eq_add
    (by simpa [Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul] using congrArg Complex.im e)
    (by simpa [Complex.exp_ofReal_mul_I_re, -Complex.ofReal_mul] using congrArg Complex.re e)⟩

/-- The loops with the time of their shapes between `τ` and the even one. -/
def timedLoop (ε : ℝ) (τ : ℝ → ℝ) (u : ℝ) (j : Fin 2) (x : ℝ) : ℝ × ℂ :=
  (lift j ((1 - u) * τ x + u * x),
    (ε * modulus j ((1 - u) * τ x + u * x) : ℝ) *
      Complex.exp ((2 * π * x : ℝ) * Complex.I))

/-- The loops pushed along the diagonal in proportion to the sine of the angle. -/
def shiftedLoop (ε u : ℝ) (j : Fin 2) (x : ℝ) : ℝ × ℂ :=
  (lift j x, (ε * modulus j x : ℝ) * Complex.exp ((2 * π * x : ℝ) * Complex.I) +
    (u * (ε / 4) * sin (π * lift j x) : ℝ) * (1 + Complex.I))

/-- A planar loop about the angle zero and its mirror image about the angle one. -/
def planarLoop (a : ℝ → ℝ) (α β : ℝ) : Fin 2 → ℝ → ℝ × ℂ :=
  ![fun x => (-(3 / 4 * (α * sin (2 * π * x) + β * cos (2 * π * x))),
      (a (sin (2 * π * x)) * (cos (2 * π * x) - sin (2 * π * x)) : ℝ)),
    fun x => (1 + 3 / 4 * (α * cos (2 * π * x) + β * sin (2 * π * x)),
      (a (cos (2 * π * x)) * (sin (2 * π * x) - cos (2 * π * x)) : ℝ) * Complex.I)]

/-- The direction at `2πx` has period one. -/
theorem periodic_exp_two_pi (x : ℝ) :
    Complex.exp ((2 * π * (x + 1) : ℝ) * Complex.I) =
      Complex.exp ((2 * π * x : ℝ) * Complex.I) := by
  rw [show (2 * π * (x + 1) : ℝ) * Complex.I =
    (2 * π * x : ℝ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- The angles are unchanged by whole turns. -/
theorem lift_int (j : Fin 2) (x : ℝ) (k : ℤ) : lift j (x + k) = lift j x := by
  simpa using (lift_periodic j).int_mul k x

/-- The distances are unchanged by whole turns. -/
theorem modulus_int (j : Fin 2) (x : ℝ) (k : ℤ) : modulus j (x + k) = modulus j x := by
  simpa using (modulus_periodic j).int_mul k x

/-- The loops cannot meet at one time. -/
theorem eq_of_lift_eq {i j : Fin 2} {x : ℝ} {m : ℤ} (h : lift i x = lift j x + 2 * m)
    (h' : modulus i x = modulus j x) : i = j := by
  fin_cases i <;> fin_cases j <;> simp at h h' ⊢
  · exact modulus_ne (k := -m) (by push_cast; linarith) h'.symm
  · exact modulus_ne (k := m) (by linarith) h'

/-- The time of the shapes can be made even. -/
theorem chartIsotopic_timedLoop (hy : IsBlockPlacing y ρ) (hc : Injective c) (hε : 0 < ε)
    (hερ : ε ≤ ρ) {τ : ι → ℝ → ℝ} (hτ : ∀ i, ContDiff ℝ ∞ (τ i))
    (hτ1 : ∀ i x, τ i (x + 1) = τ i x + 1) :
    ChartIsotopic (fun k x => (0, y (c k).1) + timedLoop ε (τ (c k).1) 0 (c k).2 x)
      fun k x => (0, y (c k).1) + timedLoop ε (τ (c k).1) 1 (c k).2 x := by
  have hper : ∀ i, Periodic (fun x => τ i x - x) 1 := fun i x => by simp [hτ1]
  have hτk : ∀ i x (k : ℤ), τ i (x + k) = τ i x + k := fun i x k => by
    have h := (hper i).int_mul k x
    simp at h
    linarith
  have hpos : ∀ j x, 0 < ε * modulus j x := fun j x => mul_pos hε (modulus_pos j x)
  have hsm : ∀ i u, ContDiff ℝ ∞ fun x => (1 - u) * τ i x + u * x := fun i u => by
    have := hτ i
    fun_prop
  refine chartIsotopic_loops hy (fun k => (c k).1) (fun u k => timedLoop ε (τ (c k).1) u (c k).2)
    (fun k => ?_) (fun u k x => ?_) (fun u _ k x => ?_) (fun u _ k x h => ?_)
    fun u _ k l s t hb m h1 h2 => ?_
  · have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * τ (c k).1 p.2 + p.1 * p.2 :=
      ((contDiff_const.sub contDiff_fst).mul ((hτ _).comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_snd)
    exact ((contDiff_lift _).comp hT).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_modulus _).comp hT))).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const).cexp)
  · simp only [timedLoop, hτ1, periodic_exp_two_pi]
    rw [show (1 - u) * (τ (c k).1 x + 1) + u * (x + 1) = (1 - u) * τ (c k).1 x + u * x + 1 by ring,
      lift_periodic, modulus_periodic]
  · simp only [timedLoop, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hε, abs_of_pos (modulus_pos _ _)]
    nlinarith [modulus_le (c k).2 ((1 - u) * τ (c k).1 x + u * x),
      modulus_pos (c k).2 ((1 - u) * τ (c k).1 x + u * x)]
  · have hP : ContDiff ℝ ∞ (timedLoop ε (τ (c k).1) u (c k).2) :=
      ((contDiff_lift _).comp (hsm _ u)).prodMk
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul ((contDiff_modulus _).comp (hsm _ u)))).mul
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
            contDiff_const).cexp)
    have hD := (hP.differentiable (by simp) x).hasDerivAt
    have hg := ((contDiff_const (c := ε)).mul
      ((contDiff_modulus (c k).2).comp (hsm (c k).1 u))).differentiable
      (by simp) x |>.hasDerivAt
    exact deriv_mul_exp_ne_zero hg (hpos _ _).ne'
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD) (by simp [h])
  · obtain ⟨hm, i, rfl⟩ := eq_of_mul_exp_eq (hpos _ _) (hpos _ _) h1
    simp only [timedLoop] at h2
    rw [hτk, show (1 - u) * (τ (c l).1 s + i) + u * (s + i) =
      (1 - u) * τ (c l).1 s + u * s + i by ring] at h2 hm
    rw [lift_int] at h2
    rw [modulus_int] at hm
    rw [show τ (c k).1 = τ (c l).1 from congrArg τ hb] at h2 hm
    exact ⟨hc (Prod.ext hb (eq_of_lift_eq h2 (mul_left_cancel₀ hε.ne' hm))), i, rfl⟩

/-- The loops can be pushed along the diagonal until they are planar. -/
theorem chartIsotopic_shiftedLoop (hy : IsBlockPlacing y ρ) (hc : Injective c) (hε : 0 < ε)
    (hερ : ε ≤ ρ) :
    ChartIsotopic (blockLoops y c (shiftedLoop ε 0)) (blockLoops y c (shiftedLoop ε 1)) := by
  have hpos : ∀ j x, 0 < ε * modulus j x := fun j x => mul_pos hε (modulus_pos j x)
  refine chartIsotopic_blockLoops hy hc _ (fun j => ?_) (fun u j x => ?_) (fun u hu j x => ?_)
    (fun u _ j x h => ?_) fun u _ i j s t m h1 h2 => ?_
  · have hl := (contDiff_lift j).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact hl.prodMk (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_modulus j).comp contDiff_snd))).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const).cexp).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.mul contDiff_const).mul
        (contDiff_const.mul hl).sin)).mul contDiff_const))
  · simp only [shiftedLoop, periodic_exp_two_pi, lift_periodic j x, modulus_periodic j x]
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (modulus_pos _ _)]
    have hI : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    rw [abs_of_nonneg hu.1, abs_div, abs_of_pos hε, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : u * (ε / 4) * |sin (π * lift j x)| ≤ ε / 4 := by
      calc _ ≤ 1 * (ε / 4) * 1 := by
            gcongr
            exacts [hu.2, abs_sin_le_one _]
        _ = _ := by ring
    nlinarith [modulus_le j x, norm_nonneg ((1 : ℂ) + Complex.I),
      mul_le_mul h1 hI (norm_nonneg _) (by positivity)]
  · have hP : ContDiff ℝ ∞ (shiftedLoop ε u j) := (contDiff_lift j).prodMk
      (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_modulus j))).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_const.mul (contDiff_lift j)).sin)).mul contDiff_const))
    have hD := h ▸ (hP.differentiable (by simp) x).hasDerivAt
    have hl : HasDerivAt (lift j) 0 x :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD
    have hshift : HasDerivAt
        (fun z => ((u * (ε / 4) * sin (π * lift j z) : ℝ) : ℂ) * (1 + Complex.I)) 0 x := by
      simpa using (((hl.const_mul π).sin.const_mul (u * (ε / 4))).ofReal_comp).mul_const
        (1 + Complex.I)
    have hX := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hD).sub hshift
    refine deriv_mul_exp_ne_zero
      (((contDiff_const (c := ε)).mul (contDiff_modulus j)).differentiable (by simp) x).hasDerivAt
      (hpos j x).ne' (hX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)) (by simp)
    simp [shiftedLoop]
  · simp only [shiftedLoop] at h1 h2
    have hs : sin (π * lift i s) = sin (π * lift j t) := by
      rw [h2, mul_add, show π * (2 * (m : ℝ)) = m * (2 * π) by ring, sin_add_int_mul_two_pi]
    rw [hs, add_left_inj] at h1
    obtain ⟨hm, k, rfl⟩ := eq_of_mul_exp_eq (hpos _ _) (hpos _ _) h1
    rw [lift_int] at h2
    rw [modulus_int] at hm
    exact ⟨eq_of_lift_eq h2 (mul_left_cancel₀ hε.ne' hm), k, rfl⟩

variable {a : ℝ → ℝ} {α β : ℝ}

/-- The planar loops are smooth when their factor is. -/
theorem contDiff_planarLoop (ha : ContDiff ℝ ∞ a) (j : Fin 2) :
    ContDiff ℝ ∞ (planarLoop a α β j) := by
  have hs : ContDiff ℝ ∞ fun x => sin (2 * π * x) := by fun_prop
  have hc : ContDiff ℝ ∞ fun x => cos (2 * π * x) := by fun_prop
  fin_cases j
  · exact ((contDiff_const.mul ((contDiff_const.mul hs).add (contDiff_const.mul hc))).neg).prodMk
      (Complex.ofRealCLM.contDiff.comp ((ha.comp hs).mul (hc.sub hs)))
  · exact (contDiff_const.add
      (contDiff_const.mul ((contDiff_const.mul hc).add (contDiff_const.mul hs)))).prodMk
      ((Complex.ofRealCLM.contDiff.comp ((ha.comp hc).mul (hs.sub hc))).mul contDiff_const)

/-- The planar loops close up. -/
theorem planarLoop_periodic (a : ℝ → ℝ) (α β : ℝ) (j : Fin 2) :
    Periodic (planarLoop a α β j) 1 := by
  intro x
  fin_cases j <;> simp only [planarLoop, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

/-- The planar loops stay within twice the bound of their factor. -/
theorem norm_planarLoop_snd_le {M : ℝ} (h : ∀ z, |z| ≤ 1 → |a z| ≤ M) (j : Fin 2) (x : ℝ) :
    ‖(planarLoop a α β j x).2‖ ≤ 2 * M := by
  have hs := abs_sin_le_one (2 * π * x)
  have hc := abs_cos_le_one (2 * π * x)
  fin_cases j <;>
    simp only [planarLoop, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
  · calc _ ≤ M * 2 := mul_le_mul (h _ hs) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
          ((abs_nonneg _).trans (h _ hs))
      _ = _ := mul_comm _ _
  · calc _ ≤ M * 2 := mul_le_mul (h _ hc) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
          ((abs_nonneg _).trans (h _ hc))
      _ = _ := mul_comm _ _

/-- The planar loops have no vanishing derivative when the first has none. -/
theorem deriv_planarLoop_ne_zero (ha : ContDiff ℝ ∞ a)
    (h : ∀ x, deriv (planarLoop a α β 0) x ≠ 0) (j : Fin 2) (x : ℝ) :
    deriv (planarLoop a α β j) x ≠ 0 := by
  fin_cases j
  · exact h x
  intro h0
  have hM : planarLoop a α β 1 = fun z =>
      (1 - (planarLoop a α β 0 (1 / 4 - z)).1,
        (planarLoop a α β 0 (1 / 4 - z)).2 * Complex.I) := by
    funext z
    have hsin : sin (2 * π * (1 / 4 - z)) = cos (2 * π * z) := by
      rw [show 2 * π * (1 / 4 - z) = π / 2 - 2 * π * z by ring, sin_pi_div_two_sub]
    have hcos : cos (2 * π * (1 / 4 - z)) = sin (2 * π * z) := by
      rw [show 2 * π * (1 / 4 - z) = π / 2 - 2 * π * z by ring, cos_pi_div_two_sub]
    simp only [planarLoop, Matrix.cons_val_zero, Matrix.cons_val_one, hsin, hcos]
    exact Prod.ext (by ring) rfl
  have hQ : HasDerivAt (fun z => planarLoop a α β 0 (1 / 4 - z))
      (-deriv (planarLoop a α β 0) (1 / 4 - x)) x := by
    simpa [Function.comp_def] using
      ((contDiff_planarLoop ha 0).differentiable (by simp) (1 / 4 - x)).hasDerivAt.scomp x
        ((hasDerivAt_id x).const_sub (1 / 4))
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hQ).const_sub 1
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hQ).mul_const Complex.I
  have e := (HasDerivAt.prodMk h1 h2).deriv
  change deriv (fun z => ((1 : ℝ) - (planarLoop a α β 0 (1 / 4 - z)).1,
    (planarLoop a α β 0 (1 / 4 - z)).2 * Complex.I)) x = _ at e
  rw [← hM, show deriv (planarLoop a α β 1) x = 0 from h0] at e
  refine h (1 / 4 - x) ?_
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, eq_comm (a := (0 : ℝ)),
    eq_comm (a := (0 : ℂ)), mul_eq_zero, Complex.I_ne_zero, or_false, neg_eq_zero,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_neg, Prod.snd_neg] at e ⊢
  exact e

/-- A combination of sine and cosine with coefficients in the unit disc is at most one. -/
theorem sin_mul_cos_le_one {z : ℝ} (hαβ : α ^ 2 + β ^ 2 ≤ 1) :
    |α * sin z + β * cos z| ≤ 1 ∧ |α * cos z + β * sin z| ≤ 1 := by
  have := sin_sq_add_cos_sq z
  constructor <;> refine abs_le_one_iff_mul_self_le_one.2 ?_
  · nlinarith [sq_nonneg (α * cos z - β * sin z)]
  · nlinarith [sq_nonneg (α * sin z - β * cos z)]

/-- The planar loops are apart, and each is embedded when the first coordinates with the offsets
tell the sine and cosine. -/
theorem planarLoop_separated (hpos : ∀ z, |z| ≤ 1 → 0 < a z) (hαβ : α ^ 2 + β ^ 2 ≤ 1)
    (h1 : 1 ≤ α + β) (h2 : (α + β) ^ 2 ≤ 2)
    (hinj : ∀ s c s' c' : ℝ, |s| ≤ 1 → α * s + β * c = α * s' + β * c' →
      a s * (c - s) = a s' * (c' - s') → s = s' ∧ c = c')
    (i j : Fin 2) (s t : ℝ) (m : ℤ) (hw : (planarLoop a α β i s).2 = (planarLoop a α β j t).2)
    (hφ : (planarLoop a α β i s).1 = (planarLoop a α β j t).1 + 2 * m) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have hsm : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → 3 / 4 * p = 3 / 4 * q + 2 * (m : ℝ) → p = q := by
    intro p q hp hq e
    have hb : |(m : ℝ)| < 1 := abs_lt.2 (by
      constructor <;> linarith [abs_le.1 hp, abs_le.1 hq])
    have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    rw [hm] at e
    push_cast at e
    linarith
  have hcross : ∀ s t : ℝ, cos (2 * π * s) = sin (2 * π * s) → sin (2 * π * t) = cos (2 * π * t) →
      ∀ k : ℤ, 1 + 3 / 4 * (α + β) * (sin (2 * π * s) + sin (2 * π * t)) ≠ 2 * k := by
    intro s t hs ht k hk
    have es := sin_sq_add_cos_sq (2 * π * s)
    have et := sin_sq_add_cos_sq (2 * π * t)
    rw [hs] at es
    rw [← ht] at et
    set p := sin (2 * π * s)
    set q := sin (2 * π * t)
    have hq : (p + q) ^ 2 = 0 ∨ (p + q) ^ 2 = 2 := by
      rcases mul_self_eq_mul_self_iff.1 (show p * p = q * q by nlinarith) with e | e
      · exact .inr (by rw [e]; nlinarith)
      · exact .inl (by rw [e]; ring)
    have hk' : (2 * (k : ℝ) - 1) ^ 2 = 9 / 16 * ((α + β) ^ 2 * (p + q) ^ 2) := by
      rw [← hk]; ring
    rcases hq with e | e <;> rw [e] at hk'
    · have : (2 * k - 1 : ℤ) = 0 := by
        exact_mod_cast sq_eq_zero_iff.1 (hk'.trans (by ring))
      omega
    · have hlo : (1 : ℤ) < (2 * k - 1) ^ 2 := by
        have : (1 : ℝ) < (2 * (k : ℝ) - 1) ^ 2 := by nlinarith
        exact_mod_cast this
      have hhi : (2 * k - 1) ^ 2 < (9 : ℤ) := by
        have : (2 * (k : ℝ) - 1) ^ 2 < 9 := by nlinarith
        exact_mod_cast this
      have b1 : -1 ≤ k := by nlinarith
      have b2 : k ≤ 1 := by nlinarith
      interval_cases k
      all_goals simp at hlo hhi
  have hmix : ∀ s t : ℝ, (planarLoop a α β 0 s).2 = (planarLoop a α β 1 t).2 → ∀ k : ℤ,
      (planarLoop a α β 1 t).1 - (planarLoop a α β 0 s).1 ≠ 2 * k := by
    intro s t e k
    simp only [planarLoop, Matrix.cons_val_zero, Matrix.cons_val_one] at e ⊢
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [-Complex.ofReal_mul, -Complex.ofReal_sub] at e1 e2
    have hs := e1.resolve_left (hpos _ (abs_sin_le_one _)).ne'
    have ht := e2.resolve_left (hpos _ (abs_cos_le_one _)).ne'
    rw [sub_eq_zero] at hs ht
    rw [hs, ← ht]
    intro hk
    exact hcross s t hs ht k (by linear_combination hk)
  have hA : ∀ z : ℝ, |α * sin (2 * π * z) + β * cos (2 * π * z)| ≤ 1 ∧
      |α * cos (2 * π * z) + β * sin (2 * π * z)| ≤ 1 := fun z => sin_mul_cos_le_one hαβ
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one] at hw hφ
  · refine ⟨rfl, ?_⟩
    simp only [planarLoop, Matrix.cons_val_zero, Complex.ofReal_inj] at hw hφ
    obtain ⟨u, v⟩ := hinj _ _ _ _ (abs_sin_le_one _)
      (hsm _ _ (hA t).1 (hA s).1 (by linarith)).symm hw
    exact exists_int_eq_add u v
  · exact absurd (by push_cast; linarith) (hmix s t hw (-m))
  · exact absurd (by linarith) (hmix t s hw.symm m)
  · refine ⟨rfl, ?_⟩
    simp only [planarLoop, Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_mul_right_iff,
      Complex.I_ne_zero, or_false, Complex.ofReal_inj] at hw hφ
    obtain ⟨u, v⟩ := hinj _ _ _ _ (abs_cos_le_one _)
      (hsm _ _ (hA s).2 (hA t).2 (by linarith)) hw
    exact exists_int_eq_add v u

/-- The derivative of the sine and cosine of `2πx`, by the first coordinate and the offset. -/
theorem deriv_planarLoop_zero {x a' : ℝ} (hd : HasDerivAt a a' (sin (2 * π * x)))
    (h : deriv (planarLoop a α β 0) x = 0) :
    α * cos (2 * π * x) - β * sin (2 * π * x) = 0 ∧
      a' * cos (2 * π * x) * (cos (2 * π * x) - sin (2 * π * x)) -
        a (sin (2 * π * x)) * (sin (2 * π * x) + cos (2 * π * x)) = 0 := by
  have hθ : HasDerivAt (fun z : ℝ => 2 * π * z) (2 * π) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π)
  have h1 := (((hθ.sin.const_mul α).add (hθ.cos.const_mul β)).const_mul (3 / 4)).neg
  have h2 := ((hd.comp x hθ.sin).mul (hθ.cos.sub hθ.sin)).ofReal_comp
  have e := (HasDerivAt.prodMk h1 h2).deriv
  change deriv (planarLoop a α β 0) x = _ at e
  rw [h] at e
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
  obtain ⟨e1, e2⟩ := e
  have e2' := Complex.ofReal_eq_zero.1 e2.symm
  constructor
  · have : (3 / 4 * (2 * π)) * (α * cos (2 * π * x) - β * sin (2 * π * x)) = 0 := by
      linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · have : (2 * π) * (a' * cos (2 * π * x) * (cos (2 * π * x) - sin (2 * π * x)) -
        a (sin (2 * π * x)) * (sin (2 * π * x) + cos (2 * π * x))) = 0 := by
      simp only [Function.comp_apply, Pi.sub_apply] at e2'
      linarith
    exact (mul_eq_zero.1 this).resolve_left two_pi_pos.ne'

/-- The factor of the third stage, between the one of the profile and a constant. -/
def planarFactor (ρ ε u z : ℝ) : ℝ := (1 - u) * (ε / 4 * profile z) + u * (ρ / (4 * √2))

/-- The factor of the third stage is positive. -/
theorem planarFactor_pos (hρ : 0 < ρ) (hε : 0 < ε) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : |z| ≤ 1) : 0 < planarFactor ρ ε u z := by
  have h1 : 0 < ε / 4 * profile z := mul_pos (by positivity) (profile_pos hz)
  have h2 : 0 < ρ / (4 * √2) := by positivity
  rcases hu.1.eq_or_lt with rfl | h0
  · simpa [planarFactor] using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) h1.le) (mul_pos h0 h2)

/-- The factor of the third stage is at most the radius of the discs. -/
theorem planarFactor_le (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) {u z : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : planarFactor ρ ε u z ≤ ρ := by
  have h1 : ε / 4 * profile z ≤ ρ := by
    nlinarith [profile_le z, pi_lt_d2]
  have h2 : ρ / (4 * √2) ≤ ρ := div_le_self hρ.le (by nlinarith [one_lt_sqrt_two])
  calc planarFactor ρ ε u z ≤ (1 - u) * ρ + u * ρ := by
        unfold planarFactor; gcongr <;> linarith [hu.1, hu.2]
    _ = ρ := by ring

/-- The factor across the planes can be made constant. -/
theorem chartIsotopic_planarFactor (hy : IsBlockPlacing y ρ) (hc : Injective c) (hε : 0 < ε)
    (hερ : ε ≤ ρ) :
    ChartIsotopic (blockLoops y c (planarLoop (planarFactor ρ ε 0) 1 0))
      (blockLoops y c (planarLoop (planarFactor ρ ε 1) 1 0)) := by
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, |z| ≤ 1 → 0 < planarFactor ρ ε u z :=
    fun u hu z hz => planarFactor_pos hy.pos hε hu hz
  have hsm : ∀ u, ContDiff ℝ ∞ (planarFactor ρ ε u) := fun u =>
    (contDiff_const.mul (contDiff_const.mul contDiff_profile)).add contDiff_const
  refine chartIsotopic_blockLoops hy hc _ (fun j => ?_) (fun u j => planarLoop_periodic _ _ _ j)
    (fun u hu j x => norm_planarLoop_snd_le (fun z hz => (abs_of_pos (hpos u hu z hz)).trans_le
      (planarFactor_le hy.pos hε hερ hu)) j x) (fun u hu j x => ?_)
    fun u hu => planarLoop_separated (hpos u hu) (by norm_num) (by norm_num) (by norm_num) ?_
  · have hp := contDiff_profile
    have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => planarFactor ρ ε q.1 q.2 :=
      ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul (hp.comp contDiff_snd))).add
        (contDiff_fst.mul contDiff_const)
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => sin (2 * π * q.2) := by fun_prop
    have hc' : ContDiff ℝ ∞ fun q : ℝ × ℝ => cos (2 * π * q.2) := by fun_prop
    fin_cases j
    · exact ((contDiff_const.mul ((contDiff_const.mul hs).add (contDiff_const.mul hc'))).neg).prodMk
        (Complex.ofRealCLM.contDiff.comp ((ha.comp (contDiff_fst.prodMk hs)).mul (hc'.sub hs)))
    · exact (contDiff_const.add
        (contDiff_const.mul ((contDiff_const.mul hc').add (contDiff_const.mul hs)))).prodMk
        ((Complex.ofRealCLM.contDiff.comp
          ((ha.comp (contDiff_fst.prodMk hc')).mul (hs.sub hc'))).mul contDiff_const)
  · refine deriv_planarLoop_ne_zero (hsm u) (fun z h => ?_) j x
    obtain ⟨e1, e2⟩ := deriv_planarLoop_zero
      ((hsm u).differentiable (by simp) _).hasDerivAt h
    simp only [one_mul, zero_mul, sub_zero] at e1
    rw [e1] at e2
    have hs : sin (2 * π * z) ≠ 0 := fun hs => by
      nlinarith [sin_sq_add_cos_sq (2 * π * z)]
    simp [hs, (hpos u hu _ (abs_sin_le_one _)).ne'] at e2
  · intro s c s' c' hs e1 e2
    obtain rfl : s = s' := by simpa using e1
    exact ⟨rfl, by simpa using mul_left_cancel₀ (hpos u hu s hs).ne' e2⟩

/-- The coefficients of the last stage. -/
theorem turn_coefficients {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - u) + u / √2) ^ 2 + (u / √2) ^ 2 ≤ 1 ∧ 1 ≤ (1 - u) + u / √2 + u / √2 ∧
      ((1 - u) + u / √2 + u / √2) ^ 2 ≤ 2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hd : u / √2 = u * √2 / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]; linear_combination (-u) * h2
  have h3 := one_lt_sqrt_two
  have h4 : √2 < 3 / 2 := by nlinarith
  rw [hd]
  have := mul_nonneg hu.1 (by linarith [hu.2] : 0 ≤ 1 - u)
  have e : ((1 - u) + u * √2 / 2) ^ 2 + (u * √2 / 2) ^ 2 =
      1 - (2 - √2) * (u * (1 - u)) := by linear_combination (u ^ 2 / 2) * h2
  exact ⟨by nlinarith, by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩

/-- The angles can be turned linearly to those of the ellipses. -/
theorem chartIsotopic_planarTurn (hy : IsBlockPlacing y ρ) (hc : Injective c) :
    ChartIsotopic (blockLoops y c (planarLoop (fun _ => ρ / (4 * √2)) 1 0))
      (blockLoops y c (planarLoop (fun _ => ρ / (4 * √2)) (1 / √2) (1 / √2))) := by
  have hb : 0 < ρ / (4 * √2) := div_pos hy.pos (by positivity)
  have hle : ρ / (4 * √2) ≤ ρ := div_le_self hy.pos.le (by nlinarith [one_lt_sqrt_two])
  have h := chartIsotopic_blockLoops hy hc
    (fun u => planarLoop (fun _ => ρ / (4 * √2)) ((1 - u) + u / √2) (u / √2))
    (fun j => ?_) (fun u j => planarLoop_periodic _ _ _ j)
    (fun u _ j x => norm_planarLoop_snd_le (fun z _ => (abs_of_pos hb).trans_le hle) j x)
    (fun u hu j x => ?_)
    fun u hu => planarLoop_separated (fun _ _ => hb) (turn_coefficients hu).1
      (turn_coefficients hu).2.1 (turn_coefficients hu).2.2 ?_
  · simpa using h
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => sin (2 * π * q.2) := by fun_prop
    have hc' : ContDiff ℝ ∞ fun q : ℝ × ℝ => cos (2 * π * q.2) := by fun_prop
    have hα : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) + q.1 / √2 := by fun_prop
    have hβ : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 / √2 := by fun_prop
    fin_cases j
    · exact ((contDiff_const.mul ((hα.mul hs).add (hβ.mul hc'))).neg).prodMk
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hc'.sub hs)))
    · exact (contDiff_const.add (contDiff_const.mul ((hα.mul hc').add (hβ.mul hs)))).prodMk
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.sub hc'))).mul contDiff_const)
  · refine deriv_planarLoop_ne_zero contDiff_const (fun z h => ?_) j x
    obtain ⟨e1, e2⟩ := deriv_planarLoop_zero (hasDerivAt_const _ _) h
    simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hb.ne', false_or] at e2
    have hsum := (turn_coefficients hu).2.1
    have : ((1 - u) + u / √2 + u / √2) * cos (2 * π * z) = 0 := by
      linear_combination e1 + u / √2 * e2
    have hcos := (mul_eq_zero.1 this).resolve_left (by linarith)
    have hsin : sin (2 * π * z) = 0 := by linarith
    have h1 := sin_sq_add_cos_sq (2 * π * z)
    rw [hsin, hcos] at h1
    norm_num at h1
  · intro s c s' c' _ e1 e2
    have e2' := mul_left_cancel₀ hb.ne' e2
    have hsum := (turn_coefficients hu).2.1
    have : ((1 - u) + u / √2 + u / √2) * (s - s') = 0 := by
      linear_combination e1 - u / √2 * e2'
    obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))
    exact ⟨rfl, by linarith⟩

/-- The last stage is the ellipse of the handle. -/
theorem range_chartCurve_planarLoop (y : ℂ) (ρ : ℝ) (j : Fin 2) :
    range (chartCurve fun x =>
      (0, y) + planarLoop (fun _ => ρ / (4 * √2)) (1 / √2) (1 / √2) j x) =
      handlePattern y ρ j := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hd : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]; linarith
  have hb : ρ / (4 * √2) = ρ / 4 * (√2 / 2) := by rw [← hd]; ring
  let θ : Fin 2 → ℝ → ℝ := ![fun x => -(2 * π * x + π / 4), fun x => 2 * π * x + π / 4 + π]
  have key : ∀ x, chartPoint ((0, y) + planarLoop (fun _ => ρ / (4 * √2)) (1 / √2) (1 / √2) j x) =
      blockTube y ρ (SeifertHandle.placing (SeifertHandle.curve j (Circle.exp (θ j x)))) := by
    intro x
    have hre : ∀ t, ((Circle.exp t : Circle) : ℂ).re = cos t := fun t => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : ∀ t, ((Circle.exp t : Circle) : ℂ).im = sin t := fun t => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [blockTube, SeifertHandle.placing_apply, chartPoint, hd, hb]
    fin_cases j <;>
      simp only [planarLoop, θ, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        SeifertHandle.curve, SeifertHandle.tube, SeifertHandle.firstTube, SeifertHandle.exchange,
        Function.comp_apply, Complex.zero_re, Complex.zero_im, add_zero, one_mul, hre, him,
        ← Circle.exp_neg, ← Circle.exp_add, cos_neg, sin_neg, cos_add,
        sin_add, cos_pi, sin_pi, mul_zero, sub_zero, sin_pi_div_four, cos_pi_div_four,
        Prod.fst_add, Prod.snd_add, zero_add]
    · refine congrArg exteriorChart (Prod.ext (congrArg Circle.exp (by ring)) ?_)
      apply Complex.ext <;> simp [-Complex.ofReal_mul, -Complex.ofReal_sub]
      ring
    · refine congrArg exteriorChart (Prod.ext (congrArg Circle.exp (by ring)) ?_)
      apply Complex.ext <;> simp [-Complex.ofReal_mul, -Complex.ofReal_sub]
      ring
  have hsurj : Surjective fun x => Circle.exp (θ j x) := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    fin_cases j
    · exact ⟨(-t - π / 4) / (2 * π), congrArg Circle.exp (by simp [θ]; field_simp; ring)⟩
    · exact ⟨(t - π - π / 4) / (2 * π), congrArg Circle.exp (by simp [θ]; field_simp; ring)⟩
  rw [handlePattern, ← hsurj.range_comp]
  exact congrArg range (funext key)

end Canon.HandleTarget

namespace Canon

open HandleTarget

/-- An isotopy which keeps the round circle carries the loops of the handles, in all blocks at
once, onto the ellipses of the handles. -/
theorem exists_isotopy_handlePattern {n : ℕ} {ι : Type*} (y : ι → ℂ) {ρ ε : ℝ}
    (hy : IsBlockPlacing y ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) (c : Fin n → ι × Fin 2)
    (hc : Injective c) {τ : ι → ℝ → ℝ} (hτ : ∀ i, ContDiff ℝ ∞ (τ i))
    (hτ1 : ∀ i x, τ i (x + 1) = τ i x + 1) :
    ∃ ψ : AmbientIsotopy, ψ.toFun 1 '' range roundCircle = range roundCircle ∧
      ∀ k, ψ.toFun 1 '' range (chartCurve (HandleTarget.curve (y (c k).1) ε (τ (c k).1) (c k).2)) =
        handlePattern (y (c k).1) ρ (c k).2 := by
  have e1 : (fun k x => ((0, y (c k).1) : ℝ × ℂ) + timedLoop ε (τ (c k).1) 1 (c k).2 x) =
      blockLoops y c (shiftedLoop ε 0) := by
    funext k x; simp [blockLoops, timedLoop, shiftedLoop]
  have e2 : shiftedLoop ε 1 = planarLoop (planarFactor ρ ε 0) 1 0 := by
    funext j x
    have hs := profile_mul_self (sin (2 * π * x))
    have hc := profile_mul_self (cos (2 * π * x))
    fin_cases j <;> refine Prod.ext (by simp [shiftedLoop, planarLoop, lift]) ?_
    · have hsin : sin (π * lift 0 x) = -(profile (sin (2 * π * x)) * sin (2 * π * x)) := by
        rw [hs, ← sin_neg]; simp [lift]; ring_nf
      apply Complex.ext <;>
        simp [shiftedLoop, planarLoop, planarFactor, modulus, hsin, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul, -Complex.ofReal_neg] <;> ring
    · have hsin : sin (π * lift 1 x) = -(profile (cos (2 * π * x)) * cos (2 * π * x)) := by
        rw [hc, ← sin_add_pi]
        show sin (π * (1 + 3 / 4 * cos (2 * π * x))) = _
        ring_nf
      apply Complex.ext <;>
        simp [shiftedLoop, planarLoop, planarFactor, modulus, hsin, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul, -Complex.ofReal_neg] <;> ring
  have e3 : planarFactor ρ ε 1 = fun _ => ρ / (4 * √2) := by
    funext z; simp [planarFactor]
  obtain ⟨ψ, hψO, hψ⟩ := (e1 ▸ chartIsotopic_timedLoop hy hc hε hερ hτ hτ1).trans
    ((chartIsotopic_shiftedLoop hy hc hε hερ).trans
      ((e2 ▸ (e3 ▸ chartIsotopic_planarFactor hy hc hε hερ)).trans
        (chartIsotopic_planarTurn hy hc)))
  refine ⟨ψ, hψO, fun k => ?_⟩
  have e0 : (fun x => ((0, y (c k).1) : ℝ × ℂ) + timedLoop ε (τ (c k).1) 0 (c k).2 x) =
      HandleTarget.curve (y (c k).1) ε (τ (c k).1) (c k).2 := by
    funext x; simp [timedLoop, HandleTarget.curve]
  rw [← e0, hψ k]
  exact range_chartCurve_planarLoop _ _ _

end Canon

end
