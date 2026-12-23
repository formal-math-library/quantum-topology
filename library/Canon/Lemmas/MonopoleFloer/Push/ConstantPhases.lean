/-
Constant phases between converging paths.
-/
import Canon.Lemmas.Analysis.LineSection
import Canon.Lemmas.MonopoleFloer.Push.PathSequences
import Canon.Lemmas.MonopoleFloer.Push.SpinorProduct
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms

/-!
# Constant phases

Let paths of points be near a trajectory at each time, after a constant phase.  The scalar product
of the spinors then determines a phase which depends smoothly on the time.  If all paths solve the
equation, up to slow gauge transformations, then this phase depends slowly on the time.

## Main results

* `MonopoleFloer.tendsto_im_div_spinorProduct`: the speed of the phase is small.
* `MonopoleFloer.exists_constant_phase`: the phases.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory FurtherProofs.MonopoleKnot SmoothConvergence
open SeibergWitten (contMDiff_direction direction spinorSMul direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Small multiples of unit spinors are small. -/
theorem exists_fieldNorm_smul_spinorSMul_le [T2Space Y] [ConnectedSpace Y] (hu0 : ∀ x, u x ≠ 0) :
    ∃ C, ∀ (f : Y → ℝ) (c : BlownUp Y), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → IsConfiguration e c →
      fieldNorm e 0 (0, fun y => f y • spinorSMul (direction he u y) Complex.I (c.spinor y)) ≤
        C * fieldNorm e 2 (fun y _ => f y, 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_fieldNorm he
  refine ⟨C, fun f c hf hc => ?_⟩
  have hN : 0 ≤ fieldNorm e 2 (fun y (_ : Fin 3) => f y, (0 : Y → ℍ[ℝ])) := Real.sqrt_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [fieldNorm_zero_sq, ← mul_one ((_ * _ : ℝ) ^ 2), ← hc.2.2, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) (integrable_frameVolume he
    (continuous_const.mul (hc.1.2.continuous.norm.pow 2))) (ae_of_all _ fun y => ?_)
  have h1 : ‖fun _ : Fin 3 => f y‖ ≤ C * fieldNorm e 2 (fun y _ => f y, 0) :=
    (hC (fun y _ => f y, 0) ⟨contMDiff_pi_space.2 fun _ => hf, contMDiff_const⟩ y).1
  rw [pi_norm_const] at h1
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero, norm_smul, ← mul_pow,
    SeibergWitten.norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) 2

include he in
/-- The spinors of converging points converge. -/
theorem TendsToPair.tendsto_fieldNorm_spinor {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (h : TendsToPair e c c₀) (hc : ∀ i, IsSmoothField ((c i).form, (c i).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (m : ℕ) :
    Tendsto (fun i => fieldNorm e m (0, (c i).spinor - c₀.spinor)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => fieldNorm_snd_le he
    (x := ((c i).form - c₀.form, (c i).spinor - c₀.spinor))
      ⟨(hc i).1.sub hc₀.1, (hc i).2.sub hc₀.2⟩) (h.tendsto_fieldNorm m)

/-- **The speed of the phase is small.**  The scalar product of the spinors of two solutions with
the gradients `w` and `w'` has the derivative in the numerator, where `f` is the speed of a gauge
transformation.  Divided by the scalar product it is almost real if the solutions are near each
other. -/
theorem tendsto_im_div_spinorProduct [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c c' : ℕ → BlownUp Y}
    {c₀ : BlownUp Y} (h : TendsToPair e c c₀) (h' : TendsToPair e c' c₀)
    (hc : ∀ i, IsConfiguration e (c i)) (hc' : ∀ i, IsConfiguration e (c' i))
    (hc₀ : IsConfiguration e c₀) {w w' : ℕ → Field Y} {w₀ : Field Y} (hw : ∀ i, IsSmoothField (w i))
    (hw' : ∀ i, IsSmoothField (w' i)) (hw₀ : IsSmoothField w₀)
    (hwt : Tendsto (fun i => fieldNorm e 0 (w i - w₀)) atTop (𝓝 0))
    (hwt' : Tendsto (fun i => fieldNorm e 0 (w' i - w₀)) atTop (𝓝 0)) {f : ℕ → Y → ℝ}
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i))
    (hft : Tendsto (fun i => fieldNorm e 2 (fun y _ => f i y, 0)) atTop (𝓝 0)) (b : ℕ → ℝ) :
    Tendsto (fun i => ((b i * spinorProduct he u (c i).spinor (c' i).spinor +
      (spinorProduct he u (-(w i).2) (c' i).spinor +
        spinorProduct he u (c i).spinor (-(w' i).2 + fun y =>
          f i y • spinorSMul (direction he u y) Complex.I ((c' i).spinor y)))) /
            spinorProduct he u (c i).spinor (c' i).spinor).im) atTop (𝓝 0) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC⟩ := exists_fieldNorm_smul_spinorSMul_le (he := he) hu0
  have h1 := h.tendsto_fieldNorm_spinor (he := he) (fun i => (hc i).1) hc₀.1 0
  have h2 := h'.tendsto_fieldNorm_spinor (he := he) (fun i => (hc' i).1) hc₀.1 0
  have h3 := tendsto_spinorProduct (he := he) (φ := fun i => (c i).spinor)
    (ψ := fun i => (c' i).spinor) hu hu0 (fun i => (hc i).1.2) hc₀.1.2 (fun i => (hc' i).1.2)
      hc₀.1.2 h1 h2
  have hm {w : ℕ → Field Y} (hw : ∀ i, IsSmoothField (w i))
      (hwt : Tendsto (fun i => fieldNorm e 0 (w i - w₀)) atTop (𝓝 0)) :
      Tendsto (fun i => fieldNorm e 0 (0, -(w i).2 - -w₀.2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => ?_) hwt
    rw [fieldNorm_sub_comm he (hw i) hw₀]
    have h4 := fieldNorm_snd_le he (k := 0) (x := w₀ - w i) ⟨hw₀.1.sub (hw i).1, hw₀.2.sub (hw i).2⟩
    rwa [Prod.snd_sub, show w₀.2 - (w i).2 = -(w i).2 - -w₀.2 by abel] at h4
  have h4 := tendsto_spinorProduct (he := he) (φ := fun i => -(w i).2) (φ₀ := -w₀.2)
    (ψ := fun i => (c' i).spinor) hu hu0 (fun i => (hw i).2.neg) hw₀.2.neg (fun i => (hc' i).1.2)
      hc₀.1.2 (hm hw hwt) h2
  let v (i : ℕ) (y : Y) : ℍ[ℝ] :=
    f i y • spinorSMul (direction he u y) Complex.I ((c' i).spinor y)
  have hv (i : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v i) :=
    (hf i).smul (contMDiff_spinorSMul hn contMDiff_const (hc' i).1.2)
  have hvt : Tendsto (fun i => fieldNorm e 0 (0, -(w' i).2 + v i - -w₀.2)) atTop (𝓝 0) := by
    have h5 := (hm hw' hwt').add (hft.const_mul C)
    rw [mul_zero, add_zero] at h5
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => ?_) h5
    have h6 := fieldNorm_add_le he 0 (x := (0, -(w' i).2 - -w₀.2)) (y := (0, v i))
      ⟨contMDiff_const, (hw' i).2.neg.sub hw₀.2.neg⟩ ⟨contMDiff_const, hv i⟩
    rw [Prod.mk_add_mk, add_zero, sub_add_eq_add_sub] at h6
    exact h6.trans (add_le_add_right (hC _ _ (hf i) (hc' i)) _)
  have h5 := tendsto_spinorProduct (he := he) (φ := fun i => (c i).spinor)
    (ψ := fun i => -(w' i).2 + v i) (ψ₀ := -w₀.2) hu hu0 (fun i => (hc i).1.2) hc₀.1.2
      (fun i => (hw' i).2.neg.add (hv i)) hw₀.2.neg h1 hvt
  rw [spinorProduct_self hu0 hc₀] at h3
  have h6 := ((Complex.continuous_im.tendsto _).comp ((h4.add h5).div h3 one_ne_zero))
  rw [div_one, add_comm, im_spinorProduct_add hu0] at h6
  refine h6.congr' ((h3.eventually_ne one_ne_zero).mono fun i hi => ?_)
  beta_reduce
  rw [Function.comp_apply, Pi.div_apply, add_div (b i * _ : ℂ), mul_div_cancel_right₀ _ hi,
    Complex.add_im, Complex.ofReal_im, zero_add]

variable [T2Space Y] {q : Field Y → Field Y} {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

/-- **Constant phases.**  Paths which tend to a trajectory at sequences of times, up to constant
phases, tend to it uniformly in the time after phases which depend smoothly on the time.  They
depend slowly on it if the imaginary part of the logarithmic derivative of the scalar product is
small. -/
theorem exists_constant_phase (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hγ : IsTrajectory he u q a b γ) {p : ℕ → ℝ → BlownUp Y} {E : ℕ → Prop}
    (hE : ∀ᶠ n in atTop, E n) (hp : ∀ n, E n → ∀ t, IsConfiguration e (p n t)) {F : ℕ → ℝ → ℂ}
    (hF : ∀ n t, F n t = spinorProduct he u (γ t).spinor (p n t).spinor)
    (hFs : ∀ n, E n → ContDiff ℝ ∞ (F n))
    (h : ∀ (n : ℕ → ℕ) (t : ℕ → ℝ) (c : BlownUp Y), StrictMono n → (∀ i, E (n i)) →
      IsConfiguration e c → TendsToPair e (fun i => γ (t i)) c →
        ∃ (φ : ℕ → ℕ) (α : ℕ → ℝ), StrictMono φ ∧ TendsToPair e (fun i =>
          (p (n (φ i)) (t (φ i))).gauge he u fun _ => Complex.exp (α i * Complex.I)) c ∧
            Tendsto (fun i => (deriv (F (n (φ i))) (t (φ i)) / F (n (φ i)) (t (φ i))).im) atTop
              (𝓝 0)) :
    ∃ a : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (a n)) ∧
      (∀ r, 0 < r → ∀ᶠ n in atTop, ∀ t, |deriv (a n) t| < r) ∧
        ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
          IsNear e m r (γ t) ((p n t).gauge he u fun _ => Complex.exp (a n t * Complex.I)) := by
  have hn := contMDiff_direction he u hu hu0
  have hg (α : ℝ) : (fun _ => Complex.exp (α * Complex.I)) ∈ gaugeGroup Y :=
    const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I α)
  -- the scalar products tend to one after the phases
  have h1 {n : ℕ → ℕ} {t : ℕ → ℝ} {c : BlownUp Y} {α : ℕ → ℝ} (hn' : ∀ i, E (n i))
      (hc : IsConfiguration e c) (hγc : TendsToPair e (fun i => γ (t i)) c)
      (hpc : TendsToPair e (fun i =>
        (p (n i) (t i)).gauge he u fun _ => Complex.exp (α i * Complex.I)) c) :
      Tendsto (fun i => Complex.exp (α i * Complex.I) * F (n i) (t i)) atTop (𝓝 1) := by
    have hs {c' : ℕ → BlownUp Y} (h : TendsToPair e c' c) (hc' : ∀ i, IsConfiguration e (c' i)) :
        Tendsto (fun i => fieldNorm e 0 (0, (c' i).spinor - c.spinor)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => fieldNorm_snd_le he
        (x := ((c' i).form - c.form, (c' i).spinor - c.spinor))
          ⟨(hc' i).1.1.sub hc.1.1, (hc' i).1.2.sub hc.1.2⟩) (h.tendsto_fieldNorm 0)
    have hp' (i : ℕ) := (hp _ (hn' i) (t i)).gauge hn (hg (α i)) hu0
    have h2 := tendsto_spinorProduct (he := he) hu hu0 (fun i => (hγ.2.1 _).1.2) hc.1.2
      (fun i => (hp' i).1.2) hc.1.2 (hs hγc fun i => hγ.2.1 _) (hs hpc hp')
    rw [spinorProduct_self hu0 hc] at h2
    refine h2.congr fun i => ?_
    rw [hF]
    exact spinorProduct_spinorSMul hu hu0 (hγ.2.1 _).1.2 (hp _ (hn' i) (t i)).1.2 _
  have h2 : ∀ᶠ n in atTop, ∀ t, F n t ≠ 0 := by
    refine hγ.eventually_forall hE fun n t c hn' hnE hc hγc => ?_
    obtain ⟨φ, α, hφ, h3, -⟩ := h n t c hn' hnE hc hγc
    obtain ⟨i, hi⟩ := ((h1 (fun i => hnE (φ i)) hc (hγc.comp hφ.tendsto_atTop) h3).eventually_ne
      one_ne_zero).exists
    exact ⟨φ i, right_ne_zero_of_mul hi⟩
  have h3 (n : ℕ) : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ((E n ∧ ∀ t, F n t ≠ 0) → ∀ t,
      Complex.exp (a t * Complex.I) * F n t = ‖F n t‖ ∧
        deriv a t = -(deriv (F n) t / F n t).im) := by
    by_cases h4 : E n ∧ ∀ t, F n t ≠ 0
    · obtain ⟨L, hL, hexp, -⟩ := Complex.exists_contDiff_log_of_normedSpace (hFs n h4.1) h4.2
        (y₀ := 0) (Complex.exp_log (h4.2 0))
      refine ⟨fun t => -(L t).im, (Complex.imCLM.contDiff.comp hL).neg, fun _ t => ⟨?_, ?_⟩⟩
      · rw [← hexp, Complex.norm_exp, ← Complex.exp_add, Complex.ofReal_exp]
        refine congrArg _ (Complex.ext ?_ ?_) <;> simp
      · have h5 := (hL.differentiable (by simp) t).hasDerivAt
        have h6 := h5.cexp
        rw [show (fun t => Complex.exp (L t)) = F n from funext hexp, hexp] at h6
        rw [h6.deriv, mul_div_cancel_left₀ _ (h4.2 t)]
        exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h5).neg.deriv
    · exact ⟨fun _ => 0, contDiff_const, fun h => absurd h h4⟩
  choose a ha h4 using h3
  refine ⟨a, ha, fun r hr => ?_, fun m r hr => ?_⟩
  · refine hγ.eventually_forall (hE.and h2) fun n t c hn' hnE hc hγc => ?_
    obtain ⟨φ, α, hφ, -, h5⟩ := h n t c hn' (fun i => (hnE i).1) hc hγc
    obtain ⟨i, hi⟩ := (h5.abs.eventually_lt_const (by simpa using hr)).exists
    exact ⟨φ i, by rwa [(h4 _ (hnE _) _).2, abs_neg]⟩
  · refine hγ.eventually_forall (hE.and h2) fun n t c hn' hnE hc hγc => ?_
    obtain ⟨φ, α, hφ, h5, -⟩ := h n t c hn' (fun i => (hnE i).1) hc hγc
    have h6 := h1 (fun i => (hnE (φ i)).1) hc (hγc.comp hφ.tendsto_atTop) h5
    have h7 : Tendsto (fun i => Complex.exp ((a (n (φ i)) (t (φ i)) - α i : ℝ) * Complex.I)) atTop
        (𝓝 1) := by
      have h8 := (Complex.continuous_ofReal.tendsto _).comp h6.norm
      have h9 := h8.div h6 one_ne_zero
      rw [norm_one, Complex.ofReal_one, div_one] at h9
      refine h9.congr fun i => ?_
      rw [Pi.div_apply, Function.comp_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        ← ((h4 _ (hnE (φ i))) (t (φ i))).1, mul_div_mul_right _ _ ((hnE (φ i)).2 _),
        ← Complex.exp_sub, ← sub_mul, Complex.ofReal_sub]
    have h8 := h5.gauge_of_isSupClose (he := he) hu hu0 (fun i => ((hp _ (hnE (φ i)).1 _).gauge hn
      (hg (α i)) hu0).1) hc.1 (fun i => hg (a (n (φ i)) (t (φ i)) - α i))
        (const_mem_gaugeGroup norm_one) (isSupClose_const h7)
    rw [show c.gauge he u (fun _ => 1) = c from c.gauge_one] at h8
    have h9 (i : ℕ) : ((p (n (φ i)) (t (φ i))).gauge he u fun _ =>
        Complex.exp (α i * Complex.I)).gauge he u (fun _ =>
          Complex.exp ((a (n (φ i)) (t (φ i)) - α i : ℝ) * Complex.I)) =
        (p (n (φ i)) (t (φ i))).gauge he u fun _ =>
          Complex.exp (a (n (φ i)) (t (φ i)) * Complex.I) := by
      rw [gauge_gauge_point hu0 (hg _) (hg _)]
      refine congrArg (fun g => (p (n (φ i)) (t (φ i))).gauge he u g) (funext fun _ => ?_)
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
    simp only [h9] at h8
    obtain ⟨i, hi⟩ := ((hγc.comp hφ.tendsto_atTop).eventually_isNear (he := he) h8
      (fun i => (hγ.2.1 _).1) (fun i => ((hp _ (hnE (φ i)).1 _).gauge hn (hg _) hu0).1) hc.1 m
        hr).exists
    exact ⟨φ i, hi⟩

end MonopoleFloer

