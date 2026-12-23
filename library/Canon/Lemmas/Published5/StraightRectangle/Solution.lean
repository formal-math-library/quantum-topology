/-
The Cauchy-Riemann equation on the strip with two marked points on its edge.
-/
import Canon.Lemmas.Published5.StraightRectangle.CornerSolution
import Canon.Lemmas.Published5.StraightRectangle.Map
import Canon.Lemmas.Published5.StraightRectangle.Vanishing

/-!
# The equation on the strip with two marked points

## Main results

* `Published5.StraightRectangle.exists_solution_of_isWeight`: solutions that are real on the edges
  and grow less than given weights.
* `Published5.StraightRectangle.exists_solution`: up to a multiple of the derivative of a change of
  height the equation has solutions that are real on the edges, grow less than `exp (π |t| / 2)` and
  vanish at the two marked points.
-/

open scoped ContDiff Real Topology ComplexConjugate
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h k : ℝ}

/-- The strip without the marked points is a neighbourhood of its points in the strip. -/
theorem marked_mem_nhdsWithin {p : ℝ × ℝ} (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    strip \ {(0, 0), (0, h)} ∈ 𝓝[strip] p :=
  inter_mem_nhdsWithin _ ((toFinite _).isClosed.isOpen_compl.mem_nhds hp.2)

theorem differentiableWithinAt_marked {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (strip \ {(0, 0), (0, h)})) {p : ℝ × ℝ}
    (hp : p ∈ strip \ {(0, 0), (0, h)}) : DifferentiableWithinAt ℝ f strip p :=
  ((hf p hp).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin (marked_mem_nhdsWithin hp)

theorem fderivWithin_marked {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    {p : ℝ × ℝ} (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    fderivWithin ℝ f (strip \ {(0, 0), (0, h)}) p = fderivWithin ℝ f strip p :=
  fderivWithin_inter ((toFinite _).isClosed.isOpen_compl.mem_nhds hp.2)

/-- The operator keeps smooth functions. -/
theorem contDiffOn_dbar {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (strip \ {(0, 0), (0, h)})) :
    ContDiffOn ℝ ∞ (dbar f) (strip \ {(0, 0), (0, h)}) := by
  have h1 := hf.fderivWithin (uniqueDiffOn_marked h) (m := ∞) (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ f (strip \ {(0, 0), (0, h)}) p (1, 0) +
      I * fderivWithin ℝ f (strip \ {(0, 0), (0, h)}) p (0, 1)) (strip \ {(0, 0), (0, h)}) :=
    (h1.clm_apply contDiffOn_const).add (contDiffOn_const.mul (h1.clm_apply contDiffOn_const))
  exact h2.congr fun p hp => by rw [dbar, fderivWithin_marked f hp]

/-- **A solution near one of the marked points.** -/
theorem exists_marked_solution {A : Coefficient} {w : ℝ → ℝ} (hw : IsWeight A w) (hh : 0 < h)
    (hk : k = 0 ∨ k = h) {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (strip \ {(0, 0), (0, h)}))
    (hgc : EndLimit (fun q => ((w q.2)⁻¹ : ℝ) *
      (conj (cornerDerivative q) * g (cornerPoint q + (0, k)))) (fun _ => 0) (-1)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hρ1 : ρ ≤ 1) :
    ∃ η : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ η (strip \ {(0, 0), (0, h)}) ∧
      (∀ t, (η (0, t)).im = 0 ∧ (η (1, t)).im = 0) ∧ (∀ p, ρ ≤ ‖p - (0, k)‖ → η p = 0) ∧
      (∃ r > 0, ∀ p ∈ strip \ {(0, 0), (0, h)}, ‖p - (0, k)‖ < r → dbar η p = g p) ∧
      EndLimit (fun q => ((w q.2)⁻¹ : ℝ) * η (cornerPoint q + (0, k))) (fun _ => 0) (-1) := by
  have hmem : ∀ p ∈ triangleStrip ∩ Metric.ball 0 ρ, p + (0, k) ∈ strip \ {(0, 0), (0, h)} :=
    fun p hp => by
      have hn : |p.2| < h := (norm_snd_le p).trans_lt ((mem_ball_zero_iff.1 hp.2).trans_le hρh)
      refine ⟨⟨by simpa using hp.1.1.1, mem_univ _⟩, fun e => hp.1.2 ?_⟩
      have e1 : p.1 = 0 := by rcases e with e | e <;> simpa using congrArg Prod.fst e
      have e2 : p.2 + k = 0 ∨ p.2 + k = h := by
        rcases e with e | e
        · exact Or.inl (by simpa using congrArg Prod.snd e)
        · exact Or.inr (by simpa using congrArg Prod.snd e)
      have := abs_lt.1 hn
      refine Prod.ext e1 ?_
      rcases hk with rfl | rfl <;> rcases e2 with e2 | e2 <;> simp <;> linarith
  have hsub : ∀ p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}, p - (0, k) ∈ triangleStrip :=
    fun p hp => ⟨⟨by simpa using hp.1.1, mem_univ _⟩, fun e => hp.2 (by
      rw [sub_eq_zero.1 e]
      rcases hk with rfl | rfl <;> simp)⟩
  obtain ⟨η, hη, hηr, hη0, ⟨r, hr, hηe⟩, hηc⟩ := exists_corner_solution hw hρ
    (g := fun p => g (p + (0, k))) (hg.comp (contDiff_id.add contDiff_const).contDiffOn hmem) hgc
  refine ⟨fun p => η (p - (0, k)), hη.comp (contDiff_id.sub contDiff_const).contDiffOn hsub,
    fun t => ⟨?_, ?_⟩, fun p hp => hη0 _ hp, ⟨r, hr, fun p hp hn => ?_⟩, ?_⟩
  · simpa using hηr (t - k)
  · show (η ((1, t) - (0, k))).im = 0
    rw [hη0 _ (hρ1.trans (by simp)), zero_im]
  · have h1 := dbar_comp_add (fun p => η (p - (0, k))) k (p - (0, k))
    simp only [add_sub_cancel_right, sub_add_cancel] at h1
    rw [← h1, hηe _ (hsub p hp) hn, sub_add_cancel]
  · simp only [add_sub_cancel_right]
    exact hηc

theorem dbar_eq_zero {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : f =ᶠ[𝓝 p] 0) : dbar f p = 0 := by
  have h1 : fderivWithin ℝ f strip p = 0 :=
    ((hf.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hf.eq_of_nhds).trans (by simp)
  simp [dbar, h1]

/-- **Solutions with weights at the four ends.**  They are the sum of a function that vanishes far
out and, divided by the weight at the marked points, tends to zero there, and of a smooth function
on the whole strip whose quotient by the weight of the strip tends to zero. -/
theorem exists_solution_of_isWeight (hh : 0 < h) {A B : Coefficient} {W w : ℝ → ℝ}
    (hW : IsWeight A W) (hw : IsWeight B w) {g : ℝ × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (strip \ {(0, 0), (0, h)}))
    (hge : ∀ σ, EndLimit (fun p => ((W p.2)⁻¹ : ℝ) * g p) (fun _ => 0) σ)
    (hgc : ∀ k, k = 0 ∨ k = h → EndLimit (fun q => ((w q.2)⁻¹ : ℝ) *
      (conj (cornerDerivative q) * g (cornerPoint q + (0, k)))) (fun _ => 0) (-1)) :
    ∃ η ζ : ℝ × ℝ → ℂ,
      (ContDiffOn ℝ ∞ η (strip \ {(0, 0), (0, h)}) ∧ (∀ t, (η (0, t)).im = 0 ∧ (η (1, t)).im = 0) ∧
        (∀ p : ℝ × ℝ, h + 1 < |p.2| → η p = 0) ∧ ∀ k, k = 0 ∨ k = h →
          EndLimit (fun q => ((w q.2)⁻¹ : ℝ) * η (cornerPoint q + (0, k))) (fun _ => 0) (-1)) ∧
      (ContDiffOn ℝ ∞ ζ strip ∧ (∀ t, (ζ (0, t)).im = 0 ∧ (ζ (1, t)).im = 0) ∧
        ∀ σ, EndLimit (fun p => ((W p.2)⁻¹ : ℝ) * ζ p) (fun _ => 0) σ) ∧
      ∀ p ∈ strip \ {(0, 0), (0, h)}, dbar (fun q => η q + ζ q) p = g p := by
  set ρ := min (h / 3) 1
  have hρ : 0 < ρ := lt_min (by positivity) one_pos
  have hρh : ρ ≤ h / 3 := min_le_left _ _
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  obtain ⟨η₀, s₀, r₀, z₀, ⟨ε₀, hε₀, e₀⟩, c₀⟩ :=
    exists_marked_solution hw hh (Or.inl rfl) hg (hgc 0 (Or.inl rfl)) hρ (by linarith) hρ1
  obtain ⟨η₁, s₁, r₁, z₁, ⟨ε₁, hε₁, e₁⟩, c₁⟩ :=
    exists_marked_solution hw hh (Or.inr rfl) hg (hgc h (Or.inr rfl)) hρ (by linarith) hρ1
  -- the two solutions vanish near the other marked point and near the ends
  have near : ∀ {k k' : ℝ} {η : ℝ × ℝ → ℂ}, |k' - k| = h → (∀ p, ρ ≤ ‖p - (0, k')‖ → η p = 0) →
      ∀ p : ℝ × ℝ, ‖p - (0, k)‖ < h / 3 → η =ᶠ[𝓝 p] 0 := by
    intro k k' η hkk hz p hp
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
      hp] with q (hq : ‖q - (0, k)‖ < h / 3)
    have h2 := (norm_snd_le (q - (0, k))).trans_lt hq
    have h3 := norm_snd_le (q - (0, k'))
    simp only [Prod.snd_sub, Real.norm_eq_abs] at h2 h3
    have h4 := abs_sub_le k' q.2 k
    rw [hkk, abs_sub_comm k' q.2] at h4
    exact hz q (by linarith)
  have far : ∀ {k' : ℝ} {η : ℝ × ℝ → ℂ}, |k'| ≤ h → (∀ p, ρ ≤ ‖p - (0, k')‖ → η p = 0) →
      ∀ p : ℝ × ℝ, h + 1 < |p.2| → η =ᶠ[𝓝 p] 0 := by
    intro k' η hk' hz p hp
    filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hp] with q hq
    have h3 := norm_snd_le (q - (0, k'))
    simp only [Prod.snd_sub, Real.norm_eq_abs] at h3
    have h4 := abs_sub_abs_le_abs_sub q.2 k'
    exact hz q (by linarith [show h + 1 < |q.2| from hq])
  set g₁ : ℝ × ℝ → ℂ := (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator fun p =>
    g p - (dbar η₀ p + dbar η₁ p) with hg₁
  have hd : ContDiffOn ℝ ∞ (fun p => g p - (dbar η₀ p + dbar η₁ p)) (strip \ {(0, 0), (0, h)}) :=
    hg.sub ((contDiffOn_dbar s₀).add (contDiffOn_dbar s₁))
  have hz : ∀ {k : ℝ} {η η' : ℝ × ℝ → ℂ} {ε : ℝ}, 0 < ε →
      (∀ p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}, ‖p - (0, k)‖ < ε → dbar η p = g p) →
      (∀ p : ℝ × ℝ, ‖p - (0, k)‖ < h / 3 → η' =ᶠ[𝓝 p] 0) →
      (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p => g p - (dbar η p + dbar η' p))
        =ᶠ[𝓝 (0, k)] 0 := by
    intro k η η' ε hε he hn
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), k) (lt_min hε (show 0 < h / 3 by positivity))]
      with p hp
    rw [mem_ball_iff_norm] at hp
    refine indicator_apply_eq_zero.2 fun hpS => ?_
    rw [he p hpS (hp.trans_le (min_le_left _ _)),
      dbar_eq_zero (hn p (hp.trans_le (min_le_right _ _))), add_zero, sub_self]
  have hg₁s : ContDiffOn ℝ ∞ g₁ strip := fun p hp => by
    by_cases hpS : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
    · exact ((hd p hpS).congr (fun q hq => indicator_of_mem hq _)
        (indicator_of_mem hpS _)).mono_of_mem_nhdsWithin (marked_mem_nhdsWithin hpS)
    · have e : g₁ =ᶠ[𝓝 p] fun _ => 0 := by
        have hp' : p = (0, 0) ∨ p = (0, h) := by
          by_contra hc
          exact hpS ⟨hp, hc⟩
        rcases hp' with rfl | rfl
        · exact hz hε₀ e₀ (near (by simp [abs_of_pos hh]) z₁)
        · simp only [hg₁, add_comm (dbar η₀ _)]
          exact hz hε₁ e₁ (near (by simp [abs_of_pos hh]) z₀)
      exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  have habs : ∀ {σ : ℤˣ} {p : ℝ × ℝ}, h + 2 ≤ ((σ : ℤ) : ℝ) * p.2 → h + 1 < |p.2| := by
    intro σ p ht
    rcases Int.units_eq_one_or σ with rfl | rfl
    · linarith [le_abs_self p.2, show h + 2 ≤ p.2 by simpa using ht]
    · linarith [neg_le_abs p.2, show h + 2 ≤ -p.2 by simpa using ht]
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ strip → h + 1 < |p.2| → p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)} :=
    fun hp ht => ⟨hp, fun e => by
      rcases e with rfl | rfl
      · simp at ht; linarith
      · simp [abs_of_pos hh] at ht; linarith⟩
  obtain ⟨ζ, hζ, hζr, hζe, hζl⟩ := exists_weighted_solution hW hg₁s fun σ => by
    refine (hge σ).congr (T₀ := h + 2) fun p hp ht => ?_
    have hp1 := habs ht
    rw [hg₁, indicator_of_mem (hmem hp hp1), dbar_eq_zero (far (by simp [hh.le]) z₀ p hp1),
      dbar_eq_zero (far (by simp [abs_of_pos hh]) z₁ p hp1), add_zero, sub_zero]
  refine ⟨fun p => η₀ p + η₁ p, ζ, ⟨s₀.add s₁, fun t => by simp [(r₀ t).1, (r₀ t).2, (r₁ t).1,
    (r₁ t).2], fun p hp => ?_, fun k hk => ?_⟩, ⟨hζ, hζr, hζl⟩, fun p hp => ?_⟩
  · simp [(far (by simp [hh.le]) z₀ p hp).eq_of_nhds,
      (far (by simp [abs_of_pos hh]) z₁ p hp).eq_of_nhds]
  · obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt (show 0 < h / 3 by positivity)
    have key : ∀ {η η' : ℝ × ℝ → ℂ}, (∀ p : ℝ × ℝ, ‖p - (0, k)‖ < h / 3 → η' =ᶠ[𝓝 p] 0) →
        EndLimit (fun q => ((w q.2)⁻¹ : ℝ) * η (cornerPoint q + (0, k))) (fun _ => 0) (-1) →
        EndLimit (fun q => ((w q.2)⁻¹ : ℝ) * (η (cornerPoint q + (0, k)) +
          η' (cornerPoint q + (0, k)))) (fun _ => 0) (-1) := by
      intro η η' hn hc
      refine hc.congr (T₀ := R) fun q _ ht => ?_
      have h2 : ‖cornerPoint q + (0, k) - (0, k)‖ < h / 3 := by
        rw [add_sub_cancel_right]
        exact hR q (by simp at ht; linarith)
      rw [(hn _ h2).eq_of_nhds, Pi.zero_apply, add_zero]
    rcases hk with rfl | rfl
    · exact key (near (by simp [abs_of_pos hh]) z₁) c₀
    · simp only [add_comm (η₀ _)]
      exact key (near (by simp [abs_of_pos hh]) z₀) c₁
  · have d₀ := differentiableWithinAt_marked s₀ hp
    have d₁ := differentiableWithinAt_marked s₁ hp
    rw [dbar_add hp.1 (d₀.fun_add d₁) ((hζ p hp.1).differentiableWithinAt (by simp)),
      dbar_add hp.1 d₀ d₁, hζe p hp.1, hg₁, indicator_of_mem hp]
    ring

/-- The weight at a marked point. -/
theorem isWeight_exp : IsWeight crossingCoefficient fun t => Real.exp (π / 2 * t) := by
  refine ⟨fun t => (Real.exp_pos _).ne', by fun_prop, fun t => ?_⟩
  refine (((hasDerivAt_id t).const_mul (π / 2)).exp).congr_deriv ?_
  simp only [id, mul_one, crossingCoefficient]
  ring

/-- The weight of the strip. -/
theorem isWeight_cosh : IsWeight bigonCoefficient fun t => Real.cosh (π / 2 * t) := by
  refine ⟨fun t => (Real.cosh_pos _).ne', Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id),
    fun t => (((hasDerivAt_id t).const_mul (π / 2)).cosh).congr_deriv ?_⟩
  simp only [id, mul_one, bigonCoefficient, bigonFun, Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos (π / 2 * t)).ne'
  field_simp

/-- The two weights at an end. -/
theorem endLimit_cosh (σ : ℤˣ) :
    EndLimit (fun p => (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) *
      (Real.cosh (π / 2 * p.2) : ℂ)) (fun _ => 1 / 2) σ := by
  refine ((endLimit_exp Real.pi_pos σ).comp_contDiff (Φ := fun z : ℂ => (1 + z) / 2)
    (by fun_prop)).congr (T₀ := 0) (fun p _ _ => ?_) |>.congr_limit fun _ _ => by simp
  rw [← ofReal_mul, Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [show -(π / 2 * ((((1 : ℤˣ) : ℤ) : ℝ) * p.2)) + π / 2 * p.2 = 0 by simp,
      show -(π / 2 * ((((1 : ℤˣ) : ℤ) : ℝ) * p.2)) + -(π / 2 * p.2) =
        -(π * ((((1 : ℤˣ) : ℤ) : ℝ) * p.2)) by simp; ring]
    push_cast
    simp
  · rw [show -(π / 2 * ((((-1 : ℤˣ) : ℤ) : ℝ) * p.2)) + -(π / 2 * p.2) = 0 by simp,
      show -(π / 2 * ((((-1 : ℤˣ) : ℤ) : ℝ) * p.2)) + π / 2 * p.2 =
        -(π * ((((-1 : ℤˣ) : ℤ) : ℝ) * p.2)) by simp; ring, add_comm]
    push_cast
    simp

/-- **Solutions on the strip with two marked points.**  Up to a multiple of the derivative of a
change of height the equation can be solved. -/
theorem exists_solution (hh : 0 < h) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (h0 : χ 0 = 0) (h1 : χ h = 1) {g : ℝ × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (strip \ {(0, 0), (0, h)}))
    (hge : ∀ σ : ℤˣ, EndLimit (fun p => (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) * g p)
      (fun _ => 0) σ)
    (hgc : ∀ k, k = 0 ∨ k = h → EndLimit (fun q => ((Real.exp (π / 2 * q.2))⁻¹ : ℝ) *
      (conj (cornerDerivative q) * g (cornerPoint q + (0, k)))) (fun _ => 0) (-1)) :
    ∃ (c : ℝ) (η : ℝ × ℝ → ℂ), ContDiffOn ℝ ∞ η (strip \ {(0, 0), (0, h)}) ∧
      (∀ t, (η (0, t)).im = 0 ∧ (η (1, t)).im = 0) ∧
      (∀ p ∈ strip \ {(0, 0), (0, h)}, dbar η p = g p + c * I * deriv χ p.2) ∧
      (∀ σ : ℤˣ, EndLimit (fun p => (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) * η p)
        (fun _ => 0) σ) ∧
      ∀ k, k = 0 ∨ k = h → EndLimit (fun q => ((Real.exp (π / 2 * q.2))⁻¹ : ℝ) *
        η (cornerPoint q + (0, k))) (fun _ => 0) (-1) := by
  have hC0 : ∀ x : ℝ, (Real.cosh x : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  obtain ⟨η, ζ, ⟨s₁, r₁, z₁, c₁⟩, ⟨s₂, r₂, c₂⟩, e⟩ := exists_solution_of_isWeight hh
    isWeight_cosh isWeight_exp hg (fun σ => by
      refine (endLimit_mul_zero (endLimit_inv (endLimit_cosh σ) fun _ => by norm_num)
        (hge σ)).congr (T₀ := 0) fun p _ _ => ?_
      have h2 : (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (Real.exp_pos _).ne'
      have h3 := hC0 (π / 2 * p.2)
      rw [ofReal_inv]
      field_simp) hgc
  set c : ℝ := (ζ (0, 0)).re - (ζ (0, h)).re with hc
  set G : ℝ × ℝ → ℂ := fun p => ζ p + ((-(ζ (0, 0)).re + c * χ p.2 : ℝ) : ℂ) with hG
  have hχ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((-(ζ (0, 0)).re + c * χ p.2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul (hχ.comp contDiff_snd)))
  have hGs : ContDiffOn ℝ ∞ G strip := s₂.add hχ'.contDiffOn
  have hG0 : ∀ k, k = 0 ∨ k = h → G (0, k) = 0 := by
    have hre : ∀ k, ζ (0, k) = ((ζ (0, k)).re : ℂ) := fun k =>
      Complex.ext rfl (by simp [(r₂ k).1])
    rintro k (rfl | rfl)
    · simp only [hG, h0]
      push_cast
      linear_combination hre 0
    · simp only [hG, h1, hc]
      push_cast
      linear_combination hre k
  refine ⟨c, fun p => η p + G p, s₁.add (hGs.mono sdiff_subset), fun t => ?_,
    fun p hp => ?_, fun σ => ?_, fun k hk => ?_⟩
  · simp [hG, (r₁ t).1, (r₁ t).2, (r₂ t).1, (r₂ t).2]
  · have dχ := (hχ'.differentiable (by simp) p).differentiableWithinAt (s := strip)
    have h5 : dbar (fun p => ((-(ζ (0, 0)).re + c * χ p.2 : ℝ) : ℂ)) p = c * I * deriv χ p.2 := by
      have h6 : HasFDerivAt (fun p : ℝ × ℝ => ((-(ζ (0, 0)).re + c * χ p.2 : ℝ) : ℂ))
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((c * deriv χ p.2 : ℝ) : ℂ)) p := by
        refine (ofRealCLM.hasFDerivAt.comp p (((((hχ.differentiable (by simp)
          p.2).hasDerivAt.const_mul c).const_add _).hasFDerivAt).comp p
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv ?_
        ext <;> simp
      rw [dbar, h6.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p hp.1)]
      simp
      ring
    simp only [hG, ← add_assoc]
    rw [dbar_add hp.1 ((differentiableWithinAt_marked s₁ hp).fun_add
      ((s₂ p hp.1).differentiableWithinAt (by simp))) dχ, e p hp, h5]
  · obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
    refine (((endLimit_mul (endLimit_cosh σ) (c₂ σ)).add (endLimit_mul (endLimit_exp
      Real.pi_div_two_pos σ) (EndLimit.const ((-(ζ (0, 0)).re : ℝ) : ℂ) σ))).congr_limit
        fun _ _ => by simp).congr (T₀ := max (h + 2) (R + 1)) fun p hp ht => ?_
    have hp1 : h + 1 < |p.2| ∧ R < |p.2| := by
      have h3 := (le_max_left _ _).trans ht
      have h4 := (le_max_right (h + 2) _).trans ht
      have h5 : ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · simpa using le_abs_self p.2
        · simpa using neg_le_abs p.2
      constructor <;> linarith
    have hχ0 : χ p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h2 => (hR _ h2).not_gt hp1.2
    have h3 := hC0 (π / 2 * p.2)
    simp only [z₁ p hp1.1, hG, hχ0, mul_zero, add_zero, zero_add, ofReal_inv]
    rw [mul_assoc, mul_inv_cancel_left₀ h3, mul_add]
  · have hv := endLimit_of_eq_zero (G := fun p => G (p + (0, k)))
      (hGs.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp =>
        ⟨by simpa using hp.1, mem_univ _⟩) (by simpa using hG0 k hk)
    exact (((c₁ k hk).add hv).congr_limit fun _ _ => (add_zero _).symm).congr (T₀ := 0)
      fun q _ _ => mul_add _ _ _

end Published5.StraightRectangle

end
