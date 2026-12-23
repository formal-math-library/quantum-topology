import Canon.Other.Proofs.Knot.Framed.Blackboard
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Framings of curves with immersed shadow

Along a curve with immersed vertical projection the velocity, the blackboard field and the
vertical vector form a basis, so every framing is deformed to the blackboard field turned by an
angle function, and only the number of turns of that function matters.
-/

noncomputable section

open scoped ContDiff
open Real

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {γ v : ℝ → E}

/-- A vertical component `c` and a component `b` along the blackboard field. -/
def normalField (γ : ℝ → E) (b c : ℝ → ℝ) (t : ℝ) : E :=
  b t • blackboardField γ t + c t • !₂[0, 0, 1]

/-- The blackboard field turned by the angle `θ` towards the vertical. -/
def turnedField (γ : ℝ → E) (θ : ℝ → ℝ) : ℝ → E :=
  normalField γ (fun t => cos (θ t)) fun t => sin (θ t)

/-- A smooth curve of period one with immersed vertical projection. -/
structure IsShadowImmersed (γ : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ 1
  sq_pos : ∀ t, 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2

lemma Link.isShadowImmersed {L : Link} (h : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (i : Fin L.numComponents) : IsShadowImmersed (L.curve i) where
  smooth := L.smooth i
  periodic := L.periodic i
  sq_pos t := by
    have := h i t
    rw [L.deriv_shadow] at this
    by_contra hc
    refine this (Prod.ext ?_ ?_) <;> simp <;> nlinarith [sq_nonneg (deriv (L.curve i) t 0),
      sq_nonneg (deriv (L.curve i) t 1)]

namespace IsShadowImmersed

variable (hγ : IsShadowImmersed γ)
include hγ

lemma contDiff_deriv : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ.smooth).2

lemma periodic_deriv (t : ℝ) : deriv γ (t + 1) = deriv γ t := by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext hγ.periodic)

lemma contDiff_normalField {b c : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      normalField γ (fun t => b (p.1, t)) (fun t => c (p.1, t)) p.2 := by
  have h := contDiff_euclidean.1 (hγ.contDiff_deriv.comp
    (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)))
  refine (hb.smul (contDiff_euclidean.2 fun j => ?_)).add (hc.smul contDiff_const)
  have h0 := h 0
  have h1 := h 1
  fin_cases j <;> simp [blackboardField] <;>
    first | exact h1.neg | exact h0 | exact contDiff_const

lemma isFraming_normalField {b c : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hbp : Function.Periodic b 1) (hcp : Function.Periodic c 1)
    (hne : ∀ t, b t ≠ 0 ∨ c t ≠ 0) : IsFraming γ (normalField γ b c) where
  smooth := (hγ.contDiff_normalField (hb.comp contDiff_snd) (hc.comp contDiff_snd)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  periodic t := by simp [normalField, blackboardField, hbp t, hcp t, hγ.periodic_deriv]
  ne_smul_deriv t a h := by
    have e0 := congrArg (fun x : E => x 0) h
    have e1 := congrArg (fun x : E => x 1) h
    have e2 := congrArg (fun x : E => x 2) h
    simp [normalField, blackboardField] at e0 e1 e2
    have ha : a * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0 := by
      linear_combination -deriv γ t 0 * e0 - deriv γ t 1 * e1
    have hb0 : b t * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0 := by
      linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0
    obtain rfl := (mul_eq_zero.1 ha).resolve_right (hγ.sq_pos t).ne'
    have hb1 := (mul_eq_zero.1 hb0).resolve_right (hγ.sq_pos t).ne'
    rcases hne t with h' | h'
    · exact h' hb1
    · exact h' (by simpa using e2)

lemma isFraming_turnedField {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (hk : ∀ t, θ (t + 1) = θ t + k * (2 * π)) : IsFraming γ (turnedField γ θ) :=
  hγ.isFraming_normalField hθ.cos hθ.sin
    (fun t => by show cos (θ (t + 1)) = _; rw [hk, cos_add_int_mul_two_pi])
    (fun t => by show sin (θ (t + 1)) = _; rw [hk, sin_add_int_mul_two_pi]) fun t => by
      by_contra h
      push Not at h
      have := sin_sq_add_cos_sq (θ t)
      simp [h.1, h.2] at this

/-- A field with positive length whose angle has the same number of turns as `θ` is deformed to
the turned blackboard field. -/
lemma areFramingsHomotopic_turnedField {r φ θ : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : Function.Periodic r 1) (hφ : ContDiff ℝ ∞ φ) (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (hφk : ∀ t, φ (t + 1) = φ t + k * (2 * π)) (hθk : ∀ t, θ (t + 1) = θ t + k * (2 * π)) :
    AreFramingsHomotopic γ
      (normalField γ (fun t => exp (r t) * cos (φ t)) fun t => exp (r t) * sin (φ t))
      (turnedField γ θ) := by
  set σ := Real.smoothTransition
  let a : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * φ t + σ u * θ t
  let ρ : ℝ → ℝ → ℝ := fun u t => exp ((1 - σ u) * r t)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2 :=
    ((contDiff_const.sub hσ).mul (hφ.comp contDiff_snd)).add (hσ.mul (hθ.comp contDiff_snd))
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.1 p.2 :=
    ((contDiff_const.sub hσ).mul (hr.comp contDiff_snd)).exp
  refine ⟨fun u => normalField γ (fun t => ρ u t * cos (a u t)) fun t => ρ u t * sin (a u t),
    hγ.contDiff_normalField (b := fun p => ρ p.1 p.2 * cos (a p.1 p.2))
      (c := fun p => ρ p.1 p.2 * sin (a p.1 p.2)) (hρ.mul ha.cos) (hρ.mul ha.sin), fun u => ?_,
    by funext t; simp [σ, a, ρ], by funext t; simp [σ, a, ρ, turnedField]⟩
  have hak : ∀ t, a u (t + 1) = a u t + k * (2 * π) := fun t => by
    simp only [a, hφk, hθk]; ring
  have hs : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => f (u, t) := fun hf =>
    hf.comp (contDiff_const.prodMk contDiff_id)
  refine hγ.isFraming_normalField (hs (hρ.mul ha.cos)) (hs (hρ.mul ha.sin)) (fun t => ?_)
    (fun t => ?_) fun t => ?_
  · show ρ u (t + 1) * cos (a u (t + 1)) = _
    rw [hak, cos_add_int_mul_two_pi, show ρ u (t + 1) = ρ u t by simp [ρ, hrp t]]
  · show ρ u (t + 1) * sin (a u (t + 1)) = _
    rw [hak, sin_add_int_mul_two_pi, show ρ u (t + 1) = ρ u t by simp [ρ, hrp t]]
  · by_contra h
    push Not at h
    have := sin_sq_add_cos_sq (a u t)
    simp [ρ, exp_ne_zero] at h
    simp [h.1, h.2] at this

omit hγ in
/-- A smooth closed curve in the punctured plane has a smooth logarithm. -/
lemma exists_log {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hp : Function.Periodic z 1)
    (h0 : ∀ t, z t ≠ 0) : ∃ (l : ℝ → ℂ) (k : ℤ), ContDiff ℝ ∞ l ∧
      (∀ t, Complex.exp (l t) = z t) ∧ ∀ t, l (t + 1) = l t + k * (2 * π * Complex.I) := by
  set g : ℝ → ℂ := fun t => deriv z t * (z t)⁻¹ with hg
  have hgs : ContDiff ℝ ∞ g := ((contDiff_infty_iff_deriv.mp hz).2).mul (hz.inv h0)
  set l : ℝ → ℂ := fun t => Complex.log (z 0) + ∫ x in (0 : ℝ)..t, g x with hl
  have hld : ∀ t, HasDerivAt l (g t) t := fun t =>
    (hgs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hls : ContDiff ℝ ∞ l := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hld t).differentiableAt, by rwa [funext fun t => (hld t).deriv]⟩
  have hexp : ∀ t, Complex.exp (l t) = z t := by
    have hd : ∀ t, HasDerivAt (fun t => z t * Complex.exp (-l t)) 0 t := fun t => by
      have h1 := ((hz.differentiable (by simp) t).hasDerivAt).mul ((hld t).neg.cexp)
      refine h1.congr_deriv ?_
      rw [hg]
      field_simp [h0 t]
      ring
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    rw [show l 0 = Complex.log (z 0) by simp [hl], Complex.exp_neg (Complex.log (z 0)),
      Complex.exp_log (h0 0), mul_inv_cancel₀ (h0 0), Complex.exp_neg] at this
    exact (eq_of_mul_inv_eq_one this).symm
  have hc : ∀ t, l (t + 1) - l t = l 1 - l 0 := fun t => by
    have hd : ∀ t, HasDerivAt (fun t => l (t + 1) - l t) 0 t := fun t => by
      have hper : g (t + 1) = g t := by
        have : deriv z (t + 1) = deriv z t := by
          rw [← deriv_comp_add_const]
          exact congrArg (fun f => deriv f t) (funext hp)
        simp [hg, this, hp t]
      have h := ((hld (t + 1)).comp_add_const t 1).sub (hld t)
      rw [hper, sub_self] at h
      exact h
    simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (l 1) = Complex.exp (l 0) by rw [hexp, hexp]; simpa using hp 0)
  exact ⟨l, k, hls, hexp, fun t => by linear_combination hc t + hk⟩

/-- Every framing is deformed to a turned blackboard field; only the number of turns matters. -/
theorem exists_areFramingsHomotopic_turnedField (hv : IsFraming γ v) :
    ∃ k : ℤ, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (∀ t, θ (t + 1) = θ t + k * (2 * π)) →
      AreFramingsHomotopic γ v (turnedField γ θ) := by
  have hd := contDiff_euclidean.1 hγ.contDiff_deriv
  have hv' := contDiff_euclidean.1 hv.smooth
  set D : ℝ → ℝ := fun t => deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 with hD
  have hD0 : ∀ t, D t ≠ 0 := fun t => (hγ.sq_pos t).ne'
  have hDs : ContDiff ℝ ∞ D := ((hd 0).pow 2).add ((hd 1).pow 2)
  set a : ℝ → ℝ := fun t => (v t 0 * deriv γ t 0 + v t 1 * deriv γ t 1) / D t with ha
  set b : ℝ → ℝ := fun t => (v t 1 * deriv γ t 0 - v t 0 * deriv γ t 1) / D t with hb
  set c : ℝ → ℝ := fun t => v t 2 - a t * deriv γ t 2 with hc
  have has : ContDiff ℝ ∞ a := (((hv' 0).mul (hd 0)).add ((hv' 1).mul (hd 1))).div hDs hD0
  have hbs : ContDiff ℝ ∞ b := (((hv' 1).mul (hd 0)).sub ((hv' 0).mul (hd 1))).div hDs hD0
  have hcs : ContDiff ℝ ∞ c := (hv' 2).sub (has.mul (hd 2))
  have hap : Function.Periodic a 1 := fun t => by
    simp [ha, hD, hv.periodic t, hγ.periodic_deriv]
  have hsplit : ∀ t, v t = a t • deriv γ t + normalField γ b c t := fun t => by
    ext j
    fin_cases j <;> simp [normalField, blackboardField, hc] <;>
      (simp only [ha, hb]; field_simp [hD0 t]; simp only [hD]; ring)
  have hne : ∀ t, (b t : ℂ) + c t * Complex.I ≠ 0 := fun t h => by
    have h' : b t = 0 ∧ c t = 0 := by simpa [Complex.ext_iff] using h
    exact hv.ne_smul_deriv t (a t) (by rw [hsplit t]; simp [normalField, h'.1, h'.2])
  obtain ⟨l, k, hls, hl, hlk⟩ := exists_log (z := fun t => (b t : ℂ) + c t * Complex.I)
    ((Complex.ofRealCLM.contDiff.comp hbs).add
      ((Complex.ofRealCLM.contDiff.comp hcs).mul contDiff_const))
    (fun t => by simp [hb, hc, hD, hap t, hv.periodic t, hγ.periodic_deriv]) hne
  refine ⟨k, fun θ hθ hθk => ?_⟩
  have hbc : ∀ t, b t = exp ((l t).re) * cos ((l t).im) ∧
      c t = exp ((l t).re) * sin ((l t).im) := fun t => by
    have := hl t
    simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have h1 : AreFramingsHomotopic γ v (normalField γ b c) := by
    set σ := Real.smoothTransition
    refine ⟨fun u t => v t - (σ u * a t) • deriv γ t, ?_, fun u => ?_,
      by funext t; simp [σ], by funext t; simp [σ, hsplit t]⟩
    · exact (hv.smooth.comp contDiff_snd).sub
        (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (has.comp contDiff_snd)).smul
          (hγ.contDiff_deriv.comp contDiff_snd))
    · refine ⟨hv.smooth.sub ((contDiff_const.mul has).smul hγ.contDiff_deriv), fun t => ?_,
        fun t e he => hv.ne_smul_deriv t (e + σ u * a t) ?_⟩
      · simp [hv.periodic t, hap t, hγ.periodic_deriv]
      · rw [add_smul, ← he, sub_add_cancel]
  refine h1.trans ?_
  rw [show b = fun t => exp ((l t).re) * cos ((l t).im) from funext fun t => (hbc t).1,
    show c = fun t => exp ((l t).re) * sin ((l t).im) from funext fun t => (hbc t).2]
  refine hγ.areFramingsHomotopic_turnedField (Complex.reCLM.contDiff.comp hls) (fun t => ?_)
    (Complex.imCLM.contDiff.comp hls) hθ (fun t => ?_) hθk
  · simp [hlk t]
  · simp [hlk t]

end IsShadowImmersed

end Canon
