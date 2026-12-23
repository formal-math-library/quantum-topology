import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The chart that closes up the slab

The chart `(x, z) ↦ (sinh X, -cos πz) / (cosh X + sin πz)` with `X = π (x + R)` has period two in
`z`. To the right of `x = -R` it is injective up to this period and orientation preserving; it
carries the two faces of the slab, and only these levels, into the unit circle.
-/

noncomputable section

open Real Set Filter Topology
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon

/-- The denominator of the chart of the slab. -/
def slabDenom (R : ℝ) (p : ℝ × ℝ) : ℝ := cosh (π * (p.1 + R)) + sin (π * p.2)

/-- The chart of the slab. -/
def slabChart (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (sinh (π * (p.1 + R)) / slabDenom R p, -cos (π * p.2) / slabDenom R p)

variable {R : ℝ} {p q : ℝ × ℝ}

lemma slabDenom_pos (h : -R < p.1) : 0 < slabDenom R p := by
  have h1 : 1 < cosh (π * (p.1 + R)) :=
    one_lt_cosh.2 (mul_pos pi_pos (by linarith)).ne'
  unfold slabDenom
  linarith [neg_one_le_sin (π * p.2)]

lemma contDiffAt_slabChart (h : -R < p.1) : ContDiffAt ℝ ∞ (slabChart R) p := by
  have hS : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => sinh (π * (p.1 + R))) p := by fun_prop
  have hC : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => -cos (π * p.2)) p := by fun_prop
  have hD : ContDiffAt ℝ ∞ (slabDenom R) p := by unfold slabDenom; fun_prop
  exact (hS.div hD (slabDenom_pos h).ne').prodMk (hC.div hD (slabDenom_pos h).ne')

lemma slabChart_add_two_mul (x z : ℝ) (k : ℤ) :
    slabChart R (x, z + 2 * k) = slabChart R (x, z) := by
  have e : π * (z + 2 * k) = π * z + k * (2 * π) := by ring
  simp [slabChart, slabDenom, e]

lemma sq_add_sq_slabChart (h : -R < p.1) :
    (slabChart R p).1 ^ 2 + (slabChart R p).2 ^ 2 =
      (cosh (π * (p.1 + R)) - sin (π * p.2)) / slabDenom R p := by
  have hD := (slabDenom_pos h).ne'
  simp only [slabChart, div_pow, ← add_div]
  rw [div_eq_div_iff (pow_ne_zero 2 hD) hD]
  simp only [slabDenom]
  linear_combination -(cosh (π * (p.1 + R)) + sin (π * p.2)) *
    (cosh_sq (π * (p.1 + R)) - sin_sq_add_cos_sq (π * p.2))

lemma slabChart_mem_circle_iff (h : -R < p.1) :
    (slabChart R p).1 ^ 2 + (slabChart R p).2 ^ 2 = 1 ↔ sin (π * p.2) = 0 := by
  rw [sq_add_sq_slabChart h, div_eq_one_iff_eq (slabDenom_pos h).ne', slabDenom]
  constructor <;> intro <;> linarith

/-- The chart takes a value at one point only, up to the period. -/
theorem slabChart_eq_imp (hp : -R < p.1) (hq : -R < q.1)
    (he : slabChart R p = slabChart R q) : q.1 = p.1 ∧ ∃ k : ℤ, q.2 = p.2 + 2 * k := by
  have hN := sq_add_sq_slabChart hp
  rw [he, sq_add_sq_slabChart hq] at hN
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have hDp := (slabDenom_pos hp).ne'
  have hDq := (slabDenom_pos hq).ne'
  simp only [slabChart] at h1 h2
  rw [div_eq_div_iff hDp hDq] at h1 h2
  rw [div_eq_div_iff hDq hDp] at hN
  have hsum : sinh (π * (p.1 + R) - π * (q.1 + R)) * slabDenom R p = 0 := by
    rw [sinh_sub]
    simp only [slabDenom] at h1 hN ⊢
    linear_combination cosh (π * (p.1 + R)) * h1 +
      (sinh (π * (p.1 + R)) / 2) * hN
  have hX : q.1 = p.1 := by
    have := sinh_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_right hDp)
    nlinarith [pi_pos]
  refine ⟨hX, ?_⟩
  have hS : sinh (π * (p.1 + R)) ≠ 0 :=
    (sinh_pos_iff.2 (mul_pos pi_pos (by linarith))).ne'
  rw [hX] at h1
  have hD : slabDenom R q = slabDenom R p := mul_left_cancel₀ hS h1
  rw [hD] at h2
  have hc : cos (π * p.2) = cos (π * q.2) := by
    have := mul_right_cancel₀ hDp h2
    linarith
  have hs : sin (π * p.2) = sin (π * q.2) := by
    simp only [slabDenom, hX] at hD
    linarith
  have h0 : cos (π * q.2 - π * p.2) = 1 := by
    rw [cos_sub, hc, hs, ← sin_sq_add_cos_sq (π * q.2)]
    ring
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h0
  exact ⟨k, mul_left_cancel₀ pi_ne_zero (by linarith)⟩

/-- The derivative of the chart turns plane vectors by a positive multiple of a rotation. -/
theorem exists_fderiv_slabChart (h : -R < p.1) : ∃ a b : ℝ, 0 < a ^ 2 + b ^ 2 ∧
    ∀ v, fderiv ℝ (slabChart R) p v = (a * v.1 - b * v.2, b * v.1 + a * v.2) := by
  set S := sinh (π * (p.1 + R)) with hS
  set C := cosh (π * (p.1 + R)) with hC
  set s := sin (π * p.2) with hs
  set c := cos (π * p.2) with hc
  have hD := slabDenom_pos h
  have hDe : slabDenom R p = C + s := rfl
  have hdiff := ((contDiffAt_slabChart h).differentiableAt (by simp)).hasFDerivAt
  have hx : HasDerivAt (fun x => slabChart R (x, p.2))
      (π * (1 + C * s) / (C + s) ^ 2, π * (S * c) / (C + s) ^ 2) p.1 := by
    have hu : HasDerivAt (fun x => π * (x + R)) π p.1 := by
      simpa using ((hasDerivAt_id p.1).add_const R).const_mul π
    have hd : HasDerivAt (fun x => slabDenom R (x, p.2)) (S * π) p.1 :=
      hu.cosh.add_const (sin (π * p.2))
    refine ((hu.sinh.div hd hD.ne').congr_deriv ?_).prodMk
      (((hasDerivAt_const p.1 (-c)).div hd hD.ne').congr_deriv ?_)
    · rw [hDe]
      congr 1
      linear_combination π * cosh_sq (π * (p.1 + R))
    · rw [hDe]
      congr 1
      ring
  have hz : HasDerivAt (fun z => slabChart R (p.1, z))
      (-(π * (S * c)) / (C + s) ^ 2, π * (1 + C * s) / (C + s) ^ 2) p.2 := by
    have hu : HasDerivAt (fun z => π * z) π p.2 := by simpa using (hasDerivAt_id p.2).const_mul π
    have hd : HasDerivAt (fun z => slabDenom R (p.1, z)) (c * π) p.2 := hu.sin.const_add C
    refine (((hasDerivAt_const p.2 S).div hd hD.ne').congr_deriv ?_).prodMk
      ((hu.cos.neg.div hd hD.ne').congr_deriv ?_)
    · rw [hDe]
      congr 1
      ring
    · rw [hDe]
      congr 1
      simp only [Pi.neg_apply]
      linear_combination π * sin_sq_add_cos_sq (π * p.2)
  have e₁ : fderiv ℝ (slabChart R) p (1, 0) = _ :=
    (hdiff.comp_hasDerivAt (f := fun x => (x, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hx
  have e₂ : fderiv ℝ (slabChart R) p (0, 1) = _ :=
    (hdiff.comp_hasDerivAt (f := fun z => (p.1, z)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique hz
  refine ⟨π * (1 + C * s) / (C + s) ^ 2, π * (S * c) / (C + s) ^ 2, ?_, fun v => ?_⟩
  · have hne : 0 < C + s := hDe ▸ hD
    have hsum : (1 + C * s) ^ 2 + (S * c) ^ 2 = (C + s) ^ 2 := by
      linear_combination -c ^ 2 * cosh_sq (π * (p.1 + R)) +
        (C ^ 2 - 1) * sin_sq_add_cos_sq (π * p.2)
    rw [div_pow, div_pow, ← add_div, mul_pow π, mul_pow π, ← mul_add, hsum]
    positivity
  · rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, e₁, e₂]
    ext <;> simp <;> ring

/-- The derivative of the chart keeps the sign of cross products. -/
theorem planeCross_fderiv_slabChart (h : -R < p.1) : ∃ m > 0, ∀ u v,
    planeCross (fderiv ℝ (slabChart R) p u) (fderiv ℝ (slabChart R) p v) = m * planeCross u v := by
  obtain ⟨a, b, hab, hd⟩ := exists_fderiv_slabChart h
  exact ⟨_, hab, fun u v => by simp only [hd, planeCross]; ring⟩

lemma injective_fderiv_slabChart (h : -R < p.1) :
    Function.Injective (fderiv ℝ (slabChart R) p) := by
  obtain ⟨m, hm, hcross⟩ := planeCross_fderiv_slabChart h
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := hcross v (0, 1)
  have h2 := hcross v (1, 0)
  simp [hv, planeCross, hm.ne'] at h1 h2
  exact Prod.ext h1 h2

/-- At the two faces the chart sends the vertical direction across the circle, at the bottom into
the disc. -/
theorem radial_fderiv_slabChart (h : -R < p.1) (hs : sin (π * p.2) = 0) :
    (slabChart R p).1 * (fderiv ℝ (slabChart R) p (0, 1)).1 +
      (slabChart R p).2 * (fderiv ℝ (slabChart R) p (0, 1)).2 =
        -(π * cos (π * p.2)) / cosh (π * (p.1 + R)) := by
  have hz : HasDerivAt (fun z => slabChart R (p.1, z)) (fderiv ℝ (slabChart R) p (0, 1)) p.2 :=
    ((contDiffAt_slabChart h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun z => (p.1, z)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hz).pow 2
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hz).pow 2
  have hu : HasDerivAt (fun z => π * z) π p.2 := by simpa using (hasDerivAt_id p.2).const_mul π
  have hq := (hu.sin.const_sub (cosh (π * (p.1 + R)))).div
    (hu.sin.const_add (cosh (π * (p.1 + R)))) (slabDenom_pos h).ne'
  have he := ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (sq_add_sq_slabChart (p := (p.1, z)) h).symm)).unique hq
  simp [hs] at he
  have hC := (cosh_pos (π * (p.1 + R))).ne'
  field_simp at he ⊢
  linear_combination (1 / 2 : ℝ) * he

/-! ### Derivatives of a smooth change of coordinates of a moving curve -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × ℝ → E} {z : ℝ × ℝ}

lemma partialParam_eventuallyEq (h : f =ᶠ[𝓝 z] g) : partialParam f =ᶠ[𝓝 z] partialParam g :=
  h.fderiv.mono fun _ e => by rw [partialParam, partialParam, e]

lemma partialTime_eventuallyEq (h : f =ᶠ[𝓝 z] g) : partialTime f =ᶠ[𝓝 z] partialTime g :=
  h.fderiv.mono fun _ e => by rw [partialTime, partialTime, e]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}

/-- The derivatives of `φ ∘ f` that the events of a moving curve use: those of first order, the
second one with a bilinear term, and those at a singular parameter. -/
theorem derivatives_comp (hφ : ContDiffAt ℝ ∞ φ (f z)) (hf : ContDiff ℝ ∞ f) {G : ℝ × ℝ → F}
    (hG : G =ᶠ[𝓝 z] φ ∘ f) :
    partialParam G z = fderiv ℝ φ (f z) (partialParam f z) ∧
      partialTime G z = fderiv ℝ φ (f z) (partialTime f z) ∧
      partialParam (partialParam G) z =
        fderiv ℝ φ (f z) (partialParam (partialParam f) z) +
          fderiv ℝ (fderiv ℝ φ) (f z) (partialParam f z) (partialParam f z) ∧
      (partialParam f z = 0 →
        partialTime (partialParam G) z = fderiv ℝ φ (f z) (partialTime (partialParam f) z) ∧
        partialParam (partialParam (partialParam G)) z =
          fderiv ℝ φ (f z) (partialParam (partialParam (partialParam f)) z)) := by
  have hd : ∀ w, DifferentiableAt ℝ f w := fun w => hf.differentiable (by simp) w
  have hdφ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 3 φ (f w) :=
    hf.continuous.continuousAt.eventually
      ((hφ.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp))
  have h₁ : partialParam G =ᶠ[𝓝 z] fun w => fderiv ℝ φ (f w) (partialParam f w) := by
    filter_upwards [partialParam_eventuallyEq hG, hdφ] with w hw hφw
    rw [hw, partialParam, fderiv_comp w (hφw.differentiableAt (by simp)) (hd w)]
    rfl
  have ht : partialTime G z = fderiv ℝ φ (f z) (partialTime f z) := by
    rw [(partialTime_eventuallyEq hG).self_of_nhds, partialTime,
      fderiv_comp z (hφ.differentiableAt (by simp)) (hd z)]
    rfl
  have hpd : ∀ w, DifferentiableAt ℝ (partialParam f) w := fun w =>
    (contDiff_partialParam hf).differentiable (by simp) w
  have hppd : DifferentiableAt ℝ (partialParam (partialParam f)) z :=
    (contDiff_partialParam (contDiff_partialParam hf)).differentiable (by simp) z
  have hΦ : ∀ {w}, ContDiffAt ℝ 3 φ (f w) → HasFDerivAt (fun u => fderiv ℝ φ (f u))
      ((fderiv ℝ (fderiv ℝ φ) (f w)).comp (fderiv ℝ f w)) w := fun {w} hφw =>
    (((hφw.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).comp w
      (hd w).hasFDerivAt
  have hA : ∀ {w}, ContDiffAt ℝ 3 φ (f w) →
      HasFDerivAt (fun u => fderiv ℝ φ (f u) (partialParam f u))
      ((fderiv ℝ φ (f w)).comp (fderiv ℝ (partialParam f) w) +
        ((fderiv ℝ (fderiv ℝ φ) (f w)).comp (fderiv ℝ f w)).flip (partialParam f w)) w :=
    fun hφw => (hΦ hφw).clm_apply (hpd _).hasFDerivAt
  have h₂ : partialParam (partialParam G) =ᶠ[𝓝 z] fun w =>
      fderiv ℝ φ (f w) (partialParam (partialParam f) w) +
        fderiv ℝ (fderiv ℝ φ) (f w) (partialParam f w) (partialParam f w) := by
    filter_upwards [partialParam_eventuallyEq h₁, hdφ] with w hw hφw
    rw [hw, partialParam, (hA hφw).fderiv]
    rfl
  have hz := hdφ.self_of_nhds
  refine ⟨h₁.self_of_nhds, ht, h₂.self_of_nhds, fun h0 => ⟨?_, ?_⟩⟩
  · rw [(partialTime_eventuallyEq h₁).self_of_nhds, partialTime, (hA hz).fderiv]
    simp [h0, partialTime]
  · have hH : DifferentiableAt ℝ (fun w => fderiv ℝ (fderiv ℝ φ) (f w)) z :=
      ((((hz.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))
        ).differentiableAt (by simp)).comp z (hd z)
    have hB := ((hΦ hz).clm_apply hppd.hasFDerivAt).add
      ((hH.hasFDerivAt.clm_apply (hpd z).hasFDerivAt).clm_apply (hpd z).hasFDerivAt)
    rw [(partialParam_eventuallyEq h₂).self_of_nhds, partialParam]
    refine (congrArg (· (0, 1)) hB.fderiv).trans ?_
    have h0' : fderiv ℝ f z (0, 1) = 0 := h0
    simp [h0', partialParam]

end Canon
