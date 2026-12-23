/-
Borders of the complex linear part of the normal operator of the hyperboloid plane with one complex
unknown and one complex equation, and their signs.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneHeight

/-!
# Borders with signs along the hyperboloid plane

A form and its multiple by `i` are two real unknowns, and the real and the imaginary part of the
normal coordinate of a section at the origin are two real equations.  Together they frame the
complex linear part of the normal operator.  Against the empty border the framing has the product
of the signs that are put before the second unknown and before the second equation.

## Main result

* `Supplements.exists_signedBorder`: the borders and their signs.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Metric EmbeddedContact EmbeddedContact.Hyperboloid FarFloer.Taubes
open FarFloer.Taubes.HyperboloidPlane FarFloer.Taubes.HyperboloidPlane.PlaneChart
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border relSign)

noncomputable section

namespace Supplements

theorem continuous_size : Continuous size := by
  unfold size
  fun_prop

/-- A continuous function with compact support decays like a power of the size. -/
theorem exists_bound_of_hasCompactSupport {f : ℂ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ C, ∀ w, ‖f w‖ ≤ C * Real.exp (-1 * Real.log (size w)) / size w := by
  have hs : Continuous fun w => ((size w ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_size.pow 2)
  obtain ⟨C, hC⟩ := (show Continuous fun w => f w * ((size w ^ 2 : ℝ) : ℂ) from
    hf.mul hs).bounded_above_of_compact_support hc.mul_right
  refine ⟨C, fun w => ?_⟩
  have h := size_pos w
  have h1 := hC w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos h 2)] at h1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log h, le_div_iff₀ h, ← div_eq_mul_inv, le_div_iff₀ h,
    mul_assoc, ← pow_two]
  exact h1

/-- A bump at the origin of the plane with its equation. -/
theorem exists_section_one : ∃ h : ℂ → ℂ, IsPlaneSection h ∧ h 0 = 1 ∧
    IsPlaneTarget (switchedEquation (fun _ => 1) h) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ fun w => (b w : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport fun w => (b w : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hd : HasCompactSupport (switchedEquation (fun _ => 1) fun w => (b w : ℂ)) := by
    refine (hc.fderiv ℝ).mono fun w hw h0 => hw ?_
    rw [switchedEquation_one, h0]
    simp
  have hs : ContDiff ℝ ∞ (switchedEquation (fun _ => 1) fun w => (b w : ℂ)) := by
    have e : switchedEquation (fun _ => 1) (fun w => (b w : ℂ)) = fun w =>
        fderiv ℝ (fun w => (b w : ℂ)) w 1 + Complex.I * fderiv ℝ (fun w => (b w : ℂ)) w Complex.I :=
      funext (switchedEquation_one _)
    rw [e]
    have h1 := hb.fderiv_right (m := ∞) (by simp)
    exact (h1.clm_apply contDiff_const).add (contDiff_const.mul (h1.clm_apply contDiff_const))
  obtain ⟨C, hC⟩ := exists_bound_of_hasCompactSupport hb.continuous hc
  obtain ⟨D, hD⟩ := exists_bound_of_hasCompactSupport hs.continuous hd
  refine ⟨_, ⟨hb, 1, one_pos, C, fun w => (hC w).trans (div_le_self ?_ (one_le_size w))⟩, ?_,
    hs, 1, one_pos, D, hD⟩
  · have := (norm_nonneg _).trans (hC w)
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at this) (inv_pos.2 (size_pos w))
  · show ((b 0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]

/-- A section plus a complex multiple of a section. -/
theorem isPlaneSection_add_mul {k h : ℂ → ℂ} (hk : IsPlaneSection k) (hh : IsPlaneSection h)
    (c : ℂ) : IsPlaneSection fun w => k w + c * h w := by
  have h1 : IsPlaneSection fun w => c * h w := by
    obtain ⟨h1, δ, hδ, C, hC⟩ := hh
    refine ⟨contDiff_const.mul h1, δ, hδ, ‖c‖ * C, fun w => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg c)
  simpa using hk.combination h1 1

/-- A complex multiple of a right-hand side. -/
theorem isPlaneTarget_mul {f : ℂ → ℂ} (hf : IsPlaneTarget f) (c : ℂ) :
    IsPlaneTarget fun w => c * f w := by
  obtain ⟨h1, δ, hδ, C, hC⟩ := hf
  refine ⟨contDiff_const.mul h1, δ, hδ, ‖c‖ * C, fun w => ?_⟩
  rw [norm_mul, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg c)

/-- The complex linear part is complex linear. -/
theorem switchedEquation_add_mul {k h : ℂ → ℂ} (hk : Differentiable ℝ k) (hh : Differentiable ℝ h)
    (c w : ℂ) : switchedEquation (fun _ => 1) (fun w => k w + c * h w) w =
      switchedEquation (fun _ => 1) k w + c * switchedEquation (fun _ => 1) h w := by
  have e : fderiv ℝ (fun w => k w + c * h w) w = fderiv ℝ k w + c • fderiv ℝ h w :=
    ((hk w).hasFDerivAt.add ((hh w).hasFDerivAt.const_mul c)).fderiv
  rw [switchedEquation_one, switchedEquation_one, switchedEquation_one, e]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The normal coordinate at the origin of a section along the plane. -/
def originCoordinate {ι : Type} {u : ι → Parametrisation Space3} [Unique ι]
    (P : ∀ k, PlaneChart (u k)) (η : SectionAlong u) : ℂ :=
  ⟨(η default ((P default).point 0)).1, (η default ((P default).point 0)).2 2⟩

section Family

variable {ι : Type} {u : ι → Parametrisation Space3} [Unique ι] (P : ∀ k, PlaneChart (u k))

theorem originCoordinate_sectionOf (h : ℂ → ℂ) :
    originCoordinate P (sectionOf P h) = (normalScale 0 : ℂ) * h 0 := by
  have e : sectionOf P h default ((P default).point 0) = planeVector 0 (h 0) := by
    rw [sectionOf_of_mem P h ((P default).point_mem 0), (P default).coord_point]
  rw [originCoordinate, e]
  apply Complex.ext <;> simp [planeVector, normal₁, normal₂, size_zero, discMap]

/-- The border with the unknowns `ψ`, `s i ψ` and the equations `re q`, `t im q`. -/
abbrev signedBorder (ψ : FormAlong u) (q : SectionAlong u → ℂ) (s t : ℝ) :
    Border (SectionAlong u) (FormAlong u) :=
  ⟨2, 2, ![ψ, s • rotateForm form adaptedStructure u ψ], fun η => ![(q η).re, t * (q η).im], 0⟩

variable [∀ k, T2Space (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] {h : ℂ → ℂ}

theorem isFraming_signedBorder (hh : IsPlaneSection h) (h0 : h 0 = 1)
    (hf : IsPlaneTarget (switchedEquation (fun _ => 1) h)) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (signedBorder (formOf P (switchedEquation (fun _ => 1) h)) (originCoordinate P) s t).IsFraming
      (normalOperator form adaptedStructure u 1) (normalSections form adaptedStructure u)
      (normalTargets form adaptedStructure u) (normalForms u) := by
  set g := switchedEquation (fun _ => 1) h with hg
  have hi := isPlaneTarget_mul hf Complex.I
  refine isFraming_of_injective (U0 := sectionSpace P) (T0 := targetSpace P)
    (isLinearMap_normalOperator P 1) (isFraming_empty P) rfl (fun j => ?_) (fun i => ?_)
    (fun a _ b _ => ?_) (fun c a _ => ?_) fun x hx he => ?_
  · fin_cases j
    · exact (mem_targetSpace P).2 ⟨_, hf, rfl⟩
    · exact (targetSpace P).smul_mem s ((mem_targetSpace P).2 ⟨_, hi, rotateForm_formOf P _⟩)
  · refine ⟨default, _, (P default).point_mem 0, ?_⟩
    fin_cases i
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ Space3, rfl⟩
    · exact ⟨t • (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Space3), rfl⟩
  · funext i
    fin_cases i
    · rfl
    · exact mul_add t _ _
  · funext i
    fin_cases i
    · rfl
    · exact mul_left_comm t c _
  obtain ⟨k, hk, e⟩ := (mem_sectionSpace P).1 hx
  obtain ⟨a, p⟩ := x
  subst e
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  have hq : k 0 = 0 := by
    have e1 : (originCoordinate P (sectionOf P k)).re + (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVec p 0 =
      0 := congrFun he2 0
    have e2 : t * (originCoordinate P (sectionOf P k)).im +
      (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVec p 1 = 0 := congrFun he2 1
    rw [Matrix.zero_mulVec, Pi.zero_apply, add_zero] at e1 e2
    have h1 := originCoordinate_sectionOf P k
    rw [show originCoordinate P (sectionOf P k) = 0 from
      Complex.ext e1 ((mul_eq_zero.1 e2).resolve_left ht)] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Complex.ofReal_ne_zero.2 (normalScale_pos 0).ne')
  set c : ℂ := p 0 + p 1 * s * Complex.I with hc
  have heq : (fun w => k w + c * h w) = 0 := by
    refine eq_zero_of_dbar (isPlaneSection_add_mul hk hh c) fun w => ?_
    have e3 : formOf P (fun w => switchedEquation (fun _ => 1) k w + c * g w) = 0 := by
      have e4 : normalOperator form adaptedStructure u 1 (sectionOf P k) + ∑ j : Fin 2,
          p j • (![formOf P g, s • rotateForm form adaptedStructure u (formOf P g)] :
            Fin 2 → FormAlong u) j = 0 := he1
      rw [normalOperator_eq_switched P 1 hk, Fin.sum_univ_two] at e4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rotateForm_formOf] at e4
      rw [smul_smul, ← formOf_smul, ← formOf_smul, ← formOf_add, ← formOf_add] at e4
      rw [← e4]
      refine congrArg _ (funext fun w => ?_)
      rw [hc]
      push_cast
      show _ = switchedEquation (fun _ => 1) k w + _
      ring
    rw [switchedEquation_add_mul (hk.1.differentiable (by simp)) (hh.1.differentiable (by simp))]
    exact congrFun (formOf_injective P (e3.trans (formOf_zero P).symm)) w
  have hc0 : c = 0 := by simpa [hq, h0] using congrFun heq 0
  have hp : p = 0 := funext fun j => by
    have h1 := congrArg Complex.re hc0
    have h2 := congrArg Complex.im hc0
    simp only [hc, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, Complex.zero_re, Complex.zero_im,
      mul_eq_zero, hs, or_false] at h1 h2
    fin_cases j
    · exact h1
    · exact h2
  refine Prod.ext ?_ hp
  show sectionOf P k = 0
  rw [← sectionOf_zero P]
  exact congrArg _ (funext fun w => by simpa [hc0] using congrFun heq w)

theorem relSign_signedBorder (hh : IsPlaneSection h) (h0 : h 0 = 1)
    (hf : IsPlaneTarget (switchedEquation (fun _ => 1) h)) (s t : ℤˣ) :
    relSign (normalOperator form adaptedStructure u 1) (normalSections form adaptedStructure u)
      (normalTargets form adaptedStructure u) (normalForms u)
      (signedBorder (formOf P (switchedEquation (fun _ => 1) h)) (originCoordinate P) ((s : ℤ) : ℝ)
        ((t : ℤ) : ℝ)) ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = (s * t : ℤˣ) := by
  have hs : ((s : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 s.ne_zero
  have ht : ((t : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 t.ne_zero
  have hsolve : ∀ c : ℂ, Border.solve (normalOperator form adaptedStructure u 1)
      (sectionSpace P : Set (SectionAlong u)) Fin.elim0 (fun _ => Fin.elim0)
      (0 : Matrix (Fin 0) (Fin 0) ℝ)
      (formOf P fun w => c * switchedEquation (fun _ => 1) h w, 0) =
        (sectionOf P fun w => c * h w, Fin.elim0) := fun c => by
    have h1 : IsPlaneSection fun w => c * h w := by
      simpa using isPlaneSection_add_mul isPlaneSection_zero hh c
    refine Border.solve_eq ((isFraming_empty P).2.2.2.2 _
        ((mem_targetSpace P).2 ⟨_, isPlaneTarget_mul hf c, rfl⟩) 0)
      ⟨sectionOf_mem P h1, Prod.ext ?_ (funext fun i => i.elim0)⟩
    simp only [Border.extend, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      normalOperator_eq_switched P 1 h1]
    refine congrArg _ (funext fun w => ?_)
    have := switchedEquation_add_mul (k := fun _ => 0) (differentiable_const 0)
      (hh.1.differentiable (by simp)) c w
    simpa [switchedEquation_zero] using this
  refine (relSign_empty (U0 := sectionSpace P) (T0 := targetSpace P)
    (isLinearMap_normalOperator P 1) (isFraming_empty P)
    (isFraming_signedBorder P hh h0 hf hs ht)).trans ?_
  have h1 := hsolve 1
  have h2 := hsolve (((s : ℤ) : ℝ) * Complex.I)
  have e : ((s : ℤ) : ℝ) • rotateForm form adaptedStructure u
      (formOf P (switchedEquation (fun _ => 1) h)) =
        formOf P fun w => ((s : ℤ) : ℝ) * Complex.I * switchedEquation (fun _ => 1) h w := by
    rw [rotateForm_formOf, ← formOf_smul]
    exact congrArg _ (funext fun w => (mul_assoc _ _ _).symm)
  simp only [one_mul] at h1
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, e, h1, h2, originCoordinate_sectionOf, h0]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [normalScale_pos]

end Family

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold

/-- **Borders with signs.**  Along the hyperboloid plane a form `ψ` and a complex linear coordinate
`q` of normal sections give framings of the complex linear part of the normal operator, with the
unknowns `ψ`, `s i ψ` and the equations `re q`, `t im q`.  Against the empty border they have the
sign `s t`. -/
theorem exists_signedBorder : ∃ (ψ : FormAlong planeCurve) (q : SectionAlong planeCurve → ℂ),
    ψ ∈ normalTargets form adaptedStructure planeCurve ∧
    (∀ η ∈ normalSections form adaptedStructure planeCurve,
      q (rotateSection form adaptedStructure planeCurve η) = Complex.I * q η) ∧
    ∀ s t : ℤˣ,
      (signedBorder ψ q ((s : ℤ) : ℝ) ((t : ℤ) : ℝ)).IsFraming
        (normalOperator form adaptedStructure planeCurve 1)
        (normalSections form adaptedStructure planeCurve)
        (normalTargets form adaptedStructure planeCurve) (normalForms planeCurve) ∧
      relSign (normalOperator form adaptedStructure planeCurve 1)
        (normalSections form adaptedStructure planeCurve)
        (normalTargets form adaptedStructure planeCurve) (normalForms planeCurve)
        (signedBorder ψ q ((s : ℤ) : ℝ) ((t : ℤ) : ℝ))
        ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = (s * t : ℤˣ) := by
  obtain ⟨P⟩ := nonempty_planeChart_plane
  obtain ⟨h, hh, h0, hf⟩ := exists_section_one
  refine ⟨_, originCoordinate fun _ => P, (mem_targetSpace fun _ => P).2 ⟨_, hf, rfl⟩,
    fun η hη => ?_, fun s t => ⟨isFraming_signedBorder (fun _ => P) hh h0 hf
      (Int.cast_ne_zero.2 s.ne_zero) (Int.cast_ne_zero.2 t.ne_zero),
      relSign_signedBorder (fun _ => P) hh h0 hf s t⟩⟩
  obtain ⟨k, hk, rfl⟩ := (mem_sectionSpace fun _ => P).1 hη
  rw [rotateSection_sectionOf, originCoordinate_sectionOf, originCoordinate_sectionOf]
  ring

end Supplements

end
