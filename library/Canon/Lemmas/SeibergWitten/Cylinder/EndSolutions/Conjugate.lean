/-
Conjugation of monopoles as an equivalence, and its gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions

/-!
# Conjugation of monopoles on a manifold with ends

Conjugation of pairs of a field and a configuration is an equivalence, since the one-forms of
conjugations add under composition, so two monopoles give one zero exactly when they are
conjugate.  A conjugation which keeps the field commutes with its direction, so it is a smooth
map to the circle in the complex numbers of the direction, and acts as a gauge transformation.

## Main results

* `SeibergWitten.Cylinder.equivalence_isConjugate`: conjugation is an equivalence.
* `SeibergWitten.Cylinder.endZero_mk_eq_iff`: equal zeros are conjugate monopoles.
* `SeibergWitten.Cylinder.isConjugate_self_iff`: for one field conjugation is gauge.
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion
open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Algebra

/-- The quaternion of a complex number, in the complex numbers of a vector. -/
def phaseQ (n : Fin 3 → ℝ) (z : ℂ) : ℍ[ℝ] := (z.re : ℍ[ℝ]) + z.im • imQ n

/-- The inverse of a number of modulus one acts as the quaternion of the number. -/
theorem spinorSMul_conj_eq_mul_phaseQ (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n (conj z) ψ = ψ * phaseQ n z := by
  simp [spinorSMul, phaseQ, sub_eq_add_neg]

/-- The quaternion of a number of modulus one is a unit. -/
theorem normSq_phaseQ {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    normSq (phaseQ n z) = 1 := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  simp [dotProduct, Fin.sum_univ_three] at hn
  simp [phaseQ, Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination h1 + z.im * z.im * hn

/-- The quaternion of a number commutes with the vector. -/
theorem commute_phaseQ (n : Fin 3 → ℝ) (z : ℂ) : phaseQ n z * imQ n = imQ n * phaseQ n z := by
  simp [phaseQ, add_mul, mul_add, Quaternion.coe_commutes]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The derivative of the quaternion of a circle valued map. -/
theorem frameDeriv_phaseQ (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (i : Fin 3) (x : M) :
    frameDeriv e i (fun y => phaseQ (direction he u y) (γ y)) x =
      ((frameDeriv e i γ x).re : ℍ[ℝ]) + ((frameDeriv e i γ x).im • imQ (direction he u x) +
        (γ x).im • imQ (frameDeriv e i (direction he u) x)) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x := hγ.mdifferentiableAt (by simp)
  set R : ℂ →L[ℝ] ℍ[ℝ] := Complex.reCLM.smulRight (1 : ℍ[ℝ]) with hR
  set B : ℂ →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).bilinearComp Complex.imCLM
      imQCLM with hB
  have he1 : (fun y => phaseQ (direction he u y) (γ y)) =
      fun y => R (γ y) + B (γ y) (direction he u y) := funext fun y => by
    ext <;> simp [phaseQ, hR, hB, imQCLM_apply]
  have hdn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
    hdir.mdifferentiableAt (by simp)
  have hR' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => R (γ y)) x :=
    (R.contMDiff.comp hγ).mdifferentiableAt (by simp)
  rw [he1, frameDeriv_fun_add e i hR' ((contMDiff_bilin B hγ hdir).mdifferentiableAt (by simp)),
    frameDeriv_clm_apply e i R hd, frameDeriv_fun_bilin e i B hd hdn]
  ext <;> simp [hR, hB, imQCLM_apply]

/-- Conjugation by the quaternion of a circle valued map moves the one-form by twice its angular
derivative. -/
theorem conjugationForm_phaseQ (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (x : M) (i : Fin 3) :
    conjugationForm he u (fun y => phaseQ (direction he u y) (γ y)) x i =
      2 * (conj (γ x) * frameDeriv e i γ x).im := by
  have h0 := direction_dotProduct_frameDeriv_of_unit hdir hn i x
  have h1 := hn x
  simp [dotProduct, Fin.sum_univ_three] at h0 h1
  rw [conjugationForm, mulFrameVec, frameDeriv_phaseQ hdir hγ]
  simp [phaseQ, imVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Complex.mul_im]
  linear_combination
    ((γ x).re * (frameDeriv e i γ x).im - (γ x).im * (frameDeriv e i γ x).re) * h1 +
      ((γ x).re * (γ x).im) * h0

namespace Cylinder

section Equivalence

variable {p q r : ((x : M) → TangentSpace I x) × (M → C₇)}

/-- A pair is conjugate to itself. -/
theorem IsConjugate.refl (p : ((x : M) → TangentSpace I x) × (M → C₇)) : IsConjugate he p p :=
  ⟨fun _ => 1, contMDiff_const, fun _ => map_one _, fun x => by simp, fun x => by
    simp [conjugationForm_one]⟩

/-- Conjugation is symmetric. -/
theorem IsConjugate.symm (h : IsConjugate he p q) : IsConjugate he q p := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := h
  have h1 : ∀ x, g x * star (g x) = 1 := fun x => by
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
  refine ⟨fun x => star (g x), contMDiff_star_quaternion hg,
    fun x => by rw [Quaternion.normSq_star, hg1], fun x => ?_, fun x => ?_⟩
  · rw [hgc x, star_star, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  · rw [hgf x, conjugationForm_star hg hg1 hgc, mul_assoc, h1, mul_one, add_neg_cancel_right]

/-- Conjugation is transitive. -/
theorem IsConjugate.trans (h : IsConjugate he p q) (h' : IsConjugate he q r) :
    IsConjugate he p r := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := h
  obtain ⟨k, hk, hk1, hkc, hkf⟩ := h'
  refine ⟨fun x => g x * k x, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg hk,
    fun x => by rw [map_mul, hg1, hk1, one_mul], fun x => ?_, fun x => ?_⟩
  · simp only [hkc x, hgc x, star_mul, mul_assoc]
  · rw [hkf x, hgf x, conjugationForm_mul (hg.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp)) (hk1 x) (hgc x), mul_assoc, add_assoc]

/-- **Conjugation is an equivalence.** -/
theorem equivalence_isConjugate :
    Equivalence (IsConjugate he : ((x : M) → TangentSpace I x) × (M → C₇) → _ → Prop) :=
  ⟨IsConjugate.refl, IsConjugate.symm, IsConjugate.trans⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {u₀ : (x : M) → TangentSpace I x}
  {η : ((x : M) → TangentSpace I x) → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {R : M → C₇}

/-- Two solutions give one zero exactly when they are conjugate. -/
theorem endZero_mk_eq_iff (p q : EndSolution he u₀ η R) :
    (Quot.mk _ p : EndZero he u₀ η R) = Quot.mk _ q ↔ IsConjugate he p.1 q.1 :=
  Quot.eq.trans (equivalence_isConjugate.comap fun p : EndSolution he u₀ η R => p.1).eqvGen_iff

end Equivalence

/-- **For one field conjugation is gauge**: by a smooth map to the circle. -/
theorem isConjugate_self_iff (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {f f' : M → C₇} :
    IsConjugate he (u, f) (u, f') ↔
      ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ x, ‖γ x‖ = 1) ∧
        ∀ x, (f' x).1 = spinorSMul (direction he u x) (conj (γ x)) (f x).1 ∧
          ∀ i, (f' x).2 i = (f x).2 i + 2 * (conj (γ x) * frameDeriv e i γ x).im := by
  constructor
  · rintro ⟨g, hg, hg1, hgc, hgf⟩
    have hcomm : ∀ x, g x * imQ (direction he u x) = imQ (direction he u x) * g x := fun x => by
      conv_lhs => rw [hgc x, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hg1,
        Quaternion.coe_one, one_mul]
    set γ : M → ℂ := fun x => ⟨(g x).re, imVec (g x) ⬝ᵥ direction he u x⟩ with hγdef
    have hgq : g = fun x => phaseQ (direction he u x) (γ x) :=
      funext fun x => (eq_re_add_smul_imQ_of_commute (hn x) (hcomm x).symm).1
    have hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ := by
      have h : γ = fun x => (g x).re • (1 : ℂ) +
          (imVec (g x) ⬝ᵥ direction he u x) • Complex.I := funext fun x => by
        apply Complex.ext <;> simp [hγdef]
      have hre : ContDiff ℝ ∞ fun p : ℍ[ℝ] × (Fin 3 → ℝ) =>
          p.1.re • (1 : ℂ) + (imVecCLM p.1 ⬝ᵥ p.2) • Complex.I := by
        have h1 : ContDiff ℝ ∞ fun w : ℍ[ℝ] => w.re := by
          simpa [Quaternion.inner_def] using (innerSL ℝ (1 : ℍ[ℝ])).contDiff (n := ∞)
        simp only [dotProduct, Fin.sum_univ_three]
        fun_prop
      rw [h]
      exact hre.comp_contMDiff (hg.prodMk_space hdir)
    have hγ1 : ∀ x, ‖γ x‖ = 1 := fun x => by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, ← hg1 x,
        (eq_re_add_smul_imQ_of_commute (hn x) (hcomm x).symm).2]
    refine ⟨γ, hγ, hγ1, fun x => ⟨?_, fun i => ?_⟩⟩
    · rw [spinorSMul_conj_eq_mul_phaseQ, ← congrFun hgq x]
      exact congrArg Prod.fst (hgf x)
    · rw [← conjugationForm_phaseQ hdir hn hγ x i, ← hgq]
      exact congrFun (congrArg Prod.snd (hgf x)) i
  · rintro ⟨γ, hγ, hγ1, hff⟩
    have hq : ContDiff ℝ ∞ fun p : ℂ × (Fin 3 → ℝ) =>
        p.1.re • (1 : ℍ[ℝ]) + p.1.im • imQCLM p.2 :=
      ((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).smul (imQCLM.contDiff.comp contDiff_snd))
    refine ⟨fun x => phaseQ (direction he u x) (γ x), ?_, fun x => normSq_phaseQ (hn x) (hγ1 x),
      fun x => ?_, fun x => Prod.ext ?_ (funext fun i => ?_)⟩
    · exact (hq.comp_contMDiff (hγ.prodMk_space hdir)).congr fun x => by
        ext <;> simp [phaseQ, imQCLM_apply]
    · rw [mul_assoc, ← commute_phaseQ, ← mul_assoc, Quaternion.star_mul_self,
        normSq_phaseQ (hn x) (hγ1 x), Quaternion.coe_one, one_mul]
    · rw [← spinorSMul_conj_eq_mul_phaseQ]
      exact (hff x).1
    · simp only [Pi.add_apply]
      rw [conjugationForm_phaseQ hdir hn hγ x i]
      exact (hff x).2 i

end Cylinder

end SeibergWitten

end
