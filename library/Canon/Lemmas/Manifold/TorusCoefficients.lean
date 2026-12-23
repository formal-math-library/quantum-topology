/-
Cosine and sine coefficients of vector-valued functions on the flat torus.
-/
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Fourier coefficients on the flat torus

For a function `F` on the flat torus `ℝᵈ / ℤᵈ` with values in a real vector space, the cosine and
sine coefficients with frequency `n` are the integrals of `cos (2 π n · x) F` and
`sin (2 π n · x) F` for the Haar measure of mass one.  Real and imaginary parts of the characters
are smooth functions on the torus, hence test functions for weak derivatives.

## Main definitions

* `Manifold.FlatTorus.cosCoeff n F`, `Manifold.FlatTorus.sinCoeff n F`: the coefficients.

## Main results

* `Manifold.FlatTorus.cosCoeff_of_isWeakFrameDeriv`,
  `Manifold.FlatTorus.sinCoeff_of_isWeakFrameDeriv`: the coefficients of a weak derivative along
  the `i`-th coordinate field are `2 π n i` times the sine coefficients and `-2 π n i` times the
  cosine coefficients of the function.
* `Manifold.FlatTorus.ae_eq_zero_of_coeff_eq_zero`,
  `Manifold.FlatTorus.ae_eq_const_of_coeff_eq_zero`: a square integrable function with values in
  a finite-dimensional space is determined by its coefficients, and is constant if the
  coefficients with non-zero frequency vanish.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory

noncomputable section

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cosine coefficient with frequency `n` of a function `F` on the torus with values in a
real vector space: the integral of `cos (2 π n · x) F`. -/
def cosCoeff (n : Fin d → ℤ) (F : FlatTorus d → V) : V :=
  ∫ q, (torusPhase n q).re • F q ∂haar d

/-- The sine coefficient with frequency `n` of a function `F` on the torus with values in a real
vector space: the integral of `sin (2 π n · x) F`. -/
def sinCoeff (n : Fin d → ℤ) (F : FlatTorus d → V) : V :=
  ∫ q, (torusPhase n q).im • F q ∂haar d

/-- The characters of the torus are continuous. -/
theorem continuous_torusPhase (n : Fin d → ℤ) : Continuous (torusPhase (d := d) n) :=
  isQuotientMap_proj.continuous_iff.2 (contDiff_torusPhase n).continuous

/-- The real part of a character is a smooth function on the torus. -/
theorem contMDiff_re_torusPhase (n : Fin d → ℤ) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun q : FlatTorus d => (torusPhase n q).re :=
  (contMDiff_iff_contDiff_comp_proj _).2 (Complex.reCLM.contDiff.comp (contDiff_torusPhase n))

/-- The imaginary part of a character is a smooth function on the torus. -/
theorem contMDiff_im_torusPhase (n : Fin d → ℤ) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun q : FlatTorus d => (torusPhase n q).im :=
  (contMDiff_iff_contDiff_comp_proj _).2 (Complex.imCLM.contDiff.comp (contDiff_torusPhase n))

/-- The derivative of the real part of a character along a coordinate field. -/
theorem frameDeriv_re_torusPhase (n : Fin d → ℤ) (i : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (fun q : FlatTorus d => (torusPhase n q).re) q =
      -(2 * Real.pi * n i) * (torusPhase n q).im := by
  have h := frameDeriv_torusFrame_clm_comp Complex.reCLM
    ((contDiff_torusPhase n).of_le (by simp) : ContDiff ℝ 1 (torusPhase n ∘ proj)) i q
  have h' : frameDeriv torusFrame i (fun q : FlatTorus d => (torusPhase n q).re) q =
      (frameDeriv torusFrame i (torusPhase n) q).re := h
  rw [h', frameDeriv_torusPhase]
  simp

/-- The derivative of the imaginary part of a character along a coordinate field. -/
theorem frameDeriv_im_torusPhase (n : Fin d → ℤ) (i : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (fun q : FlatTorus d => (torusPhase n q).im) q =
      (2 * Real.pi * n i) * (torusPhase n q).re := by
  have h := frameDeriv_torusFrame_clm_comp Complex.imCLM
    ((contDiff_torusPhase n).of_le (by simp) : ContDiff ℝ 1 (torusPhase n ∘ proj)) i q
  have h' : frameDeriv torusFrame i (fun q : FlatTorus d => (torusPhase n q).im) q =
      (frameDeriv torusFrame i (torusPhase n) q).im := h
  rw [h', frameDeriv_torusPhase]
  simp

/-- The product of the real part of a character with a square integrable function is
integrable. -/
theorem integrable_re_torusPhase_smul {F : FlatTorus d → V} (hF : MemLp F 2 (haar d))
    (n : Fin d → ℤ) : Integrable (fun q => (torusPhase n q).re • F q) (haar d) :=
  (hF.integrable one_le_two).bdd_smul (φ := fun q => (torusPhase n q).re) 1
    (Complex.continuous_re.comp (continuous_torusPhase n)).aestronglyMeasurable
    (ae_of_all _ fun q => (Complex.abs_re_le_norm _).trans (norm_torusPhase n q).le)

/-- The product of the imaginary part of a character with a square integrable function is
integrable. -/
theorem integrable_im_torusPhase_smul {F : FlatTorus d → V} (hF : MemLp F 2 (haar d))
    (n : Fin d → ℤ) : Integrable (fun q => (torusPhase n q).im • F q) (haar d) :=
  (hF.integrable one_le_two).bdd_smul (φ := fun q => (torusPhase n q).im) 1
    (Complex.continuous_im.comp (continuous_torusPhase n)).aestronglyMeasurable
    (ae_of_all _ fun q => (Complex.abs_im_le_norm _).trans (norm_torusPhase n q).le)

/-- The cosine coefficients only depend on the class of the function. -/
theorem cosCoeff_congr_ae {F G : FlatTorus d → V} (h : F =ᵐ[haar d] G) (n : Fin d → ℤ) :
    cosCoeff n F = cosCoeff n G :=
  integral_congr_ae (h.mono fun q hq => by simp only [hq])

/-- The sine coefficients only depend on the class of the function. -/
theorem sinCoeff_congr_ae {F G : FlatTorus d → V} (h : F =ᵐ[haar d] G) (n : Fin d → ℤ) :
    sinCoeff n F = sinCoeff n G :=
  integral_congr_ae (h.mono fun q hq => by simp only [hq])

/-- The cosine coefficients commute with multiplication by real numbers. -/
theorem cosCoeff_smul (c : ℝ) (F : FlatTorus d → V) (n : Fin d → ℤ) :
    cosCoeff n (fun q => c • F q) = c • cosCoeff n F := by
  unfold cosCoeff
  rw [← integral_smul]
  simp only [smul_comm c]

/-- The sine coefficients commute with multiplication by real numbers. -/
theorem sinCoeff_smul (c : ℝ) (F : FlatTorus d → V) (n : Fin d → ℤ) :
    sinCoeff n (fun q => c • F q) = c • sinCoeff n F := by
  unfold sinCoeff
  rw [← integral_smul]
  simp only [smul_comm c]

/-- The character with frequency zero is the constant `1`. -/
theorem torusPhase_zero (q : FlatTorus d) : torusPhase (0 : Fin d → ℤ) q = 1 := by
  have h := UnitAddTorus.mFourier_zero (d := Fin d)
  exact congrArg (fun f : C(UnitAddTorus (Fin d), ℂ) => f q) h

/-- The sine coefficient with frequency zero vanishes. -/
theorem sinCoeff_zero (F : FlatTorus d → V) : sinCoeff (0 : Fin d → ℤ) F = 0 := by
  unfold sinCoeff
  simp [torusPhase_zero]

/-- The cosine coefficient with frequency zero is the integral of the function. -/
theorem cosCoeff_zero (F : FlatTorus d → V) : cosCoeff (0 : Fin d → ℤ) F = ∫ q, F q ∂haar d := by
  unfold cosCoeff
  simp [torusPhase_zero]

/-- The character with frequency `-n` is the conjugate of the character with frequency `n`. -/
theorem torusPhase_neg (n : Fin d → ℤ) (q : FlatTorus d) :
    torusPhase (-n) q = conj (torusPhase n q) :=
  UnitAddTorus.mFourier_neg (n := n) (x := q)

/-- The cosine coefficients are even in the frequency. -/
theorem cosCoeff_neg (n : Fin d → ℤ) (F : FlatTorus d → V) : cosCoeff (-n) F = cosCoeff n F := by
  unfold cosCoeff
  simp only [torusPhase_neg, Complex.conj_re]

/-- The sine coefficients are odd in the frequency. -/
theorem sinCoeff_neg (n : Fin d → ℤ) (F : FlatTorus d → V) :
    sinCoeff (-n) F = -sinCoeff n F := by
  unfold sinCoeff
  simp only [torusPhase_neg, Complex.conj_im, neg_smul]
  exact integral_neg _

/-- The cosine coefficients are additive. -/
theorem cosCoeff_add {F G : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (hG : MemLp G 2 (haar d))
    (n : Fin d → ℤ) : cosCoeff n (fun q => F q + G q) = cosCoeff n F + cosCoeff n G := by
  unfold cosCoeff
  rw [← integral_add (integrable_re_torusPhase_smul hF n) (integrable_re_torusPhase_smul hG n)]
  simp only [smul_add]

/-- The sine coefficients are additive. -/
theorem sinCoeff_add {F G : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (hG : MemLp G 2 (haar d))
    (n : Fin d → ℤ) : sinCoeff n (fun q => F q + G q) = sinCoeff n F + sinCoeff n G := by
  unfold sinCoeff
  rw [← integral_add (integrable_im_torusPhase_smul hF n) (integrable_im_torusPhase_smul hG n)]
  simp only [smul_add]

variable [CompleteSpace V]

/-- The cosine coefficients of a weak derivative along the `i`-th coordinate field are
`2 π n i` times the sine coefficients of the function. -/
theorem cosCoeff_of_isWeakFrameDeriv {F G : FlatTorus d → V} {i : Fin d}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i F G) (n : Fin d → ℤ) :
    cosCoeff n G = (2 * Real.pi * n i) • sinCoeff n F := by
  obtain ⟨-, -, heq⟩ := h _ (contMDiff_re_torusPhase n) (HasCompactSupport.of_compactSpace _)
  rw [frameVolume_torusFrame_eq_haar] at heq
  have h1 : (fun q => (frameDeriv torusFrame i (fun q : FlatTorus d => (torusPhase n q).re) q +
      frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * (torusPhase n q).re) • F q) =
      fun q => -((2 * Real.pi * n i) • ((torusPhase n q).im • F q)) := by
    funext q
    rw [frameDeriv_re_torusPhase, frameDivergence_torusFrame, zero_mul, add_zero, neg_mul,
      neg_smul, mul_smul]
  rw [h1, integral_neg, neg_neg, integral_smul] at heq
  exact heq

/-- The sine coefficients of a weak derivative along the `i`-th coordinate field are
`-2 π n i` times the cosine coefficients of the function. -/
theorem sinCoeff_of_isWeakFrameDeriv {F G : FlatTorus d → V} {i : Fin d}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i F G) (n : Fin d → ℤ) :
    sinCoeff n G = -((2 * Real.pi * n i) • cosCoeff n F) := by
  obtain ⟨-, -, heq⟩ := h _ (contMDiff_im_torusPhase n) (HasCompactSupport.of_compactSpace _)
  rw [frameVolume_torusFrame_eq_haar] at heq
  have h1 : (fun q => (frameDeriv torusFrame i (fun q : FlatTorus d => (torusPhase n q).im) q +
      frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * (torusPhase n q).im) • F q) =
      fun q => (2 * Real.pi * n i) • ((torusPhase n q).re • F q) := by
    funext q
    rw [frameDeriv_im_torusPhase, frameDivergence_torusFrame, zero_mul, add_zero, mul_smul]
  rw [h1, integral_smul] at heq
  exact heq

/-- A square integrable complex function on the product of circles which is orthogonal to all
exponential monomials vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_conj_mFourier_mul_eq_zero {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d))))
    (h : ∀ n : Fin d → ℤ, ∫ t, conj (UnitAddTorus.mFourier n t) * f t = 0) :
    f =ᵐ[(volume : Measure (UnitAddTorus (Fin d)))] 0 := by
  have hg : ∀ n : Fin d → ℤ, UnitAddTorus.mFourierBasis.repr (hf.toLp f) n = 0 := by
    intro n
    rw [UnitAddTorus.mFourierBasis_repr]
    have h1 : UnitAddTorus.mFourierCoeff
        ((hf.toLp f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
          UnitAddTorus (Fin d) → ℂ) n = ∫ t, conj (UnitAddTorus.mFourier n t) * f t := by
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with t ht
      rw [ht, UnitAddTorus.mFourier_neg, smul_eq_mul]
    rw [h1, h n]
  have h0 : hf.toLp f = 0 := by
    refine (LinearIsometryEquiv.map_eq_zero_iff UnitAddTorus.mFourierBasis.repr).1 ?_
    ext n
    exact hg n
  have h2 := hf.coeFn_toLp
  rw [h0] at h2
  have h3 := Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))
  exact h2.symm.trans h3

/-- A square integrable complex function on the torus which is orthogonal to all characters
vanishes almost everywhere: the characters span a dense subspace of `L²`. -/
theorem ae_eq_zero_of_integral_conj_torusPhase_mul_eq_zero {f : FlatTorus d → ℂ}
    (hf : MemLp f 2 (haar d))
    (h : ∀ n : Fin d → ℤ, ∫ q, conj (torusPhase n q) * f q ∂haar d = 0) :
    f =ᵐ[haar d] 0 :=
  ae_eq_zero_of_integral_conj_mFourier_mul_eq_zero (f := f) hf h

/-- The cosine coefficients commute with continuous linear maps. -/
theorem cosCoeff_clm_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']
    (L : V →L[ℝ] V') {F : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (n : Fin d → ℤ) :
    cosCoeff n (fun q => L (F q)) = L (cosCoeff n F) := by
  unfold cosCoeff
  rw [← L.integral_comp_comm (integrable_re_torusPhase_smul hF n)]
  simp only [map_smul]

/-- The sine coefficients commute with continuous linear maps. -/
theorem sinCoeff_clm_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']
    (L : V →L[ℝ] V') {F : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (n : Fin d → ℤ) :
    sinCoeff n (fun q => L (F q)) = L (sinCoeff n F) := by
  unfold sinCoeff
  rw [← L.integral_comp_comm (integrable_im_torusPhase_smul hF n)]
  simp only [map_smul]

/-- The coefficients of a constant function: the cosine coefficient with frequency zero is the
constant and all the others vanish. -/
theorem cosCoeff_const (n : Fin d → ℤ) (v : V) :
    cosCoeff n (fun _ : FlatTorus d => v) = if n = 0 then v else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [cosCoeff_zero, if_pos rfl, integral_const, probReal_univ, one_smul]
  · rw [if_neg hn]
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra hcon
      exact hn (funext fun j => not_not.mp (not_exists.mp hcon j))
    have hw := isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus d => v) contDiff_const i
    have h0 : frameDeriv torusFrame i (fun _ : FlatTorus d => v) = fun _ => 0 :=
      funext fun q => frameDeriv_torusFrame_const i v q
    rw [h0] at hw
    have h1 := sinCoeff_of_isWeakFrameDeriv hw n
    have h2 : sinCoeff n (fun _ : FlatTorus d => (0 : V)) = 0 := by
      unfold sinCoeff
      simp
    rw [h2, eq_comm, neg_eq_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exfalso
      have hpi := Real.pi_pos
      have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
      rcases mul_eq_zero.mp h1 with h3 | h3
      · linarith [mul_eq_zero.mp h3 |>.resolve_left two_ne_zero]
      · exact hni h3
    · exact h1

/-- The sine coefficients of a constant function vanish. -/
theorem sinCoeff_const (n : Fin d → ℤ) (v : V) : sinCoeff n (fun _ : FlatTorus d => v) = 0 := by
  by_cases hn : n = 0
  · subst hn
    exact sinCoeff_zero _
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra hcon
      exact hn (funext fun j => not_not.mp (not_exists.mp hcon j))
    have hw := isWeakFrameDeriv_torusFrame (f := fun _ : FlatTorus d => v) contDiff_const i
    have h0 : frameDeriv torusFrame i (fun _ : FlatTorus d => v) = fun _ => 0 :=
      funext fun q => frameDeriv_torusFrame_const i v q
    rw [h0] at hw
    have h1 := cosCoeff_of_isWeakFrameDeriv hw n
    have h2 : cosCoeff n (fun _ : FlatTorus d => (0 : V)) = 0 := by
      unfold cosCoeff
      simp
    rw [h2, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exfalso
      have hpi := Real.pi_pos
      have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
      rcases mul_eq_zero.mp h1 with h3 | h3
      · linarith [mul_eq_zero.mp h3 |>.resolve_left two_ne_zero]
      · exact hni h3
    · exact h1

/-- **Uniqueness of Fourier coefficients.**  A square integrable function on the torus with
values in a finite-dimensional space, all of whose cosine and sine coefficients vanish, vanishes
almost everywhere. -/
theorem ae_eq_zero_of_coeff_eq_zero [FiniteDimensional ℝ V] {F : FlatTorus d → V}
    (hF : MemLp F 2 (haar d))
    (h : ∀ n : Fin d → ℤ, cosCoeff n F = 0 ∧ sinCoeff n F = 0) : F =ᵐ[haar d] 0 := by
  have key : ∀ L : V →L[ℝ] ℝ, (fun q => L (F q)) =ᵐ[haar d] 0 := by
    intro L
    have hLF : MemLp (fun q => L (F q)) 2 (haar d) := L.comp_memLp' hF
    have hf : MemLp (fun q => ((L (F q) : ℝ) : ℂ)) 2 (haar d) := hLF.ofReal
    have hcoef : ∀ n : Fin d → ℤ,
        ∫ q, conj (torusPhase n q) * ((L (F q) : ℝ) : ℂ) ∂haar d = 0 := by
      intro n
      have h1 : (fun q => conj (torusPhase n q) * ((L (F q) : ℝ) : ℂ)) =
          fun q => (((torusPhase n q).re • L (F q) : ℝ) : ℂ) -
            Complex.I * (((torusPhase n q).im • L (F q) : ℝ) : ℂ) := by
        funext q
        apply Complex.ext <;> simp
      have i1 : Integrable (fun q => (((torusPhase n q).re • L (F q) : ℝ) : ℂ)) (haar d) :=
        (integrable_re_torusPhase_smul hLF n).ofReal
      have i2' : Integrable (fun q => (((torusPhase n q).im • L (F q) : ℝ) : ℂ)) (haar d) :=
        (integrable_im_torusPhase_smul hLF n).ofReal
      have i2 := i2'.const_mul Complex.I
      have e1 : ∫ q, (torusPhase n q).re • L (F q) ∂haar d = L (cosCoeff n F) :=
        cosCoeff_clm_comp L hF n
      have e2 : ∫ q, (torusPhase n q).im • L (F q) ∂haar d = L (sinCoeff n F) :=
        sinCoeff_clm_comp L hF n
      rw [h1, integral_sub i1 i2, integral_const_mul, integral_complex_ofReal,
        integral_complex_ofReal, e1, e2, (h n).1, (h n).2]
      simp
    have h0 := ae_eq_zero_of_integral_conj_torusPhase_mul_eq_zero hf hcoef
    filter_upwards [h0] with q hq
    have hq' : ((L (F q) : ℝ) : ℂ) = 0 := hq
    change L (F q) = 0
    exact_mod_cast hq'
  have hall : ∀ᵐ q ∂haar d, ∀ i, (Module.finBasis ℝ V).coord i (F q) = 0 :=
    ae_all_iff.2 fun i => key (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i))
  filter_upwards [hall] with q hq
  exact (Module.finBasis ℝ V).ext_elem fun i => by simpa using hq i

/-- A square integrable function on the torus with values in a finite-dimensional space whose
cosine and sine coefficients vanish for all non-zero frequencies is constant almost everywhere,
equal to its integral. -/
theorem ae_eq_const_of_coeff_eq_zero [FiniteDimensional ℝ V] {F : FlatTorus d → V}
    (hF : MemLp F 2 (haar d))
    (h : ∀ n : Fin d → ℤ, n ≠ 0 → cosCoeff n F = 0 ∧ sinCoeff n F = 0) :
    F =ᵐ[haar d] fun _ => cosCoeff 0 F := by
  have hc : MemLp (fun _ : FlatTorus d => -cosCoeff (0 : Fin d → ℤ) F) 2 (haar d) :=
    memLp_const _
  have h0 : (fun q => F q + -cosCoeff (0 : Fin d → ℤ) F) =ᵐ[haar d] 0 := by
    refine ae_eq_zero_of_coeff_eq_zero (hF.add hc) fun n => ?_
    rw [cosCoeff_add hF hc, sinCoeff_add hF hc, cosCoeff_const, sinCoeff_const, add_zero]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, add_neg_cancel, sinCoeff_zero]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hn, add_zero]
      exact h n hn
  filter_upwards [h0] with q hq
  exact add_neg_eq_zero.mp hq

end FlatTorus

end Manifold
