import Mathlib.Algebra.Order.Chebyshev
import Canon.Lemmas.Manifold.TorusCoefficients
import Canon.Lemmas.Manifold.WeakFrameDeriv

/-!
# Weak derivatives and Fourier coefficients on the flat torus

Weak derivatives along the coordinate fields of the flat torus `ℝᵈ / ℤᵈ`, a closed manifold:
every smooth function is a test function, in particular the constant `1` and the characters
`Manifold.FlatTorus.torusPhase n`.  So weak derivatives can be read on Fourier coefficients, and
conversely square integrable functions with given coefficients have weak derivatives.  The
complex coefficients are Mathlib's `UnitAddTorus.mFourierCoeff`, integrals for the Haar measure
`Manifold.FlatTorus.haar d`; the cosine and sine coefficients of functions with values in a real
vector space are `Manifold.FlatTorus.cosCoeff` and `Manifold.FlatTorus.sinCoeff`.

Complex functions on the torus are written with the binder `fun q : FlatTorus d => _`, the torus
being Mathlib's `UnitAddTorus (Fin d)` only up to unfolding.

## Main results

* `Manifold.FlatTorus.integrable_of_isWeakFrameDeriv`,
  `Manifold.FlatTorus.integral_eq_zero_of_isWeakFrameDeriv`: a weak derivative along a coordinate
  field is integrable and its integral over the torus vanishes.
* `Manifold.FlatTorus.ae_eq_const_of_isWeakFrameDeriv_zero`: a square integrable function whose
  weak derivatives along all the coordinate fields vanish is constant almost everywhere.
* `Manifold.FlatTorus.integral_mul_of_isWeakFrameDeriv`: the weak derivative identity for smooth
  complex test functions.
* `Manifold.FlatTorus.mFourierCoeff_of_isWeakFrameDeriv`: if `g` is the weak derivative of `f`
  along the `j`-th field then `ĝ n = 2 π i n j f̂ n` for all `n`.
* `Manifold.FlatTorus.hasSum_conj_mFourierCoeff_mul`: Parseval's identity for square integrable
  functions.
* `Manifold.FlatTorus.isWeakFrameDeriv_of_mFourierCoeff`: conversely, for square integrable `f`
  and `g`, these identities make `g` the weak derivative of `f`.
* `Manifold.FlatTorus.exists_memLp_mFourierCoeff_eq`,
  `Manifold.FlatTorus.exists_memLp_real_mFourierCoeff_eq`: every square summable family is the
  family of coefficients of a square integrable function, a real one if `a (-n) = conj (a n)`.
* `Manifold.FlatTorus.isWeakFrameDeriv_of_cosCoeff_sinCoeff`,
  `Manifold.FlatTorus.exists_memLp_cosCoeff_sinCoeff_eq`: the same two facts for functions with
  values in a finite-dimensional real vector space, in cosine and sine coefficients.
* `Manifold.FlatTorus.summable_norm_sq_cosCoeff_add_sinCoeff`: Bessel's inequality for these
  coefficients.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The weak derivative identity on the torus for the test function `1`. -/
theorem isWeakFrameDeriv_one {i : Fin d} {f g : FlatTorus d → V}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f g) :
    Integrable g (haar d) ∧ ∫ q, g q ∂haar d = 0 := by
  obtain ⟨h1, -, h3⟩ := h (fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _)
  have hd : ∀ q : FlatTorus d, frameDeriv torusFrame i (fun _ : FlatTorus d => (1 : ℝ)) q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := proj_surjective q
    rw [frameDeriv_torusFrame_proj]
    have hc : (fun _ : FlatTorus d => (1 : ℝ)) ∘ proj =
        fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ) := rfl
    rw [hc, fderiv_const_apply]
    rfl
  simp only [one_smul, hd, frameDivergence_torusFrame, zero_mul, add_zero, zero_smul,
    integral_zero, neg_zero] at h1 h3
  rw [frameVolume_torusFrame_eq_haar] at h1 h3
  exact ⟨h1, h3⟩

/-- A weak derivative along a coordinate field of the torus is integrable. -/
theorem integrable_of_isWeakFrameDeriv {i : Fin d} {f g : FlatTorus d → V}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f g) : Integrable g (haar d) :=
  (isWeakFrameDeriv_one h).1

/-- The integral over the torus of a weak derivative along a coordinate field vanishes: the
torus is closed, so the constant `1` is a test function. -/
theorem integral_eq_zero_of_isWeakFrameDeriv {i : Fin d} {f g : FlatTorus d → V}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f g) : ∫ q, g q ∂haar d = 0 :=
  (isWeakFrameDeriv_one h).2

/-- **Constants.**  On the flat torus a square integrable function with values in a
finite-dimensional space whose weak derivatives along all the coordinate fields vanish is constant
almost everywhere, equal to its integral. -/
theorem ae_eq_const_of_isWeakFrameDeriv_zero [FiniteDimensional ℝ V] {F : FlatTorus d → V}
    (hF : MemLp F 2 (haar d))
    (h : ∀ i : Fin d, IsWeakFrameDeriv isLocalFrameOn_torusFrame i F fun _ => 0) :
    F =ᵐ[haar d] fun _ => ∫ q, F q ∂haar d := by
  rw [← cosCoeff_zero]
  refine ae_eq_const_of_coeff_eq_zero hF fun n hn => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hne : (2 * π * n i : ℝ) ≠ 0 := by
    have hi' : (n i : ℝ) ≠ 0 := by
      simpa using hi
    simp [Real.pi_ne_zero, hi']
  have hc := cosCoeff_of_isWeakFrameDeriv (h i) n
  have hs := sinCoeff_of_isWeakFrameDeriv (h i) n
  rw [cosCoeff_const] at hc
  rw [sinCoeff_const, eq_comm, neg_eq_zero] at hs
  have hc' : (2 * π * n i : ℝ) • sinCoeff n F = 0 := by
    rw [← hc]
    simp
  exact ⟨(smul_eq_zero.mp hs).resolve_left hne, (smul_eq_zero.mp hc').resolve_left hne⟩

section Fourier

/-- The Fourier coefficients of a function on the flat torus are integrals against the
characters for its Haar measure. -/
theorem mFourierCoeff_eq_integral_haar (f : FlatTorus d → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f n = ∫ q, torusPhase (-n) q * f q ∂haar d :=
  rfl

/-- The weak derivative identity on the torus for complex valued test functions: if `g` is the
weak derivative of `f` along the `j`-th coordinate field, then `∫ W g = -∫ (e j W) f` for every
smooth complex function `W`. -/
theorem integral_mul_of_isWeakFrameDeriv {j : Fin d} {f g : FlatTorus d → ℂ}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f g) {W : FlatTorus d → ℂ}
    (hW : ContDiff ℝ ∞ (W ∘ proj)) :
    ∫ q, W q * g q ∂haar d = -∫ q, frameDeriv torusFrame j W q * f q ∂haar d := by
  have hW1 : ContDiff ℝ 1 (W ∘ proj) := hW.of_le (by simp)
  have hw₁ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun q => (W q).re :=
    (contMDiff_iff_contDiff_comp_proj _).2 (Complex.reCLM.contDiff.comp hW)
  have hw₂ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun q => (W q).im :=
    (contMDiff_iff_contDiff_comp_proj _).2 (Complex.imCLM.contDiff.comp hW)
  obtain ⟨a1, a2, a3⟩ := h _ hw₁ (HasCompactSupport.of_compactSpace _)
  obtain ⟨b1, b2, b3⟩ := h _ hw₂ (HasCompactSupport.of_compactSpace _)
  simp only [frameDivergence_torusFrame, zero_mul, add_zero] at a2 a3 b2 b3
  rw [frameVolume_torusFrame_eq_haar] at a1 a2 a3 b1 b2 b3
  have hre : ∀ q, frameDeriv torusFrame j (fun q => (W q).re) q =
      (frameDeriv torusFrame j W q).re := fun q =>
    frameDeriv_torusFrame_clm_comp Complex.reCLM hW1 j q
  have him : ∀ q, frameDeriv torusFrame j (fun q => (W q).im) q =
      (frameDeriv torusFrame j W q).im := fun q =>
    frameDeriv_torusFrame_clm_comp Complex.imCLM hW1 j q
  have e1 : (fun q => W q * g q) =
      fun q => (W q).re • g q + Complex.I * ((W q).im • g q) := by
    funext q
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (W q)]
    ring
  have e2 : (fun q => frameDeriv torusFrame j W q * f q) =
      fun q => frameDeriv torusFrame j (fun q => (W q).re) q • f q +
        Complex.I * (frameDeriv torusFrame j (fun q => (W q).im) q • f q) := by
    funext q
    rw [hre, him, Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (frameDeriv torusFrame j W q)]
    ring
  rw [e1, e2, integral_add a1 (b1.const_mul _), integral_add a2 (b2.const_mul _),
    integral_const_mul, integral_const_mul, a3, b3]
  ring

/-- **Weak derivatives in Fourier coefficients.**  If `g` is the weak derivative of `f` along the
`j`-th coordinate field of the flat torus, then the Fourier coefficient of index `n` of `g` is
`2 π i n j` times that of `f`. -/
theorem mFourierCoeff_of_isWeakFrameDeriv {j : Fin d} {f g : FlatTorus d → ℂ}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f g) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff g n =
      (2 * π * Complex.I * n j) * UnitAddTorus.mFourierCoeff f n := by
  rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar,
    integral_mul_of_isWeakFrameDeriv h (contDiff_torusPhase (-n)), ← integral_const_mul,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [frameDeriv_torusPhase, Pi.neg_apply, Int.cast_neg]
  ring

/-- The Fourier coefficients of a square integrable function on the torus are those of its class
in `L²`. -/
theorem mFourierCoeff_toLp_haar {u : FlatTorus d → ℂ} (hu : MemLp u 2 (haar d))
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (hu.toLp u) n = UnitAddTorus.mFourierCoeff u n := by
  rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with q hq
  rw [hq]

/-- **Parseval's identity** on the flat torus, for square integrable functions: the sum of the
products of the Fourier coefficients of `u`, conjugated, and of `v` is the integral of
`conj u * v`. -/
theorem hasSum_conj_mFourierCoeff_mul {u v : FlatTorus d → ℂ} (hu : MemLp u 2 (haar d))
    (hv : MemLp v 2 (haar d)) :
    HasSum (fun n : Fin d → ℤ => (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff u n) *
      UnitAddTorus.mFourierCoeff v n) (∫ q, (starRingEnd ℂ) (u q) * v q ∂haar d) := by
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (hu.toLp u) (hv.toLp v)
  have hfun : (fun n : Fin d → ℤ => (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff u n) *
      UnitAddTorus.mFourierCoeff v n) = fun n : Fin d → ℤ =>
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (hu.toLp u) n) *
        UnitAddTorus.mFourierCoeff (hv.toLp v) n :=
    funext fun n => by rw [mFourierCoeff_toLp_haar hu n, mFourierCoeff_toLp_haar hv n]
  have hint : ∫ q, (starRingEnd ℂ) (u q) * v q ∂haar d =
      ∫ q, (starRingEnd ℂ) (hu.toLp u q) * hv.toLp v q ∂haar d := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with q hq hq'
    rw [hq, hq']
  rw [hfun, hint]
  exact h

/-- **Existence.**  Every square summable family of complex numbers indexed by `ℤᵈ` is the
family of Fourier coefficients of a square integrable function on the flat torus. -/
theorem exists_memLp_mFourierCoeff_eq {a : (Fin d → ℤ) → ℂ}
    (ha : Summable fun n => ‖a n‖ ^ 2) :
    ∃ f : FlatTorus d → ℂ, MemLp f 2 (haar d) ∧ ∀ n, UnitAddTorus.mFourierCoeff f n = a n := by
  have hA : Memℓp a 2 := by
    refine memℓp_gen ?_
    simpa using ha
  set F := UnitAddTorus.mFourierBasis.repr.symm (⟨a, hA⟩ : lp (fun _ : Fin d → ℤ => ℂ) 2)
    with hF
  refine ⟨F, Lp.memLp F, fun n => ?_⟩
  have h1 := UnitAddTorus.mFourierBasis_repr F n
  rw [hF, LinearIsometryEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- **Fourier coefficients give weak derivatives.**  Let `f` and `g` be square integrable
functions on the flat torus.  If the Fourier coefficient of index `n` of `g` is `2 π i n j` times
that of `f` for every `n`, then `g` is the weak derivative of `f` along the `j`-th coordinate
field. -/
theorem isWeakFrameDeriv_of_mFourierCoeff {j : Fin d} {f g : FlatTorus d → ℂ}
    (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d))
    (h : ∀ n : Fin d → ℤ, UnitAddTorus.mFourierCoeff g n =
      (2 * π * Complex.I * n j) * UnitAddTorus.mFourierCoeff f n) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame j f g := by
  intro w hw _
  have hw' : ContDiff ℝ ∞ (w ∘ proj) := (contMDiff_iff_contDiff_comp_proj w).1 hw
  have hw1 : ContDiff ℝ 1 (w ∘ proj) := hw'.of_le (by simp)
  have hcw : Continuous w := isQuotientMap_proj.continuous_iff.2 hw1.continuous
  have hcd : Continuous (frameDeriv torusFrame j w) := continuous_frameDeriv_torusFrame hw1 j
  have hdiv : (fun q => (frameDeriv torusFrame j w q +
      frameDivergence (isLocalFrameOn_torusFrame (d := d)) j q * w q) • f q) =
      fun q => frameDeriv torusFrame j w q • f q := by
    funext q
    rw [frameDivergence_torusFrame, zero_mul, add_zero]
  have i1 : Integrable (fun q => w q • g q) (haar d) :=
    (hg.integrable one_le_two).smul_of_top_right (memLp_haar_of_continuous hcw ⊤)
  have i2 : Integrable (fun q => frameDeriv torusFrame j w q • f q) (haar d) :=
    (hf.integrable one_le_two).smul_of_top_right (memLp_haar_of_continuous hcd ⊤)
  rw [frameVolume_torusFrame_eq_haar, hdiv]
  refine ⟨i1, i2, ?_⟩
  have hwc : MemLp (fun q : FlatTorus d => (w q : ℂ)) 2 (haar d) :=
    memLp_haar_of_continuous (Complex.continuous_ofReal.comp hcw) 2
  have hdc : MemLp (fun q : FlatTorus d => ((frameDeriv torusFrame j w q : ℝ) : ℂ)) 2 (haar d) :=
    memLp_haar_of_continuous (Complex.continuous_ofReal.comp hcd) 2
  have hweak : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) j
      (fun q : FlatTorus d => (w q : ℂ))
      (fun q : FlatTorus d => ((frameDeriv torusFrame j w q : ℝ) : ℂ)) :=
    (isWeakFrameDeriv_torusFrame hw1 j).clm_comp Complex.ofRealCLM
  have hcoef := mFourierCoeff_of_isWeakFrameDeriv hweak
  have s1 := hasSum_conj_mFourierCoeff_mul hwc hg
  have s2 := hasSum_conj_mFourierCoeff_mul hdc hf
  have hterm : (fun n : Fin d → ℤ => (starRingEnd ℂ)
      (UnitAddTorus.mFourierCoeff
        (fun q : FlatTorus d => ((frameDeriv torusFrame j w q : ℝ) : ℂ)) n) *
        UnitAddTorus.mFourierCoeff f n) = fun n : Fin d → ℤ =>
      -((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (w q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff g n) := by
    funext n
    rw [hcoef n, h n]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  rw [hterm] at s2
  have huniq := s2.unique s1.neg
  simp only [Complex.conj_ofReal] at huniq
  simp only [Complex.real_smul]
  rw [huniq, neg_neg]

/-- Real square integrable functions `f` and `g` on the flat torus whose Fourier coefficients
satisfy `ĝ n = 2 π i n j f̂ n` for every `n`: then `g` is the weak derivative of `f` along the
`j`-th coordinate field. -/
theorem isWeakFrameDeriv_ofReal_of_mFourierCoeff {j : Fin d} {f g : FlatTorus d → ℝ}
    (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d))
    (h : ∀ n : Fin d → ℤ, UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (g q : ℂ)) n =
      (2 * π * Complex.I * n j) * UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame j f g := by
  exact (isWeakFrameDeriv_of_mFourierCoeff hf.ofReal hg.ofReal h).clm_comp Complex.reCLM

/-- The product of a character and an integrable function on the torus is integrable. -/
theorem integrable_torusPhase_mul {u : FlatTorus d → ℂ} (hu : Integrable u (haar d))
    (n : Fin d → ℤ) : Integrable (fun q : FlatTorus d => torusPhase n q * u q) (haar d) :=
  hu.smul_of_top_right (memLp_haar_of_continuous (continuous_torusPhase n) ⊤)

/-- The Fourier coefficients of a sum of integrable functions on the torus. -/
theorem mFourierCoeff_add_haar {u v : FlatTorus d → ℂ} (hu : Integrable u (haar d))
    (hv : Integrable v (haar d)) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => u q + v q) n =
      UnitAddTorus.mFourierCoeff u n + UnitAddTorus.mFourierCoeff v n := by
  rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar,
    mFourierCoeff_eq_integral_haar,
    ← integral_add (integrable_torusPhase_mul hu (-n)) (integrable_torusPhase_mul hv (-n))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  ring

/-- The Fourier coefficients of a constant multiple of a function on the torus. -/
theorem mFourierCoeff_const_mul_haar (c : ℂ) (u : FlatTorus d → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => c * u q) n =
      c * UnitAddTorus.mFourierCoeff u n := by
  rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  ring

/-- The Fourier coefficients of the conjugate of a function on the torus: the coefficient of
index `n` is the conjugate of the coefficient of index `-n`. -/
theorem mFourierCoeff_conj_haar (u : FlatTorus d → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (starRingEnd ℂ) (u q)) n =
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff u (-n)) := by
  rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [neg_neg, map_mul]
  exact congrArg (fun z => z * (starRingEnd ℂ) (u q))
    (UnitAddTorus.mFourier_neg (n := n) (x := q))

/-- Every square summable family of complex numbers indexed by `ℤᵈ` with `a (-n) = conj (a n)`
is the family of Fourier coefficients of a real square integrable function on the flat torus. -/
theorem exists_memLp_real_mFourierCoeff_eq {a : (Fin d → ℤ) → ℂ}
    (ha : Summable fun n => ‖a n‖ ^ 2) (hsym : ∀ n, a (-n) = (starRingEnd ℂ) (a n)) :
    ∃ f : FlatTorus d → ℝ, MemLp f 2 (haar d) ∧
      ∀ n, UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n = a n := by
  obtain ⟨F, hF, hFa⟩ := exists_memLp_mFourierCoeff_eq ha
  refine ⟨fun q => (F q).re, hF.re, fun n => ?_⟩
  have hre : (fun q : FlatTorus d => (((F q).re : ℝ) : ℂ)) =
      fun q : FlatTorus d => (1 / 2 : ℂ) * (F q + (starRingEnd ℂ) (F q)) := by
    funext q
    rw [Complex.add_conj]
    push_cast
    ring
  have hcF : MemLp (fun q : FlatTorus d => (starRingEnd ℂ) (F q)) 2 (haar d) := hF.star
  rw [hre, mFourierCoeff_const_mul_haar,
    mFourierCoeff_add_haar (hF.integrable one_le_two) (hcF.integrable one_le_two),
    mFourierCoeff_conj_haar, hFa, hFa, hsym, Complex.conj_conj]
  ring

end Fourier

section Coefficients

/-- The complex Fourier coefficients of a real square integrable function on the torus in terms
of its cosine and sine coefficients. -/
theorem mFourierCoeff_ofReal_eq_cosCoeff_sub {f : FlatTorus d → ℝ} (hf : MemLp f 2 (haar d))
    (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n =
      ((cosCoeff n f : ℝ) : ℂ) - Complex.I * ((sinCoeff n f : ℝ) : ℂ) := by
  have h1 : (fun q : FlatTorus d => torusPhase (-n) q * (f q : ℂ)) =
      fun q => (((torusPhase n q).re • f q : ℝ) : ℂ) -
        Complex.I * (((torusPhase n q).im • f q : ℝ) : ℂ) := by
    funext q
    have h2 : torusPhase (-n) q = (starRingEnd ℂ) (torusPhase n q) :=
      UnitAddTorus.mFourier_neg (n := n) (x := q)
    rw [h2]
    apply Complex.ext <;> simp
  have i1 : Integrable (fun q => (((torusPhase n q).re • f q : ℝ) : ℂ)) (haar d) :=
    (integrable_re_torusPhase_smul hf n).ofReal
  have i2 : Integrable (fun q => (((torusPhase n q).im • f q : ℝ) : ℂ)) (haar d) :=
    (integrable_im_torusPhase_smul hf n).ofReal
  rw [mFourierCoeff_eq_integral_haar, h1, integral_sub i1 (i2.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]
  rfl

/-- **Cosine and sine coefficients give weak derivatives**, real functions.  If the cosine and
sine coefficients of the square integrable functions `f` and `g` on the flat torus are related as
those of a function and its derivative along the `i`-th coordinate field, then `g` is the weak
derivative of `f` along this field. -/
theorem isWeakFrameDeriv_of_cosCoeff_sinCoeff_real {i : Fin d} {f g : FlatTorus d → ℝ}
    (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d))
    (hc : ∀ n : Fin d → ℤ, cosCoeff n g = (2 * π * n i) • sinCoeff n f)
    (hs : ∀ n : Fin d → ℤ, sinCoeff n g = -((2 * π * n i) • cosCoeff n f)) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame i f g := by
  refine isWeakFrameDeriv_ofReal_of_mFourierCoeff hf hg fun n => ?_
  rw [mFourierCoeff_ofReal_eq_cosCoeff_sub hg, mFourierCoeff_ofReal_eq_cosCoeff_sub hf, hc n,
    hs n]
  simp only [smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Cosine and sine coefficients give weak derivatives.**  Let `F` and `G` be square integrable
functions on the flat torus with values in a finite-dimensional space.  If for every frequency
`n` the cosine coefficient of `G` is `2 π n i` times the sine coefficient of `F` and the sine
coefficient of `G` is `-2 π n i` times the cosine coefficient of `F`, then `G` is the weak
derivative of `F` along the `i`-th coordinate field. -/
theorem isWeakFrameDeriv_of_cosCoeff_sinCoeff [FiniteDimensional ℝ V] {i : Fin d}
    {F G : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (hG : MemLp G 2 (haar d))
    (hc : ∀ n : Fin d → ℤ, cosCoeff n G = (2 * π * n i) • sinCoeff n F)
    (hs : ∀ n : Fin d → ℤ, sinCoeff n G = -((2 * π * n i) • cosCoeff n F)) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame i F G := by
  set b := Module.finBasis ℝ V with hb
  set ℓ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ :=
    fun k => LinearMap.toContinuousLinearMap (b.coord k) with hℓ
  have hk : ∀ k, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i
      (fun q => ℓ k (F q) • b k) (fun q => ℓ k (G q) • b k) := by
    intro k
    have h1 : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i
        (fun q => ℓ k (F q)) (fun q => ℓ k (G q)) := by
      refine isWeakFrameDeriv_of_cosCoeff_sinCoeff_real ((ℓ k).comp_memLp' hF)
        ((ℓ k).comp_memLp' hG) (fun n => ?_) (fun n => ?_)
      · rw [cosCoeff_clm_comp (ℓ k) hG, sinCoeff_clm_comp (ℓ k) hF, hc n, map_smul]
      · rw [sinCoeff_clm_comp (ℓ k) hG, cosCoeff_clm_comp (ℓ k) hF, hs n, map_neg, map_smul]
    exact h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b k))
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ V)),
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i
        (fun q => ∑ k ∈ s, ℓ k (F q) • b k) (fun q => ∑ k ∈ s, ℓ k (G q) • b k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact isWeakFrameDeriv_zero _ i
    | insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (hk k).add ih
  have hrepr : ∀ v : V, ∑ k, ℓ k v • b k = v := fun v => b.sum_repr v
  have h := hsum Finset.univ
  simp only [hrepr] at h
  exact h

/-- **Existence from cosine and sine coefficients**, real functions.  Two square summable
families of real numbers indexed by `ℤᵈ`, the first even and the second odd, are the families of
cosine and sine coefficients of a real square integrable function on the flat torus. -/
theorem exists_memLp_cosCoeff_sinCoeff_eq_real {c s : (Fin d → ℤ) → ℝ}
    (hsum : Summable fun n => c n ^ 2 + s n ^ 2) (hc : ∀ n, c (-n) = c n)
    (hs : ∀ n, s (-n) = -s n) :
    ∃ f : FlatTorus d → ℝ, MemLp f 2 (haar d) ∧ ∀ n, cosCoeff n f = c n ∧ sinCoeff n f = s n := by
  set a : (Fin d → ℤ) → ℂ := fun n => (c n : ℂ) - Complex.I * (s n : ℂ) with ha
  have hnorm : ∀ n, ‖a n‖ ^ 2 = c n ^ 2 + s n ^ 2 := by
    intro n
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ha]
    ring
  have hsum' : Summable fun n => ‖a n‖ ^ 2 := by
    simpa only [hnorm] using hsum
  have hsym : ∀ n, a (-n) = (starRingEnd ℂ) (a n) := by
    intro n
    simp only [ha, hc n, hs n, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  obtain ⟨f, hf, hfa⟩ := exists_memLp_real_mFourierCoeff_eq hsum' hsym
  refine ⟨f, hf, fun n => ?_⟩
  have h := hfa n
  rw [mFourierCoeff_ofReal_eq_cosCoeff_sub hf] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [ha] at hre him
  exact ⟨hre, him⟩

/-- **Existence from cosine and sine coefficients.**  Two square summable families of vectors of
a finite-dimensional space indexed by `ℤᵈ`, the first even and the second odd, are the families
of cosine and sine coefficients of a square integrable function on the flat torus. -/
theorem exists_memLp_cosCoeff_sinCoeff_eq [FiniteDimensional ℝ V] {c s : (Fin d → ℤ) → V}
    (hsum : Summable fun n => ‖c n‖ ^ 2 + ‖s n‖ ^ 2) (hc : ∀ n, c (-n) = c n)
    (hs : ∀ n, s (-n) = -s n) :
    ∃ F : FlatTorus d → V, MemLp F 2 (haar d) ∧ ∀ n, cosCoeff n F = c n ∧ sinCoeff n F = s n := by
  set b := Module.finBasis ℝ V with hb
  set ℓ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ :=
    fun k => LinearMap.toContinuousLinearMap (b.coord k) with hℓ
  have hex : ∀ k, ∃ f : FlatTorus d → ℝ, MemLp f 2 (haar d) ∧
      ∀ n, cosCoeff n f = ℓ k (c n) ∧ sinCoeff n f = ℓ k (s n) := by
    intro k
    refine exists_memLp_cosCoeff_sinCoeff_eq_real ?_ (fun n => by rw [hc n])
      (fun n => by rw [hs n, map_neg])
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hsum.mul_left (‖ℓ k‖ ^ 2))
    have h1 : ℓ k (c n) ^ 2 ≤ ‖ℓ k‖ ^ 2 * ‖c n‖ ^ 2 := by
      have h := (ℓ k).le_opNorm (c n)
      rw [Real.norm_eq_abs] at h
      calc ℓ k (c n) ^ 2 = |ℓ k (c n)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖ℓ k‖ * ‖c n‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = ‖ℓ k‖ ^ 2 * ‖c n‖ ^ 2 := mul_pow _ _ _
    have h2 : ℓ k (s n) ^ 2 ≤ ‖ℓ k‖ ^ 2 * ‖s n‖ ^ 2 := by
      have h := (ℓ k).le_opNorm (s n)
      rw [Real.norm_eq_abs] at h
      calc ℓ k (s n) ^ 2 = |ℓ k (s n)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖ℓ k‖ * ‖s n‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = ‖ℓ k‖ ^ 2 * ‖s n‖ ^ 2 := mul_pow _ _ _
    calc ℓ k (c n) ^ 2 + ℓ k (s n) ^ 2 ≤ ‖ℓ k‖ ^ 2 * ‖c n‖ ^ 2 + ‖ℓ k‖ ^ 2 * ‖s n‖ ^ 2 :=
        add_le_add h1 h2
      _ = ‖ℓ k‖ ^ 2 * (‖c n‖ ^ 2 + ‖s n‖ ^ 2) := by ring
  choose f hf hfc using hex
  have hrepr : ∀ v : V, ∑ k, ℓ k v • b k = v := fun v => b.sum_repr v
  have hmem : ∀ k, MemLp (fun q => f k q • b k) 2 (haar d) := fun k =>
    (ContinuousLinearMap.toSpanSingleton ℝ (b k)).comp_memLp' (hf k)
  refine ⟨fun q => ∑ k, f k q • b k, memLp_finsetSum _ fun k _ => hmem k, fun n => ⟨?_, ?_⟩⟩
  · have h1 : (fun q => (torusPhase n q).re • ∑ k, f k q • b k) =
        fun q => ∑ k, ((torusPhase n q).re • f k q) • b k := by
      funext q
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => (smul_assoc _ _ _).symm
    unfold cosCoeff
    rw [h1, integral_finsetSum _ fun k _ =>
      (integrable_re_torusPhase_smul (hf k) n).smul_const (b k)]
    have h2 : ∀ k, ∫ q, ((torusPhase n q).re • f k q) • b k ∂haar d = ℓ k (c n) • b k := by
      intro k
      rw [integral_smul_const]
      exact congrArg (· • b k) (hfc k n).1
    simp only [h2, hrepr]
  · have h1 : (fun q => (torusPhase n q).im • ∑ k, f k q • b k) =
        fun q => ∑ k, ((torusPhase n q).im • f k q) • b k := by
      funext q
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => (smul_assoc _ _ _).symm
    unfold sinCoeff
    rw [h1, integral_finsetSum _ fun k _ =>
      (integrable_im_torusPhase_smul (hf k) n).smul_const (b k)]
    have h2 : ∀ k, ∫ q, ((torusPhase n q).im • f k q) • b k ∂haar d = ℓ k (s n) • b k := by
      intro k
      rw [integral_smul_const]
      exact congrArg (· • b k) (hfc k n).2
    simp only [h2, hrepr]

/-- **Bessel's inequality**, real functions: the squares of the cosine and sine coefficients of a
real square integrable function on the flat torus are summable. -/
theorem summable_sq_cosCoeff_add_sinCoeff_real {f : FlatTorus d → ℝ} (hf : MemLp f 2 (haar d)) :
    Summable fun n : Fin d → ℤ => cosCoeff n f ^ 2 + sinCoeff n f ^ 2 := by
  have hf' : MemLp (fun q : FlatTorus d => (f q : ℂ)) 2 (haar d) := hf.ofReal
  have h := (hasSum_conj_mFourierCoeff_mul hf' hf').summable
  have hterm : ∀ n : Fin d → ℤ,
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n =
      ((cosCoeff n f ^ 2 + sinCoeff n f ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [mFourierCoeff_ofReal_eq_cosCoeff_sub hf]
    have h1 : (starRingEnd ℂ) (((cosCoeff n f : ℝ) : ℂ) - Complex.I * ((sinCoeff n f : ℝ) : ℂ)) =
        ((cosCoeff n f : ℝ) : ℂ) + Complex.I * ((sinCoeff n f : ℝ) : ℂ) := by
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [h1]
    push_cast
    linear_combination (-((sinCoeff n f : ℝ) : ℂ) ^ 2) * Complex.I_sq
  simp only [hterm] at h
  exact Complex.summable_ofReal.mp h

/-- **Bessel's inequality** on the flat torus: the squares of the norms of the cosine and sine
coefficients of a square integrable function with values in a finite-dimensional space are
summable. -/
theorem summable_norm_sq_cosCoeff_add_sinCoeff [FiniteDimensional ℝ V] {F : FlatTorus d → V}
    (hF : MemLp F 2 (haar d)) :
    Summable fun n : Fin d → ℤ => ‖cosCoeff n F‖ ^ 2 + ‖sinCoeff n F‖ ^ 2 := by
  set b := Module.finBasis ℝ V with hb
  set ℓ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ :=
    fun k => LinearMap.toContinuousLinearMap (b.coord k) with hℓ
  have hrepr : ∀ v : V, ∑ k, ℓ k v • b k = v := fun v => b.sum_repr v
  have hv : ∀ v : V, ‖v‖ ^ 2 ≤ Module.finrank ℝ V * ∑ k, ℓ k v ^ 2 * ‖b k‖ ^ 2 := by
    intro v
    have h1 : ‖v‖ ≤ ∑ k, |ℓ k v| * ‖b k‖ := by
      calc ‖v‖ = ‖∑ k, ℓ k v • b k‖ := by rw [hrepr v]
        _ ≤ ∑ k, ‖ℓ k v • b k‖ := norm_sum_le _ _
        _ = ∑ k, |ℓ k v| * ‖b k‖ := Finset.sum_congr rfl fun k _ => by
            rw [norm_smul, Real.norm_eq_abs]
    calc ‖v‖ ^ 2 ≤ (∑ k, |ℓ k v| * ‖b k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ V))).card *
          ∑ k, (|ℓ k v| * ‖b k‖) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = Module.finrank ℝ V * ∑ k, ℓ k v ^ 2 * ‖b k‖ ^ 2 := by
          rw [Finset.card_univ, Fintype.card_fin]
          refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
          rw [mul_pow, sq_abs]
  have hk : ∀ k, Summable fun n : Fin d → ℤ =>
      (ℓ k (cosCoeff n F) ^ 2 + ℓ k (sinCoeff n F) ^ 2) * ‖b k‖ ^ 2 := by
    intro k
    have h : Summable fun n : Fin d → ℤ => cosCoeff n (fun q => ℓ k (F q)) ^ 2 +
        sinCoeff n (fun q => ℓ k (F q)) ^ 2 :=
      summable_sq_cosCoeff_add_sinCoeff_real ((ℓ k).comp_memLp' hF)
    simp only [cosCoeff_clm_comp (ℓ k) hF, sinCoeff_clm_comp (ℓ k) hF] at h
    exact h.mul_right _
  have hsum : Summable fun n : Fin d → ℤ => (Module.finrank ℝ V : ℝ) *
      ∑ k, (ℓ k (cosCoeff n F) ^ 2 + ℓ k (sinCoeff n F) ^ 2) * ‖b k‖ ^ 2 :=
    (summable_sum fun k _ => hk k).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  calc ‖cosCoeff n F‖ ^ 2 + ‖sinCoeff n F‖ ^ 2
      ≤ Module.finrank ℝ V * ∑ k, ℓ k (cosCoeff n F) ^ 2 * ‖b k‖ ^ 2 +
        Module.finrank ℝ V * ∑ k, ℓ k (sinCoeff n F) ^ 2 * ‖b k‖ ^ 2 :=
        add_le_add (hv _) (hv _)
    _ = Module.finrank ℝ V *
        ∑ k, (ℓ k (cosCoeff n F) ^ 2 + ℓ k (sinCoeff n F) ^ 2) * ‖b k‖ ^ 2 := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        ring

end Coefficients

end FlatTorus

end Manifold
