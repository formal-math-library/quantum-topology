/-
Translations of the flat torus: weak derivatives and Fourier coefficients of translated
functions, and Parseval's identity in cosine and sine coefficients.
-/
import Canon.Lemmas.Manifold.TorusFourierWeak

/-!
# Translations of the flat torus

The flat torus `ℝᵈ / ℤᵈ` is a group and its Haar measure, its coordinate frame and its smooth
functions are invariant under translations.  So a weak derivative of a function along a
coordinate field is carried by a translation to a weak derivative of the translated function,
and the cosine and sine coefficients of the translated function are those of the function,
turned by the value of the character at the translation vector.

## Main results

* `Manifold.FlatTorus.isWeakFrameDeriv_comp_add`: translations carry weak derivatives to weak
  derivatives.
* `Manifold.FlatTorus.cosCoeff_comp_add`, `Manifold.FlatTorus.sinCoeff_comp_add`: the
  coefficients of a translated function.
* `Manifold.FlatTorus.hasSum_sq_cosCoeff_add_sinCoeff`: Parseval's identity for a real square
  integrable function, in cosine and sine coefficients.
* `Manifold.FlatTorus.memLp_bilin_of_continuous`: a continuous bilinear map applied to a
  continuous function and to a function of class `Lᵖ` gives a function of class `Lᵖ`.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Translations of the torus preserve the Haar measure. -/
theorem measurePreserving_add_left_haar (a : FlatTorus d) :
    MeasurePreserving (fun q : FlatTorus d => a + q) (haar d) (haar d) :=
  measurePreserving_add_left
    (Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (a : UnitAddTorus (Fin d))

/-- A function on the torus composed with a translation, read on `ℝᵈ`, is the function read on
`ℝᵈ` composed with a translation. -/
theorem comp_add_comp_proj {α : Type*} (f : FlatTorus d → α) (y : EuclideanSpace ℝ (Fin d)) :
    (fun q => f (proj y + q)) ∘ proj = fun x => (f ∘ proj) (y + x) := by
  funext x
  simp only [Function.comp_apply, proj_add]

/-- The composite of a function of class `Cⁿ` on the torus with a translation is of class
`Cⁿ`. -/
theorem contMDiff_comp_add {n : WithTop ℕ∞} {f : FlatTorus d → V}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V) n f) (a : FlatTorus d) :
    ContMDiff (𝓡 d) 𝓘(ℝ, V) n fun q => f (a + q) := by
  obtain ⟨y, rfl⟩ := proj_surjective a
  rw [contMDiff_iff_contDiff_comp_proj] at hf ⊢
  rw [comp_add_comp_proj]
  exact hf.comp (contDiff_const.add contDiff_id)

/-- The derivative along a coordinate field of a function composed with a translation is the
derivative of the function at the translated point. -/
theorem frameDeriv_torusFrame_comp_add (i : Fin d) (f : FlatTorus d → V) (a q : FlatTorus d) :
    frameDeriv torusFrame i (fun q => f (a + q)) q = frameDeriv torusFrame i f (a + q) := by
  obtain ⟨y, rfl⟩ := proj_surjective a
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [frameDeriv_torusFrame_proj, ← proj_add, frameDeriv_torusFrame_proj, comp_add_comp_proj,
    fderiv_comp_add_left]

/-- The characters of the torus are multiplicative. -/
theorem torusPhase_add (n : Fin d → ℤ) (a q : FlatTorus d) :
    torusPhase n (a + q) = torusPhase n a * torusPhase n q := by
  obtain ⟨y, rfl⟩ := proj_surjective a
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [← proj_add, torusPhase_proj, torusPhase_proj, torusPhase_proj, ← Complex.exp_add]
  congr 1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ((y + x) j : ℝ) = y j + x j := rfl
  rw [h]
  push_cast
  ring

/-- The character at the opposite point is the conjugate. -/
theorem torusPhase_neg_apply (n : Fin d → ℤ) (a : FlatTorus d) :
    torusPhase n (-a) = (starRingEnd ℂ) (torusPhase n a) := by
  have h1 : torusPhase n (-a) * torusPhase n a = 1 := by
    rw [← torusPhase_add, neg_add_cancel]
    obtain h := torusPhase_proj n (0 : EuclideanSpace ℝ (Fin d))
    rw [proj_zero] at h
    rw [h]
    simp
  have h2 : (starRingEnd ℂ) (torusPhase n a) * torusPhase n a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusPhase]
    simp
  have h3 : torusPhase n a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ h3 (h1.trans h2.symm)

/-- **Translations carry weak derivatives to weak derivatives.**  If `G` is a weak derivative
of `F` along a coordinate field of the flat torus, then the translate of `G` is a weak
derivative of the translate of `F`. -/
theorem isWeakFrameDeriv_comp_add [CompleteSpace V] {i : Fin d} {F G : FlatTorus d → V}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i F G) (a : FlatTorus d) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame i (fun q => F (a + q)) (fun q => G (a + q)) := by
  intro w hw _
  have hw' : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ fun q => w (-a + q) := contMDiff_comp_add hw (-a)
  obtain ⟨h1, h2, h3⟩ := h _ hw' (HasCompactSupport.of_compactSpace _)
  rw [frameVolume_torusFrame_eq_haar] at h1 h2 h3 ⊢
  have hmp := measurePreserving_add_left_haar (d := d) a
  have e1 : (fun q => w q • G (a + q)) = fun q => (fun q => w (-a + q) • G q) (a + q) := by
    funext q
    simp only [neg_add_cancel_left]
  have e2 : (fun q => (frameDeriv torusFrame i w q +
      frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * w q) • F (a + q)) =
      fun q => (fun q => (frameDeriv torusFrame i (fun q => w (-a + q)) q +
        frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * w (-a + q)) • F q)
          (a + q) := by
    funext q
    simp only [frameDeriv_torusFrame_comp_add, frameDivergence_torusFrame, neg_add_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact hmp.integrable_comp_of_integrable h1
  · rw [e2]
    exact hmp.integrable_comp_of_integrable h2
  · rw [e1, e2, integral_add_left_haar (fun q => w (-a + q) • G q) a,
      integral_add_left_haar (fun q => (frameDeriv torusFrame i (fun q => w (-a + q)) q +
        frameDivergence (isLocalFrameOn_torusFrame (d := d)) i q * w (-a + q)) • F q) a]
    exact h3

/-- The cosine coefficients of a translated function. -/
theorem cosCoeff_comp_add {F : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (n : Fin d → ℤ)
    (a : FlatTorus d) :
    cosCoeff n (fun q => F (a + q)) =
      (torusPhase n a).re • cosCoeff n F + (torusPhase n a).im • sinCoeff n F := by
  have e : (fun q => (torusPhase n q).re • F (a + q)) =
      fun q => (fun q => (torusPhase n a).re • ((torusPhase n q).re • F q) +
        (torusPhase n a).im • ((torusPhase n q).im • F q)) (a + q) := by
    funext q
    have h1 : torusPhase n q = torusPhase n (-a) * torusPhase n (a + q) := by
      rw [← torusPhase_add, neg_add_cancel_left]
    have h2 : (torusPhase n q).re = (torusPhase n a).re * (torusPhase n (a + q)).re +
        (torusPhase n a).im * (torusPhase n (a + q)).im := by
      rw [h1, torusPhase_neg_apply]
      simp [Complex.mul_re]
    simp only [smul_smul, ← add_smul, ← h2]
  have i1 : Integrable (fun q => (torusPhase n a).re • ((torusPhase n q).re • F q)) (haar d) :=
    (integrable_re_torusPhase_smul hF n).smul _
  have i2 : Integrable (fun q => (torusPhase n a).im • ((torusPhase n q).im • F q)) (haar d) :=
    (integrable_im_torusPhase_smul hF n).smul _
  unfold cosCoeff sinCoeff
  rw [e, integral_add_left_haar (fun q => (torusPhase n a).re • ((torusPhase n q).re • F q) +
      (torusPhase n a).im • ((torusPhase n q).im • F q)) a,
    integral_add i1 i2, integral_smul, integral_smul]

/-- The sine coefficients of a translated function. -/
theorem sinCoeff_comp_add {F : FlatTorus d → V} (hF : MemLp F 2 (haar d)) (n : Fin d → ℤ)
    (a : FlatTorus d) :
    sinCoeff n (fun q => F (a + q)) =
      (torusPhase n a).re • sinCoeff n F - (torusPhase n a).im • cosCoeff n F := by
  have e : (fun q => (torusPhase n q).im • F (a + q)) =
      fun q => (fun q => (torusPhase n a).re • ((torusPhase n q).im • F q) -
        (torusPhase n a).im • ((torusPhase n q).re • F q)) (a + q) := by
    funext q
    have h1 : torusPhase n q = torusPhase n (-a) * torusPhase n (a + q) := by
      rw [← torusPhase_add, neg_add_cancel_left]
    have h2 : (torusPhase n q).im = (torusPhase n a).re * (torusPhase n (a + q)).im -
        (torusPhase n a).im * (torusPhase n (a + q)).re := by
      rw [h1, torusPhase_neg_apply]
      simp [Complex.mul_im]
      ring
    simp only [smul_smul, ← sub_smul, ← h2]
  have i1 : Integrable (fun q => (torusPhase n a).re • ((torusPhase n q).im • F q)) (haar d) :=
    (integrable_im_torusPhase_smul hF n).smul _
  have i2 : Integrable (fun q => (torusPhase n a).im • ((torusPhase n q).re • F q)) (haar d) :=
    (integrable_re_torusPhase_smul hF n).smul _
  unfold cosCoeff sinCoeff
  rw [e, integral_add_left_haar (fun q => (torusPhase n a).re • ((torusPhase n q).im • F q) -
      (torusPhase n a).im • ((torusPhase n q).re • F q)) a,
    integral_sub i1 i2, integral_smul, integral_smul]

omit [NormedSpace ℝ V] in
/-- A translate of a function of class `L^p` on the torus is of class `L^p`. -/
theorem memLp_comp_add {F : FlatTorus d → V} {p : ℝ≥0∞} (hF : MemLp F p (haar d))
    (a : FlatTorus d) : MemLp (fun q => F (a + q)) p (haar d) :=
  hF.comp_measurePreserving (measurePreserving_add_left_haar a)

/-- **Parseval's identity**, real functions: the sum of the squares of the cosine and sine
coefficients of a real square integrable function on the flat torus is the integral of its
square. -/
theorem hasSum_sq_cosCoeff_add_sinCoeff {f : FlatTorus d → ℝ} (hf : MemLp f 2 (haar d)) :
    HasSum (fun n : Fin d → ℤ => cosCoeff n f ^ 2 + sinCoeff n f ^ 2)
      (∫ q, f q ^ 2 ∂haar d) := by
  have hf' : MemLp (fun q : FlatTorus d => (f q : ℂ)) 2 (haar d) := hf.ofReal
  have h := hasSum_conj_mFourierCoeff_mul hf' hf'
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
  have hint : ∫ q, (starRingEnd ℂ) ((f q : ℂ)) * (f q : ℂ) ∂haar d =
      ((∫ q, f q ^ 2 ∂haar d : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  simp only [hterm] at h
  rw [hint] at h
  exact Complex.hasSum_ofReal.mp h

/-- On the torus, a continuous bilinear map applied to a continuous function and to a function
of class `Lᵖ` gives a function of class `Lᵖ`. -/
theorem memLp_bilin_of_continuous {V₁ V V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    (B : V₁ →L[ℝ] V →L[ℝ] V₃) {A : FlatTorus d → V₁} (hA : Continuous A)
    {f : FlatTorus d → V} {p : ENNReal} (hf : MemLp f p (haar d)) :
    MemLp (fun q => B (A q) (f q)) p (haar d) := by
  obtain ⟨K, hK⟩ := exists_norm_le_of_continuous hA
  refine MemLp.of_le_mul (c := ‖B‖ * K) hf
    (B.aestronglyMeasurable_comp₂ hA.aestronglyMeasurable hf.1) (ae_of_all _ fun q => ?_)
  calc ‖B (A q) (f q)‖ ≤ ‖B‖ * ‖A q‖ * ‖f q‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * K * ‖f q‖ := by
      gcongr
      exact hK q

end FlatTorus

end Manifold
