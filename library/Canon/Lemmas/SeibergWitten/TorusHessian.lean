/-
The differential of the Seiberg-Witten map on the flat three-torus is orthogonal to the gauge
orbits at the constant configurations.
-/
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock
import Mathlib.MeasureTheory.Function.Holder

/-!
# The slice of the gauge action on the flat three-torus

The linearised Seiberg-Witten operator with gauge fixing has the block form
`T (x, f) = (F x + G f, G^* x)`, where `x = (φ, b)` is a pair of a spinor and a one-form, `F` is
the differential of the Seiberg-Witten map, `G` the infinitesimal gauge action and `G^*` its
formal adjoint.  On the flat three-torus, at the constant configuration with a real spinor `t`
and the base gauge field, the image of `F` is orthogonal to the image of `G`, for pairs and
functions of Sobolev class `L²_1` only: the integral of `⟨T (x, 0), T (0, f')⟩` vanishes.  This
is the weak form of `F ∘ G = 0`, the linearised gauge invariance of the equations at a
configuration with `D_A ψ = 0`.

## Main results

* `Manifold.FlatTorus.integralZero_isWeakFrameDeriv_mul_add`: integration by parts for two
  functions with square integrable weak derivatives.
* `SeibergWitten.integralZero_tripleDot_linearizationSymbol_torusFrame`: the orthogonality.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- **Integration by parts** on the flat torus for two real functions with square integrable
weak derivatives along the `i`-th coordinate field: `∂ᵢ f * g + f * ∂ᵢ g` has integral zero.
Both integrals are sums over the frequencies `n` of `2 π i nᵢ` times products of Fourier
coefficients, with opposite signs. -/
theorem integralZero_isWeakFrameDeriv_mul_add {i : Fin d} {f g fi gi : FlatTorus d → ℝ}
    (hfi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f fi)
    (hgi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i g gi)
    (hf2 : MemLp f 2 (haar d)) (hg2 : MemLp g 2 (haar d))
    (hfi2 : MemLp fi 2 (haar d)) (hgi2 : MemLp gi 2 (haar d)) :
    IntegralZero fun q => fi q * g q + f q * gi q := by
  have cfi := mFourierCoeff_of_isWeakFrameDeriv (hfi.clm_comp Complex.ofRealCLM)
  have cgi := mFourierCoeff_of_isWeakFrameDeriv (hgi.clm_comp Complex.ofRealCLM)
  have p1 := hasSum_conj_mFourierCoeff_mul hfi2.ofReal hg2.ofReal
  have p2 := hasSum_conj_mFourierCoeff_mul hf2.ofReal hgi2.ofReal
  have hterm : (fun n : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (fi q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (g q : ℂ)) n) =
      fun n : Fin d → ℤ =>
      -(conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gi q : ℂ)) n) := by
    funext n
    have e1 := cfi n
    have e2 := cgi n
    simp only [Complex.ofRealCLM_apply] at e1 e2
    rw [e1, e2]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have p1' : HasSum (fun n : Fin d → ℤ =>
      -(conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gi q : ℂ)) n))
      (∫ q, conj (fi q : ℂ) * (g q : ℂ) ∂haar d) := by
    rw [← hterm]
    exact p1
  have p2' : HasSum (fun n : Fin d → ℤ =>
      -(conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (f q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gi q : ℂ)) n))
      (-∫ q, conj (f q : ℂ) * (gi q : ℂ) ∂haar d) := p2.neg
  have huniq := p1'.unique p2'
  simp only [Complex.conj_ofReal] at huniq
  have h1 : ∫ q, (fi q : ℂ) * (g q : ℂ) ∂haar d = ((∫ q, fi q * g q ∂haar d : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact integral_ofReal
  have h2 : ∫ q, (f q : ℂ) * (gi q : ℂ) ∂haar d = ((∫ q, f q * gi q ∂haar d : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact integral_ofReal
  rw [h1, h2] at huniq
  have h3 : ∫ q, fi q * g q ∂haar d = -∫ q, f q * gi q ∂haar d := by exact_mod_cast huniq
  have i1 : Integrable (fun q => fi q * g q) (haar d) := hfi2.integrable_mul hg2
  have i2 : Integrable (fun q => f q * gi q) (haar d) := hf2.integrable_mul hgi2
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, h3, neg_add_cancel]

/-- The products `∂ᵢ f * ∂ⱼ g - ∂ⱼ f * ∂ᵢ g` of square integrable weak derivatives have integral
zero on the flat torus: weak derivatives commute. -/
theorem integralZero_isWeakFrameDeriv_mul_sub {i j : Fin d} {f g fi fj gi gj : FlatTorus d → ℝ}
    (hfi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f fi)
    (hfj : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f fj)
    (hgi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i g gi)
    (hgj : IsWeakFrameDeriv isLocalFrameOn_torusFrame j g gj)
    (hfi2 : MemLp fi 2 (haar d)) (hfj2 : MemLp fj 2 (haar d))
    (hgi2 : MemLp gi 2 (haar d)) (hgj2 : MemLp gj 2 (haar d)) :
    IntegralZero fun q => fi q * gj q - fj q * gi q := by
  have i1 : Integrable (fun q => fi q * gj q) (haar d) := hfi2.integrable_mul hgj2
  have i2 : Integrable (fun q => fj q * gi q) (haar d) := hfj2.integrable_mul hgi2
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2,
    integral_isWeakFrameDeriv_mul_comm hfi hfj hgi hgj hfi2 hfj2 hgi2 hgj2, sub_self]

end FlatTorus

end Manifold

namespace SeibergWitten

open Manifold.FlatTorus

/-- For square integrable triples the Euclidean scalar product is integrable. -/
theorem integrable_tripleDot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v w : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun x => tripleDot (v x) (w x)) μ := by
  have h := tripleDotCLM.memLp_of_bilin 1 hv hw
  simp only [tripleDotCLM_apply] at h
  exact memLp_one_iff_integrable.1 h

section Jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (J : ↥(frameSobolevJets V (isLocalFrameOn_torusFrame (d := 3)))) (L : V →L[ℝ] W)

/-- A continuous linear function of the value of an element of `L²_1` of the flat three-torus
has the same function of the derivative components as weak derivatives. -/
theorem frameSobolevJets_torusFrame_clm_isWeakFrameDeriv [CompleteSpace W] (i : Fin 3) :
    IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (fun q => L (J.1 q).1)
      (fun q => L ((J.1 q).2 i)) :=
  (J.2 i).clm_comp L

/-- A continuous linear function of the value of an element of `L²_1` of the flat three-torus
is square integrable. -/
theorem frameSobolevJets_torusFrame_clm_memLp : MemLp (fun q => L (J.1 q).1) 2 (haar 3) := by
  have h1 : MemLp (fun q => J.1 q) 2 (frameVolume (torusFrame (d := 3))) := Lp.memLp J.1
  exact (L.comp_memLp' h1.fst).mono_measure frameVolume_torusFrame_eq_haar.ge

/-- A continuous linear function of a derivative component of an element of `L²_1` of the flat
three-torus is square integrable. -/
theorem frameSobolevJets_torusFrame_clm_memLp_deriv (i : Fin 3) :
    MemLp (fun q => L ((J.1 q).2 i)) 2 (haar 3) := by
  have h1 : MemLp (fun q => J.1 q) 2 (frameVolume (torusFrame (d := 3))) := Lp.memLp J.1
  exact (L.comp_memLp' ((memLp_pi_iff.mp h1.snd) i)).mono_measure
    frameVolume_torusFrame_eq_haar.ge

/-- If a continuous linear function of the value of an element of `L²_1` of the flat
three-torus vanishes almost everywhere, so does the same function of every derivative
component: weak derivatives are unique. -/
theorem frameSobolevJets_torusFrame_clm_deriv_ae_eq_zero [CompleteSpace W]
    (h : ∀ᵐ q ∂haar 3, L (J.1 q).1 = 0) (i : Fin 3) : ∀ᵐ q ∂haar 3, L ((J.1 q).2 i) = 0 := by
  rw [← frameVolume_torusFrame_eq_haar] at h ⊢
  have h1 := frameSobolevJets_torusFrame_clm_isWeakFrameDeriv J L i
  have h0 : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (fun q => L (J.1 q).1)
      (fun _ => (0 : W)) := by
    refine (isWeakFrameDeriv_zero (isLocalFrameOn_torusFrame (d := 3)) i).congr ?_
      (Filter.EventuallyEq.refl _ _)
    filter_upwards [h] with q hq
    exact hq.symm
  exact h1.ae_eq h0

end Jets

/-- The pointwise form of the orthogonality on the flat three-torus, at the constant
configuration with the real spinor `t` and the base gauge field: for a jet `p` of a pair
`(φ, b)` and a jet `p'` of a function `f'`, the scalar product of the values of the operator is
`t` times derivatives of products of `f'` with components of `φ`, minus twice the scalar product
of the curl of `b` with the gradient of `f'`. -/
theorem tripleDot_linearizationSymbol_torusFrame_slice (t : ℝ) (q : FlatTorus 3)
    (p p' : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    (h1 : p.1.2.2 = 0) (h2 : ∀ i, (p.2 i).2.2 = 0)
    (h3 : p'.1.1 = 0) (h4 : p'.1.2.1 = 0) (h5 : ∀ i, (p'.2 i).1 = 0)
    (h6 : ∀ i, (p'.2 i).2.1 = 0) :
    tripleDot
      (linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 p)
      (linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 p') =
    t * ((p.2 0).1.imJ * p'.1.2.2 + p.1.1.imJ * (p'.2 0).2.2)
    - t * ((p.2 1).1.imI * p'.1.2.2 + p.1.1.imI * (p'.2 1).2.2)
    + t * ((p.2 2).1.re * p'.1.2.2 + p.1.1.re * (p'.2 2).2.2)
    - 2 * (((p.2 1).2.1 2 * (p'.2 0).2.2 - (p.2 0).2.1 2 * (p'.2 1).2.2)
         + ((p.2 2).2.1 0 * (p'.2 1).2.2 - (p.2 1).2.1 0 * (p'.2 2).2.2)
         + ((p.2 0).2.1 1 * (p'.2 2).2.2 - (p.2 2).2.1 1 * (p'.2 0).2.2)) := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [linearizationSymbol_torusFrame, linearizationSymbol_torusFrame]
  simp only [tripleDot, h1, h2, h3, h4, h5, h6, Fin.sum_univ_three, h01, h02, h11, h12, h21, h22]
  simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The component `p` of the spinor of a triple, as a continuous linear map. -/
def tripleSpinorCoord (p : Fin 4) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ :=
  (quaternionCoord p).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))

/-- The component `j` of the one-form of a triple, as a continuous linear map. -/
def tripleFormCoord (j : Fin 3) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))

/-- The function of a triple, as a continuous linear map. -/
def tripleFunctionCoord : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))

/-- **The differential of the equations is orthogonal to the gauge orbit**, on the flat
three-torus at the constant configuration with the real spinor `t` and the base gauge field,
for classes of Sobolev class `L²_1`.  Let `J` be an element of `L²_1` with vanishing function,
a pair `x = (φ, b)`, and `J'` one with vanishing spinor and one-form, a function `f'`.  Then the
scalar product of the values `T (x, 0)` and `T (0, f')` of the operator has integral zero: the
image `F x` of the differential of the Seiberg-Witten map is orthogonal to the infinitesimal
gauge action `G f'`. -/
theorem integralZero_tripleDot_linearizationSymbol_torusFrame (t : ℝ)
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3))))
    (hJ : ∀ᵐ q ∂haar 3, (J.1 q).1.2.2 = 0)
    (hJ' : ∀ᵐ q ∂haar 3, (J'.1 q).1.1 = 0 ∧ (J'.1 q).1.2.1 = 0) :
    IntegralZero fun q => tripleDot
      (linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 (J.1 q))
      (linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 (J'.1 q)) := by
  -- the derivative components vanish with the values
  have hJd := frameSobolevJets_torusFrame_clm_deriv_ae_eq_zero J tripleFunctionCoord hJ
  have hJ's := frameSobolevJets_torusFrame_clm_deriv_ae_eq_zero J'
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) (hJ'.mono fun q hq => hq.1)
  have hJ'b := frameSobolevJets_torusFrame_clm_deriv_ae_eq_zero J'
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) (hJ'.mono fun q hq => hq.2)
  -- weak derivatives and square integrability of the components
  have wφ := fun (p : Fin 4) (i : Fin 3) =>
    frameSobolevJets_torusFrame_clm_isWeakFrameDeriv J (tripleSpinorCoord p) i
  have mφ := fun (p : Fin 4) => frameSobolevJets_torusFrame_clm_memLp J (tripleSpinorCoord p)
  have dφ := fun (p : Fin 4) (i : Fin 3) =>
    frameSobolevJets_torusFrame_clm_memLp_deriv J (tripleSpinorCoord p) i
  have wb := fun (j i : Fin 3) =>
    frameSobolevJets_torusFrame_clm_isWeakFrameDeriv J (tripleFormCoord j) i
  have db := fun (j i : Fin 3) =>
    frameSobolevJets_torusFrame_clm_memLp_deriv J (tripleFormCoord j) i
  have wf := fun (i : Fin 3) =>
    frameSobolevJets_torusFrame_clm_isWeakFrameDeriv J' tripleFunctionCoord i
  have mf := frameSobolevJets_torusFrame_clm_memLp J' tripleFunctionCoord
  have df := fun (i : Fin 3) => frameSobolevJets_torusFrame_clm_memLp_deriv J' tripleFunctionCoord i
  -- the pieces of integral zero
  have A0 := integralZero_isWeakFrameDeriv_mul_add (wφ 2 0) (wf 0) (mφ 2) mf (dφ 2 0) (df 0)
  have A1 := integralZero_isWeakFrameDeriv_mul_add (wφ 1 1) (wf 1) (mφ 1) mf (dφ 1 1) (df 1)
  have A2 := integralZero_isWeakFrameDeriv_mul_add (wφ 0 2) (wf 2) (mφ 0) mf (dφ 0 2) (df 2)
  have C2 := integralZero_isWeakFrameDeriv_mul_sub (wb 2 1) (wb 2 0) (wf 1) (wf 0) (db 2 1)
    (db 2 0) (df 1) (df 0)
  have C0 := integralZero_isWeakFrameDeriv_mul_sub (wb 0 2) (wb 0 1) (wf 2) (wf 1) (db 0 2)
    (db 0 1) (df 2) (df 1)
  have C1 := integralZero_isWeakFrameDeriv_mul_sub (wb 1 0) (wb 1 2) (wf 0) (wf 2) (db 1 0)
    (db 1 2) (df 0) (df 2)
  have key := (((A0.const_mul t).sub (A1.const_mul t)).add (A2.const_mul t)).sub
    (((C2.add C0).add C1).const_mul 2)
  refine key.congr ?_
  have e1 := ae_all_iff.mpr hJd
  have e2 := ae_all_iff.mpr hJ's
  have e3 := ae_all_iff.mpr hJ'b
  filter_upwards [hJ, hJ', e1, e2, e3] with q h1 h34 h2 h5 h6
  rw [tripleDot_linearizationSymbol_torusFrame_slice t q (J.1 q) (J'.1 q) h1 h2 h34.1 h34.2 h5 h6]
  rfl

end SeibergWitten
