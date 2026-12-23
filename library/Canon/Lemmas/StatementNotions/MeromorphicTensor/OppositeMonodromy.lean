/-
The monodromy of the abelian difference equation of the opposite sign.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrixSwap
import Canon.Lemmas.StatementNotions.MeromorphicTensor.WindowMonodromy

/-!
# The monodromy of the opposite sign

The R-matrices of opposite signs satisfy `R^σ_{VW}(s) R^{-σ}_{WV}(-s)_{21} = 1`, as their factors
do.  So the symmetric windows of `R^{-ε}` tend to the inverse of the exchanged R-matrix of the loop
algebra at `exp (-2πis)`.

## Main results

* `StatementNotions.MeromorphicTensor.eventually_rMatrixOp_mul_comm`
* `StatementNotions.MeromorphicTensor.eventually_tendsto_prod_rMatrixOp_not_loop`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u v w

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- The R-matrix of a pair is inverted by that of the exchanged pair of the opposite sign at the
negated point. -/
theorem eventually_rMatrix_mul_swap {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ}
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hc : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hω' : ∀ t : ℝ, t ≤ 0 → stepShift ħ l (!σ) ≠ t) :
    ∀ᶠ s in codiscrete ℂ,
      π.rMatrix l c σ s * π.swapHom (π.swap.rMatrix l c (!σ) (-s)) = 1 := by
  obtain ⟨F₁, F, G, hF, hF₁, hF₁', hinv⟩ := RepPair.exists_isStep_swap h hc σ
  filter_upwards [stepSet_mem_codiscrete hω F,
    tendsto_neg_codiscrete (stepSet_mem_codiscrete hω' F₁),
    tendsto_neg_codiscrete (stepSet_mem_codiscrete hω' G)] with s hs hs₁ hsG
  have h₁ := hF.tendsto_stepSolution hω hs
  have h₂ := ((RepPair.continuous_algHom (π := π.swap) π.swapHom).tendsto _).comp
    (hF₁.tendsto_stepSolution hω' hs₁)
  refine tendsto_nhds_unique (h₁.mul h₂) ?_
  refine tendsto_const_nhds.congr fun N => ?_
  simp only [Function.comp_apply, map_prod, ← prod_mul_distrib]
  refine (prod_eq_one fun n _ => ?_).symm
  have e := hinv _ (hsG n)
  rw [mul_comm]
  convert e using 3
  rw [stepShift_not]
  ring

section Modules

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- The R-matrices of opposite signs satisfy the unitarity constraint. -/
theorem eventually_rMatrixOp_mul_comm (hc : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hω' : ∀ t : ℝ, t ≤ 0 → stepShift ħ l (!σ) ≠ t) :
    ∀ᶠ s in codiscrete ℂ, rMatrixOp C ħ V W l c σ s *
      (TensorProduct.comm ℂ W V).conjAlgEquiv ℂ (rMatrixOp C ħ W V l c (!σ) (-s)) = 1 := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨P', K', h'⟩ := RepPair.exists_isPoleBound_ofModules C ħ W V
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h' (!σ)
  set φ := ((tensorMatrix W V).symm.trans
    (((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).trans (tensorMatrix V W))).toAlgHom
  have hφ : ∀ b, φ.comp ((RepPair.ofModules C ħ W V).rep b) =
      (RepPair.ofModules C ħ V W).swap.rep b := fun b => AlgHom.ext fun y => by
    refine (tensorMatrix V W).symm.injective (TensorProduct.ext' fun x z => ?_)
    cases b <;> simp [φ, RepPair.swap, RepPair.ofModules, TensorProduct.liftAux_tmul]
  filter_upwards [eventually_rMatrix_mul_swap h hc hω hω',
    tendsto_neg_codiscrete (stepSet_mem_codiscrete hω' F)] with s hs hs'
  have e := congrArg (fun a : (RepPair.ofModules C ħ V W).cartan =>
    (tensorMatrix V W).symm (a : Matrix _ _ ℂ)) hs
  simp only [Subalgebra.coe_mul, Subalgebra.coe_one, map_mul, map_one, RepPair.coe_swapHom] at e
  rw [RepPair.rMatrix_map (π' := (RepPair.ofModules C ħ V W).swap) h' φ hφ hω' hF hs'] at e
  simpa [φ, rMatrixOp] using e

variable {q : ℂˣ} {GV : Type*} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
  [IsScalarTower ℂ (QuantumAffine C q) GV]
  {GW : Type*} [AddCommGroup GW] [Module ℂ GW] [Module (QuantumAffine C q) GW]
  [IsScalarTower ℂ (QuantumAffine C q) GW]
  {P : Bool → I → Finset ℂ} {K : ℕ} {g : Bool → I → ℂ} {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW}
  (hħ : ∀ r : ℚ, ħ ≠ r)
  (hbV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) (P true) K)
  (hbW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] Module.End ℂ W) (P false) K)
  (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ))
  (hgV : IsGTLAction (q := q) C ħ g gV) (hgW : IsGTLAction (q := q) C ħ g gW)

include hħ hbV hbW hP hgV hgW

/-- **The monodromy of the difference equation of the sign `-ε`**: its windows composed with the
exchanged R-matrix of the loop algebra at the inverse point tend to the identity. -/
theorem eventually_tendsto_prod_rMatrixOp_not_loop (hc : C.IsTCartanInverse l c)
    (hω : 0 < (stepShift ħ l σ).im) {RU : ℂ → Module.End ℂ (GW ⊗[ℂ] GV)}
    (hRU : QuantumAffine.IsCommutativeRMatrix (V := GW) (W := GV) C q ħ l c RU) :
    ∀ᶠ s in codiscrete ℂ, ∀ (x : V ⊗[ℂ] W) (φ : Module.Dual ℂ (V ⊗[ℂ] W)), Tendsto
      (fun N : ℕ => φ (((List.range (2 * N + 1)).map fun k : ℕ =>
        rMatrixOp C ħ V W l c (!σ) (s + N - k)).prod
          (TensorProduct.comm ℂ W V ((TensorProduct.congr gW gV).symm
            (RU (cycExp (-s)) (TensorProduct.congr gW gV (TensorProduct.comm ℂ V W x)))))))
      atTop (𝓝 (φ x)) := by
  have hω₁ : (stepShift ħ l (!σ)).im ≠ 0 := by simpa [stepShift_not] using hω.ne'
  obtain ⟨R₀, hR₀, hs₀⟩ := exists_loopRMatrix (P := fun b => P (!b)) hħ hbW hbV
    (fun b => hP (!b)) hgW hgV hc hω
  have hWV := eventually_comm_rMatrixOp_eq_loop (P := fun b => P (!b)) hħ hbW hbV
    (fun b => hP (!b)) hgW hgV hc hω hRU
  filter_upwards [eventually_tendsto_prod_rMatrixOp (C := C) (V := V) (W := W) hc hω₁,
    eventually_comm_rMatrixOp_twistOp (C := C) (V := V) (W := W) (c := c) hω₁,
    tendsto_neg_codiscrete.eventually hWV,
    eventually_rMatrixOp_mul_comm (C := C) (V := V) (W := W) hc (ne_ofReal_of_im_ne_zero hω₁)
      (ne_ofReal_of_im_ne_zero (by rw [Bool.not_not]; exact hω.ne')),
    tendsto_neg_codiscrete.eventually (eventually_isUnit_twistOp (C := C) (V := W) (W := V)
      (c := c) (ne_ofReal_of_im_ne_zero hω.ne'))] with s hlim hVW hWV' huni hunit x φ
  set T := TensorProduct.comm ℂ W V ((TensorProduct.congr gW gV).symm
    (RU (cycExp (-s)) (TensorProduct.congr gW gV (TensorProduct.comm ℂ V W x)))) with hT
  suffices windowOp C ħ V W l c (!σ) s T = x by simpa only [this] using hlim T φ
  have h₁ := hVW T
  have h₂ := hWV' (TensorProduct.comm ℂ V W x)
  rw [Bool.not_not] at h₁ huni
  rw [neg_neg] at h₂
  have hinj := ((Module.End.isUnit_iff _).1 hunit).1
  refine (TensorProduct.comm ℂ V W).injective (hinj ?_)
  rw [← h₁]
  have h₃ := congrArg (TensorProduct.comm ℂ V W) (LinearMap.congr_fun huni
    (TensorProduct.comm ℂ W V (twistOp C ħ W V l c σ (-s) (TensorProduct.comm ℂ V W x))))
  have h₄ : twistOp C ħ V W l c (!σ) s T =
      TensorProduct.comm ℂ W V (rMatrixOp C ħ W V l c σ (-s)
        (twistOp C ħ W V l c σ (-s) (TensorProduct.comm ℂ V W x))) := by
    rw [h₂, hT]
  rw [h₄]
  simpa [LinearEquiv.conjAlgEquiv_apply] using h₃

end Modules

end StatementNotions.MeromorphicTensor

end
