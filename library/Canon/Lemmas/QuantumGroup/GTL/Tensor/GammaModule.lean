/-
The twist intertwines the functor on a tensor product with the tensor product of the loop modules.
-/
import Canon.Lemmas.QuantumGroup.GTL.Functor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorShift

/-!
# The functor on a tensor product of modules

At an admissible shift the composite of the twist with the identifications makes `Γ(V ⊗_s W)` the
deformed Drinfeld tensor product of `Γ(V)` and `Γ(W)`.

## Main results

* `QuantumGroup.GTL.RepPair.mul_loopTensorX`
* `QuantumGroup.GTL.IsTensorShift.exists_isDrinfeldTensor_gamma`
-/

noncomputable section

open scoped Pointwise
open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

section Pair

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- The functional of a function with values in the Cartan subalgebra of the pair. -/
theorem RepPair.applyFun_coe (b ε : Bool) (i : I) {G : ℂ → π.cartan}
    (hG : ∀ p ∈ P b i, AnalyticAt ℂ G p) :
    applyFun (π.rep b) (P b) K ε i (fun u => (G u : R)) =
      ∑ p ∈ P b i, ∑ l ∈ range K,
        ((jet G p l : π.cartan) : R) * xPart (π.rep b) (P b) K ε i p l :=
  sum_congr rfl fun p hp => sum_congr rfl fun l _ =>
    congrArg (· * xPart (π.rep b) (P b) K ε i p l) (jet_clm π.coeCLM (hG p hp) l)

/-- **An element that moves past the currents of both slots carries the loop currents of the
tensor product to those of the functor on the tensor product.** -/
theorem RepPair.mul_loopTensorX (hħ : ħ ≠ 0) (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hs : IsGenericShift (P true) (P false) s)
    (hP : ∀ i, Complex.IsNonCongruent (((P true i).image (· + s) ∪ P false i : Finset ℂ) : Set ℂ))
    (hslot : π.IsSlotShift P K s) {J : π.cartan}
    (hJ : ∀ b ε i, ∀ p ∈ P b i, Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K ε i p n) K p J
      fun z => regProd 1 (π.slotMult P K b ε i) (sgn ε • π.log (!b) i 0) (slotDir b * z + s))
    (c : Bool → I → ℂ) (ε : Bool) (i : I) (k : ℤ) :
    (J : R) * π.loopTensorX P K c s ε i k =
      loopX (tensorHom hħ (h true) (h false) π.commute hs)
        (fun i => (P true i).image (· + s) ∪ P false i) K c ε i k * J := by
  have hPb : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ) := fun b i => by
    obtain ⟨h₁, h₂⟩ := isNonCongruent_of_union (hP i)
    cases b
    exacts [h₂, h₁]
  have ha : ∀ (ε : Bool) {p : ℂ}, p ∈ (P true i).image (· + s) ∪ P false i →
      AnalyticAt ℂ (fun u => cycExp (k * u) •
        (π.incl true (gCartan (π.rep true) (P true) K (sgn ε) i (u - s)) *
          π.incl false (gCartan (π.rep false) (P false) K (sgn ε) i u))) p :=
    fun ε p hp => (π.jet_current_tensorHom hħ h hs ε (hP i) k hp 0).1
  have hL : ∀ p ∈ P true i, AnalyticAt ℂ (fun u => cycExp (k * (u + s)) •
      (π.incl true (gCartan (π.rep true) (P true) K (sgn ε) i u) *
        π.incl false (gCartan (π.rep false) (P false) K (sgn ε) i (u + s)))) p := fun p hp => by
    have := (ha ε (mem_union_left _ (mem_image_of_mem (· + s) hp))).comp_of_eq
      (f := fun u => u + s) (by fun_prop) rfl
    simpa only [Function.comp_def, add_sub_cancel_right] using this
  cases ε with
  | true =>
    simp only [sgn, if_true] at hL
    rw [π.intertwine_loopTensorX_true h hPb hslot hJ c i k,
      π.loopX_tensorHom_true hħ h hs c (hP i) k, RepPair.applyFun_coe true true i hL,
      RepPair.applyFun_coe false true i fun q hq => ?_]
    have hxi : AnalyticAt ℂ (fun z => π.xiPair P K true i (z - s)) q :=
      ((π.isRegular_xiPair (h true) i).analytic _
        (fun hp => hs i i _ hp (by rwa [sub_add_cancel]))).comp_of_eq (f := fun z => z - s)
          (by fun_prop) rfl
    refine ((ha true (mem_union_right _ hq)).fun_mul hxi).congr (Eventually.of_forall fun u => ?_)
    simp only [sgn, if_true, smul_mul_assoc, mul_right_comm]
  | false =>
    simp only [sgn, Bool.false_eq_true, if_false] at hL
    rw [π.intertwine_loopTensorX_false h hPb hslot hJ c i k,
      π.loopX_tensorHom_false hħ h hs c (hP i) k, RepPair.applyFun_coe true false i fun p hp => ?_,
      RepPair.applyFun_coe false false i fun q hq => by
        simpa only [sgn, Bool.false_eq_true, if_false] using ha false (mem_union_right _ hq)]
    have hxi : AnalyticAt ℂ (fun z => π.xiPair P K false i (z + s)) p :=
      ((π.isRegular_xiPair (h false) i).analytic _ (hs i i p hp)).comp_of_eq (f := fun z => z + s)
        (by fun_prop) rfl
    refine ((hL p hp).fun_mul hxi).congr (Eventually.of_forall fun u => ?_)
    simp only [smul_mul_assoc]
    congr 1
    ring

end Pair

variable {q : ℂˣ}

/-- An identification with the operators of a deformed Drinfeld tensor product is one. -/
theorem isDrinfeldTensor_of_symm_smul {GV GW T T' : Type*}
    [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
    [IsScalarTower ℂ (QuantumAffine C q) GV]
    [AddCommGroup GW] [Module ℂ GW] [Module (QuantumAffine C q) GW]
    [IsScalarTower ℂ (QuantumAffine C q) GW]
    [AddCommGroup T] [Module ℂ T] [Module (QuantumAffine C q) T]
    [IsScalarTower ℂ (QuantumAffine C q) T]
    [AddCommGroup T'] [Module ℂ T'] [Module (QuantumAffine C q) T']
    [IsScalarTower ℂ (QuantumAffine C q) T']
    {ζ : ℂˣ} {t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T} (ht : QuantumAffine.IsDrinfeldTensor C q ζ t)
    (t' : GV ⊗[ℂ] GW ≃ₗ[ℂ] T') (h : ∀ (a : QuantumAffine C q) x, t'.symm (a • t' x) = t.symm (a • t x)) :
    QuantumAffine.IsDrinfeldTensor C q ζ t' where
  finiteDimensional := ht.finiteDimensional
  cHalf_smul_factors := ht.cHalf_smul_factors
  disjoint_poleSet := ht.disjoint_poleSet
  cHalf_smul u := by
    have := h (QuantumAffine.cHalf C q 1) (t'.symm u)
    rw [ht.cHalf_smul, t.symm_apply_apply, t'.apply_symm_apply] at this
    exact t'.symm.injective this
  phi_apply s i m v w := t'.symm.injective (by
    rw [h, ht.phi_apply, t.symm_apply_apply, t'.symm_apply_apply])
  xPlus_apply i k φ ψ v w := by simpa only [h] using ht.xPlus_apply i k φ ψ v w
  xMinus_apply i k φ ψ v w := by simpa only [h] using ht.xMinus_apply i k φ ψ v w

variable [Fintype I] {l : ℕ} {cT : I → I → LaurentPolynomial ℤ} {σ : Bool} {c : Bool → I → ℂ}
  {V W U : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : Bool → I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- **The twist identifies the tensor product of the loop modules with the functor on the tensor
product.** -/
theorem IsTensorShift.exists_isDrinfeldTensor_gamma [DecidableEq I]
    (hs : IsTensorShift C ħ l cT σ V W P K s) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hcT : C.IsTCartanInverse l cT) (hlħ : (l * ħ : ℂ) ≠ 0)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (he : Yangian.IsDrinfeldTensor C ħ s e) {GV GW GU : ModuleCat.{v} (QuantumAffine C q)}
    {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW} {gU : U ≃ₗ[ℂ] GU}
    (hgV : IsGTLAction (q := q) C ħ c gV) (hgW : IsGTLAction (q := q) C ħ c gW)
    (hgU : IsGTLAction (q := q) C ħ c gU)
    (hd : Disjoint (cycExp s • QuantumAffine.poleSet C q GV) (QuantumAffine.poleSet C q GW)) :
    ∃ t : GV ⊗[ℂ] GW ≃ₗ[ℂ] GU,
      QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s)) t ∧
      ∀ x, t x = gU (e (twistOp C ħ V W l cT σ s ((TensorProduct.congr gV gW).symm x))) := by
  set π := RepPair.ofModules C ħ V W
  set j : π.cartan := π.twistElt l cT σ s
  set M := tensorMatrix V W
  have hħ0 := ne_zero_of_irrational hħ
  have := FiniteDimensional.complete ℂ
    (Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ)
  set Δ := tensorHom hħ0 (hs.bound true) (hs.bound false) π.commute hs.genericShift
  have hΔ := isPoleBound_tensorHom hħ0 (hs.bound true) (hs.bound false) π.commute hs.genericShift
  set π' := (e.conjAlgEquiv ℂ).toAlgHom.comp M.symm.toAlgHom
  have hπ : ∀ y, π' (Δ y) = Algebra.lsmul ℂ ℂ U y := fun y => by
    have e₁ : M.symm.toAlgHom.comp Δ = tensorAction hħ0 hs.bound_left hs.bound_right
        hs.genericShift :=
      (tensorHom_natural hħ0 (hs.bound true) (hs.bound false) π.commute hs.genericShift
        M.symm.toAlgHom).trans (tensorHom_congr hħ0
          (AlgHom.ext fun y => M.symm_apply_apply _) (AlgHom.ext fun y => M.symm_apply_apply _)
          _ _ _ _ _ _ _ _)
    refine LinearMap.ext fun u => ?_
    have := ((isDrinfeldTensor_iff hħ0 hs.bound_left hs.bound_right hs.genericShift e).1 he).2 y
      (e.symm u)
    rw [e.apply_symm_apply] at this
    change _ = y • u
    rw [this, ← e₁]
    rfl
  set L := loopHom hΔ hs.nonCongruent hq hħ hc
  -- the twist as an automorphism of the space
  have hu : IsUnit (M.symm (j : Matrix _ _ ℂ)) :=
    ((hs.isUnit_twistElt hω).map π.cartan.val).map M.symm
  set J : V ⊗[ℂ] W ≃ₗ[ℂ] V ⊗[ℂ] W :=
    LinearMap.GeneralLinearGroup.toLinearEquiv hu.unit
  have hJ : ∀ x, J x = M.symm (j : Matrix _ _ ℂ) x := fun x => rfl
  set D := M.toAlgHom.comp ((J.symm.conjAlgEquiv ℂ).toAlgHom.comp (M.symm.toAlgHom.comp L))
  have key : ∀ a Y, (j : Matrix _ _ ℂ) * Y = L a * (j : Matrix _ _ ℂ) → D a = Y := fun a Y hY => by
    refine M.symm.injective (LinearMap.ext fun x => J.injective ?_)
    have := LinearMap.congr_fun (congrArg M.symm hY) x
    simp only [map_mul, Module.End.mul_apply, ← hJ] at this
    simp [D, this]
  have hD : D (QuantumAffine.cHalf C q 1) = 1 := key _ _ (by
    rw [loopHom_cHalf, one_mul, mul_one])
  have hphi : ∀ (σ : ℤˣ) (i : I) (m : ℕ), D (QuantumAffine.phi C q σ i ((σ : ℤ) * m)) =
      ∑ p ∈ range (m + 1), cycExp s ^ ((σ : ℤ) * p) •
        ((loopPsi (π.rep true) (P true) K (signBool σ) i p : Matrix _ _ ℂ) *
          (loopPsi (π.rep false) (P false) K (signBool σ) i (m - p) : Matrix _ _ ℂ)) := by
    intro τ i m
    have e₁ := π.loopPsi_tensorHom hħ0 hs.bound hs.genericShift (hs.nonCongruent i) (signBool τ) m
    refine key _ _ ?_
    rw [loopHom_phi, ← π.coe_tensorIncl hħ0 hs.bound hs.genericShift, ← π.cartan_commute, e₁]
    refine congrArg _ ?_
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MulMemClass.coe_mul,
      RepPair.coe_incl]
    refine sum_congr rfl fun p _ => ?_
    congr 1
    rw [sgn_signBool, cycExp, cycExp, ← Complex.exp_int_mul]
    push_cast
    ring_nf
  have hx : ∀ (σ : ℤˣ) (i : I) (k : ℤ), D (QuantumAffine.x C q σ i k) =
      π.loopTensorX P K c s (signBool σ) i k := fun τ i k => key _ _ (by
    rw [loopHom_x]
    exact RepPair.mul_loopTensorX hħ0 hs.bound hs.genericShift hs.nonCongruent hs.slotShift
      (hs.moves hcT hlħ hω) c (signBool τ) i k)
  have hper : ∀ i, ∀ p ∈ P true i, p + s ∈ perSet (P false i) := fun i p hp q hq n e =>
    (hs.slotShift true i p hp (-n)).1 (by
      rw [show p + slotDir true * s + ((-n : ℤ) : ℂ) = q by simp [slotDir, e]]
      exact hq)
  have hT := isDrinfeldTensor_loopTensor hħ hs.bound_left hs.bound_right hs.nonCongruent_bound
    hgV hgW hd hper D hD hphi hx
  set t : GV ⊗[ℂ] GW ≃ₗ[ℂ] GU :=
    (TensorProduct.congr gV gW).symm ≪≫ₗ J ≪≫ₗ e ≪≫ₗ gU
  refine ⟨t, isDrinfeldTensor_of_symm_smul hT t fun a x => ?_, fun x => rfl⟩
  rw [twistEquiv_symm_smul]
  have e₁ := eq_loopHom_of_isGTLAction hΔ hs.nonCongruent hq hħ hc hπ hgU a
    (e (J ((TensorProduct.congr gV gW).symm x)))
  simp only [t, LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.symm_symm]
  rw [e₁]
  simp [π', D, L, M]

end QuantumGroup.GTL

end
