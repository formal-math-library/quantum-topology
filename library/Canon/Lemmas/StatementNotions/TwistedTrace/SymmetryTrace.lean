/-
The trace of a symmetry of the algebra of a loop over a point.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.FibreMaps
import Canon.Lemmas.StatementNotions.TwistedTrace.Quotient
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusScale
import Canon.Lemmas.StatementNotions.TwistedTrace.TraceSquare

/-!
# The trace of a symmetry of the algebra of a loop over a point

The small quantum group acts on the algebra `C` of a loop over a point through the matrices of the
loop, and two commuting copies of the loop differ by an element of it.  So `C ⊗ C` is the space of
linear maps of the small quantum group to `C`, and the trace of a symmetry of `C` by the torus is
zero or the trace of the same symmetry of the small quantum group.

## Main results

* `StatementNotions.TwistedTrace.IsFibre.exists_rightMul`: the action.
* `StatementNotions.TwistedTrace.IsFibre.trace_sq_eq`: the trace.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.TorusMomentMap (entriesOf_lTensor)
open ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Algebra

variable {k E C : Type*} [Field k] [Ring E] [Algebra k E] [Ring C] [Algebra k C]

/-- A linear map of the entries, on a matrix between two constant ones. -/
private theorem lTensor_tmul_mul_mul_tmul (f : C →ₗ[k] C) (u v : E) (x : E ⊗[k] C) :
    f.lTensor E ((u ⊗ₜ[k] 1) * x * (v ⊗ₜ[k] 1)) = (u ⊗ₜ[k] 1) * f.lTensor E x * (v ⊗ₜ[k] 1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e c => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

private theorem map_includeLeft_mul_tmul (x : E ⊗[k] C) (u : E) (a b : C) :
    Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft x *
        (u ⊗ₜ[k] (a ⊗ₜ[k] b)) =
      ((TensorProduct.mk k C C).flip b ∘ₗ LinearMap.mulRight k a).lTensor E
        (x * (u ⊗ₜ[k] 1)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e c => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

private theorem lTensor_includeLeft_mul_includeRight (f : C →ₗ[k] C) (x y : E ⊗[k] C) :
    (LinearMap.mul' k C ∘ₗ f.lTensor C).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft x *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight y) =
      x * f.lTensor E y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e c =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul e' c' => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- An element of a triple product is a sum of pure tensors. -/
private theorem exists_sum_tmul_tmul {H : Type*} [AddCommGroup H] [Module k H]
    (n : H ⊗[k] (C ⊗[k] C)) :
    ∃ (s : Finset ((_ : H × C ⊗[k] C) × C × C)) (e : (_ : H × C ⊗[k] C) × C × C → H)
      (a b : (_ : H × C ⊗[k] C) × C × C → C), n = ∑ i ∈ s, e i ⊗ₜ[k] (a i ⊗ₜ[k] b i) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset n
  choose T hT using fun z : C ⊗[k] C => TensorProduct.exists_finset z
  refine ⟨S.sigma fun p => T p.2, fun i => i.1.1, fun i => i.2.1, fun i => i.2.2, ?_⟩
  rw [Finset.sum_sigma, hS]
  exact Finset.sum_congr rfl fun p _ => (congrArg (p.1 ⊗ₜ[k] ·) (hT p.2)).trans (tmul_sum _ _ _)

end Algebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

namespace IsFibre

variable (hX : IsFibre D π X)

include hX

/-- Linear maps that agree on the matrices of the loop are equal. -/
theorem linearMap_ext {B : Type*} [AddCommGroup B] [Module ℂ B] {f f' : C →ₗ[ℂ] B}
    (h : ∀ V, f.lTensor (Module.End ℂ V.obj.V) (X V) = f'.lTensor _ (X V)) : f = f' := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ V, LinearMap.range (entriesOf (X V)) := hX.iSup_range ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem V x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    rw [← entriesOf_lTensor, h, entriesOf_lTensor]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- **The small quantum group acts on the fibre** through the matrices of the loop. -/
theorem exists_rightMul : ∃ r : SmallHopf G q →ₗ[ℂ] Module.End ℂ C, ∀ h V,
    (r h).lTensor _ (X V) = X V * (rep V h ⊗ₜ[ℂ] 1) := by
  choose r hr using fun h => hX.exists_linearMap (hX.isPointLinear.mul_rep hq.1 1 h)
  simp only [map_one, ← Algebra.TensorProduct.one_def, one_mul] at hr
  exact ⟨{  toFun := r
            map_add' := fun a b => hX.linearMap_ext fun V => by
              rw [hr, LinearMap.lTensor_add, LinearMap.add_apply, hr, hr, map_add, add_tmul,
                mul_add]
            map_smul' := fun t a => hX.linearMap_ext fun V => by
              rw [hr, RingHom.id_apply, LinearMap.lTensor_smul, LinearMap.smul_apply, hr, map_smul,
                ← smul_tmul', mul_smul_comm] }, hr⟩

/-- **The trace of a symmetry** is zero or the trace on the small quantum group. -/
theorem trace_sq_eq [FiniteDimensional ℂ C] {c : Multiplicative Λ →* ℂˣ} {Θ : C →ₐ[ℂ] C}
    (hΘ : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ (X V) =
      (torusScale c V ⊗ₜ[ℂ] 1) * X V * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1))
    {φ : SmallHopf G q →ₐ[ℂ] SmallHopf G q}
    (hφ : ∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
      rep V (φ h) * torusScale c V = torusScale c V * rep V h) :
    LinearMap.trace ℂ C Θ.toLinearMap ^ 2 =
      LinearMap.trace ℂ C Θ.toLinearMap * LinearMap.trace ℂ _ φ.toLinearMap := by
  obtain ⟨r, hr⟩ := hX.exists_rightMul
  obtain ⟨n, hn⟩ := hX.exists_quotient
  obtain ⟨s, e, a, b, rfl⟩ := exists_sum_tmul_tmul n
  refine StatementNotions.TwistedTrace.trace_sq_eq r s e a b (fun d => ?_) (fun h => ?_) Θ
    φ.toLinearMap fun h d => ?_
  · -- the quotient carries the first copy of the loop to the second one
    let f : C →ₗ[ℂ] C ⊗[ℂ] C :=
      ∑ i ∈ s, ((TensorProduct.mk ℂ C C).flip (b i) ∘ₗ LinearMap.mulRight ℂ (a i)) ∘ₗ r (e i)
    have hf : f = TensorProduct.mk ℂ C C 1 := hX.linearMap_ext fun V => by
      refine Eq.trans ?_ (hn V)
      change LinearMap.lTensorHom _ f (X V) = _
      rw [map_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (LinearMap.lTensor_comp_apply _ _ _ _).trans
        ((congrArg _ (hr (e i) V)).trans (map_includeLeft_mul_tmul (X V) _ (a i) (b i)).symm)
    simpa [f] using LinearMap.congr_fun hf d
  · -- it is the inverse of the first copy times the second one
    obtain ⟨P, hP⟩ := exists_injective_rep hq.1
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := C) (rep P).toLinearMap hP ?_
    obtain ⟨u, hu⟩ := hX.isLoopFamily.isUnit (isRMatrixFamily_rFamily D) P
    have h1 : Algebra.TensorProduct.map (rep P) (AlgHom.id ℂ (C ⊗[ℂ] C))
        (∑ i ∈ s, e i ⊗ₜ[ℂ] (a i ⊗ₜ[ℂ] b i)) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft u⁻¹.val *
          Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight (X P) := by
      rw [← hn, ← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
    have h2 := congrArg ((LinearMap.mul' ℂ C ∘ₗ (r h).lTensor C).lTensor _) h1
    rw [lTensor_includeLeft_mul_includeRight, hr, ← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
    refine Eq.trans ?_ h2
    simp only [map_sum]
    rfl
  · -- the symmetry respects the action
    refine LinearMap.congr_fun (f := r h ∘ₗ Θ.toLinearMap) (g := Θ.toLinearMap ∘ₗ r (φ h))
      (hX.linearMap_ext fun V => ?_) d
    have h1 : torusScale c V * torusScale c⁻¹ V = 1 :=
      (torusScale_mul c c⁻¹ V).symm.trans
        ((congrArg (torusScale · V) (mul_inv_cancel c)).trans (torusScale_one V))
    have h2 : torusScale c⁻¹ V * torusScale c V = 1 :=
      (torusScale_mul c⁻¹ c V).symm.trans
        ((congrArg (torusScale · V) (inv_mul_cancel c)).trans (torusScale_one V))
    have h3 : torusScale c⁻¹ V * rep V (φ h) = rep V h * torusScale c⁻¹ V :=
      SemiconjBy.units_inv_symm_left (a := ⟨torusScale c V, torusScale c⁻¹ V, h1, h2⟩)
        (hφ V h).symm
    have h4 : Θ.toLinearMap.lTensor (Module.End ℂ V.obj.V) (X V) = _ := hΘ V
    have h5 : Θ.toLinearMap.lTensor _ (X V * (rep V (φ h) ⊗ₜ[ℂ] 1)) =
        (torusScale c V ⊗ₜ[ℂ] 1) * X V * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1) * (rep V (φ h) ⊗ₜ[ℂ] 1) := by
      refine (map_mul (Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ) _ _).trans ?_
      rw [hΘ, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    rw [LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply, hr, h4, h5,
      lTensor_tmul_mul_mul_tmul, hr]
    simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h3, mul_one]

end IsFibre

end StatementNotions.TwistedTrace

end
