/-
The matrix of a handle with the loop `b` on the left.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Moment
import Canon.Lemmas.StatementNotions.SmallHopf.Drag

/-!
# The matrix of a handle with the loop `b` on the left

The factor `θ⁻² B A⁻¹ B⁻¹ A` of a handle in the boundary matrix has the loop `b` on both sides of
the inverse of `a`.  Let `B = ∑ β ⊗ b` be the matrix of `b` on `V* ⊗ V` and `A⁻¹ = ∑ y ⊗ α` that of
the inverse of `a` on `V`.  Then the factor is `(∑ drag β y ⊗ b α) A`.

* `StatementNotions.SmallHopf.handleMatrix_eq`: the formula.
-/

open TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model (dualObj)
open ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.SmallHopf

/-- A bilinear map that is a linear image of products, on matrices with entries in an algebra. -/
theorem map_lift_tensorTensorTensorComm {k E F N B : Type*} [CommRing k] [Ring E] [Algebra k E]
    [Ring F] [Algebra k F] [Ring N] [Algebra k N] [Ring B] [Algebra k B] (e : E →ₐ[k] N)
    (f : F →ₐ[k] N) (r : N) (c : N →ₗ[k] F) (u : F) {d : E →ₗ[k] F →ₗ[k] F}
    (hd : ∀ x y, d x y = c (e x * f y * r) * u) (x : E ⊗[k] B) (y : F ⊗[k] B) :
    TensorProduct.map (TensorProduct.lift d) (LinearMap.mul' k B)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (x ⊗ₜ[k] y)) =
      c.rTensor B (Algebra.TensorProduct.map e (AlgHom.id k B) x *
        Algebra.TensorProduct.map f (AlgHom.id k B) y * r ⊗ₜ[k] 1) * u ⊗ₜ[k] 1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b' => simp [hd, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, add_mul, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

-- the ring structures of the matrices agree only after unfolding that of the moduli algebra
set_option backward.isDefEq.respectTransparency false in
/-- **The matrix of a handle** with the loop `b` on the left. -/
theorem handleMatrix_eq (hθ : IsDoubleBraidingTwist D) (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    handleMatrix D g i V =
      TensorProduct.map (TensorProduct.lift (drag D V)) (LinearMap.mul' ℂ (moduliAlgebra D g))
        (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _
          (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V) ⊗ₜ[ℂ]
            loopMatrix D g (.aInv i) V)) * loopMatrix D g (.a i) V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let W := dualObj V
  let u := QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V W)
  let u' := Ring.inverse u
  refine congrArg (· * loopMatrix D g (.a i) V) (Eq.trans ?_ (map_lift_tensorTensorTensorComm
    ((TensorProduct.comm ℂ W.obj.V V.obj.V).conjAlgEquiv ℂ).toAlgHom
    (Module.End.rTensorAlgHom ℂ V.obj.V W.obj.V) (rMatrix D V W)
    (QuantumDModule.coevContract ℂ V.obj.V) u' (fun _ _ => rfl) _ _).symm)
  let A' := loopMatrix D g (.aInv i) V
  let B := loopMatrix D g (.b i) V
  let B' := loopMatrix D g (.bInv i) V
  let t := twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)
  let r := rUnit (g := g) D V W
  let o := rOpUnit (g := g) D V W
  let X : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
    loopMatrix D g (.b i) (ModuliGenerators.tensorObj V W)
  let Y := r.val * rightFactor V.obj.V (loopMatrix D g (.b i) W)
  let Z := exchangeFactors D V W (loopMatrix D g (.b i) (ModuliGenerators.tensorObj W V))
  let K : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g →ₗ[ℂ]
      Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g :=
    (QuantumDModule.coevContract ℂ V.obj.V).rTensor (moduliAlgebra D g)
  have hK (a : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) (N) :
      a * K N = K (leftFactor W.obj.V a * N) :=
    (QuantumDModule.coevContract_rTensor_firstLeg_mul a N).symm
  have hB' : B' = K Y * u' ⊗ₜ[ℂ] 1 := by
    have h : u * u' = 1 := Ring.mul_inverse_cancel _ (isUnit_coevContract_rMatrix D V)
    have h1 : K Y = B' * u ⊗ₜ[ℂ] 1 := coevContract_rMatrix_mul ⟨i, .inr rfl⟩ V
    rw [h1, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, h,
      ← Algebra.TensorProduct.one_def, mul_one]
  have ht : K (Y * o.val * r.val) = t * K Y :=
    coevContract_mul_double hθ V Y (commute_twist_pushed i V)
  have hc : Commute t (B * A') :=
    (commute_twist_loopMatrix (.b i) V).mul_right (commute_twist_loopMatrix (.aInv i) V)
  have hA : leftFactor W.obj.V A' * (Y * o.val) = Y * r⁻¹.val * leftFactor W.obj.V A' :=
    (SemiconjBy.units_inv_symm_left (a := loopUnit D V W (.a i)) (handle_semiconjBy D V W i).2).eq
  have hB : leftFactor W.obj.V B * Y = r.val * X :=
    leftFactor_mul_rMatrix_mul ⟨i, .inr rfl⟩ V W
  have hX : r.val * X = Z * r.val := by
    obtain ⟨c, hc⟩ := exists_braiding D V W
    have h := intertwines_loopMatrix (D := D) (g := g) (.b i) c
    rw [hc] at h
    exact tmul_mul_eq_conj_mul (TensorProduct.comm ℂ V.obj.V W.obj.V) _ _ _ h
  calc t * B * A' * B' = B * (A' * K (Y * o.val * r.val)) * u' ⊗ₜ[ℂ] 1 := by
        rw [mul_assoc t, hc.eq, hB', ht]
        simp only [mul_assoc]
    _ = K (Z * leftFactor W.obj.V A' * r.val) * u' ⊗ₜ[ℂ] 1 := by
        rw [hK, hK, ← mul_assoc (leftFactor W.obj.V A'), hA, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          hB, hX, Units.mul_inv_cancel_right]

end StatementNotions.SmallHopf

end
