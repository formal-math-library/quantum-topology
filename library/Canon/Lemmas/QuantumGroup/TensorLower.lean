/-
The lowering operators on a tensor product of integrable modules: the relations of `f`.
-/
import Canon.QuantumGroup.TensorLower
import Canon.Lemmas.QuantumGroup.CoproductAction
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.Crystal.Loop.TensorModule

/-!
# The operators `F_i` of a tensor product satisfy the relations of `f`

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the operators `F_i` on the first `r` factors
(`QuantumGroup.IntegrableModule.RootForm.lowerGen C lam r i`), defined through the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, satisfy every relation of the generators `θ_i` of Lusztig's
algebra `f`: the radical of Lusztig's form is sent to zero (`lift_lowerGen_eq_zero`).  So `f`
acts on the tensor product through them.

The operators on one factor (`factorEnd`) are multiplicative, commute for distinct factors, and
are computed on pure tensors.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator on the factor `m` is the tensor product of `g` at `m` with identities. -/
theorem factorEnd_apply (m : Fin l) (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    factorEnd C lam m g =
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) m g) :=
  rfl

/-- On a pure tensor, the operator on the factor `m` changes the component `m`. -/
theorem factorEnd_tprod (m : Fin l) (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) :
    factorEnd C lam m g (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update x m (g (x m))) := by
  rw [factorEnd_apply, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = m
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

/-- The operator on a factor is multiplicative. -/
theorem factorEnd_mul (m : Fin l) (g g' : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    factorEnd C lam m (g * g') = factorEnd C lam m g * factorEnd C lam m g' := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, factorEnd_tprod,
    Function.update_self, Function.update_idem]

/-- The operator on a factor given by the identity is the identity. -/
theorem factorEnd_one (m : Fin l) :
    factorEnd C lam m (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, factorEnd_tprod, Module.End.one_apply,
    Function.update_eq_self]

/-- Operators on distinct factors commute. -/
theorem factorEnd_commute {m m' : Fin l} (h : m ≠ m')
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (g' : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m'))) :
    Commute (factorEnd C lam m g) (factorEnd C lam m' g') := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, factorEnd_tprod,
    Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]

/-- A polynomial in operators on one factor is the operator on that factor given by the
polynomial. -/
theorem lift_factorEnd (m : Fin l) (A : I → Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (P : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => factorEnd C lam m (A i)) P =
      factorEnd C lam m (FreeAlgebra.lift (RatFunc ℚ) A P) := by
  induction P using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => rw [LusztigFree.word_nil, map_one, map_one, factorEnd_one]
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, map_mul, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, ih, factorEnd_mul]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | hsmul c a ha => rw [map_smul, map_smul, ha, map_smul]

/-- The polynomials in the `F_i` of `V(λ)` are the actions of their classes in `f`. -/
theorem lift_opF (n : I → ℕ) (P : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => opF C n i) P = actionHom C n (LusztigAlgebraB.mk C P) := by
  induction P using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => rw [LusztigFree.word_nil, map_one, map_one, map_one]
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, map_mul, map_mul, FreeAlgebra.lift_ι_apply, ih,
        LusztigAlgebraB.mk_ι, actionHom_theta]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]

/-- The `F_i` of `V(λ)` satisfy the relations of `f`. -/
theorem lift_opF_eq_zero (n : I → ℕ) {P : FreeAlgebra (RatFunc ℚ) I}
    (hP : P ∈ LusztigFree.formRadical C) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => opF C n i) P = 0 := by
  rw [lift_opF, (LusztigAlgebraB.mk_eq_zero_iff C P).mpr hP, map_zero]

/-- The simultaneous eigenvectors of the operators `K_i⁻¹` on the factor `m` span the tensor
product. -/
theorem span_eigen_factorEnd_opKInv (m : Fin l) :
    Submodule.span (RatFunc ℚ)
      {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m) |
        ∃ a : I → RatFunc ℚ, ∀ i, factorEnd C lam m (opKInv C (lam m) i) w = a i • w} = ⊤ := by
  classical
  rw [eq_top_iff, ← PiTensorProduct.span_tprod_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  have key : ∀ y : IntegrableModule.RootForm C (lam m),
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update x m y) ∈ Submodule.span (RatFunc ℚ)
        {w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m) |
          ∃ a : I → RatFunc ℚ, ∀ i, factorEnd C lam m (opKInv C (lam m) i) w = a i • w} := by
    intro y
    have hy : y ∈ ⨆ ν : I →₀ ℕ, weightSpace C (lam m) ν := by
      rw [iSup_weightSpace]
      trivial
    induction hy using Submodule.iSup_induction' with
    | mem ν y hy =>
      refine Submodule.subset_span ⟨fun i => ((RatFunc.X : RatFunc ℚ) ^
        ((C.d i : ℤ) * lam m i - ν.sum fun j k => (k : ℤ) * C.pairing i j))⁻¹, fun i => ?_⟩
      rw [factorEnd_tprod, Function.update_self, Function.update_idem,
        opKInv_of_mem_weightSpace C (lam m) i hy, MultilinearMap.map_update_smul]
    | zero =>
      rw [(PiTensorProduct.tprod (RatFunc ℚ)).map_update_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [MultilinearMap.map_update_add]
      exact Submodule.add_mem _ hy hz
  have h := key (x m)
  rwa [Function.update_eq_self] at h

/-- The operators `F_i` on the first `r` factors commute with the operators on a later factor. -/
theorem lowerGen_commute (r : ℕ) (i : I) (m : Fin l) (hm : r ≤ m)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    Commute (lowerGen C lam r i) (factorEnd C lam m g) := by
  induction r with
  | zero => exact Commute.zero_left _
  | succ r ih =>
    have hr : r < l := lt_of_lt_of_le (Nat.lt_of_succ_le hm) m.2.le
    have hne : (⟨r, hr⟩ : Fin l) ≠ m := by
      intro h
      have h2 := congrArg Fin.val h
      simp only at h2
      omega
    rw [lowerGen, dif_pos hr]
    exact ((ih (Nat.le_of_succ_le hm)).mul_left (factorEnd_commute C lam hne _ g)).add_left
      (factorEnd_commute C lam hne _ g)

/-- The polynomials in the zero family are the constant terms. -/
theorem lift_zero_apply {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]
    (P : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (fun _ : I => (0 : A)) P =
      algebraMap (RatFunc ℚ) A (FreeAlgebra.algebraMapInv P) := by
  induction P using LusztigFree.induction_word with
  | hw w =>
    cases w with
    | nil => simp [LusztigFree.word_nil]
    | cons i w =>
      rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply, zero_mul,
        LusztigFree.algebraMapInv_ι_mul, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hsmul c a ha => rw [map_smul, map_smul, ha, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl

/-- The operators `F_i` on the first `r` factors of the tensor product, defined through the
coproduct, satisfy the relations of `f`: the radical of Lusztig's form acts by zero. -/
theorem lift_lowerGen_eq_zero (r : ℕ) {P : FreeAlgebra (RatFunc ℚ) I}
    (hP : P ∈ LusztigFree.formRadical C) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGen C lam r i) P = 0 := by
  induction r generalizing P with
  | zero =>
    have h0 : (fun i => lowerGen C lam 0 i) = fun _ : I => 0 := rfl
    rw [h0, lift_zero_apply, ← LusztigFree.form_apply_one C,
      LusztigFree.form_eq_zero_of_mem_radical C hP, map_zero]
  | succ r ih =>
    by_cases hr : r < l
    · have h1 : (fun i => lowerGen C lam (r + 1) i) = fun i =>
          lowerGen C lam r i * factorEnd C lam ⟨r, hr⟩ (opKInv C (lam ⟨r, hr⟩) i) +
            factorEnd C lam ⟨r, hr⟩ (opF C (lam ⟨r, hr⟩) i) := by
        funext i
        rw [lowerGen, dif_pos hr]
      rw [h1]
      refine LusztigFree.lift_add_eq_zero C _ _ ?_ ?_ ?_ hP
      · intro P hP
        exact LusztigFree.lift_mul_eq_zero C _ _ (fun P hP => ih hP)
          (fun i j => (lowerGen_commute C lam r j ⟨r, hr⟩ le_rfl _).symm)
          (span_eigen_factorEnd_opKInv C lam ⟨r, hr⟩) hP
      · intro P hP
        rw [lift_factorEnd, lift_opF_eq_zero C _ hP, map_zero]
      · intro i j
        have hc := lowerGen_commute C lam r j ⟨r, hr⟩ le_rfl (opF C (lam ⟨r, hr⟩) i)
        have hKF : opKInv C (lam ⟨r, hr⟩) j * opF C (lam ⟨r, hr⟩) i =
            ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) •
              (opF C (lam ⟨r, hr⟩) i * opKInv C (lam ⟨r, hr⟩) j) := by
          refine LinearMap.ext fun x => ?_
          rw [Module.End.mul_apply, opKInv_opF_pair, LinearMap.smul_apply, Module.End.mul_apply]
          congr 2
          rw [CartanDatum.pairing, CartanDatum.pairing, C.symm]
        rw [← mul_assoc, ← hc.eq, mul_assoc, ← factorEnd_mul, mul_assoc, ← factorEnd_mul, hKF,
          map_smul, mul_smul_comm, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel,
          zpow_zero, one_smul]
    · have h1 : (fun i => lowerGen C lam (r + 1) i) = fun i => lowerGen C lam r i := by
        funext i
        rw [lowerGen, dif_neg hr]
      rw [h1]
      exact ih hP

end IntegrableModule.RootForm

end QuantumGroup
