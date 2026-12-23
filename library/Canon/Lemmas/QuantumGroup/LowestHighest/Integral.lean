/-
The integral form of the tensor product of a lowest and a highest weight module.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Comparison
import Canon.Lemmas.QuantumGroup.IdempotentedLift
import Canon.Lemmas.QuantumGroup.IntegrableFormLusztig
import Canon.Lemmas.QuantumGroup.QBinomialTheorem

/-!
# The integral form of the tensor product of a lowest and a highest weight module

The tensor products of the vectors of the integral forms of the two factors span a module over
`ℤ[q, q⁻¹]`.  It is stable under the divided powers of the `E_i` and the `F_i`, so it contains the
vectors `u (ξ ⊗ η)` with `u` in the integral form `AU̇` of the idempotented quantum group.

## Main definitions and results

* `QuantumGroup.LowestHighest.integralLattice`: the integral form.
* `QuantumGroup.LowestHighest.onVac_mem_integralLattice`: it contains the vectors `u (ξ ⊗ η)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LowestHighest

open IntegrableModule IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n n' : I → ℕ)

/-- The span over `ℤ[q, q⁻¹]` of the tensor products of the vectors of the integral forms of the two
factors. -/
noncomputable def integralLattice : Submodule (laurentSubalgebra ℤ ℚ) (Space C n n') :=
  Submodule.span (laurentSubalgebra ℤ ℚ) {z | ∃ x ∈ integralForm C n, ∃ y ∈ integralForm C n',
    z = x ⊗ₜ[RatFunc ℚ] y}

/-- The tensor product of two operators that preserve the integral forms preserves their tensor
product. -/
theorem map_mem_integralLattice {f : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    {g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n')}
    (hf : ∀ x ∈ integralForm C n, f x ∈ integralForm C n)
    (hg : ∀ y ∈ integralForm C n', g y ∈ integralForm C n') {z : Space C n n'}
    (hz : z ∈ integralLattice C n n') : TensorProduct.map f g z ∈ integralLattice C n n' := by
  unfold integralLattice at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact Submodule.subset_span ⟨_, hf x hx, _, hg y hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ c hx

/-- The powers of `K_i` preserve the integral form. -/
theorem opK_pow_mem_integralForm (i : I) (s : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) : (opK C n i ^ s) x ∈ integralForm C n := by
  induction s with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact opK_mem_integralForm C n i ih

/-- The divided powers of `E_i` preserve the integral form of the tensor product. -/
theorem dividedPower_actE_mem (i : I) (a : ℕ) {z : Space C n n'} (hz : z ∈ integralLattice C n n') :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (actE C n n' i) a z ∈
      integralLattice C n n' := by
  set v : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i with hv
  have hv2 : ((v : RatFunc ℚ) ^ (-2 : ℤ)) * (v : RatFunc ℚ) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ v.ne_zero]
    norm_num
  have h1 : TensorProduct.map (opF C n i)
        (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n')) *
        TensorProduct.map (opK C n i) (opE C n' i) =
      ((v : RatFunc ℚ) ^ 2) • (TensorProduct.map (opK C n i) (opE C n' i) *
        TensorProduct.map (opF C n i)
          (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n'))) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, opK_mul_opF,
      TensorProduct.map_smul_left, smul_smul, mul_comm, hv2, one_smul]
  have hne : ∀ m : ℕ, (qFactorial v m : RatFunc ℚ) ≠ 0 := fun m => by
    rw [hv]
    exact qFactorial_X_pow_ne_zero (C.d_pos i) m
  have h2 := inv_qFactorial_smul_add_pow_of_qcomm v h1 a (hne a)
  rw [dividedPowerB, Ring.inverse_eq_inv', actE, add_comm, h2, LinearMap.sum_apply]
  refine sum_mem fun s _ => ?_
  have h3 : (qFactorial v s : RatFunc ℚ)⁻¹ • (TensorProduct.map (opK C n i) (opE C n' i)) ^ s =
      TensorProduct.map (opK C n i ^ s) (dividedPowerB v (opE C n' i) s) := by
    rw [TensorProduct.map_pow, dividedPowerB, Ring.inverse_eq_inv', TensorProduct.map_smul_right]
  have h4 : (qFactorial v (a - s) : RatFunc ℚ)⁻¹ • (TensorProduct.map (opF C n i)
      (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n'))) ^ (a - s) =
      TensorProduct.map (dividedPowerB v (opF C n i) (a - s)) 1 := by
    rw [TensorProduct.map_pow, one_pow, dividedPowerB, Ring.inverse_eq_inv',
      TensorProduct.map_smul_left]
  rw [h3, h4, LinearMap.smul_apply, Module.End.mul_apply]
  have h5 : (v : RatFunc ℚ) ^ (s * (a - s)) ∈ laurentSubalgebra ℤ ℚ := by
    rw [hv, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact pow_mem (pow_mem (X_mem_laurentSubalgebra ℤ) _) _
  refine Submodule.smul_mem _ (⟨_, h5⟩ : laurentSubalgebra ℤ ℚ) ?_
  refine map_mem_integralLattice C n n' (fun x hx => opK_pow_mem_integralForm C n i s hx)
    (fun y hy => dividedPower_opE_mem_integralForm C n' i s hy) ?_
  exact map_mem_integralLattice C n n' (fun x hx => dividedPower_opF_mem_integralForm C n i _ hx)
    (fun y hy => hy) hz

/-- The exchange of the factors maps the integral forms to each other. -/
theorem comm_mem_integralLattice {z : Space C n n'} (hz : z ∈ integralLattice C n n') :
    TensorProduct.comm (RatFunc ℚ) _ _ z ∈ integralLattice C n' n := by
  unfold integralLattice at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact Submodule.subset_span ⟨y, hy, x, hx, TensorProduct.comm_tmul _ _ _ _ _⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : RatFunc ℚ) • x := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ c hx

/-- The divided powers of `F_i` preserve the integral form of the tensor product. -/
theorem dividedPower_actF_mem (i : I) (a : ℕ) {z : Space C n n'} (hz : z ∈ integralLattice C n n') :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (actF C n n' i) a z ∈
      integralLattice C n n' := by
  have h1 : ∀ w : Space C n n', TensorProduct.comm (RatFunc ℚ) _ _ ((actF C n n' i ^ a) w) =
      (actE C n' n i ^ a) (TensorProduct.comm (RatFunc ℚ) _ _ w) := by
    induction a with
    | zero => intro w; rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ a ih =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, comm_actF, ih]
  have h2 := comm_mem_integralLattice C n' n
    (dividedPower_actE_mem C n' n i a (comm_mem_integralLattice C n n' hz))
  rwa [dividedPowerB, LinearMap.smul_apply, ← h1, ← map_smul, ← LinearMap.smul_apply,
    TensorProduct.comm_comm] at h2

/-- The products of divided powers of the `E_i` and the `F_i` preserve the integral form. -/
theorem act_divWordFree_mem (w : List (ℤˣ × I × ℕ)) {z : Space C n n'}
    (hz : z ∈ integralLattice C n n') :
    act C n n' (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w) z ∈
      integralLattice C n n' := by
  induction w with
  | nil => rwa [UdotOver.divWordFree, List.map_nil, List.prod_nil, map_one, Module.End.one_apply]
  | cons s w ih =>
    obtain ⟨e, i, a⟩ := s
    have h1 : UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate ((e, i, a) :: w) =
        dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) (e, i)) a *
          UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w := by
      rw [UdotOver.divWordFree, List.map_cons, List.prod_cons]
      rfl
    rw [h1, map_mul, Module.End.mul_apply, dividedPowerB, map_smul, map_pow]
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [act_ι_one]
      exact dividedPower_actE_mem C n n' i a ih
    · rw [act_ι_neg_one]
      exact dividedPower_actF_mem C n n' i a ih

/-- The Laurent polynomials act on `U̇` through `ℤ[q, q⁻¹]`. -/
theorem laurentEval_mem_laurentSubalgebra (c : LaurentPolynomial ℤ) :
    UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c ∈ laurentSubalgebra ℤ ℚ := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | C_mul_T m a =>
    rw [map_mul, UdotOver.laurentEval_T, UdotOver.laurentEval_C, Units.val_zpow_eq_zpow_val]
    exact mul_mem (intCast_mem _ a) (X_zpow_mem_laurentSubalgebra m)

variable {X : Type*} [AddCommGroup X] (h : I → X →+ ℤ) (α : I → X)

/-- The vectors `u (ξ ⊗ η)` with `u` in the integral form `AU̇` lie in the integral form of the
tensor product. -/
theorem onVac_mem_integralLattice (hα : ∀ i j, h i (α j) = C.cartan i j) {lam mu : X}
    (hn : ∀ i, h i lam = (n' i : ℤ) - n i) (β : AUdot.Hom C α h lam mu) :
    onVac C n n' h α hα lam β.1.1 ∈ integralLattice C n n' := by
  induction β using AUdot.induction_on with
  | divWord w hw =>
    have h1 : onVac C n n' h α hα lam (AUdot.divWord C α h w lam mu hw).1.1 =
        act C n n' (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w) (vac C n n') :=
      onVac_mkFrom C n n' h α hα hn _
    rw [h1]
    refine act_divWordFree_mem C n n' w ?_
    exact Submodule.subset_span ⟨_, vector_mem_dividedPowerSpan C n _, _,
      vector_mem_dividedPowerSpan C n' _, rfl⟩
  | zero =>
    have h1 : onVac C n n' h α hα lam (0 : AUdot.Hom C α h lam mu).1.1 = 0 := map_zero _
    rw [h1]
    exact zero_mem _
  | add x y hx hy =>
    have h1 : onVac C n n' h α hα lam (x + y).1.1 =
      onVac C n n' h α hα lam x.1.1 + onVac C n n' h α hα lam y.1.1 := map_add _ _ _
    rw [h1]
    exact add_mem hx hy
  | smul c x hx =>
    have h1 : onVac C n n' h α hα lam (c • x).1.1 =
      UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate c • onVac C n n' h α hα lam x.1.1 :=
      map_smul _ _ _
    rw [h1]
    exact Submodule.smul_mem _
      (⟨_, laurentEval_mem_laurentSubalgebra c⟩ : laurentSubalgebra ℤ ℚ) hx

end LowestHighest

end QuantumGroup
