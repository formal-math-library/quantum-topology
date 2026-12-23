/-
Lusztig's braid operators of the integrable highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.BraidEltRep
import Canon.Lemmas.Crystal.Global.IntegrableStable
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.QuantumGroup.LusztigPBW
import Canon.QuantumGroup.RootVector

/-!
# The braid operators of `V(λ)`

For a Cartan datum of finite type the integrable module `V(λ)` is finite-dimensional, and for
every index `i` the operators `E_i`, `F_i`, `K_i`, `K_i⁻¹` make it a module over quantum `sl₂`
at the parameter `q_i = q ^ (d i)` with finitely many weights
(`QuantumGroup.IsSl2WeightModule`).  Lusztig's braid element of this module is the braid
operator `T_i = T''_{i,1}` of `V(λ)`.  In other types the terms of the braid element are infinitely
many, but only finitely many are not zero at a given vector, and the operator is their sum there.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.coordProj C n i m`: the projection onto the weight spaces of
  the weights `μ` with `⟨h_i, μ⟩ = m`.
* `QuantumGroup.IntegrableModule.RootForm.braidOp C n i`, `braidOpInv C n i`: the braid operator `T_i`
  of `V(λ)` and its inverse.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.isSl2WeightModule`: `V(λ)` as a module over quantum `sl₂`.
* `QuantumGroup.IntegrableModule.RootForm.braidOp_eq_braidElt`: in finite type `T_i` is the braid
  element.
* `QuantumGroup.IntegrableModule.RootForm.braidOp_mul_braidOpInv`, `braidOpInv_mul_braidOp`: in finite
  type the two operators are inverse to each other.
* `QuantumGroup.IntegrableModule.RootForm.braidOp_dividedPower_opF`: `T_i` sends the bottom of a string
  to its top.
* `QuantumGroup.IntegrableModule.RootForm.braidOp_mul_lift_braidSubst`: `T_i u = T''_{i,1}(u) T_i` for
  the operators `u` of the quantum group, written in the symbols of the generators.
* `QuantumGroup.IntegrableModule.RootForm.braidOp_mul_lift_braidSubstInv`: the same rule read with the
  symbols of `E_j` and `F_j` exchanged, in which `T''_{i,1}` at `q` becomes `T'_{i,-1}` at
  `q⁻¹`.
-/

noncomputable section

namespace QuantumGroup

section Swap

variable {I : Type*} (k : Type*) [Field k]

/-- The automorphism of the free algebra on the symbols of `E_j`, `F_j`, `K_j`, `K_j⁻¹` that
exchanges the symbols of `E_j` and `F_j`. -/
private def swapSymbols :
    FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
  FreeAlgebra.lift k (Sum.elim (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inl j)))
    (Sum.elim (fun j => FreeAlgebra.ι k (Sum.inl j))
      (Sum.elim (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))
        (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))))

variable {k}

/-- Evaluating the symbols with `E_j` and `F_j` exchanged is evaluating after the exchange of
the symbols. -/
private theorem lift_swap_apply {B : Type*} [Ring B] [Algebra k B] (e f g ginv : I → B)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim f (Sum.elim e (Sum.elim g ginv))) x =
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (swapSymbols k x) := by
  have h : FreeAlgebra.lift k (Sum.elim f (Sum.elim e (Sum.elim g ginv))) =
      (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))).comp (swapSymbols k) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with j | j | j | j <;>
      simp [swapSymbols]
  exact AlgHom.congr_fun h x

variable [DecidableEq I]

/-- Exchanging the symbols of `E_j` and `F_j` turns the substitution `T'_{i,-1}` at the
parameter `v⁻¹` into the substitution `T''_{i,1}` at the parameter `v`. -/
private theorem swapSymbols_braidSubstInv (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v⁻¹ ^ n ≠ 1)
    (C : CartanDatum I) (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    swapSymbols k (braidSubstInv k v⁻¹ hv C i x) = braidSubst k v C i (swapSymbols k x) := by
  have h : (swapSymbols k).comp (braidSubstInv k v⁻¹ hv C i) =
      (braidSubst k v C i).comp (swapSymbols k) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with j | j | j | j
    · by_cases hji : j = i
      · simp [swapSymbols, braidSubstInv, braidSubst, hji]
      · simp [swapSymbols, braidSubstInv, braidSubst, hji, map_dividedPower, dividedPower_inv]
    · by_cases hji : j = i
      · simp [swapSymbols, braidSubstInv, braidSubst, hji]
      · simp [swapSymbols, braidSubstInv, braidSubst, hji, map_dividedPower, dividedPower_inv]
    · simp [swapSymbols, braidSubstInv, braidSubst]
    · simp [swapSymbols, braidSubstInv, braidSubst]
  exact AlgHom.congr_fun h x

end Swap

section Pointwise

variable {α k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The sum of operators of which only finitely many are not zero at a given vector. -/
def sumApply (T : α → Module.End k V) (hT : ∀ x, (Function.support fun a => T a x).Finite) :
    Module.End k V where
  toFun x := ∑ᶠ a, T a x
  map_add' x y := by
    simp only [map_add]
    exact finsum_add_distrib (hT x) (hT y)
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' c (hT x)).symm

/-- On a space of finite dimension the sum of the operators at each vector is the sum of finitely
many operators. -/
theorem sumApply_eq_finsum [FiniteDimensional k V] (T : α → Module.End k V)
    (hT : ∀ x, (Function.support fun a => T a x).Finite) : sumApply T hT = ∑ᶠ a, T a := by
  let b := Module.finBasis k V
  have hfin : (Function.support T).Finite :=
    (Set.finite_iUnion fun j => hT (b j)).subset fun a ha => by
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact ha (b.ext fun j => by rw [h j, LinearMap.zero_apply])
  exact LinearMap.ext fun x =>
    ((LinearMap.applyₗ (R := k) (M₂ := V) x).toAddMonoidHom.map_finsum hfin).symm

/-- At a given vector only finitely many divided powers of a locally nilpotent operator are not
zero. -/
theorem finite_setOf_dividedPowerB_apply_ne_zero (v : kˣ) {E : Module.End k V}
    (hE : ∀ x, ∃ N : ℕ, (E ^ N) x = 0) (x : V) : {a | dividedPowerB v E a x ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := hE x
  refine (Set.finite_lt_nat N).subset fun a ha => ?_
  by_contra h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
  exact ha (by rw [dividedPowerB, LinearMap.smul_apply, pow_add, Module.End.mul_apply, hN, map_zero,
    smul_zero])

/-- At a given vector only finitely many terms of the braid element are not zero, if this holds for
the divided powers and the projections. -/
theorem finite_support_braidTerm_apply (v : kˣ) {e f : ℕ → Module.End k V}
    {P : ℤ → Module.End k V} (he : ∀ x, {a | e a x ≠ 0}.Finite) (hf : ∀ x, {b | f b x ≠ 0}.Finite)
    (hP : ∀ x, {m | P m x ≠ 0}.Finite) (x : V) :
    (Function.support fun t : ℕ × ℕ × ℕ => braidTerm v e f P t.1 t.2.1 t.2.2 x).Finite := by
  refine ((hP x).biUnion fun m _ => (he (P m x)).biUnion fun c _ =>
    (hf (e c (P m x))).biUnion fun b _ => (he (f b (e c (P m x)))).image
      fun a => (a, b, c)).subset ?_
  rintro ⟨a, b, c⟩ h
  have h1 : e a (f b (e c (P ((b : ℤ) - a - c) x))) ≠ 0 := fun h0 => h (by
    simp only [braidTerm, LinearMap.smul_apply, Module.End.mul_apply, h0, smul_zero])
  have h2 : f b (e c (P ((b : ℤ) - a - c) x)) ≠ 0 := fun h0 => h1 (by rw [h0, map_zero])
  have h3 : e c (P ((b : ℤ) - a - c) x) ≠ 0 := fun h0 => h2 (by rw [h0, map_zero])
  have h4 : P ((b : ℤ) - a - c) x ≠ 0 := fun h0 => h3 (by rw [h0, map_zero])
  exact Set.mem_biUnion h4 (Set.mem_biUnion h3 (Set.mem_biUnion h2 ⟨a, h1, rfl⟩))

end Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The weight projections of an index -/

/-- The projection of `V(λ)` onto the sum of the weight spaces of weight `λ - ν` with
`⟨h_i, λ - ν⟩ = m`. -/
def coordProj (i : I) (m : ℤ) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  diag C n fun ν => if (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) = m then 1 else 0

/-- The projection `coordProj C n i m` fixes the vectors of weight `λ - ν` if
`⟨h_i, λ - ν⟩ = m` and kills them otherwise. -/
theorem coordProj_of_mem (i : I) (m : ℤ) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    coordProj C n i m x =
      if (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) = m then x else 0 := by
  rw [coordProj, diag_of_mem C n _ hx]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The projections `coordProj C n i m`, `m : ℤ`, are orthogonal idempotents. -/
theorem coordProj_mul_coordProj (i : I) (m m' : ℤ) :
    coordProj C n i m * coordProj C n i m' = if m = m' then coordProj C n i m' else 0 := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [Module.End.mul_apply, coordProj_of_mem C n i m' hx]
  by_cases h' : (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) = m'
  · rw [if_pos h', coordProj_of_mem C n i m hx]
    by_cases hm : m = m'
    · rw [if_pos hm, if_pos (h'.trans hm.symm), coordProj_of_mem C n i m' hx, if_pos h']
    · rw [if_neg hm, if_neg fun h => hm (h.symm.trans h'), LinearMap.zero_apply]
  · rw [if_neg h', map_zero]
    by_cases hm : m = m'
    · rw [if_pos hm, coordProj_of_mem C n i m' hx, if_neg h']
    · rw [if_neg hm, LinearMap.zero_apply]

/-- `K_i` acts on the image of `coordProj C n i m` by `q_i ^ m`. -/
theorem opK_mul_coordProj (i : I) (m : ℤ) :
    opK C n i * coordProj C n i m =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ m • coordProj C n i m := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, coordProj_of_mem C n i m hx]
  split_ifs with h
  · rw [opK_eigen_of_mem_weightSpace C n i hx, h, Units.val_zpow_eq_zpow_val]
  · rw [map_zero, smul_zero]

section FiniteType

variable [Fintype I]

/-- In finite type only finitely many of the projections `coordProj C n i m` are not zero. -/
theorem finite_setOf_coordProj_ne_zero (hC : C.IsFiniteType) (i : I) :
    {m | coordProj C n i m ≠ 0}.Finite := by
  classical
  have _ := finiteDimensional C n hC
  have hfin : {ν | Carrier.weightSpace C n ν ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace C n)
  refine (hfin.image fun ν => (n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j).subset ?_
  intro m hm
  by_contra hcon
  refine hm (ext_weightSpace C n fun ν x hx => ?_)
  rw [coordProj_of_mem C n i m hx, LinearMap.zero_apply]
  split_ifs with h
  · by_contra hx0
    refine hcon ⟨ν, fun hbot => hx0 ?_, h⟩
    rw [hbot] at hx
    exact (Submodule.mem_bot _).1 hx
  · rfl

/-- In finite type the projections `coordProj C n i m`, `m : ℤ`, add up to the identity. -/
theorem finsum_coordProj (hC : C.IsFiniteType) (i : I) : ∑ᶠ m, coordProj C n i m = 1 := by
  have hfin := finite_setOf_coordProj_ne_zero C n hC i
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
    (fun m hm => by simpa using hm)]
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [LinearMap.sum_apply, Module.End.one_apply]
  simp only [coordProj_of_mem C n i _ hx]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h0 : coordProj C n i ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) = 0 := by
      simpa using h
    have h1 := coordProj_of_mem C n i ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) hx
    rw [if_pos rfl, h0, LinearMap.zero_apply] at h1
    exact h1

/-- **`V(λ)` as a module over quantum `sl₂`.**  In finite type, for every index `i` the
operators `E_i`, `F_i`, `K_i`, `K_i⁻¹` of `V(λ)` and the projections `coordProj C n i m` onto
the vectors on which `K_i` acts by `q_i ^ m` form a module over quantum `sl₂` at the parameter
`q_i = q ^ (d i)` with finitely many weights. -/
theorem isSl2WeightModule (hC : C.IsFiniteType) (i : I) :
    IsSl2WeightModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) (opKInv C n i) (coordProj C n i) where
  not_root := qUnit_pow_ne_one C i
  K_mul_K' := opK_mul_opKInv C n i
  K'_mul_K := opKInv_mul_opK C n i
  K_mul_E := opK_mul_opE C n i
  K_mul_F := opK_mul_opF C n i
  E_mul_F := opE_mul_opF_sub C n i
  proj_mul := coordProj_mul_coordProj C n i
  proj_finite := finite_setOf_coordProj_ne_zero C n hC i
  proj_sum := finsum_coordProj C n hC i
  K_mul_proj := opK_mul_coordProj C n i

end FiniteType

/-! ### The braid operator and its inverse -/

/-- At every vector only finitely many of the projections `coordProj C n i m` are not zero. -/
theorem finite_setOf_coordProj_apply_ne_zero (i : I) (x : IntegrableModule.RootForm C n) :
    {m | coordProj C n i m x ≠ 0}.Finite := by
  have hx : x ∈ ⨆ ν, weightSpace C n ν := by
    rw [iSup_weightSpace]
    trivial
  refine Submodule.iSup_induction _ (motive := fun x => {m | coordProj C n i m x ≠ 0}.Finite) hx
    (fun ν y hy => ?_) (by simp) fun y z hy hz => (hy.union hz).subset fun m hm => ?_
  · refine (Set.finite_singleton ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j)).subset
      fun m hm => ?_
    rw [Set.mem_ofPred_eq, coordProj_of_mem C n i m hy] at hm
    by_contra h
    exact hm (if_neg fun h' => h h'.symm)
  · by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Set.mem_ofPred_eq, not_not] at h
    exact hm (by rw [map_add, h.1, h.2, add_zero])

/-- Lusztig's braid operator `T''_{i,1}` of the module `V(λ)`: at each vector the sum of the terms
`(-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c)`, of which only finitely many are not zero there. -/
def braidOp (i : I) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  sumApply (fun t : ℕ × ℕ × ℕ =>
      braidTerm (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i))
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i))
        (coordProj C n i) t.1 t.2.1 t.2.2)
    (finite_support_braidTerm_apply _
      (finite_setOf_dividedPowerB_apply_ne_zero _ (exists_opE_pow_eq_zero C n i))
      (finite_setOf_dividedPowerB_apply_ne_zero _ (exists_opF_pow_eq_zero C n i))
      (finite_setOf_coordProj_apply_ne_zero C n i))

/-- The same sum with the roles of `E_i` and `F_i` exchanged, `q_i` inverted and the weights
negated: in finite type the inverse of the braid operator, see `braidOp_mul_braidOpInv`. -/
def braidOpInv (i : I) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  sumApply (fun t : ℕ × ℕ × ℕ =>
      braidTerm (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)⁻¹
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i))
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i))
        (fun m => coordProj C n i (-m)) t.1 t.2.1 t.2.2)
    (finite_support_braidTerm_apply _
      (finite_setOf_dividedPowerB_apply_ne_zero _ (exists_opF_pow_eq_zero C n i))
      (finite_setOf_dividedPowerB_apply_ne_zero _ (exists_opE_pow_eq_zero C n i))
      fun x => (finite_setOf_coordProj_apply_ne_zero C n i x).preimage neg_injective.injOn)

section FiniteType

variable [Fintype I]

/-- In finite type the braid operator is the braid element of the operators of `V(λ)`. -/
theorem braidOp_eq_braidElt (hC : C.IsFiniteType) (i : I) :
    braidOp C n i = braidElt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i))
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i))
      (coordProj C n i) :=
  have := finiteDimensional C n hC
  sumApply_eq_finsum _ _

/-- In finite type the inverse of the braid operator is the braid element of the operators of `V(λ)`
in exchanged roles. -/
theorem braidOpInv_eq_braidElt (hC : C.IsFiniteType) (i : I) :
    braidOpInv C n i = braidElt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)⁻¹
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i))
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i))
      fun m => coordProj C n i (-m) :=
  have := finiteDimensional C n hC
  sumApply_eq_finsum _ _

/-- In finite type the braid operator of `V(λ)` followed by `braidOpInv` is the identity. -/
theorem braidOp_mul_braidOpInv (hC : C.IsFiniteType) (i : I) :
    braidOp C n i * braidOpInv C n i = 1 := by
  have h := isSl2WeightModule C n hC i
  rw [braidOp_eq_braidElt C n hC, braidOpInv_eq_braidElt C n hC]
  exact braidElt_mul_braidElt_inv h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
    h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj

/-- In finite type `braidOpInv` followed by the braid operator of `V(λ)` is the identity. -/
theorem braidOpInv_mul_braidOp (hC : C.IsFiniteType) (i : I) :
    braidOpInv C n i * braidOp C n i = 1 := by
  have h := isSl2WeightModule C n hC i
  rw [braidOp_eq_braidElt C n hC, braidOpInv_eq_braidElt C n hC]
  exact braidElt_inv_mul_braidElt h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
    h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj

/-- **The braid operator on a string: bottom to top.**  If `η` is killed by `E_i` and `K_i`
acts on it by `q_i ^ N`, the braid operator sends `F_i^(N) η` to `η`. -/
theorem braidOp_dividedPower_opF (hC : C.IsFiniteType) (i : I) {η : IntegrableModule.RootForm C n} {N : ℕ}
    (hη : opK C n i η =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
        (N : ℤ) • η)
    (hE : opE C n i η = 0) :
    braidOp C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) N η) = η := by
  have h := (isSl2WeightModule C n hC i).braidElt_apply_string hη hE (j := N) le_rfl
  have he : (N : ℤ) - 2 * N + N * ((N : ℤ) - N + 1) = 0 := by ring
  rw [Nat.sub_self, dividedPower_zero, Module.End.one_apply, he, zpow_zero, mul_one,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h
  rwa [braidOp_eq_braidElt C n hC]

end FiniteType

/-! ### The braid operator and the operators of the quantum group -/

/-- The representation of the quantum group on `V(λ)` sends `E_j` to the operator `E_j`. -/
theorem uqRep_E (j : I) :
    Carrier.uqRep C n (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) j) = opE C n j :=
  rep_E C n (RootDatum.rootLattice C) (rootWeight_root C n) j

/-- The representation of the quantum group on `V(λ)` sends `F_j` to the operator `F_j`. -/
theorem uqRep_F (j : I) :
    Carrier.uqRep C n (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) j) = opF C n j :=
  rep_F C n (RootDatum.rootLattice C) (rootWeight_root C n) j

/-- The representation of the quantum group on `V(λ)` sends `K_(α_j)` to the operator `K_j`. -/
theorem uqRep_K_single (j : I) :
    Carrier.uqRep C n (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (Finsupp.single j 1)) = opK C n j :=
  rep_K_root C n (RootDatum.rootLattice C) (rootWeight_root C n) j

/-- The representation of the quantum group on `V(λ)` sends `K_(-α_j)` to the operator
`K_j⁻¹`. -/
theorem uqRep_K_single_neg (j : I) :
    Carrier.uqRep C n (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (Finsupp.single j (-1))) = opKInv C n j := by
  rw [Finsupp.single_neg]
  exact (rep_K C n (RootDatum.rootLattice C) (rootWeight_root C n) _).trans
    (opTorus_neg_root C n (RootDatum.rootLattice C) (rootWeight_root C n) j)

/-- The representation of the quantum group on `V(λ)` sends a word in the generators `E_j`,
`F_j`, `K_j`, `K_j⁻¹` to the word in the operators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of `V(λ)`. -/
theorem uqRep_lift (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) :
    Carrier.uqRep C n (FreeAlgebra.lift (RatFunc ℚ)
      (Sum.elim (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C))
        (Sum.elim (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C))
          (Sum.elim (fun j => Uq.K (RatFunc ℚ)
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
              (Finsupp.single j 1))
            (fun j => Uq.K (RatFunc ℚ)
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
              (Finsupp.single j (-1)))))) x) =
      FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n)))) x := by
  have h : (Carrier.uqRep C n).comp (FreeAlgebra.lift (RatFunc ℚ)
      (Sum.elim (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C))
        (Sum.elim (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C))
          (Sum.elim (fun j => Uq.K (RatFunc ℚ)
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
              (Finsupp.single j 1))
            (fun j => Uq.K (RatFunc ℚ)
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
              (Finsupp.single j (-1))))))) =
      FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n)))) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with j | j | j | j
    · simpa using uqRep_E C n j
    · simpa using uqRep_F C n j
    · simpa using uqRep_K_single C n j
    · simpa using uqRep_K_single_neg C n j
  exact AlgHom.congr_fun h x

section FiniteType

variable [Fintype I] [DecidableEq I]

/-- **The braid operator and the substitution `T''_{i,1}`.**  In finite type the braid operator
of `V(λ)` implements Lusztig's operator `T''_{i,1}` of the quantum group: for every word `x` in
the symbols of `E_j`, `F_j`, `K_j`, `K_j⁻¹`, read as the operators of `V(λ)`, one has
`T_i x = T''_{i,1}(x) T_i`. -/
theorem braidOp_mul_lift_braidSubst (hC : C.IsFiniteType) (i : I)
    (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) :
    braidOp C n i * FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n)))) x =
      FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opE C n) (Sum.elim (opF C n) (Sum.elim (opK C n) (opKInv C n))))
        (braidSubst (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) C i x) *
        braidOp C n i := by
  have hP : IsSl2WeightModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (Carrier.uqRep C n (Uq.E (RatFunc ℚ) _ (RootDatum.rootLattice C) i))
      (Carrier.uqRep C n (Uq.F (RatFunc ℚ) _ (RootDatum.rootLattice C) i))
      (Carrier.uqRep C n (Uq.K (RatFunc ℚ) _ (RootDatum.rootLattice C) (Finsupp.single i 1)))
      (Carrier.uqRep C n (Uq.K (RatFunc ℚ) _ (RootDatum.rootLattice C) (Finsupp.single i (-1))))
      (coordProj C n i) := by
    rw [uqRep_E, uqRep_F, uqRep_K_single, uqRep_K_single_neg]
    exact isSl2WeightModule C n hC i
  have h := Uq.braidElt_mul_map_lift_of_isSl2WeightModule mk0_X_pow_ne_one (Carrier.uqRep C n) i
    (coordProj C n i) hP x
  rw [uqRep_lift, uqRep_lift, uqRep_E, uqRep_F] at h
  rwa [braidOp_eq_braidElt C n hC]

/-- **The braid operator and the substitution `T'_{i,-1}`.**  In finite type the braid operator
of `V(λ)` implements Lusztig's operator `T'_{i,-1}` at the parameter `v = q⁻¹` when the symbols
of `E_j` and `F_j` are read as the operators `F_j` and `E_j` of `V(λ)`: for every word `x` in
the symbols, read in this way, one has `T_i x = T'_{i,-1}(x) T_i`. -/
theorem braidOp_mul_lift_braidSubstInv (hC : C.IsFiniteType) (i : I)
    (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) :
    braidOp C n i * FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opF C n) (Sum.elim (opE C n) (Sum.elim (opK C n) (opKInv C n)))) x =
      FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opF C n) (Sum.elim (opE C n) (Sum.elim (opK C n) (opKInv C n))))
        (braidSubstInv (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          LusztigAlgebraB.inv_mk0_X_pow_ne_one C i x) *
        braidOp C n i := by
  rw [lift_swap_apply, braidOp_mul_lift_braidSubst C n hC i, lift_swap_apply (opE C n),
    swapSymbols_braidSubstInv]

end FiniteType

end IntegrableModule.RootForm

end QuantumGroup
