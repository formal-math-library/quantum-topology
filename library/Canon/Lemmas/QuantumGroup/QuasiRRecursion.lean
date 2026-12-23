/-
The recursion for the quasi-R-matrix of integrable highest weight modules.
-/
import Canon.Lemmas.PiTensorProduct.Cons
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR

/-!
# The recursion `Θ^(ℓ) = (Θ^(2) ⊗ 1) (Δ ⊗ 1)(Θ^(ℓ-1))`

The `ℓ`-fold quasi-R-matrix `Θ^(ℓ)` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the product
`Θ_{12} Θ_{(12)3} ⋯ Θ_{(1 … ℓ-1)ℓ}` of the operators `∑ b⁻ (b*)⁺` between the first factors and the
next one.  In this product the first two modules `V(λ₁)` and `V(λ₂)` enter the operators after
`Θ_{12}` only through the action of the `F_i` on their tensor product.  So these operators make up
the quasi-R-matrix `Θ^(ℓ-1)` with the first module replaced by `V(λ₁) ⊗ V(λ₂)`.

## Main results

* `QuantumGroup.IntegrableModule.quasiR_recursion`: if `φ : V(ν) → V(λ₁) ⊗ V(λ₂)` commutes with the
  `F_i`, then `Θ^(ℓ) (φ ⊗ 1) = (Θ^(2) φ ⊗ 1) Θ^(ℓ-1)`, where `Θ^(ℓ-1)` is the quasi-R-matrix of
  `V(ν) ⊗ V(λ₃) ⊗ ⋯ ⊗ V(λ_ℓ)`.
* `QuantumGroup.IntegrableModule.exists_map_vector_eq`: each vector of `V(λ₁) ⊗ V(λ₂)` is the image
  of the highest weight vector under such a map `φ`, if the numbers `⟨h_i, ν⟩` are large.
-/

open scoped TensorProduct

namespace QuantumGroup.IntegrableModule.RootForm

open PiTensorProduct

variable {I : Type*} (C : CartanDatum I) {l : ℕ}

/-- The element `F_i` on the first `r + 1` factors: it acts on the first one, with `K_i` on the
other ones, or on these. -/
theorem lowerGenBar_consTensor (lam : Fin (l + 1) → I → ℕ) (r : ℕ) (i : I)
    (x : Carrier C (lam 0)) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ)) :
    lowerGenBar C lam (r + 1) i (consTensor (fun m => Carrier C (lam m)) x z) =
      consTensor (fun m => Carrier C (lam m)) (opF C (lam 0) i x)
        (torusUpTo C (fun m => lam m.succ) r i z) +
      consTensor (fun m => Carrier C (lam m)) x (lowerGenBar C (fun m => lam m.succ) r i z) := by
  rw [lowerGenBar, Finset.sum_filter, Fin.sum_univ_succ, LinearMap.add_apply]
  congr 1
  · rw [if_pos (by simp), map_consTensor]
    refine congrArg₂ (fun y f => consTensor (fun m => Carrier C (lam m)) y (map f z)) ?_ ?_
    · simp
    · funext m
      simp [Fin.succ_ne_zero]
  · rw [lowerGenBar, Finset.sum_filter, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.val < r
    · rw [if_pos hm, if_pos (by simpa using hm), map_consTensor]
      refine congrArg₂ (fun y f => consTensor (fun m => Carrier C (lam m)) y (map f z)) ?_ ?_
      · simp
      · funext m'
        simp
    · rw [if_neg hm, if_neg (by simpa using hm), LinearMap.zero_apply, LinearMap.zero_apply,
        map_zero]

/-- An operator on the first factor. -/
theorem factorEnd_zero_consTensor (lam : Fin (l + 1) → I → ℕ)
    (g : Module.End (RatFunc ℚ) (Carrier C (lam 0))) (x : Carrier C (lam 0))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ)) :
    factorEnd C lam 0 g (consTensor (fun m => Carrier C (lam m)) x z) =
      consTensor (fun m => Carrier C (lam m)) (g x) z := by
  rw [factorEnd_apply, map_consTensor, Function.update_self]
  refine congrArg _ ((congrFun (congrArg _ ?_) z).trans (LinearMap.id_apply z))
  rw [← PiTensorProduct.map_id]
  exact congrArg map (funext fun m => Function.update_of_ne (Fin.succ_ne_zero m) _ _)

/-- An operator on a factor after the first one. -/
theorem factorEnd_succ_consTensor (lam : Fin (l + 1) → I → ℕ) (m : Fin l)
    (g : Module.End (RatFunc ℚ) (Carrier C (lam m.succ))) (x : Carrier C (lam 0))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ)) :
    factorEnd C lam m.succ g (consTensor (fun m => Carrier C (lam m)) x z) =
      consTensor (fun m => Carrier C (lam m)) x (factorEnd C (fun m => lam m.succ) m g z) := by
  rw [factorEnd_apply, factorEnd_apply, map_consTensor,
    Function.update_of_ne (Fin.succ_ne_zero m).symm]
  refine congrArg₂ _ rfl (congrArg (map · z) (funext fun m' => ?_))
  by_cases h : m' = m
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective _ |>.ne h)]

/-- The element `K_i` on the first `r + 1` factors. -/
theorem torusUpTo_consTensor (lam : Fin (l + 1) → I → ℕ) (r : ℕ) (i : I)
    (x : Carrier C (lam 0)) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ)) :
    torusUpTo C lam (r + 1) i (consTensor (fun m => Carrier C (lam m)) x z) =
      consTensor (fun m => Carrier C (lam m)) (opK C (lam 0) i x)
        (torusUpTo C (fun m => lam m.succ) r i z) := by
  rw [torusUpTo, map_consTensor]
  refine congrArg₂ (fun y f => consTensor (fun m => Carrier C (lam m)) y (map f z)) ?_ ?_
  · simp
  · funext m
    simp

/-- The generator `F_i` on a tensor product of two modules, through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`. -/
noncomputable def pairLower (n n' : I → ℕ) (i : I) :
    Module.End (RatFunc ℚ) (Carrier C n ⊗[RatFunc ℚ] Carrier C n') :=
  TensorProduct.map (opF C n i) (opK C n' i) + TensorProduct.map LinearMap.id (opF C n' i)

theorem pairLower_tmul (n n' : I → ℕ) (i : I) (x : Carrier C n) (y : Carrier C n') :
    pairLower C n n' i (x ⊗ₜ[RatFunc ℚ] y) =
      opF C n i x ⊗ₜ[RatFunc ℚ] opK C n' i y + x ⊗ₜ[RatFunc ℚ] opF C n' i y :=
  rfl

/-- The element `F_i` on the first `r + 2` factors: it acts on the first two through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, with `K_i` on the other ones, or on these. -/
theorem lowerGenBar_consPairTensor (lam : Fin (l + 2) → I → ℕ) (r : ℕ) (i : I)
    (t : Carrier C (lam 0) ⊗[RatFunc ℚ] Carrier C (lam (Fin.succ 0)))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ.succ)) :
    lowerGenBar C lam (r + 2) i (consPairTensor (fun m => Carrier C (lam m)) t z) =
      consPairTensor (fun m => Carrier C (lam m))
        (pairLower C (lam 0) (lam (Fin.succ 0)) i t)
        (torusUpTo C (fun m => lam m.succ.succ) r i z) +
      consPairTensor (fun m => Carrier C (lam m)) t
        (lowerGenBar C (fun m => lam m.succ.succ) r i z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht]
    abel
  | tmul x y =>
    rw [consPairTensor_tmul, lowerGenBar_consTensor, lowerGenBar_consTensor C fun m => lam m.succ,
      torusUpTo_consTensor C fun m => lam m.succ, map_add, pairLower_tmul, map_add,
      LinearMap.add_apply, consPairTensor_tmul, consPairTensor_tmul, consPairTensor_tmul]
    exact (add_assoc _ _ _).symm

/-- An operator on a factor after the first two. -/
theorem factorEnd_consPairTensor (lam : Fin (l + 2) → I → ℕ) (m : Fin l)
    (g : Module.End (RatFunc ℚ) (Carrier C (lam m.succ.succ)))
    (t : Carrier C (lam 0) ⊗[RatFunc ℚ] Carrier C (lam (Fin.succ 0)))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ.succ)) :
    factorEnd C lam m.succ.succ g (consPairTensor (fun m => Carrier C (lam m)) t z) =
      consPairTensor (fun m => Carrier C (lam m)) t
        (factorEnd C (fun m => lam m.succ.succ) m g z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul x y =>
    exact (factorEnd_succ_consTensor C lam m.succ g x _).trans
      (congrArg _ (factorEnd_succ_consTensor C (fun m => lam m.succ) m g y z))

/-- Lusztig's algebra acts on the first factor through the `F_i`. -/
theorem lowerUpToV_one_consTensor (lam : Fin (l + 1) → I → ℕ) (u : LusztigAlgebraB C)
    (x : Carrier C (lam 0)) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ)) :
    lowerUpToV C lam 1 u (consTensor (fun m => Carrier C (lam m)) x z) =
      consTensor (fun m => Carrier C (lam m)) (u • x) z := by
  have h0 (i : I) (x : Carrier C (lam 0)) :
      lowerGenBar C lam 1 i (consTensor (fun m => Carrier C (lam m)) x z) =
        consTensor (fun m => Carrier C (lam m)) (opF C (lam 0) i x) z := by
    have h1 : torusUpTo C (fun m : Fin l => lam m.succ) 0 i = 1 := by
      rw [torusUpTo]
      exact PiTensorProduct.map_one
    have h2 : lowerGenBar C (fun m : Fin l => lam m.succ) 0 i = 0 := by
      rw [lowerGenBar, Finset.filter_false_of_mem fun m _ => Nat.not_lt_zero _, Finset.sum_empty]
    rw [lowerGenBar_consTensor C lam 0, h1, h2, LinearMap.zero_apply, map_zero, add_zero,
      Module.End.one_apply]
  induction u using LusztigAlgebraB.induction_on with
  | h P =>
    change FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGenBar C lam 1 i) P _ = _
    induction P using FreeAlgebra.induction generalizing x with
    | grade0 a =>
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul, map_smul,
        LinearMap.smul_apply]
    | grade1 i =>
      rw [FreeAlgebra.lift_ι_apply, h0]
      rfl
    | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_smul]
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul, map_add, LinearMap.add_apply]

/-- The operator `∑ b⁻ ⊗ (b*)⁺` of weight `μ` on the tensor product of two modules. -/
noncomputable def pairAction (n n' : I → ℕ) (μ : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (Carrier C n ⊗[RatFunc ℚ] Carrier C n') :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id (RatFunc ℚ)) _ _ _ _).compl₁₂
    (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (Carrier C n)).toLinearMap (raiseHom C n').toLinearMap)
    (LusztigAlgebraB.canonicalElementV C μ)

/-- The operator `∑ b⁻ (b*)⁺` between the first factor and the second one. -/
theorem canonicalActionV_consPairTensor (lam : Fin (l + 2) → I → ℕ) (μ : I →₀ ℕ)
    (t : Carrier C (lam 0) ⊗[RatFunc ℚ] Carrier C (lam (Fin.succ 0)))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ.succ)) :
    canonicalActionV C lam (Fin.succ 0) μ (consPairTensor (fun m => Carrier C (lam m)) t z) =
      consPairTensor (fun m => Carrier C (lam m))
        (pairAction C (lam 0) (lam (Fin.succ 0)) μ t) z := by
  rw [canonicalActionV, pairAction]
  induction LusztigAlgebraB.canonicalElementV C μ using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul u w =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul x y =>
      refine (congrArg (lowerUpToV C lam 1 u) ((factorEnd_succ_consTensor C lam 0
        (raiseHom C (lam (Fin.succ 0)) w) x _).trans (congrArg _ (factorEnd_zero_consTensor C
          (fun m => lam m.succ) (raiseHom C (lam (Fin.succ 0)) w) y z)))).trans ?_
      exact lowerUpToV_one_consTensor C lam u x _

/-- Each vector of a tensor product of two modules is killed by all but finitely many of the
multiples `a_μ ∑ b⁻ ⊗ (b*)⁺`. -/
theorem finite_support_smul_pairAction (n n' : I → ℕ) (a : (I →₀ ℕ) → RatFunc ℚ)
    (t : Carrier C n ⊗[RatFunc ℚ] Carrier C n') :
    (Function.support fun μ : I →₀ ℕ => a μ • pairAction C n n' μ t).Finite := by
  refine (finite_support_smul_canonicalActionV C ![n, n'] (Fin.succ 0) a
    ((finTwoEquiv fun m => Carrier C (![n, n'] m)).symm t)).subset fun μ hμ h0 => hμ ?_
  refine (finTwoEquiv fun m => Carrier C (![n, n'] m)).symm.injective ?_
  refine ((map_smul _ _ _).trans ?_).trans (map_zero _).symm
  exact (congrArg (a μ • ·) (canonicalActionV_consPairTensor C ![n, n'] μ t _)).symm.trans h0

/-- The sum of the operators `a_μ ∑ b⁻ (b*)⁺` between the first factor and the second one. -/
theorem canonicalSumV_consPairTensor (lam : Fin (l + 2) → I → ℕ) (a : (I →₀ ℕ) → RatFunc ℚ)
    (t : Carrier C (lam 0) ⊗[RatFunc ℚ] Carrier C (lam (Fin.succ 0)))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m.succ.succ)) :
    canonicalSumV C lam (Fin.succ 0) a (consPairTensor (fun m => Carrier C (lam m)) t z) =
      consPairTensor (fun m => Carrier C (lam m))
        (∑ᶠ μ, a μ • pairAction C (lam 0) (lam (Fin.succ 0)) μ t) z := by
  let g := (consPairTensor (R := RatFunc ℚ) fun m => Carrier C (lam m)).flip z
  refine Eq.trans ?_ (map_finsum g (finite_support_smul_pairAction C _ _ a t)).symm
  exact finsum_congr fun μ => (congrArg _ (canonicalActionV_consPairTensor C lam μ t z)).trans
    (map_smul g _ _).symm

/-- The quasi-R-matrix of two factors is the sum of the operators `a_μ ∑ b⁻ ⊗ (b*)⁺`. -/
theorem finTwoEquiv_quasiR (lam : Fin 2 → I → ℕ) (s : ⨂[RatFunc ℚ] m, Carrier C (lam m)) :
    finTwoEquiv (fun m => Carrier C (lam m)) (Carrier.quasiR C lam s) =
      ∑ᶠ μ, Carrier.quasiRCoeff C μ • pairAction C (lam 0) (lam (Fin.succ 0)) μ
        (finTwoEquiv (fun m => Carrier C (lam m)) s) := by
  obtain ⟨t, rfl⟩ := (finTwoEquiv fun m => Carrier C (lam m)).symm.surjective s
  have h : Carrier.quasiR C lam = canonicalSumV C lam (Fin.succ 0) (Carrier.quasiRCoeff C) := by
    rw [Carrier.quasiR, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_singleton, FurtherNotions.TensorBar.canonicalSumV_of_val_eq_zero C lam 0 _ rfl,
      FurtherNotions.TensorBar.quasiRCoeff_zero, one_smul, one_mul]
  rw [h, finTwoEquiv_symm_apply, canonicalSumV_consPairTensor, ← finTwoEquiv_symm_apply,
    ← finTwoEquiv_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- On two factors `F_i` acts through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`. -/
theorem finTwoEquiv_piTensorFBar (lam : Fin 2 → I → ℕ) (i : I)
    (s : ⨂[RatFunc ℚ] m, Carrier C (lam m)) :
    finTwoEquiv (fun m => Carrier C (lam m)) (piTensorFBar C lam i s) =
      pairLower C (lam 0) (lam (Fin.succ 0)) i (finTwoEquiv (fun m => Carrier C (lam m)) s) := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    rw [map_smul, map_smul, map_smul, map_smul, piTensorFBar, Fin.sum_univ_two,
      LinearMap.add_apply, map_add, map_tprod, map_tprod, finTwoEquiv_tprod, finTwoEquiv_tprod,
      finTwoEquiv_tprod, pairLower_tmul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

section Pair

variable {P : Type*} (f : P → I → ℕ) (lam : Fin (l + 2) → P) (ν : P)
  (φ : Carrier C (f ν) →ₗ[RatFunc ℚ]
    Carrier C (f (lam 0)) ⊗[RatFunc ℚ] Carrier C (f (lam (Fin.succ 0))))

/-- The labels with the first two factors replaced by one factor. -/
abbrev mergedLabels (m : Fin (l + 1)) : I → ℕ :=
  f (Fin.cons (α := fun _ => P) ν (fun m => lam m.succ.succ) m)

/-- The map `φ ⊗ 1`. -/
noncomputable abbrev splitMap :
    (⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) →ₗ[RatFunc ℚ]
      ⨂[RatFunc ℚ] m, Carrier C (f (lam m)) :=
  splitPair (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam φ

theorem splitMap_consTensor (x : Carrier C (f ν))
    (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (f (lam m.succ.succ))) :
    splitMap C f lam ν φ (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z) =
      consPairTensor (fun m => Carrier C (f (lam m))) (φ x) z :=
  liftCons_consTensor _ _ _ _

variable {C f lam ν φ}
  (hφ : ∀ i x, φ (opF C (f ν) i x) = pairLower C (f (lam 0)) (f (lam (Fin.succ 0))) i (φ x))

include hφ in
/-- The map `φ ⊗ 1` commutes with the elements `F_i` on the first factors. -/
theorem splitMap_lowerGenBar (r : ℕ) (i : I)
    (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
    splitMap C f lam ν φ (lowerGenBar C (mergedLabels f lam ν) (r + 1) i w) =
      lowerGenBar C (fun m => f (lam m)) (r + 2) i (splitMap C f lam ν φ w) := by
  have key (x : Carrier C (f ν)) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (f (lam m.succ.succ))) :
      splitMap C f lam ν φ (lowerGenBar C (mergedLabels f lam ν) (r + 1) i
          (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z)) =
        lowerGenBar C (fun m => f (lam m)) (r + 2) i (splitMap C f lam ν φ
          (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z)) := by
    have h : lowerGenBar C (fun m => f (lam m)) (r + 2) i
          (consPairTensor (fun m => Carrier C (f (lam m))) (φ x) z) =
        consPairTensor (fun m => Carrier C (f (lam m))) (φ (opF C (f ν) i x))
          (torusUpTo C (fun m => f (lam m.succ.succ)) r i z) +
        consPairTensor (fun m => Carrier C (f (lam m))) (φ x)
          (lowerGenBar C (fun m => f (lam m.succ.succ)) r i z) := by
      rw [lowerGenBar_consPairTensor C fun m => f (lam m), hφ]
    exact (congrArg _ (lowerGenBar_consTensor C (mergedLabels f lam ν) r i x z)).trans <|
      (map_add _ _ _).trans <| (congrArg₂ (· + ·) (splitMap_consTensor C f lam ν φ _ _)
        (splitMap_consTensor C f lam ν φ _ _)).trans <| h.symm.trans <|
          congrArg _ (splitMap_consTensor C f lam ν φ x z).symm
  induction w using induction_consTensor with
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | h x z => exact key x z

include hφ in
/-- The map `φ ⊗ 1` commutes with Lusztig's algebra on the first factors. -/
theorem splitMap_lowerUpToV (r : ℕ) (x : LusztigAlgebraB C)
    (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
    splitMap C f lam ν φ (lowerUpToV C (mergedLabels f lam ν) (r + 1) x w) =
      lowerUpToV C (fun m => f (lam m)) (r + 2) x (splitMap C f lam ν φ w) := by
  induction x using LusztigAlgebraB.induction_on with
  | h P =>
    change splitMap C f lam ν φ (FreeAlgebra.lift (RatFunc ℚ)
      (fun i => lowerGenBar C (mergedLabels f lam ν) (r + 1) i) P w) =
        FreeAlgebra.lift (RatFunc ℚ) (fun i => lowerGenBar C (fun m => f (lam m)) (r + 2) i) P _
    induction P using FreeAlgebra.induction generalizing w with
    | grade0 a => simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    | grade1 i => simp only [FreeAlgebra.lift_ι_apply, splitMap_lowerGenBar hφ]
    | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The map `φ ⊗ 1` commutes with the operators on the factors after the first ones. -/
theorem splitMap_factorEnd (m : Fin l)
    (g : Module.End (RatFunc ℚ) (Carrier C (f (lam m.succ.succ))))
    (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
    splitMap C f lam ν φ (factorEnd C (mergedLabels f lam ν) m.succ g w) =
      factorEnd C (fun m => f (lam m)) m.succ.succ g (splitMap C f lam ν φ w) := by
  have key (x : Carrier C (f ν)) (z : ⨂[RatFunc ℚ] m : Fin l, Carrier C (f (lam m.succ.succ))) :
      splitMap C f lam ν φ (factorEnd C (mergedLabels f lam ν) m.succ g
          (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z)) =
        factorEnd C (fun m => f (lam m)) m.succ.succ g (splitMap C f lam ν φ
          (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z)) :=
    (congrArg _ (factorEnd_succ_consTensor C (mergedLabels f lam ν) m g x z)).trans <|
      (splitMap_consTensor C f lam ν φ _ _).trans <|
        (factorEnd_consPairTensor C (fun m => f (lam m)) m g (φ x) z).symm.trans <|
          congrArg _ (splitMap_consTensor C f lam ν φ x z).symm
  induction w using induction_consTensor with
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | h x z => exact key x z

include hφ in
/-- The map `φ ⊗ 1` commutes with the operators `∑ b⁻ (b*)⁺` between the first factors and a later
one. -/
theorem splitMap_canonicalActionV (m : Fin l) (μ : I →₀ ℕ)
    (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
    splitMap C f lam ν φ (canonicalActionV C (mergedLabels f lam ν) m.succ μ w) =
      canonicalActionV C (fun m => f (lam m)) m.succ.succ μ (splitMap C f lam ν φ w) := by
  rw [canonicalActionV, canonicalActionV]
  induction LusztigAlgebraB.canonicalElementV C μ using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul x y =>
    exact (splitMap_lowerUpToV hφ m.val x _).trans
      (congrArg _ (splitMap_factorEnd m (raiseHom C (f (lam m.succ.succ)) y) w))

include hφ in
/-- The map `φ ⊗ 1` commutes with the sums of these operators. -/
theorem splitMap_canonicalSumV (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ)
    (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
    splitMap C f lam ν φ (canonicalSumV C (mergedLabels f lam ν) m.succ a w) =
      canonicalSumV C (fun m => f (lam m)) m.succ.succ a (splitMap C f lam ν φ w) := by
  refine (map_finsum _ (finite_support_smul_canonicalActionV C (mergedLabels f lam ν) m.succ a
    w)).trans (finsum_congr fun μ => ?_)
  rw [map_smul, splitMap_canonicalActionV hφ]

include hφ in
/-- The quasi-R-matrix on the image of `φ ⊗ 1`: the operator `∑ b⁻ (b*)⁺` of the first two factors
after the quasi-R-matrix with the first two factors replaced by one. -/
theorem quasiR_splitMap (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
    Carrier.quasiR C (fun m => f (lam m)) (splitMap C f lam ν φ w) =
      canonicalSumV C (fun m => f (lam m)) (Fin.succ 0) (Carrier.quasiRCoeff C)
        (splitMap C f lam ν φ (Carrier.quasiR C (mergedLabels f lam ν) w)) := by
  have hlist (s : List (Fin l)) :
      (s.map fun m => canonicalSumV C (fun m => f (lam m)) m.succ.succ (Carrier.quasiRCoeff C)).prod
          (splitMap C f lam ν φ w) =
        splitMap C f lam ν φ ((s.map fun m => canonicalSumV C (mergedLabels f lam ν) m.succ
          (Carrier.quasiRCoeff C)).prod w) := by
    induction s with
    | nil => rfl
    | cons m s ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ih,
        Module.End.mul_apply, splitMap_canonicalSumV hφ]
  rw [Carrier.quasiR, Carrier.quasiR, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.prod_cons, List.prod_cons, List.prod_cons,
    FurtherNotions.TensorBar.canonicalSumV_of_val_eq_zero C (fun m => f (lam m)) 0 _ rfl,
    FurtherNotions.TensorBar.canonicalSumV_of_val_eq_zero C (mergedLabels f lam ν) 0 _ rfl,
    FurtherNotions.TensorBar.quasiRCoeff_zero, one_smul, one_smul, one_mul, one_mul,
    Module.End.mul_apply, List.ofFn_eq_map, List.ofFn_eq_map, hlist]

end Pair

/-- The recursion for the quasi-R-matrix on the spaces of the modules with the labels `f p`. -/
theorem quasiR_splitFirst {P : Type*} (f : P → I → ℕ) (lam : Fin (l + 2) → P) {ν : P}
    (φ : Carrier C (f ν) →ₗ[RatFunc ℚ] ⨂[RatFunc ℚ] m : Fin 2, Carrier C (f (![lam 0, lam 1] m)))
    (hφ : ∀ i x, φ (opF C (f ν) i x) = piTensorFBar C (fun m => f (![lam 0, lam 1] m)) i (φ x)) :
    Carrier.quasiR C (fun m => f (lam m)) ∘ₗ
        splitFirst (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam φ =
      splitFirst (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam
          (Carrier.quasiR C (fun m => f (![lam 0, lam 1] m)) ∘ₗ φ) ∘ₗ
        Carrier.quasiR C (mergedLabels f lam ν) := by
  have h (w : ⨂[RatFunc ℚ] m, Carrier C (mergedLabels f lam ν m)) :
      canonicalSumV C (fun m => f (lam m)) (Fin.succ 0) (Carrier.quasiRCoeff C)
          (splitFirst (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam φ w) =
        splitFirst (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam
          (Carrier.quasiR C (fun m => f (![lam 0, lam 1] m)) ∘ₗ φ) w := by
    induction w using induction_consTensor with
    | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | h x z =>
      let t₀ : Carrier C (f (lam 0)) ⊗[RatFunc ℚ] Carrier C (f (lam (Fin.succ 0))) :=
        finTwoEquiv (fun m => Carrier C (f (![lam 0, lam 1] m))) (φ x)
      let t₁ : Carrier C (f (lam 0)) ⊗[RatFunc ℚ] Carrier C (f (lam (Fin.succ 0))) :=
        finTwoEquiv (fun m => Carrier C (f (![lam 0, lam 1] m)))
          (Carrier.quasiR C (fun m => f (![lam 0, lam 1] m)) (φ x))
      have h1 : t₁ = ∑ᶠ μ, Carrier.quasiRCoeff C μ •
          pairAction C (f (lam 0)) (f (lam (Fin.succ 0))) μ t₀ :=
        finTwoEquiv_quasiR C (fun m => f (![lam 0, lam 1] m)) (φ x)
      have h2 : splitFirst (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam φ
          (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z) =
            consPairTensor (fun m => Carrier C (f (lam m))) t₀ z :=
        splitPair_consTensor (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam _ x z
      have h3 : splitFirst (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam
          (Carrier.quasiR C (fun m => f (![lam 0, lam 1] m)) ∘ₗ φ)
          (consTensor (fun m => Carrier C (mergedLabels f lam ν m)) x z) =
            consPairTensor (fun m => Carrier C (f (lam m))) t₁ z :=
        splitPair_consTensor (R := RatFunc ℚ) (fun p => Carrier C (f p)) lam _ x z
      refine (congrArg _ h2).trans (Eq.trans ?_ h3.symm)
      rw [h1]
      exact canonicalSumV_consPairTensor C (fun m => f (lam m)) _ t₀ z
  refine LinearMap.ext fun w => ?_
  refine (quasiR_splitMap (lam := lam)
    (φ := (finTwoEquiv fun m => Carrier C (f (![lam 0, lam 1] m))).toLinearMap ∘ₗ φ)
    (fun i x => ?_) w).trans (h _)
  exact (congrArg _ (hφ i x)).trans (finTwoEquiv_piTensorFBar C _ i (φ x))

/-- If `F_i ^ q` kills a vector `y`, then it kills `K_i y`. -/
theorem opF_pow_opK_eq_zero (n : I → ℕ) (i : I) (q : ℕ) {y : Carrier C n}
    (hy : (opF C n i ^ q) y = 0) : (opF C n i ^ q) (opK C n i y) = 0 := by
  induction q generalizing y with
  | zero => rw [show y = 0 from hy, map_zero, map_zero]
  | succ q ih =>
    rw [pow_succ, Module.End.mul_apply] at hy ⊢
    have h : opF C n i (opK C n i y) =
        (RatFunc.X : RatFunc ℚ) ^ (2 * C.d i) • opK C n i (opF C n i y) := by
      rw [opK_opF, smul_inv_smul₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    rw [h, map_smul, ih hy, smul_zero]

/-- The generator `F_i` acts on a tensor product of two modules by a locally nilpotent operator. -/
theorem exists_pairLower_pow_eq_zero (n n' : I → ℕ) (i : I)
    (t : Carrier C n ⊗[RatFunc ℚ] Carrier C n') : ∃ N : ℕ, (pairLower C n n' i ^ N) t = 0 := by
  set D := pairLower C n n' i
  have key (N : ℕ) : ∀ (p q : ℕ) (x : Carrier C n) (y : Carrier C n'), p + q = N →
      (opF C n i ^ p) x = 0 → (opF C n' i ^ q) y = 0 → (D ^ N) (x ⊗ₜ[RatFunc ℚ] y) = 0 := by
    induction N with
    | zero =>
      intro p q x y h hx _
      obtain rfl : p = 0 := by omega
      rw [show x = 0 from hx, TensorProduct.zero_tmul, map_zero]
    | succ N ih =>
      intro p q x y h hx hy
      rcases p with - | p
      · rw [show x = 0 from hx, TensorProduct.zero_tmul, map_zero]
      rcases q with - | q
      · rw [show y = 0 from hy, TensorProduct.tmul_zero, map_zero]
      rw [pow_succ, Module.End.mul_apply, pairLower_tmul, map_add,
        ih p (q + 1) _ _ (by omega) (by rwa [pow_succ, Module.End.mul_apply] at hx)
          (opF_pow_opK_eq_zero C n' i _ hy),
        ih (p + 1) q _ _ (by omega) hx (by rwa [pow_succ, Module.End.mul_apply] at hy), add_zero]
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add s t hs ht =>
    obtain ⟨M, hM⟩ := hs
    obtain ⟨N, hN⟩ := ht
    refine ⟨M + N, ?_⟩
    rw [map_add, pow_add, Module.End.mul_apply, Module.End.mul_apply, hN, map_zero, add_zero,
      ← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hM, map_zero]
  | tmul x y =>
    obtain ⟨p, hp⟩ := exists_opF_pow_eq_zero C n i x
    obtain ⟨q, hq⟩ := exists_opF_pow_eq_zero C n' i y
    exact ⟨p + q, key _ p q x y rfl hp hq⟩

/-- On all factors, the element `F_i` on the first `l` factors is the generator `F_i`. -/
theorem lowerGenBar_eq_piTensorFBar (lam : Fin l → I → ℕ) (i : I) :
    lowerGenBar C lam l i = piTensorFBar C lam i := by
  rw [lowerGenBar, piTensorFBar, Finset.filter_true_of_mem fun m _ => m.isLt]
  refine Finset.sum_congr rfl fun m _ => congrArg map (funext fun m' => ?_)
  rw [if_pos m'.isLt]

/-- A vector `t` of a tensor product of modules is the image of the highest weight vector of a
module `V(n)` under a linear map that commutes with the `F_i`, if `F_i ^ (n i + 1)` kills `t`. -/
theorem exists_map_vector_eq (lam : Fin l → I → ℕ) (n : I → ℕ)
    (t : ⨂[RatFunc ℚ] m, Carrier C (lam m))
    (ht : ∀ i, (piTensorFBar C lam i ^ (n i + 1)) t = 0) :
    ∃ φ : Carrier C n →ₗ[RatFunc ℚ] ⨂[RatFunc ℚ] m, Carrier C (lam m),
      (∀ i x, φ (opF C n i x) = piTensorFBar C lam i (φ x)) ∧ φ (Carrier.vector C n) = t := by
  have hθ (i : I) : lowerUpToV C lam l (LusztigAlgebraB.theta C i) = piTensorFBar C lam i := by
    rw [← lowerGenBar_eq_piTensorFBar]
    exact FreeAlgebra.lift_ι_apply _ _
  let g : LusztigAlgebraB C →ₗ[RatFunc ℚ] ⨂[RatFunc ℚ] m, Carrier C (lam m) :=
    LinearMap.applyₗ t ∘ₗ (lowerUpToV C lam l).toLinearMap
  have hg : (relations C n).restrictScalars (RatFunc ℚ) ≤ LinearMap.ker g := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      change lowerUpToV C lam l (LusztigAlgebraB.theta C i ^ (n i + 1)) t = 0
      rw [map_pow, hθ, ht]
    | zero => exact Submodule.zero_mem _
    | add u w _ _ hu hw => exact Submodule.add_mem _ hu hw
    | smul a u _ hu =>
      change lowerUpToV C lam l (a * u) t = 0
      rw [map_mul, Module.End.mul_apply, show lowerUpToV C lam l u t = 0 from hu, map_zero]
  refine ⟨Submodule.liftQ _ g hg ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ) (relations C n)).symm.toLinearMap,
    fun i x => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change lowerUpToV C lam l (LusztigAlgebraB.theta C i * u) t =
      piTensorFBar C lam i (lowerUpToV C lam l u t)
    rw [map_mul, hθ, Module.End.mul_apply]
  · change lowerUpToV C lam l 1 t = t
    rw [map_one, Module.End.one_apply]

/-- The generator `F_i` acts on `V(λ₁) ⊗ V(λ₂)` by a locally nilpotent operator. -/
theorem exists_piTensorFBar_pow_eq_zero (lam : Fin 2 → I → ℕ) (i : I)
    (t : ⨂[RatFunc ℚ] m, Carrier C (lam m)) :
    ∃ N : ℕ, ∀ k, N ≤ k → (piTensorFBar C lam i ^ k) t = 0 := by
  have h (k : ℕ) : finTwoEquiv (fun m => Carrier C (lam m)) ((piTensorFBar C lam i ^ k) t) =
      (pairLower C (lam 0) (lam (Fin.succ 0)) i ^ k)
        (finTwoEquiv (fun m => Carrier C (lam m)) t) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih,
        finTwoEquiv_piTensorFBar]
  obtain ⟨N, hN⟩ := exists_pairLower_pow_eq_zero C _ _ i
    (finTwoEquiv (fun m => Carrier C (lam m)) t)
  refine ⟨N, fun k hk => (finTwoEquiv fun m => Carrier C (lam m)).injective ?_⟩
  rw [h, ← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, hN, map_zero, map_zero]

end QuantumGroup.IntegrableModule.RootForm

namespace QuantumGroup.IntegrableModule

open PiTensorProduct FurtherNotions.TensorBar

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- The module `V(μ)` of a dominant weight `μ`. -/
abbrev ofDominant (μ : {μ // W.IsDominant μ}) : Type _ :=
  IntegrableModule W μ.1 μ.2

variable {l : ℕ} (lam : Fin (l + 2) → {μ // W.IsDominant μ}) {ν : {μ // W.IsDominant μ}}

/-- The recursion `Θ^(ℓ) = (Θ^(2) ⊗ 1) (Δ ⊗ 1) (Θ^(ℓ-1))` for the quasi-R-matrix of
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, with `λ_m = lam m`.  Let `φ` be a linear map from a module `V(ν)` to
`V(λ₁) ⊗ V(λ₂)` that commutes with the `F_i`, which act on `V(λ₁) ⊗ V(λ₂)` through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`.  Then `Θ^(ℓ) (φ ⊗ 1) = (Θ^(2) φ ⊗ 1) Θ^(ℓ-1)`, where `Θ^(ℓ-1)` is the
quasi-R-matrix of `V(ν) ⊗ V(λ₃) ⊗ ⋯ ⊗ V(λ_ℓ)`.  By `exists_map_vector_eq` the maps `φ` reach every
vector of `V(λ₁) ⊗ V(λ₂)`. -/
theorem quasiR_recursion
    (φ : ofDominant W ν →ₗ[RatFunc ℚ] ⨂[RatFunc ℚ] m, ofDominant W (![lam 0, lam 1] m))
    (hφ : ∀ i x, φ (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum i • x) = actF W _ (fun m => (![lam 0, lam 1] m).2) i (φ x)) :
    quasiR W _ (fun m => (lam m).2) ∘ₗ @splitFirst (RatFunc ℚ) _ _ _ (ofDominant W) _ _ lam _ φ =
      @splitFirst (RatFunc ℚ) _ _ _ (ofDominant W) _ _ lam _
          (quasiR W _ (fun m => (![lam 0, lam 1] m).2) ∘ₗ φ) ∘ₗ
        quasiR W _ fun m =>
          ((Fin.cons ν fun m => lam m.succ.succ : Fin (l + 1) → {μ // W.IsDominant μ}) m).2 :=
  RootForm.quasiR_splitFirst C (fun μ : {μ // W.IsDominant μ} => labels W μ.1) lam φ fun i x =>
    (congrArg φ (uq_F_smul_eq_opF W ν.1 ν.2 i x)).symm.trans
      ((hφ i x).trans (LinearMap.congr_fun (actF_eq W _ _ i) (φ x)))

/-- Each vector `t` of `V(λ₁) ⊗ V(λ₂)` is the image of the highest weight vector of `V(ν)` under a
linear map that commutes with the `F_i`, which act on `V(λ₁) ⊗ V(λ₂)` through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, if the numbers `⟨h_i, ν⟩` are large. -/
theorem exists_map_vector_eq (mu : Fin 2 → {μ // W.IsDominant μ})
    (t : ⨂[RatFunc ℚ] m, ofDominant W (mu m)) :
    ∃ N : I → ℕ, ∀ ν : {μ // W.IsDominant μ}, (∀ i, (N i : ℤ) ≤ W.coroot i ν.1) →
      ∃ φ : ofDominant W ν →ₗ[RatFunc ℚ] ⨂[RatFunc ℚ] m, ofDominant W (mu m),
        (∀ i x, φ (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          W.torusDatum i • x) = actF W _ (fun m => (mu m).2) i (φ x)) ∧
        φ (vector W ν.1 ν.2) = t := by
  choose N hN using fun i =>
    RootForm.exists_piTensorFBar_pow_eq_zero C (fun m => labels W (mu m).1) i t
  refine ⟨N, fun ν hν => ?_⟩
  obtain ⟨φ, hφ, ht⟩ := RootForm.exists_map_vector_eq C (fun m => labels W (mu m).1)
    (labels W ν.1) t fun i => hN i _ (Nat.le_succ_of_le (Int.le_toNat (ν.2 i) |>.mpr (hν i)))
  exact ⟨φ, fun i x => (congrArg φ (uq_F_smul_eq_opF W ν.1 ν.2 i x)).trans
    ((hφ i x).trans (LinearMap.congr_fun (actF_eq W _ _ i) (φ x)).symm), ht⟩

end QuantumGroup.IntegrableModule
