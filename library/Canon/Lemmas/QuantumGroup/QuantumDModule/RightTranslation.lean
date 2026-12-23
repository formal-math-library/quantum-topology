/-
The right translations in Jordan's algebra of differential operators.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.EntrywiseAction
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionCoaction

/-!
# Right translations

In Jordan's algebra `D_U` the subalgebra `U` acts by left translations.  The locally finite part
`U'` also acts by right translations: if `y ↦ y₍₀₎ ⊗ y₍₁₎` is the coaction of the functions on `U'`,
then `E(y) = y₍₁₎ S(y₍₀₎)` is an algebra map `E : U' → D_U` whose values commute with `U`
(`DiffOp.existsUnique_rightTranslation`).
-/

open TensorProduct WithConv Coalgebra QuantumGroup.QuiverFrobenius FurtherTheory

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- The value of the contraction `u ⊗ d ↦ d S(u)`. -/
theorem contract_id_tmul (u : U) (d : 𝓡.DiffOp) :
    contract 𝓡 LinearMap.id (u ⊗ₜ[k] d) = d * ofU 𝓡 (HopfAlgebra.antipode k u) := rfl

/-- The contraction along a map `f` to `U`. -/
theorem contract_rTensor {W : Type*} [AddCommGroup W] [Module k W] (f : W →ₗ[k] U)
    (t : W ⊗[k] 𝓡.DiffOp) :
    contract 𝓡 LinearMap.id (f.rTensor 𝓡.DiffOp t) = contract 𝓡 f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul v d => rfl

/-- An element of `U ⊗ D_U` that commutes with `x₍₂₎ ⊗ x₍₁₎` contracts to an element that commutes
with `U`. -/
theorem commute_contract {t : U ⊗[k] 𝓡.DiffOp}
    (h : ∀ x : U, Commute t (Algebra.TensorProduct.map (AlgHom.id k U) (ofU 𝓡)
      (TensorProduct.comm k U U (Coalgebra.comul x)))) (x : U) :
    Commute (ofU 𝓡 x) (contract 𝓡 LinearMap.id t) := by
  set e := contract 𝓡 LinearMap.id t with he
  have h₁ : ∀ s : U ⊗[k] 𝓡.DiffOp, ∀ x, contract 𝓡 LinearMap.id
      (s * Algebra.TensorProduct.map (AlgHom.id k U) (ofU 𝓡)
        (TensorProduct.comm k U U (Coalgebra.comul x))) =
          (Coalgebra.counit x : k) • contract 𝓡 LinearMap.id s := fun s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, smul_add, hp, hq]
    | tmul u d =>
      have e := congrArg (fun y => d * ofU 𝓡 y * ofU 𝓡 (HopfAlgebra.antipode k u))
        (HopfAlgebra.sum_mul_antipode_eq_smul (R := k) (ℛ k x))
      rw [← (ℛ k x).eq]
      simpa [Finset.mul_sum, Finset.sum_mul, contract_id_tmul, mul_assoc,
        HopfAlgebra.antipode_mul_antidistrib] using e
  have h₂ : ∀ s : U ⊗[k] 𝓡.DiffOp, ∀ x, contract 𝓡 LinearMap.id
      (Algebra.TensorProduct.map (AlgHom.id k U) (ofU 𝓡)
        (TensorProduct.comm k U U (Coalgebra.comul x)) * s) =
          ∑ i ∈ (ℛ k x).index, ofU 𝓡 ((ℛ k x).left i) * contract 𝓡 LinearMap.id s *
            ofU 𝓡 (HopfAlgebra.antipode k ((ℛ k x).right i)) := fun s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, add_mul, map_add, Finset.sum_add_distrib, hp, hq]
    | tmul u d =>
      conv_lhs => rw [← (ℛ k x).eq]
      simp [Finset.sum_mul, contract_id_tmul, mul_assoc, HopfAlgebra.antipode_mul_antidistrib]
  have key : (convUnit (ofU 𝓡)).val * constHom e * (convUnit (ofU 𝓡))⁻¹.val = constHom e :=
    WithConv.ext <| LinearMap.ext fun x => by
      rw [(ℛ k x).convMul_apply]
      refine (Finset.sum_congr rfl fun i _ => congrArg (· * _) (mul_constHom_apply e _ _)).trans ?_
      exact (h₂ t x).symm.trans ((congrArg _ (h x).eq.symm).trans (h₁ t x))
  have h' := congrArg (fun f : WithConv (U →ₗ[k] 𝓡.DiffOp) => f.ofConv x)
    ((Units.mul_inv_eq_iff_eq_mul _).1 key)
  exact ((mul_constHom_apply e _ x).symm.trans h').trans (constHom_mul_apply e _ x)

/-- The contraction of a product whose second factor contracts into the commutant of `U`. -/
theorem contract_mul {t : U ⊗[k] 𝓡.DiffOp}
    (h : ∀ x, Commute (ofU 𝓡 x) (contract 𝓡 LinearMap.id t)) (s : U ⊗[k] 𝓡.DiffOp) :
    contract 𝓡 LinearMap.id (s * t) =
      contract 𝓡 LinearMap.id s * contract 𝓡 LinearMap.id t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]
  | tmul u d =>
    rw [contract_id_tmul, mul_assoc, (h _).eq, ← mul_assoc]
    generalize t = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, mul_add, map_add, hp, hq]
    | tmul v e =>
      simp [contract_id_tmul, mul_assoc, HopfAlgebra.antipode_mul_antidistrib]

variable {𝓡} in
/-- The map `E` with these values is `E(y) = y₍₁₎ S(y₍₀₎)`. -/
theorem eq_contract {E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp}
    {δ : (locallyFinitePart k U).1 →ₐ[k] U ⊗[k] 𝓡.DiffOp}
    (hE : ∀ (W) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
        E (f w) = contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)))
    (hδ : ∀ (W) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
        δ (f w) = ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f).rTensor 𝓡.DiffOp
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)))
    (y : (locallyFinitePart k U).1) : E y = contract 𝓡 LinearMap.id (δ y) := by
  obtain ⟨W, f, hW, hf, w, rfl⟩ :=
    (LOperators.hasEnoughModules (𝓡 := 𝓡)).exists_image_locallyFinitePart y
  rw [hE W hW f hf, hδ W hW f hf, contract_rTensor]

/-- **The right translations.** -/
theorem existsUnique_rightTranslation : ∃! E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp,
    (∀ (W) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
        E (f w) = contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW))) ∧
      ∀ x y, Commute (ofU 𝓡 x) (E y) := by
  obtain ⟨δ, hδ, hf⟩ := exists_functionCoaction 𝓡
  have hc : ∀ x y, Commute (ofU 𝓡 x) (contract 𝓡 LinearMap.id (δ y)) := fun x y =>
    commute_contract 𝓡 (fun x => ext_of_map 𝓡 fun Z hZ =>
      (functionUnit 𝓡 Z hZ).isUnit.mul_right_cancel (by
        have e : ∀ r : U ⊗[k] U, Algebra.TensorProduct.map Z.ρ (AlgHom.id k _)
            (Algebra.TensorProduct.map (AlgHom.id k U) (ofU 𝓡) r) =
              Algebra.TensorProduct.map Z.ρ (ofU 𝓡) r := fun r => by
          induction r using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, hp, hq]
          | tmul a b => rfl
        rw [val_functionUnit, map_mul, map_mul, e, mul_assoc, ← functionMatrix_mul, ← mul_assoc,
          hδ, mul_assoc _ _ (functionMatrix 𝓡 Z hZ), hδ,
          ← mul_assoc (Algebra.TensorProduct.map Z.ρ (ofU 𝓡) _), ← functionMatrix_mul, mul_assoc,
          mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, one_mul, mul_one])) x
  refine ⟨AlgHom.ofLinearMap (contract 𝓡 LinearMap.id ∘ₗ δ.toLinearMap) ?_ fun x y => ?_,
    ⟨fun W hW f h w => ?_, hc⟩, fun E hE => AlgHom.ext (eq_contract hE.1 hf)⟩
  · simp [Algebra.TensorProduct.one_def, contract_id_tmul]
  · exact (congrArg _ (map_mul δ x y)).trans (contract_mul 𝓡 (fun z => hc z y) _)
  · exact (congrArg (contract 𝓡 LinearMap.id) (hf W hW f h w)).trans (contract_rTensor 𝓡 _ _)

end Hopf.RibbonCompletion.DiffOp
