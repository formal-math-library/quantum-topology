/-
The vector comodule of `O_q(SL_2)` is its own dual.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.VerlindeSL.TensorSquare

/-!
# The vector comodule of `O_q(SL_2)` is its own dual

The evaluation `cap` and the coevaluation `cup` of the vector comodule of `O_q(SL_2)` satisfy both
zigzag identities up to the scalar `-q⁻¹` (`VerlindeSL.whiskerLeft_cup_comp_cap_whiskerRight`,
`VerlindeSL.cup_whiskerRight_comp_whiskerLeft_cap`).

* `VerlindeSL.exactPairingVectorComodule`: so the vector comodule is its own dual, with evaluation
  `cap` and coevaluation `-q` times `cup`.
* `VerlindeSL.Ver.nonempty_exactPairing_vector_two`: so is the vector object of the Verlinde
  category.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

open scoped TensorProduct in
/-- The zigzag of the coevaluation and the evaluation of the vector comodule of `O_q(SL_2)` is
the scalar `-q⁻¹`: the composite `V ⊗ 𝟙 ⟶ V ⊗ (V ⊗ V) ⟶ (V ⊗ V) ⊗ V ⟶ 𝟙 ⊗ V ⟶ V` is `-q⁻¹`
times the right unit isomorphism. -/
theorem whiskerLeft_cup_comp_cap_whiskerRight (q : ℂˣ) :
    (OqSL.vectorComodule q 2 ◁ cup q) ≫
        (α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).inv ≫
          (cap q ▷ OqSL.vectorComodule q 2) ≫ (λ_ (OqSL.vectorComodule q 2)).hom =
      (-(↑q⁻¹ : ℂ)) • (ρ_ (OqSL.vectorComodule q 2)).hom := by
  apply FDComod.hom_ext
  apply TensorProduct.ext'
  intro v c
  have key : ∀ x y : Fin 2 → ℂ,
      FDComod.Hom.toLinearMap
        ((α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).inv ≫
          (cap q ▷ OqSL.vectorComodule q 2) ≫ (λ_ (OqSL.vectorComodule q 2)).hom)
        (v ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) = capLin q (v ⊗ₜ[ℂ] x) • y := fun x y => rfl
  have h1 : FDComod.Hom.toLinearMap
      ((OqSL.vectorComodule q 2 ◁ cup q) ≫
        (α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).inv ≫
          (cap q ▷ OqSL.vectorComodule q 2) ≫ (λ_ (OqSL.vectorComodule q 2)).hom)
      (v ⊗ₜ[ℂ] c) =
      FDComod.Hom.toLinearMap
        ((α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).inv ≫
          (cap q ▷ OqSL.vectorComodule q 2) ≫ (λ_ (OqSL.vectorComodule q 2)).hom)
        (v ⊗ₜ[ℂ] (c • cupVec q)) := rfl
  have h2 : FDComod.Hom.toLinearMap ((-(↑q⁻¹ : ℂ)) • (ρ_ (OqSL.vectorComodule q 2)).hom)
      (v ⊗ₜ[ℂ] c) = (-(↑q⁻¹ : ℂ)) • c • v := rfl
  have hG : ∀ cc : ℂ, FDComod.Hom.toLinearMap
      ((α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).inv ≫
        (cap q ▷ OqSL.vectorComodule q 2) ≫ (λ_ (OqSL.vectorComodule q 2)).hom)
      ((v : Fin 2 → ℂ) ⊗ₜ[ℂ] (cc • cupVec q)) = (-(↑q⁻¹ : ℂ)) • cc • (v : Fin 2 → ℂ) := by
    intro cc
    have e : (v : Fin 2 → ℂ) ⊗ₜ[ℂ] (cc • cupVec q) =
        cc • ((v : Fin 2 → ℂ) ⊗ₜ[ℂ]
          ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ))) -
        (cc * (↑q⁻¹ : ℂ)) • ((v : Fin 2 → ℂ) ⊗ₜ[ℂ]
          ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) := by
      rw [cupVec, smul_sub, smul_smul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]
    rw [e, map_sub, map_smul, map_smul, key, key, capLin_tmul, capLin_tmul]
    funext k
    fin_cases k <;> simp <;> ring
  rw [h1, h2]
  exact hG c

open scoped TensorProduct in
/-- The other zigzag of the coevaluation and the evaluation of the vector comodule of
`O_q(SL_2)` is the scalar `-q⁻¹` too: the composite
`𝟙 ⊗ V ⟶ (V ⊗ V) ⊗ V ⟶ V ⊗ (V ⊗ V) ⟶ V ⊗ 𝟙 ⟶ V` is `-q⁻¹` times the left unit isomorphism. -/
theorem cup_whiskerRight_comp_whiskerLeft_cap (q : ℂˣ) :
    (cup q ▷ OqSL.vectorComodule q 2) ≫
        (α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).hom ≫
          (OqSL.vectorComodule q 2 ◁ cap q) ≫ (ρ_ (OqSL.vectorComodule q 2)).hom =
      (-(↑q⁻¹ : ℂ)) • (λ_ (OqSL.vectorComodule q 2)).hom := by
  apply FDComod.hom_ext
  apply TensorProduct.ext'
  intro c v
  have key : ∀ x y : Fin 2 → ℂ,
      FDComod.Hom.toLinearMap
        ((α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).hom ≫
          (OqSL.vectorComodule q 2 ◁ cap q) ≫ (ρ_ (OqSL.vectorComodule q 2)).hom)
        ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] v) = capLin q (y ⊗ₜ[ℂ] v) • x := fun x y => rfl
  have h1 : FDComod.Hom.toLinearMap
      ((cup q ▷ OqSL.vectorComodule q 2) ≫
        (α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).hom ≫
          (OqSL.vectorComodule q 2 ◁ cap q) ≫ (ρ_ (OqSL.vectorComodule q 2)).hom)
      (c ⊗ₜ[ℂ] v) =
      FDComod.Hom.toLinearMap
        ((α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).hom ≫
          (OqSL.vectorComodule q 2 ◁ cap q) ≫ (ρ_ (OqSL.vectorComodule q 2)).hom)
        ((c • cupVec q) ⊗ₜ[ℂ] v) := rfl
  have h2 : FDComod.Hom.toLinearMap ((-(↑q⁻¹ : ℂ)) • (λ_ (OqSL.vectorComodule q 2)).hom)
      (c ⊗ₜ[ℂ] v) = (-(↑q⁻¹ : ℂ)) • c • v := rfl
  have hG : ∀ cc : ℂ, FDComod.Hom.toLinearMap
      ((α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).hom ≫
        (OqSL.vectorComodule q 2 ◁ cap q) ≫ (ρ_ (OqSL.vectorComodule q 2)).hom)
      ((cc • cupVec q) ⊗ₜ[ℂ] (v : Fin 2 → ℂ)) = (-(↑q⁻¹ : ℂ)) • cc • (v : Fin 2 → ℂ) := by
    intro cc
    have e : (cc • cupVec q) ⊗ₜ[ℂ] (v : Fin 2 → ℂ) =
        cc • (((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) ⊗ₜ[ℂ]
          (v : Fin 2 → ℂ)) -
        (cc * (↑q⁻¹ : ℂ)) • (((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) ⊗ₜ[ℂ]
          (v : Fin 2 → ℂ)) := by
      rw [cupVec, smul_sub, smul_smul, TensorProduct.sub_tmul]
      simp only [TensorProduct.smul_tmul']
    rw [e, map_sub, map_smul, map_smul, key, key, capLin_tmul, capLin_tmul]
    funext k
    fin_cases k <;> simp <;> ring
  rw [h1, h2]
  exact hG c

/-- The vector comodule of `O_q(SL_2)` is its own dual, on both sides: the exact pairing with
coevaluation `-q` times `cup` and evaluation `cap`. -/
@[instance_reducible]
noncomputable def exactPairingVectorComodule (q : ℂˣ) :
    ExactPairing (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) where
  coevaluation' := (-(q : ℂ)) • cup q
  evaluation' := cap q
  coevaluation_evaluation' := by
    have h : (OqSL.vectorComodule q 2 ◁ cup q) ≫
        (α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).inv ≫
          (cap q ▷ OqSL.vectorComodule q 2) =
        (-(↑q⁻¹ : ℂ)) • ((ρ_ (OqSL.vectorComodule q 2)).hom ≫
          (λ_ (OqSL.vectorComodule q 2)).inv) := by
      rw [← cancel_mono (λ_ (OqSL.vectorComodule q 2)).hom]
      simp only [Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id]
      exact whiskerLeft_cup_comp_cap_whiskerRight q
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, h, smul_smul]
    simp
  evaluation_coevaluation' := by
    have h : (cup q ▷ OqSL.vectorComodule q 2) ≫
        (α_ (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2) (OqSL.vectorComodule q 2)).hom ≫
          (OqSL.vectorComodule q 2 ◁ cap q) =
        (-(↑q⁻¹ : ℂ)) • ((λ_ (OqSL.vectorComodule q 2)).hom ≫
          (ρ_ (OqSL.vectorComodule q 2)).inv) := by
      rw [← cancel_mono (ρ_ (OqSL.vectorComodule q 2)).hom]
      simp only [Category.assoc, Linear.smul_comp, Iso.inv_hom_id, Category.comp_id]
      exact cup_whiskerRight_comp_whiskerLeft_cap q
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, h, smul_smul]
    simp

/-- The vector object of the Verlinde category of `SL_2` is its own dual, on both sides. -/
theorem Ver.nonempty_exactPairing_vector_two (q : ℂˣ) :
    Nonempty (ExactPairing
      ((negligibleIdeal q 2).quotientFunctor.obj
        ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩)
      ((negligibleIdeal q 2).quotientFunctor.obj
        ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩)) :=
  let _ := exactPairingVectorComodule q
  let _ : ExactPairing (⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ :
      (tilting q 2).FullSubcategory) ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ :=
    (tilting q 2).exactPairingFullSubcategory _ _
  ⟨Functor.Monoidal.mapExactPairing (negligibleIdeal q 2).quotientFunctor _ _⟩

end VerlindeSL
