/-
The duals of morphisms and of tensor products of weight representations.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.Published3.QuantumGroup.ProjectiveWeightRep

/-!
# Duals of finitely generated projective weight representations

* `ProjectiveWeightRep.dual_apply`: the dual of a morphism is its transpose.
* `ProjectiveWeightRep.tensor_evaluation_apply`: the evaluation of the dual `N* ⊗ M*` of a tensor
  product `M ⊗ N`.
* `ProjectiveWeightRep.rightDualTensorIso_inv_comp_evaluation`: the comparison of this dual with the
  chosen dual of `M ⊗ N` respects the evaluations.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace Published3.QuantumGroup.ProjectiveWeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  {M N : ProjectiveWeightRep D k q}

/-- The dual of a morphism is its transpose. -/
theorem dual_apply (g : M ⟶ N) (f : Module.Dual k N.obj.V) (v : M.obj.V) :
    (show Module.Dual k M.obj.V from (gᘁ).hom.1 f) v = f (g.hom.1 v) :=
  congrArg (fun t : (Nᘁ : ProjectiveWeightRep D k q) ⊗ M ⟶ 𝟙_ (ProjectiveWeightRep D k q) =>
    t.hom.1 (f ⊗ₜ[k] v)) (rightAdjointMate_comp_evaluation g)

variable (M N)

/-- The evaluation of the dual `N* ⊗ M*` of a tensor product `M ⊗ N` on pure tensors:
`(g ⊗ f) ⊗ (v ⊗ w) ↦ f v * g w`. -/
theorem tensor_evaluation_apply (g : Module.Dual k N.obj.V) (f : Module.Dual k M.obj.V)
    (v : M.obj.V) (w : N.obj.V) :
    (ε_ (M ⊗ N) ((Nᘁ : ProjectiveWeightRep D k q) ⊗ (Mᘁ : ProjectiveWeightRep D k q))).hom.1
      ((g ⊗ₜ[k] f) ⊗ₜ[k] (v ⊗ₜ[k] w)) = f v * g w := by
  rw [ExactPairing.tensor_evaluation_eq]
  change g (f v • w) = f v * g w
  rw [map_smul, smul_eq_mul]

/-- The inverse of the comparison `(M ⊗ N)* ≅ N* ⊗ M*` carries the evaluation of the dual of `M ⊗ N`
to the evaluation of the tensor product of the duals. -/
theorem rightDualTensorIso_inv_comp_evaluation :
    (rightDualTensorIso M N).inv ▷ (M ⊗ N) ≫ ε_ (M ⊗ N) ((M ⊗ N)ᘁ : ProjectiveWeightRep D k q) =
      ε_ (M ⊗ N) ((Nᘁ : ProjectiveWeightRep D k q) ⊗ (Mᘁ : ProjectiveWeightRep D k q)) :=
  PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (ExactPairing.tensor (X₁ := M) (X₂ := N) (Y₁ := (Mᘁ : ProjectiveWeightRep D k q))
      (Y₂ := (Nᘁ : ProjectiveWeightRep D k q))) HasRightDual.exact

end Published3.QuantumGroup.ProjectiveWeightRep
