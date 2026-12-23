/-
The 2-unitors of a tricategory with one object are those of a monoidal bicategory.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.TwoUnitorModifications
import Canon.Lemmas.StatementNotions.Tricategory.ConstantUnit
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors

/-!
# 2-unitors with one object

The composition of 1-morphisms of a tricategory with one object is the tensor product of a monoidal
bicategory, and the identity is its unit. The 2-unitors are triples of invertible modifications
between composites of the unitors and the associator.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

open CategoryTheory.Bicategory.TwoUnitors

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)

/-- With one object, a `StatementNotions.TricategoryTwoUnitors` consists of the 2-unitors of the
monoidal bicategory whose tensor product is the composition of 1-morphisms. It is a triple of
invertible modifications, from `l_A ⊗ B` to `l_{A ⊗ B} ∘ a_{I,A,B}`, from `r_A ⊗ B` to
`(A ⊗ l_B) ∘ a_{A,I,B}` and from `r_{A ⊗ B}` to `(A ⊗ r_B) ∘ a_{A,B,I}`, with the same
components. -/
theorem exists_equiv_monoidal_twoUnitors :
    ∃ e : @TricategoryTwoUnitors PUnit.{1} (fun _ _ => M) (fun _ _ => inferInstance)
          (fun _ _ _ => S.tensor) (fun _ => .constPt U.unit) (fun _ _ _ _ => S.associator)
          (fun _ _ => constantLeft U.leftUnitor) (fun _ _ => constantRight U.rightUnitor) ≃
        (leftEdge U ≅ leftPath U) × (middleEdge U ≅ middlePath U) × (rightEdge U ≅ rightPath U),
      ∀ ν A B, (e ν).1.hom.as.app (A, B) =
            (@TricategoryTwoUnitors.left _ _ _ _ _ _ _ _ ν ⟨⟩ ⟨⟩ ⟨⟩ A B).hom ∧
          (e ν).2.1.hom.as.app (A, B) =
            (@TricategoryTwoUnitors.middle _ _ _ _ _ _ _ _ ν ⟨⟩ ⟨⟩ ⟨⟩ A B).hom ∧
          (e ν).2.2.hom.as.app (A, B) =
            (@TricategoryTwoUnitors.right _ _ _ _ _ _ _ _ ν ⟨⟩ ⟨⟩ ⟨⟩ A B).hom :=
  ⟨{ toFun ν := equivModifications U ⟨ν.left (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩), ν.left_naturality,
        ν.middle (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩), ν.middle_naturality,
        ν.right (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩), ν.right_naturality⟩
     invFun e := ⟨((equivModifications U).symm e).lambda,
        ((equivModifications U).symm e).lambda_naturality, ((equivModifications U).symm e).mu,
        ((equivModifications U).symm e).mu_naturality, ((equivModifications U).symm e).rho,
        ((equivModifications U).symm e).rho_naturality⟩ }, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

end StatementNotions
