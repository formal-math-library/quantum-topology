/-
Inverses of pseudonatural equivalences.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Pseudonatural equivalences are equivalences of pseudofunctors

A pseudonatural transformation whose components are equivalences has an inverse up to isomorphism.

## Main results

* `StatementNotions.exists_equivalence_of_isIso`: a 1-morphism with an invertible class is an
  equivalence.
* `StatementNotions.exists_inverse`: a pseudonatural equivalence has an inverse.
* `StatementNotions.exists_adjoint_inverse`: a pseudonatural equivalence has an adjoint inverse.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

open HomotopyOneCategory

variable {B : Type*} [Bicategory B]

/-- A 1-morphism with an invertible class is an equivalence. -/
theorem exists_equivalence_of_isIso {a b : B} (f : a ⟶ b) [IsIso (homMk f)] :
    ∃ e : a ≌ b, e.hom = f := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep (inv (homMk f))
  have h : homMk f ≫ homMk g = 𝟙 _ := (congrArg _ hg).trans (IsIso.hom_inv_id _)
  have h' : homMk g ≫ homMk f = 𝟙 _ := (congrArg (· ≫ _) hg).trans (IsIso.inv_hom_id _)
  exact ⟨.mkOfAdjointifyCounit (homMk_eq_iff.1 h).some.symm (homMk_eq_iff.1 h').some, rfl⟩

variable {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- A pseudonatural equivalence has an inverse up to isomorphism. -/
theorem exists_inverse {θ : F ⟶ G} (h : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence θ) :
    ∃ θ' : G ⟶ F, Nonempty (𝟙 F ≅ θ ≫ θ') ∧ Nonempty (θ' ≫ θ ≅ 𝟙 G) := by
  choose e he using h
  obtain ⟨app, naturality, h₁, h₂, h₃⟩ := θ
  obtain rfl : app = fun X => (e X).hom := funext fun X => (he X).symm
  let E := Pseudofunctor.equivalenceOfApp e naturality h₁ h₂ h₃
  exact ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

/-- A pseudonatural equivalence has an adjoint inverse. -/
theorem exists_adjoint_inverse {θ : F ⟶ G}
    (h : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence θ) :
    ∃ (θ' : G ⟶ F) (η : 𝟙 F ≅ θ ≫ θ') (ε : θ' ≫ θ ≅ 𝟙 G),
      leftZigzagIso η ε = λ_ θ ≪≫ (ρ_ θ).symm :=
  have ⟨θ', ⟨η⟩, ⟨ε⟩⟩ := exists_inverse h
  ⟨θ', η, adjointifyCounit η ε, adjointifyCounit_left_triangle η ε⟩

end StatementNotions
