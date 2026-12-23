import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.HigherCategory.SegalSpace.HomotopyFunctor
import Canon.Other.Proofs.Lemmas.Category.Braided.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.HomotopyCategory

/-!
# Homotopy categories along completions of symmetric monoidal Segal spaces

A completion induces a braided equivalence of symmetric monoidal homotopy categories, whose
quasi-inverse is braided, with monoidal unit and counit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace GammaSpace

variable {A B : GammaSpace.{0} 1} {hA : A.IsSymmetricMonoidalNFoldSegalSpace}
  {hB : B.IsSymmetricMonoidalNFoldSegalSpace} {η : A ⟶ B}

/-- A completion induces an equivalence of homotopy categories. -/
theorem IsCompletion.isEquivalence_homotopyMap (hη : IsCompletion η) :
    (homotopyMap (hA := hA) (hB := hB) η).IsEquivalence :=
  MultiSimplicialSpace.IsCompletion.isEquivalence_homotopyCategoryMap (hη.level 1) (fun _ ↦ ⦋0⦌)

variable (hA hB) in
/-- The functor of homotopy categories of a completion, as an equivalence. -/
noncomputable def IsCompletion.homotopyEquivalence (hη : IsCompletion η) :
    A.HomotopyCategory hA ≌ B.HomotopyCategory hB :=
  have := hη.isEquivalence_homotopyMap (hA := hA) (hB := hB)
  (homotopyMap η).asEquivalence

noncomputable instance (hη : IsCompletion η) : (hη.homotopyEquivalence hA hB).functor.Braided :=
  inferInstanceAs (homotopyMap (hA := hA) (hB := hB) η).Braided

/-- The quasi-inverse is monoidal. -/
noncomputable instance (hη : IsCompletion η) : (hη.homotopyEquivalence hA hB).inverse.Monoidal :=
  (hη.homotopyEquivalence hA hB).inverseMonoidal

set_option backward.isDefEq.respectTransparency false in
/-- The unit and counit are compatible with the monoidal structures. -/
instance (hη : IsCompletion η) : (hη.homotopyEquivalence hA hB).IsMonoidal :=
  let e := hη.homotopyEquivalence hA hB
  letI := e.inverseMonoidal
  (inferInstance : e.IsMonoidal)

/-- The quasi-inverse is braided. -/
noncomputable instance (hη : IsCompletion η) : (hη.homotopyEquivalence hA hB).inverse.Braided :=
  inverseBraided (hη.homotopyEquivalence hA hB)

/-- The unit is monoidal. -/
theorem IsCompletion.isMonoidal_unit (hη : IsCompletion η) :
    NatTrans.IsMonoidal (hη.homotopyEquivalence hA hB).unit :=
  inferInstanceAs (NatTrans.IsMonoidal (hη.homotopyEquivalence hA hB).toAdjunction.unit)

/-- The counit is monoidal. -/
theorem IsCompletion.isMonoidal_counit (hη : IsCompletion η) :
    NatTrans.IsMonoidal (hη.homotopyEquivalence hA hB).counit :=
  inferInstanceAs (NatTrans.IsMonoidal (hη.homotopyEquivalence hA hB).toAdjunction.counit)

/-- A completion has a braided inverse on homotopy categories. -/
theorem IsCompletion.exists_braided_inverse (hη : IsCompletion η) :
    ∃ (G : B.HomotopyCategory hB ⥤ A.HomotopyCategory hA) (_ : G.Braided)
      (u : 𝟭 _ ≅ homotopyMap (hA := hA) (hB := hB) η ⋙ G)
      (c : G ⋙ homotopyMap (hA := hA) (hB := hB) η ≅ 𝟭 _),
      NatTrans.IsMonoidal u.hom ∧ NatTrans.IsMonoidal c.hom :=
  ⟨_, inferInstance, (hη.homotopyEquivalence hA hB).unitIso,
    (hη.homotopyEquivalence hA hB).counitIso, hη.isMonoidal_unit, hη.isMonoidal_counit⟩

end GammaSpace

end Canon
