import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Exact
import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# Restriction to the product of two objects of a site

The restriction of sheaves of modules to an object of a site can be extended by zero. If one does
this for two objects one after the other, the result is the restriction to the product of the
objects, extended by zero.

## Main result

* `WebsterWilliamson.nonempty_extendedRestriction_comp`
-/

open CategoryTheory MonoidalCategory Functor

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R]

/-- A tensor product of local isomorphisms is a local isomorphism. -/
instance isMonoidal_W : (J.W (A := ModuleCat.{0} R)).IsMonoidal :=
  GrothendieckTopology.W.transport_isMonoidal J _
    ((equivSmallModel.{0} C).inverse.inducedTopology J) (equivSmallModel.{0} C).inverse

/-- The sheaf of a tensor product with the sheaf of a presheaf is the sheaf of the tensor product
with the presheaf. -/
theorem nonempty_tensorLeft_comp (P Q : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    Nonempty ((sheafToPresheaf J _ ⋙ tensorLeft Q ⋙ presheafToSheaf J _) ⋙
        sheafToPresheaf J _ ⋙ tensorLeft P ⋙ presheafToSheaf J _ ≅
      sheafToPresheaf J _ ⋙ tensorLeft (P ⊗ Q) ⋙ presheafToSheaf J _) := by
  let α := whiskerLeft (sheafToPresheaf J _ ⋙ tensorLeft Q)
    (whiskerRight (sheafificationAdjunction J (ModuleCat.{0} R)).unit
      (tensorLeft P ⋙ presheafToSheaf J _))
  have (K : Sheaf J (ModuleCat.{0} R)) : IsIso (α.app K) :=
    (J.W_iff _).1 (MorphismProperty.whiskerLeft_mem J.W P _ (J.W_toSheafify (Q ⊗ K.obj)))
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨(asIso α).symm ≪≫ isoWhiskerLeft (sheafToPresheaf J _)
      (isoWhiskerRight (tensorLeftTensor P Q).symm (presheafToSheaf J _))⟩

variable {J R} {X Y Z : C} {u : Z ⟶ X} {v : Z ⟶ Y}

/-- The restriction of sheaves to an object and then to another one, both extended by zero, is the
restriction to the product of the objects. -/
theorem nonempty_extendedRestriction_comp
    (h : ∀ (W : C) (f : W ⟶ X) (g : W ⟶ Y), ∃! a : W ⟶ Z, a ≫ u = f ∧ a ≫ v = g) :
    Nonempty ((extendedRestriction J R).obj Y ⋙ (extendedRestriction J R).obj X ≅
      (extendedRestriction J R).obj Z) := by
  let P := (whiskeringRight Cᵒᵖ _ _).obj (ModuleCat.free.{0} R)
  let φ : yoneda.obj Z ⟶ yoneda.obj X ⊗ yoneda.obj Y :=
    { app W := ↾fun a ↦ (a ≫ u, a ≫ v)
      naturality W W' f := by
        ext a
        exact Prod.ext (Category.assoc ..) (Category.assoc ..) }
  have (W : Cᵒᵖ) : IsIso (φ.app W) := (isIso_iff_bijective _).2 <|
    (Function.bijective_iff_existsUnique _).2 fun ⟨f, g⟩ ↦
      let ⟨a, h₁, h₂⟩ := h W.unop f g
      ⟨a, Prod.ext h₁.1 h₁.2, fun b hb ↦ h₂ b ⟨congrArg Prod.fst hb, congrArg Prod.snd hb⟩⟩
  have := NatIso.isIso_of_isIso_app φ
  obtain ⟨i⟩ := nonempty_tensorLeft_comp J R (P.obj (yoneda.obj X)) (P.obj (yoneda.obj Y))
  exact ⟨i ≪≫ isoWhiskerLeft (sheafToPresheaf J _) (isoWhiskerRight ((curriedTensor _).mapIso
    (Monoidal.μIso P _ _ ≪≫ P.mapIso (asIso φ).symm)) (presheafToSheaf J _))⟩

end WebsterWilliamson
