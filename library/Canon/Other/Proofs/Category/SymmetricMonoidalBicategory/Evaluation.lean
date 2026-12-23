import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison

/-!
# Evaluation of homomorphisms at a trivialised object

An object `x` with a trivialisation of its Serre automorphism sends a symmetric monoidal
homomorphism to a Calabi–Yau object of the target, a transformation and a modification to their
components at `x`. A pseudofunctor into Calabi–Yau objects doing exactly this is an evaluation
at `x`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

/-- A pseudofunctor from symmetric monoidal homomorphisms `B → C` to Calabi–Yau objects of `C` is
an evaluation at the object `x`, whose Serre automorphism is trivialised by `t`, if it takes `Z` to
`Z x` with the trivialisation carried over by the comparison of Serre automorphisms, and
transformations and modifications to their components at `x`.


-/
structure IsEvaluationAt {x : B} {d : SerreData x} (t : serreAutomorphism d ≅ 𝟙 x)
    (F : SymmetricMonoidalHomomorphism B C ⥤ᵖ CalabiYauObject C) : Prop where
  /-- An object goes to the value at `x` with the transported trivialisation. -/
  obj_eq : ∀ Z, ∃ h : IsFullyDualizableObject (Z.obj x),
    F.obj Z = ⟨Z.obj x, h, Z.trivialisationImage h t⟩
  /-- A transformation goes to its component at `x`. -/
  map_eq : ∀ {Z Z' : SymmetricMonoidalHomomorphism B C} (θ : Z ⟶ Z'),
    HEq (F.map θ).map (θ.app x)
  /-- A modification goes to its component at `x`. -/
  map₂_eq : ∀ {Z Z' : SymmetricMonoidalHomomorphism B C} {θ θ' : Z ⟶ Z'} (m : θ ⟶ θ'),
    HEq (F.map₂ m).hom (m.app x)
  /-- The unit cells are identities. -/
  mapId_eq : ∀ Z, HEq (F.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj x)))
  /-- The composition cells are identities. -/
  mapComp_eq : ∀ {Z Z' Z'' : SymmetricMonoidalHomomorphism B C} (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
    HEq (F.mapComp θ θ').hom.hom (𝟙 (θ.app x ≫ θ'.app x))

end Canon
