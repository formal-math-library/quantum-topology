import Canon.Other.Proofs.Category.Fusion.FourthDual

/-!
# The pivotalization of a fusion category

For a fusion category `C` with canonical isomorphism `g` to the fourth dual, the pivotalization
`C̃` has as objects the pairs of an object `V` and an isomorphism `ψ : V ≅ Vᘁᘁ` with
`ψᘁᘁ ∘ ψ = g`, with the morphisms of `C` that commute with these isomorphisms.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

variable (C) in
/-- The pivotalization `C̃` of a fusion category: an object of `C` with an isomorphism `ψ` to its
double dual whose double dual after it is the canonical isomorphism with the fourth dual.


-/
structure Pivotalization where
  /-- The underlying object. -/
  obj : C
  /-- The isomorphism with the double dual. -/
  iso : obj ≅ (objᘁ)ᘁ
  /-- It is a square root of the canonical isomorphism with the fourth dual. -/
  iso_comp : iso.hom ≫ ((iso.hom)ᘁ)ᘁ = (fourthDualIso k).hom.hom.app obj

namespace Pivotalization

variable {k}

theorem iso_comp_component (X : Pivotalization k C) :
    X.iso.hom ≫ ((X.iso.hom)ᘁ)ᘁ = (fourthDualComponent k X.obj).hom :=
  X.iso_comp

/-- A morphism of the pivotalization: a morphism of `C` commuting with the isomorphisms to the
double duals.

-/
@[ext]
structure Hom (X Y : Pivotalization k C) where
  /-- The underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  comm : hom ≫ Y.iso.hom = X.iso.hom ≫ (homᘁ)ᘁ

attribute [reassoc] Hom.comm

@[simps id_hom comp_hom]
instance : Category (Pivotalization k C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Category.assoc, g.comm, f.comm_assoc, comp_rightAdjointMate, comp_rightAdjointMate]⟩

@[ext]
theorem hom_ext {X Y : Pivotalization k C} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

end Pivotalization

end Canon
