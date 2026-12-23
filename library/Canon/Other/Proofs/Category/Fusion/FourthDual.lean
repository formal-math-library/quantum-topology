import Canon.Other.Proofs.Lemmas.Category.FourthDual.Monoidal

/-!
# The canonical isomorphism with the fourth dual

In a fusion category there is a canonical monoidal natural isomorphism between the identity and
the fourth dual `X ↦ Xᘁᘁᘁᘁ`, the double dual functor applied twice. It is the one that exchanges
the left and the right quantum trace.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- A morphism `u` to an object from its fourth dual exchanges the traces: the left trace of every
`h : X ⟶ Xᘁᘁ` is the right trace of `u ≫ h`. -/
def ExchangesTraces {X : C} (u : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X) : Prop :=
  ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (u ≫ h)

variable (C) in
/-- The fourth dual functor `X ↦ Xᘁᘁᘁᘁ`: the double dual functor composed with itself. -/
def fourthDualFunctor : C ⥤ C :=
  doubleDualFunctor C ⋙ doubleDualFunctor C

/-- The monoidal structure of the fourth dual functor is that of the composite. It is stated for
monoidal categories with additive tensor product, the setting of fusion categories. -/
noncomputable instance fourthDualFunctorLaxMonoidal {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] :
    (fourthDualFunctor C).LaxMonoidal :=
  Functor.LaxMonoidal.comp (doubleDualFunctor C) (doubleDualFunctor C)

include k in
/-- Some monoidal natural isomorphism with the fourth dual exchanges the traces at every object. -/
theorem exists_fourthDualIso :
    ∃ η : LaxMonoidalFunctor.of (𝟭 C) ≅ LaxMonoidalFunctor.of (fourthDualFunctor C),
      ∀ X : C, ExchangesTraces (η.inv.hom.app X) :=
  exists_fourthDual_monoidalIso k

/-- The canonical isomorphism between the identity and the fourth dual of a fusion category, as
an isomorphism of monoidal functors: naturality and compatibility with tensor product and unit
are part of it. The fourth dual is the double dual functor composed with itself.


-/
noncomputable def fourthDualIso :
    LaxMonoidalFunctor.of (𝟭 C) ≅ LaxMonoidalFunctor.of (fourthDualFunctor C) :=
  (exists_fourthDualIso k).choose

/-- The canonical isomorphism exchanges the traces. -/
theorem exchangesTraces_fourthDualIso (X : C) :
    ExchangesTraces ((fourthDualIso k).inv.hom.app X) :=
  (exists_fourthDualIso k).choose_spec X

/-- The component at `X` of the canonical isomorphism with the fourth dual. -/
noncomputable def fourthDualComponent (X : C) : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ where
  hom := (fourthDualIso k).hom.hom.app X
  inv := (fourthDualIso k).inv.hom.app X
  hom_inv_id := congrArg (fun f => f.hom.app X) (fourthDualIso k).hom_inv_id
  inv_hom_id := congrArg (fun f => f.hom.app X) (fourthDualIso k).inv_hom_id

/-- The canonical isomorphism is natural. -/
@[reassoc]
theorem fourthDualComponent_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (fourthDualComponent k Y).hom = (fourthDualComponent k X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ :=
  (fourthDualIso k).hom.hom.naturality f

/-- The components of the canonical isomorphism. -/
@[simp]
theorem fourthDualIso_hom_app (X : C) :
    (fourthDualIso k).hom.hom.app X = (fourthDualComponent k X).hom :=
  rfl

end Canon
