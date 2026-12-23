import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Functors under other names

Categories of sheaves on the space of a scheme, and the shapes of complexes over them, are named in
several ways. These lemmas carry a property of the value of a functor to the value of an equal one:
the hypotheses, proved by `rfl`, compare functors and arguments one by one and never their values.

## Main results

* `LanglandsSatake.obj_heq`
* `LanglandsSatake.quasiIso_map_congr`, `LanglandsSatake.isKInjective_obj_congr`
-/

open CategoryTheory Limits

namespace SatakePackage.LanglandsSatake

universe v₁ v₂ u₁ u₂

/-- Equal functors take equal objects to equal objects, whatever the names of the categories. -/
theorem obj_heq {C C' : Type u₁} {D D' : Type u₂} {iC : Category.{v₁} C} {iC' : Category.{v₁} C'}
    {iD : Category.{v₂} D} {iD' : Category.{v₂} D'} {F : C ⥤ D} {F' : C' ⥤ D'} {x : C} {x' : C'}
    (hC : C = C') (hi : HEq iC iC') (hD : D = D') (hj : HEq iD iD') (hF : HEq F F')
    (hx : HEq x x') : HEq (F.obj x) (F'.obj x') := by
  subst hC hD; cases hi; cases hj; cases hF; cases hx; rfl

/-- A map inverted by a functor is inverted by an equal one. -/
theorem isIso_map_congr {C C' : Type u₂} {iC : Category.{v₂} C} {iC' : Category.{v₂} C'}
    {D D' : Type u₁} {iD : Category.{v₁} D} {iD' : Category.{v₁} D'} {Γ : D ⥤ C} {Γ' : D' ⥤ C'}
    {A B : D} {A' B' : D'} {f : A ⟶ B} {f' : A' ⟶ B'} (h : IsIso (Γ.map f)) (hC : C = C')
    (hc : HEq iC iC') (hD : D = D') (hi : HEq iD iD') (hΓ : HEq Γ Γ') (hA : HEq A A')
    (hB : HEq B B') (hf : HEq f f') : IsIso (Γ'.map f') := by
  subst hC hD; cases hc; cases hi; cases hΓ; cases hA; cases hB; cases hf; exact h

section Complex

variable {C : Type u₂} [Category.{v₂} C] {z z' : HasZeroMorphisms C} {κ : Type*}
  {c c' : ComplexShape κ} {D D' : Type u₁} {iD : Category.{v₁} D} {iD' : Category.{v₁} D'}
  {Γ : D ⥤ @HomologicalComplex κ C _ z c} {Γ' : D' ⥤ @HomologicalComplex κ C _ z' c'}

/-- A map taken to a quasi-isomorphism by a functor is taken to one by an equal functor. -/
theorem quasiIso_map_congr {A B : D} {A' B' : D'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {h₁ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c (Γ.obj A) i}
    {h₂ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c (Γ.obj B) i}
    {h₁' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' (Γ'.obj A') i}
    {h₂' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' (Γ'.obj B') i}
    (h : @QuasiIso κ C _ z c _ _ (Γ.map f) h₁ h₂) (hz : z = z') (hc : c = c') (hD : D = D')
    (hi : HEq iD iD') (hΓ : HEq Γ Γ') (hA : HEq A A') (hB : HEq B B') (hf : HEq f f') :
    @QuasiIso κ C _ z' c' _ _ (Γ'.map f') h₁' h₂' := by
  subst hz hc hD; cases hi; cases hΓ; cases hA; cases hB; cases hf; exact h

/-- A functor with an acyclic value has it when replaced by an equal one. -/
theorem acyclic_obj_congr {A : D} {A' : D'}
    (h : @HomologicalComplex.Acyclic C _ z κ c (Γ.obj A)) (hz : z = z') (hc : c = c')
    (hD : D = D') (hi : HEq iD iD') (hΓ : HEq Γ Γ') (hA : HEq A A') :
    @HomologicalComplex.Acyclic C _ z' κ c' (Γ'.obj A') := by
  subst hz hc hD; cases hi; cases hΓ; cases hA; exact h

/-- A quasi-isomorphism is one under other names of the zero maps and of the shape. -/
theorem quasiIso_congr {A B : @HomologicalComplex κ C _ z c}
    {A' B' : @HomologicalComplex κ C _ z' c'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {h₁ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c A i}
    {h₂ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c B i}
    {h₁' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' A' i}
    {h₂' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' B' i}
    (h : @QuasiIso κ C _ z c _ _ f h₁ h₂) (hz : z = z') (hc : c = c') (hA : HEq A A')
    (hB : HEq B B') (hf : HEq f f') : @QuasiIso κ C _ z' c' _ _ f' h₁' h₂' := by
  subst hz hc; cases hA; cases hB; cases hf; exact h

end Complex

/-- A functor with a K-injective value has it when replaced by an equal one. -/
theorem isKInjective_obj_congr {C C' : Type u₂} {iC : Category.{v₂} C} {iC' : Category.{v₂} C'}
    {z : Abelian C} {z' : Abelian C'} {D D' : Type u₁} {iD : Category.{v₁} D}
    {iD' : Category.{v₁} D'} {Γ : D ⥤ CochainComplex C ℤ} {Γ' : D' ⥤ CochainComplex C' ℤ} {A : D}
    {A' : D'} (h : CochainComplex.IsKInjective (Γ.obj A)) (hC : C = C') (hiC : HEq iC iC')
    (hz : HEq z z') (hD : D = D') (hi : HEq iD iD') (hΓ : HEq Γ Γ') (hA : HEq A A') :
    CochainComplex.IsKInjective (Γ'.obj A') := by
  subst hC hD; cases hiC; cases hz; cases hi; cases hΓ; cases hA; exact h

end SatakePackage.LanglandsSatake
