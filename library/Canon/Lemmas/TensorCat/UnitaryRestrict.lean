/-
Module categories over semisimple categories, and restricted actions on dagger categories.
-/
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.Unitary

/-!
# Restricting an action on a dagger category along a monoidal functor

* `TensorCat.isModuleCategory_of_isSemisimple`: a bilinear action of a locally finite semisimple
  monoidal category on a locally finite abelian category is a module category, because acting
  on a fixed object is an additive functor out of a semisimple category and so is exact.
* `TensorCat.RestrictAlong.daggerCategory`: the category `TensorCat.RestrictAlong F M`, on
  which `C'` acts through a monoidal functor `F : C' ⥤ C`, has the dagger of `M`.
* `TensorCat.RestrictAlong.dagger_actionHom`, `TensorCat.RestrictAlong.dagger_actionAssocIso`,
  `TensorCat.RestrictAlong.dagger_actionUnitIso`: if `F` commutes with the daggers and has
  unitary structure maps, and the action of `C` on `M` commutes with the daggers and has
  unitary constraints, then so does the restricted action of `C'`.

The hypotheses are written as equations, so that the file does not depend on the notions of
unitary functors and unitary module categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DaggerCategory

universe w v₁ u₁ v₂ u₂ v₃ u₃

section Semisimple

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C] (M : Type u₂) [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsLocallyFinite k M]
  [ActionLinear k C M]

/-- A bilinear action of a locally finite semisimple monoidal category on a locally finite
abelian category is a module category: acting on a fixed object is an additive functor out of
a semisimple category, so it preserves finite limits and finite colimits. -/
theorem isModuleCategory_of_isSemisimple : IsModuleCategory k C M := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have hadd : ∀ m : M, (actionRight C m).Additive := fun m =>
    ⟨fun {_ _} {f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  exact
    { preservesFiniteLimits_actionRight := fun m =>
        have := hadd m
        preservesFiniteLimits_of_isSemisimple k (actionRight C m)
      preservesFiniteColimits_actionRight := fun m =>
        have := hadd m
        preservesFiniteColimits_of_isSemisimple k (actionRight C m) }

end Semisimple

namespace RestrictAlong

section Dagger

variable {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C] {F : C' ⥤ C}
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]

/-- The dagger of `M`, on the synonym. -/
instance daggerCategory : DaggerCategory (RestrictAlong F M) :=
  inferInstanceAs (DaggerCategory M)

end Dagger

section Laws

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C'] {C : Type u₂}
  [Category.{v₂} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
  {F : C' ⥤ C} [F.Monoidal] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear ℂ M]
  [DaggerCategory M] [MonoidalLeftAction C M]

/-- If `F` commutes with the daggers and the action of `C` on `M` commutes with the daggers,
the restricted action of `C'` commutes with the daggers. -/
theorem dagger_actionHom [Preadditive C'] [Linear ℂ C'] [DaggerCategory C']
    (hF : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y), F.map (dagger f) = dagger (F.map f))
    (h : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    {c c' : C'} {m m' : RestrictAlong F M} (f : c ⟶ c') (g : m ⟶ m') :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g := by
  rw [actionHom_def, actionHom_def]
  let g' : (show M from m) ⟶ (show M from m') := g
  change dagger (C := M) (F.map f ⊵ₗ (show M from m) ≫ F.obj c' ⊴ₗ g') =
    F.map (dagger f) ⊵ₗ (show M from m') ≫ F.obj c ⊴ₗ dagger g'
  rw [← actionHom_def, ← actionHom_def, h, hF]

/-- The action of a morphism of `C` on an object of `M` commutes with the daggers when the
action does. -/
theorem dagger_actionHomLeft
    (h : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    {c c' : C} (f : c ⟶ c') (m : M) : dagger (f ⊵ₗ m) = dagger f ⊵ₗ m := by
  rw [← actionHom_id, h, DaggerCategory.dagger_id, actionHom_id]

/-- If the structure maps `F c ⊗ F c' ⟶ F (c ⊗ c')` of `F` are unitary and the action of `C`
on `M` commutes with the daggers and has unitary associativity constraints, the associativity
constraints of the restricted action of `C'` are unitary. -/
theorem dagger_actionAssocIso
    (hμ : ∀ X Y : C', dagger (Functor.LaxMonoidal.μ F X Y) = Functor.OplaxMonoidal.δ F X Y)
    (h : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (hα : ∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv)
    (c c' : C') (m : RestrictAlong F M) : dagger (αₗ c c' m).hom = (αₗ c c' m).inv := by
  have hδ : dagger (Functor.OplaxMonoidal.δ F c c') = Functor.LaxMonoidal.μ F c c' := by
    rw [← hμ, dagger_dagger]
  let x : M := m
  change dagger (Functor.OplaxMonoidal.δ F c c' ⊵ₗ x ≫ (αₗ (F.obj c) (F.obj c') x).hom) =
    (αₗ (F.obj c) (F.obj c') x).inv ≫ Functor.LaxMonoidal.μ F c c' ⊵ₗ x
  rw [dagger_comp, dagger_actionHomLeft h, hδ, hα]

/-- If the structure map `𝟙 ⟶ F 𝟙` of `F` is unitary and the action of `C` on `M` commutes
with the daggers and has unitary unit constraints, the unit constraints of the restricted
action of `C'` are unitary. -/
theorem dagger_actionUnitIso
    (hε : dagger (Functor.LaxMonoidal.ε F) = Functor.OplaxMonoidal.η F)
    (h : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (hu : ∀ m : M, dagger (λₗ[C] m).hom = (λₗ[C] m).inv)
    (m : RestrictAlong F M) : dagger (λₗ[C'] m).hom = (λₗ[C'] m).inv := by
  have hη : dagger (Functor.OplaxMonoidal.η F) = Functor.LaxMonoidal.ε F := by
    rw [← hε, dagger_dagger]
  let x : M := m
  change dagger (Functor.OplaxMonoidal.η F ⊵ₗ x ≫ (λₗ[C] x).hom) =
    (λₗ[C] x).inv ≫ Functor.LaxMonoidal.ε F ⊵ₗ x
  rw [dagger_comp, dagger_actionHomLeft h, hη, hu]

end Laws

end RestrictAlong

end TensorCat
