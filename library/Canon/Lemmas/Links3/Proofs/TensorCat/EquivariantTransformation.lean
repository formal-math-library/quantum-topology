/-
Transformations compatible with the action of a group, in three forms.
-/
import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Transformations compatible with a group action

`TensorCat.Equivariant.CompatibleWithAction` says that a natural transformation of functors commutes
with the action of a group on the two categories.  Two official notions are its cases:

* for functors of braided `G`-crossed categories and a monoidal transformation, it is the official
  notion of a transformation of such functors, `TensorCat.BraidedGCrossed.Hom₂`;
* for functors from algebras to sets and the trivial action on both categories, the functors are the
  functors of points with an action of a constant group, and it is the official notion of an
  equivariant map, `DerivedGeometry.ActedFunctor.Hom`.

## Main results

* `Published3.Links.compatibleWithAction_iff_exists_hom₂`: the first case.
* `Published3.Links.compatibleWithAction_iff_exists_actedFunctorHom`: the second case.
-/

open CategoryTheory MonoidalCategory TensorCat DerivedGeometry
open TensorCat.Equivariant (CompatibleWithγ CompatibleWithAction)

universe w w' v v' u u'

namespace Published3.Links

section Crossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- **Functors of braided crossed categories**: a monoidal natural transformation between two of
them is compatible with the actions exactly when it underlies an official transformation
`TensorCat.BraidedGCrossed.Hom₂`. -/
theorem compatibleWithAction_iff_exists_hom₂ (F F' : S.Hom S') (τ : F.functor ⟶ F'.functor)
    [NatTrans.IsMonoidal τ] :
    CompatibleWithAction F.η F'.η τ ↔ ∃ t : BraidedGCrossed.Hom₂ F F', t.app = τ :=
  ⟨fun h => ⟨⟨τ, inferInstance, fun g X => (h g X).symm⟩, rfl⟩,
    fun ⟨t, ht⟩ g X => ht ▸ (t.comm g X).symm⟩

end Crossed

section Points

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {F F' : CommAlgCat.{u} k ⥤ Type u}

/-- For the trivial actions, the isomorphism of a product is the composite. -/
theorem hom_app_mul_of_trivial {e : ∀ g : G, (GroupAction.trivial G (CommAlgCat.{u} k)).F g ⋙ F ≅
      F ⋙ (GroupAction.trivial G (Type u)).F g} (he : CompatibleWithγ F e) (g h : G)
    (R : CommAlgCat.{u} k) :
    (e (g * h)).hom.app R = (e g).hom.app R ≫ (e h).hom.app R := by
  simpa [GroupAction.trivial] using (he g h R).symm

/-- For the trivial actions, the isomorphism of the unit is the identity. -/
theorem hom_app_one_of_trivial {e : ∀ g : G, (GroupAction.trivial G (CommAlgCat.{u} k)).F g ⋙ F ≅
      F ⋙ (GroupAction.trivial G (Type u)).F g} (he : CompatibleWithγ F e)
    (R : CommAlgCat.{u} k) : (e 1).hom.app R = 𝟙 (F.obj R) := by
  have h := hom_app_mul_of_trivial he 1 1 R
  rw [one_mul] at h
  exact ((cancel_mono ((e 1).hom.app R)).1 ((Category.id_comp _).trans h)).symm

/-- The isomorphisms `F ≅ F` that make a functor from algebras to sets equivariant for the trivial
actions are an action of the group on it, natural in the algebra: `g` acts by the isomorphism of
`g⁻¹`. -/
def toActedFunctor
    (e : ∀ g : G, (GroupAction.trivial G (CommAlgCat.{u} k)).F g ⋙ F ≅
      F ⋙ (GroupAction.trivial G (Type u)).F g) (he : CompatibleWithγ F e) :
    ActedFunctor ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of G)) where
  space := F
  act R :=
    { toFun := fun g x => (e g⁻¹).hom.app R x
      map_one' := funext fun x => by
        rw [inv_one, hom_app_one_of_trivial he R]
        rfl
      map_mul' := fun g h => funext fun x => by
        rw [mul_inv_rev, hom_app_mul_of_trivial he _ _ R]
        rfl }
  natural f g x := (congr($((e g⁻¹).hom.naturality f) x)).symm

/-- Every functor of points with an action of a constant group comes from isomorphisms that make it
equivariant for the trivial actions. -/
theorem exists_toActedFunctor_eq
    (A : ActedFunctor ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of G))) :
    ∃ (e : ∀ g : G, (GroupAction.trivial G (CommAlgCat.{u} k)).F g ⋙ A.space ≅
      A.space ⋙ (GroupAction.trivial G (Type u)).F g) (he : CompatibleWithγ A.space e),
      toActedFunctor e he = A := by
  have hmul (R : CommAlgCat.{u} k) (g h : G) : A.act R (g * h) = A.act R g * A.act R h :=
    map_mul (A.act R) g h
  have hone (R : CommAlgCat.{u} k) : A.act R (1 : G) = 1 := map_one (A.act R)
  have h₁ (R : CommAlgCat.{u} k) (g : G) (x : A.space.obj R) : A.act R g (A.act R g⁻¹ x) = x :=
    congrFun ((hmul R g g⁻¹).symm.trans ((congrArg _ (mul_inv_cancel g)).trans (hone R))) x
  have h₂ (R : CommAlgCat.{u} k) (g : G) (x : A.space.obj R) : A.act R g⁻¹ (A.act R g x) = x :=
    congrFun ((hmul R g⁻¹ g).symm.trans ((congrArg _ (inv_mul_cancel g)).trans (hone R))) x
  have h₃ (R : CommAlgCat.{u} k) (g h : G) (x : A.space.obj R) :
      A.act R h⁻¹ (A.act R g⁻¹ x) = A.act R (g * h)⁻¹ x :=
    congrFun ((hmul R h⁻¹ g⁻¹).symm.trans (congrArg _ (mul_inv_rev g h).symm)) x
  refine ⟨fun g => NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := A.act R g⁻¹, invFun := A.act R g, left_inv := h₁ R g, right_inv := h₂ R g })
    fun f => ?_, fun g h R => ?_, ?_⟩
  · ext x
    exact (A.natural f g⁻¹ x).symm
  · ext x
    exact (h₃ R g h x).trans (congrArg (A.act R (g * h)⁻¹) (Functor.map_id_apply A.space R x).symm)
  · obtain ⟨F, a, ha⟩ := A
    exact (ActedFunctor.mk.injEq ..).mpr
      ⟨rfl, heq_of_eq (funext fun R => MonoidHom.ext fun g => congrArg (a R) (inv_inv g))⟩

/-- **Functors of points**: for functors from algebras to sets, equivariant for the trivial action
of a group on both categories, a natural transformation is compatible with the actions exactly when
it is an official equivariant map `DerivedGeometry.ActedFunctor.Hom` of the functors of points with
their actions of the constant group. -/
theorem compatibleWithAction_iff_exists_actedFunctorHom
    {e : ∀ g : G, (GroupAction.trivial G (CommAlgCat.{u} k)).F g ⋙ F ≅
      F ⋙ (GroupAction.trivial G (Type u)).F g} (he : CompatibleWithγ F e)
    {e' : ∀ g : G, (GroupAction.trivial G (CommAlgCat.{u} k)).F g ⋙ F' ≅
      F' ⋙ (GroupAction.trivial G (Type u)).F g} (he' : CompatibleWithγ F' e') (τ : F ⟶ F') :
    CompatibleWithAction e e' τ ↔
      ∃ f : (toActedFunctor e he).Hom (toActedFunctor e' he'), f.toNatTrans = τ := by
  refine ⟨fun h => ⟨⟨τ, fun R g x => (congr($(h g⁻¹ R) x)).symm⟩, rfl⟩, fun ⟨f, hf⟩ g R => ?_⟩
  subst hf
  ext x
  have h := f.equivariant R g⁻¹ x
  change f.toNatTrans.app R ((e g⁻¹⁻¹).hom.app R x) =
    (e' g⁻¹⁻¹).hom.app R (f.toNatTrans.app R x) at h
  rw [inv_inv] at h
  exact h.symm

end Points

end Published3.Links
