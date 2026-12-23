/-
The abelian category of coalgebras of a left exact endofunctor.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Coalgebras of an endofunctor of an abelian category

A coalgebra of an endofunctor `F` is an object `V` with a morphism `V ⟶ F V`. The functor that
forgets this morphism creates all colimits, and the limits that `F` preserves. So the coalgebras of
a left exact endofunctor of an abelian category form an abelian category with exact forgetful
functor. If `F` preserves countable products, the forgetful functor has a right adjoint: the cofree
coalgebra on `A` is the product of all `Fᵐ A`. Then there are enough injective coalgebras if there
are enough injective objects.

## Main definitions and results

* `StatementNotions.EndofunctorCoalgebra.abelian`: the abelian category of coalgebras.
* `StatementNotions.EndofunctorCoalgebra.cofreeAdjunction`: the cofree coalgebra as right adjoint.
* `StatementNotions.EndofunctorCoalgebra.enoughInjectives`: there are enough injective coalgebras.
* `StatementNotions.EndofunctorCoalgebra.injective_forget`: their objects are injective.
-/

universe v' u' v u

noncomputable section

open CategoryTheory Limits Endofunctor

namespace StatementNotions.EndofunctorCoalgebra

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) {J : Type u'} [Category.{v'} J]

/-- The structure morphisms of all coalgebras, as a natural transformation. -/
def structureMap : Coalgebra.forget F ⟶ Coalgebra.forget F ⋙ F where
  app V := V.str
  naturality _ _ f := f.h.symm

section Limits

variable {F}

/-- A morphism of objects is compatible with the structure of coalgebras after a morphism of
coalgebras, if the composite with it is one. -/
theorem str_comp_map_comp {V W X : Coalgebra F} (g : V ⟶ X) (s : W ⟶ X) (l : W.V ⟶ V.V)
    (h : l ≫ g.f = s.f) : (W.str ≫ F.map l) ≫ F.map g.f = (l ≫ V.str) ≫ F.map g.f := by
  rw [Category.assoc, ← F.map_comp, h, s.h, Category.assoc, g.h, ← Category.assoc, h]

/-- A morphism of objects is compatible with the structure of coalgebras before a morphism of
coalgebras, if the composite with it is one. -/
theorem comp_str_comp_map {V W X : Coalgebra F} (g : X ⟶ V) (s : X ⟶ W) (l : V.V ⟶ W.V)
    (h : g.f ≫ l = s.f) : g.f ≫ V.str ≫ F.map l = g.f ≫ l ≫ W.str := by
  rw [← Category.assoc, ← g.h, Category.assoc, ← F.map_comp, h, s.h, ← Category.assoc, h]

/-- A cone of the objects under a diagram of coalgebras is a cone of coalgebras, if `F` takes it to
a limit cone. -/
def liftCone (D : J ⥤ Coalgebra F) {c : Cone (D ⋙ Coalgebra.forget F)}
    (hc : IsLimit (F.mapCone c)) : Cone D where
  pt := ⟨c.pt, hc.lift ((Cone.postcompose (Functor.whiskerLeft D (structureMap F))).obj c)⟩
  π :=
    { app := fun j => ⟨c.π.app j, hc.fac _ j⟩
      naturality := fun _ _ f => Coalgebra.ext (c.π.naturality f) }

/-- The cone of coalgebras over a limit cone is a limit cone. -/
def isLimitLiftCone (D : J ⥤ Coalgebra F) {c : Cone (D ⋙ Coalgebra.forget F)} (hc : IsLimit c)
    (hF : IsLimit (F.mapCone c)) : IsLimit (liftCone D hF) where
  lift s :=
    { f := hc.lift ((Coalgebra.forget F).mapCone s)
      h := hF.hom_ext fun j =>
        str_comp_map_comp ((liftCone D hF).π.app j) (s.π.app j) _ (hc.fac _ j) }
  fac _ j := Coalgebra.ext (hc.fac _ j)
  uniq s m h := Coalgebra.ext (hc.uniq ((Coalgebra.forget F).mapCone s) m.f
    fun j => congrArg Coalgebra.Hom.f (h j))

/-- A cocone of the objects under a diagram of coalgebras is a cocone of coalgebras, if it is a
colimit cocone. -/
def liftCocone (D : J ⥤ Coalgebra F) {c : Cocone (D ⋙ Coalgebra.forget F)} (hc : IsColimit c) :
    Cocone D where
  pt := ⟨c.pt, hc.desc ((Cocone.precompose (Functor.whiskerLeft D (structureMap F))).obj
    (F.mapCocone c))⟩
  ι :=
    { app := fun j => ⟨c.ι.app j, (hc.fac ((Cocone.precompose
        (Functor.whiskerLeft D (structureMap F))).obj (F.mapCocone c)) j).symm⟩
      naturality := fun _ _ f => Coalgebra.ext (c.ι.naturality f) }

/-- The cocone of coalgebras under a colimit cocone is a colimit cocone. -/
def isColimitLiftCocone (D : J ⥤ Coalgebra F) {c : Cocone (D ⋙ Coalgebra.forget F)}
    (hc : IsColimit c) : IsColimit (liftCocone D hc) where
  desc s :=
    { f := hc.desc ((Coalgebra.forget F).mapCocone s)
      h := hc.hom_ext fun j =>
        comp_str_comp_map ((liftCocone D hc).ι.app j) (s.ι.app j) _ (hc.fac _ j) }
  fac _ j := Coalgebra.ext (hc.fac _ j)
  uniq s m h := Coalgebra.ext (hc.uniq ((Coalgebra.forget F).mapCocone s) m.f
    fun j => congrArg Coalgebra.Hom.f (h j))

end Limits

section

variable [HasLimitsOfShape J C] [PreservesLimitsOfShape J F]

instance : HasLimitsOfShape J (Coalgebra F) where
  has_limit D := ⟨⟨_, isLimitLiftCone D (limit.isLimit _) (isLimitOfPreserves F (limit.isLimit _))⟩⟩

instance : PreservesLimitsOfShape J (Coalgebra.forget F) where
  preservesLimit {D} := preservesLimit_of_preserves_limit_cone
    (isLimitLiftCone D (limit.isLimit _) (isLimitOfPreserves F (limit.isLimit _))) (limit.isLimit _)

end

section

variable [HasColimitsOfShape J C]

instance : HasColimitsOfShape J (Coalgebra F) where
  has_colimit D := ⟨⟨_, isColimitLiftCocone D (colimit.isColimit _)⟩⟩

instance : PreservesColimitsOfShape J (Coalgebra.forget F) where
  preservesColimit {D} := preservesColimit_of_preserves_colimit_cocone
    (isColimitLiftCocone D (colimit.isColimit _)) (colimit.isColimit _)

end

instance [HasFiniteLimits C] [PreservesFiniteLimits F] : HasFiniteLimits (Coalgebra F) :=
  ⟨fun _ => inferInstance⟩

instance [HasFiniteLimits C] [PreservesFiniteLimits F] :
    PreservesFiniteLimits (Coalgebra.forget F) :=
  ⟨fun _ => inferInstance⟩

instance [HasFiniteColimits C] : HasFiniteColimits (Coalgebra F) :=
  ⟨fun _ => inferInstance⟩

instance [HasFiniteColimits C] : PreservesFiniteColimits (Coalgebra.forget F) :=
  ⟨fun _ => inferInstance⟩

/-- The coalgebras of a left exact endofunctor of an abelian category form an abelian category. -/
@[instance_reducible]
def abelian {C : Type u} [Category.{v} C] [Abelian C] (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] : Abelian (Coalgebra F) :=
  have (X Y : Coalgebra F) (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    have : IsIso ((Coalgebra.forget F).map (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso (Coalgebra.forget F) f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ (Coalgebra.forget F)
  Abelian.ofCoimageImageComparisonIsIso

section Cofree

/-- The values `A`, `F A`, `F (F A)`, … of the iterates of an endofunctor. -/
@[reducible]
def iterate (A : C) : ℕ → C
  | 0 => A
  | m + 1 => F.obj (iterate A m)

/-- The morphism from a coalgebra `V` to `Fᵐ A` that a morphism `V ⟶ A` induces. -/
def iterateMap {V : Coalgebra F} {A : C} (f : V.V ⟶ A) : ∀ m, V.V ⟶ iterate F A m
  | 0 => f
  | m + 1 => V.str ≫ F.map (iterateMap f m)

variable [HasProductsOfShape ℕ C] [PreservesLimitsOfShape (Discrete ℕ) F]

/-- The cofree coalgebra: the product of all `Fᵐ A`, with the shift as structure morphism. -/
def cofree (A : C) : Coalgebra F where
  V := ∏ᶜ iterate F A
  str := (isLimitOfHasProductOfPreservesLimit F (iterate F A)).lift
    (Fan.mk _ fun m => Pi.π (iterate F A) (m + 1))

/-- The projections of the cofree coalgebra. -/
def cofreeπ (A : C) (m : ℕ) : (cofree F A).V ⟶ iterate F A m :=
  Pi.π (iterate F A) m

/-- The projection of the cofree coalgebra on `A` to `A`. -/
def cofreeCounit (A : C) : (cofree F A).V ⟶ A :=
  cofreeπ F A 0

/-- The structure morphism of the cofree coalgebra is the shift. -/
theorem cofree_str_comp_map (A : C) (m : ℕ) :
    (cofree F A).str ≫ F.map (cofreeπ F A m) = cofreeπ F A (m + 1) :=
  (isLimitOfHasProductOfPreservesLimit F (iterate F A)).fac _ ⟨m⟩

variable {F}

/-- The morphism of objects to the cofree coalgebra on `A` that a morphism to `A` induces. -/
def iterateLift {V : Coalgebra F} {A : C} (f : V.V ⟶ A) : V.V ⟶ (cofree F A).V :=
  Pi.lift (iterateMap F f)

theorem iterateLift_comp {V : Coalgebra F} {A : C} (f : V.V ⟶ A) (m : ℕ) :
    iterateLift f ≫ cofreeπ F A m = iterateMap F f m :=
  Pi.lift_π _ _

/-- The morphism to the cofree coalgebra on `A` that a morphism to `A` induces. -/
def cofreeLift {V : Coalgebra F} {A : C} (f : V.V ⟶ A) : V ⟶ cofree F A where
  f := iterateLift f
  h := (isLimitOfHasProductOfPreservesLimit F (iterate F A)).hom_ext fun ⟨m⟩ =>
    show (V.str ≫ F.map (iterateLift f)) ≫ F.map (cofreeπ F A m) =
        (iterateLift f ≫ (cofree F A).str) ≫ F.map (cofreeπ F A m) by
      rw [Category.assoc, ← F.map_comp, Category.assoc, cofree_str_comp_map, iterateLift_comp,
        iterateLift_comp, iterateMap]

/-- A morphism of coalgebras to the cofree coalgebra is determined by its part in `A`. -/
theorem comp_cofreeπ {V : Coalgebra F} {A : C} (g : V ⟶ cofree F A) (m : ℕ) :
    g.f ≫ cofreeπ F A m = iterateMap F (g.f ≫ cofreeCounit F A) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterateMap, ← ih, F.map_comp, ← Category.assoc, g.h, Category.assoc, cofree_str_comp_map]

/-- Morphisms of coalgebras to the cofree coalgebra on `A` are morphisms to `A`. -/
def cofreeEquiv (V : Coalgebra F) (A : C) : (V.V ⟶ A) ≃ (V ⟶ cofree F A) where
  toFun := cofreeLift
  invFun g := g.f ≫ cofreeCounit F A
  left_inv f := iterateLift_comp f 0
  right_inv g := Coalgebra.ext (Pi.hom_ext _ _ fun m =>
    (iterateLift_comp _ m).trans (comp_cofreeπ g m).symm)

/-- The bijection `cofreeEquiv` is natural in the coalgebra. -/
theorem cofreeEquiv_comp {V W : Coalgebra F} {A : C} (f : V ⟶ W) (g : W.V ⟶ A) :
    cofreeEquiv V A (f.f ≫ g) = f ≫ cofreeEquiv W A g := by
  rw [← Equiv.eq_symm_apply]
  exact (congrArg (f.f ≫ ·) ((cofreeEquiv W A).symm_apply_apply g)).symm.trans
    (Category.assoc _ _ _).symm

variable (F) in
/-- The cofree coalgebra is right adjoint to the functor that forgets the structure morphism. -/
def cofreeAdjunction :
    Coalgebra.forget F ⊣ Adjunction.rightAdjointOfEquiv (F := Coalgebra.forget F) cofreeEquiv
      fun _ _ _ => cofreeEquiv_comp :=
  Adjunction.adjunctionOfEquivRight _ _

/-- There are enough injective coalgebras if there are enough injective objects. -/
theorem enoughInjectives [HasFiniteLimits C] [PreservesFiniteLimits F] [EnoughInjectives C] :
    EnoughInjectives (Coalgebra F) :=
  .of_adjunction (cofreeAdjunction F)

instance [F.PreservesInjectiveObjects] (A : C) [Injective A] (m : ℕ) :
    Injective (iterate F A m) := by
  induction m with
  | zero => assumption
  | succ m _ => exact F.injective_obj _

/-- The object under an injective coalgebra is injective. -/
theorem injective_forget [HasFiniteLimits C] [PreservesFiniteLimits F] [EnoughInjectives C]
    [F.PreservesInjectiveObjects] (V : Coalgebra F) [Injective V] : Injective V.V := by
  let g : V ⟶ cofree F (Injective.under V.V) := cofreeLift (Injective.ι V.V)
  have hg : g.f ≫ cofreeCounit F _ = Injective.ι V.V := iterateLift_comp _ 0
  have : Mono g.f := mono_of_mono_fac hg
  have : Mono g := Coalgebra.mono_of_mono g
  have h := Injective.comp_factorThru (𝟙 V) g
  have : Injective (cofree F (Injective.under V.V)).V :=
    inferInstanceAs (Injective (∏ᶜ iterate F (Injective.under V.V)))
  exact Retract.injective ⟨g.f, (Injective.factorThru (𝟙 V) g).f, congrArg Coalgebra.Hom.f h⟩

end Cofree

end StatementNotions.EndofunctorCoalgebra
