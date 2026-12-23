/-
Systems of functors on the skein categories of the small open subsets of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.FunctorExt
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Systems on the skein categories of small open subsets

Fix a family `P` of open subsets of an oriented surface, fine enough that every finite subset of
an open set lies in a member inside it. A system with values in a linear category `E` is a linear
functor on the skein category of every member of the family, with isomorphisms along the
inclusions that compose. A linear functor on the skein category of the whole surface restricts to
a system.

## Main definitions

* `RibbonGraphB.IsFineBasis`: the condition on the family.
* `RibbonGraphB.SkeinSystem`: the systems.
* `RibbonGraphB.SkeinSystem.Hom`: their morphisms, which form a category.
* `RibbonGraphB.SkeinSystem.restrict`: the system of a functor on a larger open subset.
* `RibbonGraphB.SkeinSystem.restrictMap`: the morphism of systems of a transformation.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped Manifold ContDiff

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- Every finite subset of an open set lies in a member of the family inside that open set. -/
def IsFineBasis (P : Opens M → Prop) : Prop :=
  ∀ (S : Set M) (O : Opens M), S.Finite → S ⊆ O → ∃ W : Opens M, P W ∧ S ⊆ W ∧ W ≤ O

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- Including twice is including once, on an object. -/
theorem SkeinCat.inclusion_obj_inclusion_obj {U V W : Opens M} (h : U ≤ V) (h' : V ≤ W)
    (X : SkeinCat k θ U) :
    (SkeinCat.inclusion k θ h').obj ((SkeinCat.inclusion k θ h).obj X) =
      (SkeinCat.inclusion k θ (h.trans h')).obj X :=
  rfl

/-- The functors of two inclusions compose to that of the composed inclusion. -/
theorem SkeinCat.inclusion_comp_inclusion {U V W : Opens M} (h : U ≤ V) (h' : V ≤ W) :
    SkeinCat.inclusion k θ h ⋙ SkeinCat.inclusion k θ h' =
      SkeinCat.inclusion k θ (h.trans h') := by
  have := SkeinCat.inclusion_additive k θ h
  have := SkeinCat.inclusion_additive k θ h'
  have := SkeinCat.inclusion_additive k θ (h.trans h')
  refine SkeinCat.functor_ext k θ (fun f g => Functor.map_add _) (fun a g => ?_)
    (fun f g => Functor.map_add _) (fun a g => SkeinCat.inclusion_map_smul k θ _ a g)
    (fun X => rfl) fun T => ?_
  · simp only [Functor.comp_map, SkeinCat.inclusion_map_smul]
  · exact heq_of_eq ((congrArg (SkeinCat.inclusion k θ h').map
      (SkeinCat.inclusion_map_homMk k θ h T)).trans
      ((SkeinCat.inclusion_map_homMk k θ h' (T.inclusion h)).trans
        (SkeinCat.inclusion_map_homMk k θ (h.trans h') T).symm))

variable (E : Type u') [Category.{v'} E] [Preadditive E] [Linear k E]

/-- A compatible family of linear functors to `E` on the skein categories of the members of a
family of open subsets. -/
structure SkeinSystem (P : Opens M → Prop) where
  /-- The functor at a member. -/
  app : ∀ U, P U → (SkeinCat k θ U ⥤ E)
  additive : ∀ U (hU : P U), (app U hU).Additive
  linear : ∀ U (hU : P U), haveI := additive U hU; (app U hU).Linear k
  /-- The isomorphism along an inclusion. -/
  iso : ∀ {U V : Opens M} (hU : P U) (hV : P V) (h : U ≤ V),
    SkeinCat.inclusion k θ h ⋙ app V hV ≅ app U hU
  iso_trans : ∀ {U V W : Opens M} (hU : P U) (hV : P V) (hW : P W) (h : U ≤ V) (h' : V ≤ W)
    (X : SkeinCat k θ U),
    (iso hV hW h').hom.app ((SkeinCat.inclusion k θ h).obj X) ≫ (iso hU hV h).hom.app X =
      eqToHom (congrArg (app W hW).obj (SkeinCat.inclusion_obj_inclusion_obj k θ h h' X)) ≫
        (iso hU hW (h.trans h')).hom.app X

namespace SkeinSystem

variable {k θ E} {P : Opens M → Prop}

/-- A family of natural transformations that commutes with the isomorphisms along inclusions. -/
@[ext]
structure Hom (Ψ Ψ' : SkeinSystem k θ E P) where
  /-- The transformation at a member. -/
  app : ∀ U (hU : P U), Ψ.app U hU ⟶ Ψ'.app U hU
  comm : ∀ {U V : Opens M} (hU : P U) (hV : P V) (h : U ≤ V) (X : SkeinCat k θ U),
    (Ψ.iso hU hV h).hom.app X ≫ (app U hU).app X =
      (app V hV).app ((SkeinCat.inclusion k θ h).obj X) ≫ (Ψ'.iso hU hV h).hom.app X

instance : Category (SkeinSystem k θ E P) where
  Hom := Hom
  id Ψ := { app := fun _ _ => 𝟙 _, comm := fun _ _ _ _ => by simp }
  comp f g :=
    { app := fun U hU => f.app U hU ≫ g.app U hU
      comm := fun hU hV h X => by
        rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, f.comm hU hV h X,
          Category.assoc, g.comm hU hV h X, Category.assoc] }
  id_comp f := Hom.ext (funext fun U => funext fun hU => Category.id_comp _)
  comp_id f := Hom.ext (funext fun U => funext fun hU => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun U => funext fun hU => Category.assoc _ _ _)

variable {O : Opens M} (Φ : SkeinCat k θ O ⥤ E) [Φ.Additive] [Φ.Linear k]
  (hO : ∀ U, P U → U ≤ O)

/-- The restrictions of a linear functor on an open subset that contains every member. -/
def restrict : SkeinSystem k θ E P where
  app U hU := SkeinCat.inclusion k θ (hO U hU) ⋙ Φ
  additive U hU :=
    have := SkeinCat.inclusion_additive k θ (hO U hU)
    inferInstance
  linear U hU :=
    have := SkeinCat.inclusion_additive k θ (hO U hU)
    have : (SkeinCat.inclusion k θ (hO U hU)).Linear k :=
      { map_smul := fun f r => SkeinCat.inclusion_map_smul k θ (hO U hU) r f }
    inferInstance
  iso {U V} hU hV h :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (SkeinCat.inclusion_comp_inclusion k θ h (hO V hV))) Φ
  iso_trans hU hV hW h h' X := by
    simp [eqToHom_map]

/-- The morphism of restrictions of a transformation of functors. -/
def restrictMap {Φ' : SkeinCat k θ O ⥤ E} [Φ'.Additive] [Φ'.Linear k] (η : Φ ⟶ Φ') :
    restrict Φ hO ⟶ restrict Φ' hO where
  app U hU := Functor.whiskerLeft (SkeinCat.inclusion k θ (hO U hU)) η
  comm hU hV h X := by
    simp [restrict, eqToHom_map]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end SkeinSystem

end RibbonGraphB

end
