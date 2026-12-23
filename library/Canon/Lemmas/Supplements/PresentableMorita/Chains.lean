/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.AlgGamma
import Canon.Lemmas.InfinityCat.Straightening.LeftPart
import Canon.Lemmas.Supplements.MoritaObjects.FamilyLifts

/-!
# Chains in the fibres of a coCartesian fibration

Let `w` be a coCartesian fibration over `V`.  The chains of `l` arrows in its fibres, joined by
transformations with coCartesian members, lie over `V`.  A family of diagrams in `V` with parameters
in `X` has lifts to these chains, over every simplex of `X`: the diagrams of categories that the
fibres form, given by their spaces of chains.

## Main definitions

* `Supplements.fibreChains w l`: the chains of length `l` in the fibres.
* `Supplements.chainLifts F w`: the lifts of the members of a family to chains.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace Supplements

variable {V W X B : SSet.{u}}

/-- The chains of length `l` in the fibres of `w`, with coCartesian transition maps, over `V`. -/
def fibreChains (w : W ⟶ V) (l : SimplexCategory) :
    ((ihom (SSet.stdSimplex.{u}.obj l)).obj W ⊗ V).Subcomplex :=
  eqLocus (fst _ _ ≫ (ihom _).map w) (snd _ _ ≫ MonoidalClosed.curry (snd _ _)) ⊓
    ⨅ i : (SSet.stdSimplex.{u}.obj l) _⦋0⦌,
      (Straightening.leftPart w).preimage (fst _ _ ≫ SSet.evalAt W i)

/-- Chains of other lengths in the fibres are chains in the fibres. -/
theorem range_fibreChains_le (w : W ⟶ V) {l l' : SimplexCategory} (f : l' ⟶ l) :
    SSet.Subcomplex.range ((fibreChains w l).ι ≫
      (MonoidalClosed.pre (SSet.stdSimplex.map f)).app W ▷ V) ≤ fibreChains w l' := by
  rintro n _ ⟨⟨⟨x, v⟩, hx, hx'⟩, rfl⟩
  rw [Subfunctor.iInf_obj] at hx'
  refine ⟨(congrArg (((MonoidalClosed.pre (SSet.stdSimplex.map f)).app V).app n) hx).trans ?_, ?_⟩
  · exact congrArg (fun t => t.app n v) ((MonoidalClosed.curry_pre_app (SSet.stdSimplex.map f)
      (snd (SSet.stdSimplex.obj l) V)).trans (congrArg _ (whiskerRight_snd _ _)))
  · rw [Subfunctor.iInf_obj]
    exact Set.mem_iInter.2 fun i => Set.mem_iInter.1 hx' ((SSet.stdSimplex.map f).app _ i)

/-- The chains as a functor of their length. -/
def fibreChainsOver (w : W ⟶ V) : SimplexCategoryᵒᵖ ⥤ Over V where
  obj l := Over.mk ((fibreChains w l.unop).ι ≫ snd _ _)
  map {l l'} f := Over.homMk (V := Over.mk ((fibreChains w l'.unop).ι ≫ snd _ _))
    (SSet.Subcomplex.lift _ (range_fibreChains_le w f.unop)) rfl
  map_id l := Over.OverMorphism.ext ((cancel_mono (fibreChains w l.unop).ι).1 (by
    have e : SSet.stdSimplex.{u}.map (𝟙 l.unop) = 𝟙 _ := SSet.stdSimplex.map_id _
    change _ ≫ (MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 _))).app W ▷ V = _
    rw [e, MonoidalClosed.pre_id]
    rfl))
  map_comp {l l' l''} f g := Over.OverMorphism.ext ((cancel_mono (fibreChains w l''.unop).ι).1 (by
    have e : SSet.stdSimplex.{u}.map (g.unop ≫ f.unop) = _ := SSet.stdSimplex.map_comp _ _
    change _ ≫ (MonoidalClosed.pre (SSet.stdSimplex.map (g.unop ≫ f.unop))).app W ▷ V = _
    rw [e, MonoidalClosed.pre_map]
    rfl))

/-- The spaces of maps over `B`. -/
def spacesOver : (Over B)ᵒᵖ × Over B ⥤ SSet.{u} where
  obj a := mapOver a.1.unop.hom a.2.hom
  map {a b} f :=
    { app := fun n => ↾fun h => ⟨(f.1.unop.left ▷ _) ≫ h.1 ≫ f.2.left, by
        rw [Category.assoc, Category.assoc, Over.w f.2, h.2, ← Over.w f.1.unop,
          whiskerRight_fst_assoc]⟩
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
        change (f.1.unop.left ▷ _) ≫ ((a.1.unop.left ◁ SSet.stdSimplex.map φ.unop) ≫ x.1) ≫
          f.2.left = (b.1.unop.left ◁ SSet.stdSimplex.map φ.unop) ≫ (f.1.unop.left ▷ _) ≫ x.1 ≫
            f.2.left
        rw [Category.assoc, whisker_exchange_assoc] }
  map_id a := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    change (𝟙 _ ▷ _) ≫ x.1 ≫ 𝟙 _ = x.1
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]
  map_comp f g := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    change ((g.1.unop.left ≫ f.1.unop.left) ▷ _) ≫ x.1 ≫ f.2.left ≫ g.2.left =
      (g.1.unop.left ▷ _) ≫ ((f.1.unop.left ▷ _) ≫ x.1 ≫ f.2.left) ≫ g.2.left
    rw [comp_whiskerRight]
    simp only [Category.assoc]

/-- The strict diagrams of categories, given by their chains, that a family of diagrams gives:
at `(a, b, l)` the lifts of the diagram over `(a, b)` to chains of length `l` in the fibres. -/
def chainLifts (F : X ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V) :
    X.Elements ⥤ NUpleSimplicialSpace.{u} 3 :=
  Functor.curry.obj (Functor.prod'
    ((𝟭 _).prod (initFunctor 2).op ⋙ familyShapes X 2 ⋙ (Over.map F).op)
    (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙
      fibreChainsOver w) ⋙ spacesOver)

end Supplements

end
