import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.RelativeNerveCylinderFibre
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Cylinder

/-!
# Sections over the cylinder of levels with constant end

Let `P` be a diagram of Kan complexes on the levels and objects of a category whose maps to the
end are Kan fibrations. The sections over the cylinder with a given constant at the end form a
connected space when the sections of a kernel of the maps to the end, containing the constant at
the start, are connected.

## Main definitions

* `DerivedGeometry.Levels.inclusion`, `DerivedGeometry.Levels.proj`,
  `DerivedGeometry.Levels.toEnd`.

## Main results

* `DerivedGeometry.subsingleton_π₀_fibre_indexCylinder`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.RelativeNerve SatakeTheory.RankOne.InfinityCat.RelativeNerve
open SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {K B : SSet.{u}}

/-- The values of constant sections follow a map of diagrams. -/
theorem whiskerLeft_constantSectionsOn_postcomp {F G : I ⥤ SSet.{u}}
    (c : (Functor.const I).obj B ⟶ F) (b : K ⟶ nerve I) (α : F ⟶ G) :
    (K ◁ constantSectionsOn c b) ≫ mapOver.ev _ _ ≫ Monadicity.nerveMapNat α =
      (K ◁ constantSectionsOn (c ≫ α) b) ≫ mapOver.ev _ _ := by
  rw [← constantSectionsOn_postcomp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_postcomp_ev]

/-- The values of constant sections of a restricted diagram. -/
theorem whiskerLeft_constantSectionsOn_reindex (π : I ⥤ J) (F : J ⥤ SSet.{u})
    (c : (Functor.const J).obj B ⟶ F) (v : K ⟶ nerve I) :
    (K ◁ constantSectionsOn (restrictConstant π F c) v) ≫ mapOver.ev _ _ ≫ reindex π F =
      (K ◁ constantSectionsOn c (v ≫ nerveMap π)) ≫ mapOver.ev _ _ := by
  rw [← constantSectionsOn_reindex, mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, mapOver.whiskerLeft_curry_ev]

/-- The values of constant sections over equal maps. -/
theorem whiskerLeft_constantSectionsOn_congr {F : I ⥤ SSet.{u}}
    (c : (Functor.const I).obj B ⟶ F) {b b' : K ⟶ nerve I} (h : b = b') :
    (K ◁ constantSectionsOn c b) ≫ mapOver.ev _ _ =
      (K ◁ constantSectionsOn c b') ≫ mapOver.ev _ _ := by
  subst h
  rfl

end SatakeTheory.RankOne.InfinityCat.RelativeNerve

namespace SatakeTheory.RankOne.DerivedGeometry

instance (a b : ArrowIndex.{u}) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg ULift.up (InducedCategory.hom_ext (Subsingleton.elim _ _))⟩

namespace Levels

variable (C : Type (u + 1)) [Category.{u} C]

/-- A level of the arrow. -/
abbrev arrowLevel (i : Fin 2) : ArrowIndex.{u} := levelsUp.obj i

/-- The objects at a level. -/
def inclusion (i : Fin 2) : AsSmall.{u + 1} C ⥤ Levels C :=
  AsSmall.down ⋙ Prod.sectR (arrowLevel i) C ⋙ AsSmall.up

/-- The levels forgotten. -/
def proj : Levels C ⥤ AsSmall.{u + 1} C :=
  AsSmall.down ⋙ CategoryTheory.Prod.snd _ C ⋙ AsSmall.up

/-- The map of a level to the end. -/
def toEnd : 𝟭 (Levels C) ⟶ proj C ⋙ inclusion C 1 where
  app x := AsSmall.up.map
    (Prod.mkHom
      (levelsUp.map
        (homOfLE (Fin.le_last (AsSmall.down.obj x).1.objDown.down)))
      (𝟙 (AsSmall.down.obj x).2))
  naturality _ _ f := ULift.down_injective (Prod.ext (Subsingleton.elim _ _)
    ((Category.comp_id f.down.2).trans (Category.id_comp f.down.2).symm))

/-- The map to the end is an isomorphism at the end. -/
theorem isIso_toEnd_app (x : AsSmall.{u + 1} C) : IsIso ((toEnd C).app ((inclusion C 1).obj x)) :=
    by
  have h : (toEnd C).app ((inclusion C 1).obj x) = 𝟙 ((inclusion C 1).obj x) :=
    ULift.down_injective (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [h]
  exact inferInstanceAs (IsIso (𝟙 ((inclusion C 1).obj x)))

/-- The start of the cylinder is the first level. -/
theorem ι₀_indexCylinder : SSet.ι₀ ≫ indexCylinder C = nerveMap (inclusion C 0) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact _root_.CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (ULift.down_injective (Prod.ext (Subsingleton.elim _ _) rfl))

/-- The end of the cylinder is the second level. -/
theorem ι₁_indexCylinder : SSet.ι₁ ≫ indexCylinder C = nerveMap (inclusion C 1) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact _root_.CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (ULift.down_injective (Prod.ext (Subsingleton.elim _ _) rfl))

/-- The cylinder is constant in the objects. -/
theorem indexCylinder_proj : indexCylinder C ≫ nerveMap (proj C) = fst _ _ := rfl

end Levels

open SatakeTheory.RankOne.DerivedGeometry.Levels

variable {C : Type (u + 1)} [Category.{u} C] {P : Levels C ⥤ SSet.{u + 1}}
  (hP : ∀ i, SSet.KanComplex (P.obj i))
  (hfib : ∀ x, Fibration (P.map ((toEnd C).app ((Levels.inclusion C 0).obj x))))
  {G : AsSmall.{u + 1} C ⥤ SSet.{u + 1}} (α : G ⟶ Levels.inclusion C 0 ⋙ P)
  (hker : ∀ i n (x : (P.obj ((Levels.inclusion C 0).obj i)).obj n) (g : (G.obj i).obj n),
    (P.map ((toEnd C).app ((Levels.inclusion C 0).obj i))).app n x =
        (P.map ((toEnd C).app ((Levels.inclusion C 0).obj i))).app n ((α.app i).app n g) →
      ∃ g', (α.app i).app n g' = x)
  (hconst : ∀ i n (g g' : (G.obj i).obj n),
    (P.map ((toEnd C).app ((Levels.inclusion C 0).obj i))).app n ((α.app i).app n g) =
      (P.map ((toEnd C).app ((Levels.inclusion C 0).obj i))).app n ((α.app i).app n g'))
  (hα : ∀ i n, Function.Injective ((α.app i).app n))
  (c : (Functor.const (Levels C)).obj (Δ[0] : SSet.{u + 1}) ⟶ P)
  (g₀ : (Functor.const (AsSmall.{u + 1} C)).obj (Δ[0] : SSet.{u + 1}) ⟶ G)
  (hc : g₀ ≫ α = restrictConstant (Levels.inclusion C 0) P c)
  (hG : ∀ a : (∂Δ[1] : SSet.{u + 1}) ⟶
      mapOver (𝟙 (nerve (AsSmall.{u + 1} C))) (Export.relativeNerve.proj G),
    ∃ τ, ∂Δ[1].ι ≫ τ = a)

include hP hfib hker hconst hα hc hG in
/-- **Sections over the cylinder of levels with constant end form a connected space** when the
sections of the kernel are connected. -/
theorem subsingleton_π₀_fibre_indexCylinder :
    Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ rfl (Export.relativeNerve.proj P) :
        mapOver (indexCylinder C) _ ⟶ _)
      (constantSectionsOn c (SSet.ι₁ ≫ indexCylinder C)))) := by
  let η : P ⟶ proj C ⋙ Levels.inclusion C 1 ⋙ P :=
    { app := fun x => P.map ((toEnd C).app x)
      naturality := fun x y f => by
        refine (P.map_comp _ _).symm.trans (Eq.trans ?_ (P.map_comp _ _))
        exact congrArg P.map ((toEnd C).naturality f) }
  have hend : ∀ x, IsIso (η.app ((Levels.inclusion C 1).obj x)) := fun x =>
    have := isIso_toEnd_app C x
    inferInstanceAs (IsIso (P.map _))
  have hη : ∀ x, Fibration (η.app x) := by
    intro x
    obtain ⟨⟨⟨i⟩, a⟩, rfl⟩ : ∃ y, AsSmall.up.obj y = x := ⟨AsSmall.down.obj x, rfl⟩
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · exact hfib (AsSmall.up.obj a)
    · exact (fun {X Y : SSet.{u + 1}} (f : X ⟶ Y) (_ : IsIso f) =>
        (inferInstance : Fibration f)) _ (hend (AsSmall.up.obj a))
  let b := nerve (AsSmall.{u + 1} C)
  let g : b ⟶ Export.relativeNerve G :=
    lift (𝟙 b) (SSet.stdSimplex.isTerminalObj₀.from b) ≫ (b ◁ constantSectionsOn g₀ (𝟙 b)) ≫
      mapOver.ev _ _
  have hg' : fst b Δ[0] ≫ g = (b ◁ constantSectionsOn g₀ (𝟙 b)) ≫ mapOver.ev _ _ := by
    have h : fst b Δ[0] ≫ lift (𝟙 b) (SSet.stdSimplex.isTerminalObj₀.from b) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.id_comp _))
  have hg : g ≫ Export.relativeNerve.proj G = 𝟙 b := by
    simp only [g, Category.assoc, mapOver.ev_comp, Category.comp_id]
    exact (congrArg (_ ≫ ·) (whiskerLeft_fst _ _)).trans (lift_fst _ _)
  let d := restrictConstant (Levels.inclusion C 1) P c
  have hd : c ≫ η = restrictConstant (proj C) (Levels.inclusion C 1 ⋙ P) d := by
    ext1
    ext1 x
    exact (c.naturality ((toEnd C).app x)).symm.trans (Category.id_comp _)
  refine subsingleton_π₀_fibre_cylinder_end (P₁ := Levels.inclusion C 1 ⋙ P) (proj C) η
    (Levels.inclusion C 0)
    (Levels.inclusion C 1) (ι₀_indexCylinder C) (ι₁_indexCylinder C) (indexCylinder_proj C) hP
    (fun i => hP _) hη (fun x => haveI := hend x; HigherCat.isWeakEquivalence_of_isIso _) α hker
    hconst hα g hg hG (constantSectionsOn c (SSet.ι₁ ≫ indexCylinder C)) ?_
  have e₁ : (b ◁ constantSectionsOn c (SSet.ι₁ ≫ indexCylinder C)) ≫ mapOver.ev _ _ ≫
      Monadicity.nerveMapNat η ≫ reindex (proj C) (Levels.inclusion C 1 ⋙ P) =
      (b ◁ constantSectionsOn d ((SSet.ι₁ ≫ indexCylinder C) ≫ nerveMap (proj C))) ≫
        mapOver.ev _ _ := by
    rw [reassoc_of% whiskerLeft_constantSectionsOn_postcomp, hd,
      whiskerLeft_constantSectionsOn_reindex]
  have e₀ : fst b Δ[0] ≫ g ≫ Monadicity.nerveMapNat α ≫ reindex (Levels.inclusion C 0) P ≫
      Monadicity.nerveMapNat η ≫ reindex (proj C) (Levels.inclusion C 1 ⋙ P) =
      (b ◁ constantSectionsOn d ((𝟙 b ≫ nerveMap (Levels.inclusion C 0)) ≫ nerveMap (proj C))) ≫
        mapOver.ev _ _ := by
    rw [reassoc_of% hg', reassoc_of% whiskerLeft_constantSectionsOn_postcomp, hc,
      reassoc_of% whiskerLeft_constantSectionsOn_reindex,
      reassoc_of% whiskerLeft_constantSectionsOn_postcomp, hd,
      whiskerLeft_constantSectionsOn_reindex]
  refine e₁.trans ((whiskerLeft_constantSectionsOn_congr d ?_).trans e₀.symm)
  rw [Category.id_comp, ← ι₀_indexCylinder, Category.assoc, Category.assoc, indexCylinder_proj,
    SSet.ι₀_fst, SSet.ι₁_fst]

end SatakeTheory.RankOne.DerivedGeometry

end
