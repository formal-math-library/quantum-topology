import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeTwist
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite

/-!
# The factors of the first bundle with the torsor at the point

The first bundle of a point of the Hecke stack and the torsor at the point of the curve are induced
from their fibre product along the two projections of the product of the groups.

## Main definitions

* `SatakeTheory.Tori.heckePoint`: the point of the curve of a point of the Hecke stack.

## Main results

* `SatakeTheory.Tori.nonempty_hom_bunStackMap_id`: bundles induced along the identity.
* `SatakeTheory.Tori.nonempty_heckeSource_hom`: the first bundle.
* `SatakeTheory.Tori.nonempty_heckePoint_hom`: the torsor at the point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.TrivialisedTorsor ClassicalLanglands
  DerivedGeometry LanglandsTheory.BunPicard LanglandsStatement
open scoped MonObj

namespace SatakeTheory.Tori

section Torsor

variable {B : Scheme.{u}} {G G₁ : Over B} [GrpObj G] [GrpObj G₁] (π : G ⟶ G₁) [IsMonHom π]
  [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom] {Y : Over B}

/-- A map equivariant along a homomorphism identifies the induced torsor. -/
theorem exists_mapOver_of_equivariant {E : SchemeTorsor G Y} {T : SchemeTorsor G₁ Y} {f : Y ⟶ Y}
    (hf : f = 𝟙 Y) (t : E.tot ⟶ T.tot) (hp : t ≫ T.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ T.act) :
    ∃ θ : MapOver f (inducedAlong π E) T, toInducedAlong π E ≫ θ.hom = t := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc π (toInducedAlong π E)
    (toInducedAlong_proj π E) (act_toInducedAlong π E) (q := f) (F := T) t
    (by rw [hp, hf, Category.comp_id]) ht
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁⟩

end Torsor

section Stack

variable {k : CommRingCat.{u}} {X G G' : Over (Spec k)} [GrpObj G] [GrpObj G']
  [IsSeparated X.hom]

variable (X G) in
/-- **The point of the curve** of a point of the Hecke stack. -/
def heckePoint :
    (heckeStack X G PUnit.{u + 1}).toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory where
  obj A := ⟨A.algebra, A.points ⟨⟩⟩
  map m := ⟨m.map, (m.points_eq ⟨⟩).symm⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl
  w := rfl

omit [IsSeparated X.hom] in
variable (X G) in
/-- Inducing bundles along the identity changes nothing. -/
theorem nonempty_hom_bunStackMap_id [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    Nonempty (BasedFunctor.id (bunStack X G).toBasedCategory ⟶ bunStackMap X (𝟙 G)) := by
  have hid : ∀ A : BunPoint X G, X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := fun A => by simp
  choose θ hθ using fun A : BunPoint X G => exists_mapOver_of_equivariant (𝟙 G) (hid A)
    (E := A.torsor) (𝟙 A.torsor.tot) (Category.id_comp _) (by simp)
  have hnat : ∀ {A C : BunPoint X G} (m : A ⟶ C), m ≫ (⟨𝟙 C.algebra, θ C⟩ : C ⟶
      (inducedFunctor X (𝟙 G)).obj C) = (⟨𝟙 A.algebra, θ A⟩ : A ⟶ (inducedFunctor X (𝟙 G)).obj A) ≫
        (inducedFunctor X (𝟙 G)).map m := fun {A C} m => by
    have h : (θ C).compOver m.torsor (f' := X ◁ (algSpec k).map m.map.op)
          (by rw [hid, Category.id_comp]) =
        (inducedMapOver (𝟙 G) m.torsor).compOver (θ A) (by rw [hid, Category.comp_id]) := by
      refine compOver_eq_of_induced (𝟙 G) _ _ ?_
      rw [reassoc_of% hθ C, toInducedAlong_inducedMapOver_assoc, hθ A, Category.comp_id]
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨{ app := fun A => ⟨𝟙 A.algebra, θ A⟩
           naturality := fun A C m => hnat m
           isHomLift' := fun A => isHomLift_id_of_map_eq (bunStack X G) _ rfl rfl rfl }⟩

variable (D : OffDiagonal X G')

/-- **The first bundle** is induced from its product with the torsor at the point. -/
theorem nonempty_heckeSource_hom [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    Nonempty (heckeSource X G PUnit.{u + 1} ⟶
      (heckeProduct D).comp (bunStackMap X (fst G G'))) := by
  have hid : ∀ A : HeckePoint X G PUnit.{u + 1},
      X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := fun A => by simp
  choose θ hθ using fun A : HeckePoint X G PUnit.{u + 1} =>
    exists_mapOver_of_equivariant (fst G G') (hid A)
      (A.source.prodFst (D.atPoint (A.points ⟨⟩))) rfl
      (A.source.act_prodFst (D.atPoint (A.points ⟨⟩)))
  let app : ∀ A : HeckePoint X G PUnit.{u + 1}, (⟨A.algebra, A.source⟩ : BunPoint X G) ⟶
      (inducedFunctor X (fst G G')).obj ((heckeProductFunctor D).obj A) :=
    fun A => ⟨𝟙 A.algebra, θ A⟩
  have hnat : ∀ {A C : HeckePoint X G PUnit.{u + 1}} (m : A ⟶ C),
      (⟨m.map, m.source⟩ : (⟨A.algebra, A.source⟩ : BunPoint X G) ⟶ ⟨C.algebra, C.source⟩) ≫
          app C =
        app A ≫ (inducedFunctor X (fst G G')).map ((heckeProductFunctor D).map m) :=
    fun {A C} m => by
    have h : (θ C).compOver m.source (f' := X ◁ (algSpec k).map m.map.op)
          (by rw [hid, Category.id_comp]) =
        (inducedMapOver (fst G G') (prodMapOver m.source
          (D.atPointMap ((algSpec k).map m.map.op) (m.points_eq ⟨⟩)))).compOver (θ A)
            (by rw [hid, Category.comp_id]) := by
      refine compOver_eq_of_induced (fst G G') _ _ ?_
      rw [reassoc_of% hθ C, toInducedAlong_inducedMapOver_assoc, hθ A]
      exact (prodMapOver_hom_fst _ _).symm
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨{ app := app
           naturality := fun A C m => hnat m
           isHomLift' := fun A => isHomLift_id_of_map_eq (bunStack X G) (app A) rfl rfl rfl }⟩

/-- **The torsor at the point** is induced from its product with the first bundle. -/
theorem nonempty_heckePoint_hom [IsAffineHom G'.hom] [Flat G'.hom]
    [LocallyOfFinitePresentation G'.hom] :
    Nonempty ((heckePoint X G).comp D.pointFunctor ⟶
      (heckeProduct D).comp (bunStackMap X (snd G G'))) := by
  have hid : ∀ A : HeckePoint X G PUnit.{u + 1},
      X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := fun A => by simp
  choose θ hθ using fun A : HeckePoint X G PUnit.{u + 1} =>
    exists_mapOver_of_equivariant (snd G G') (hid A)
      (A.source.prodSnd (D.atPoint (A.points ⟨⟩))) (A.source.isPullback_prodFst _).w.symm
      (A.source.act_prodSnd (D.atPoint (A.points ⟨⟩)))
  let app : ∀ A : HeckePoint X G PUnit.{u + 1}, (⟨A.algebra, D.atPoint (A.points ⟨⟩)⟩ :
      BunPoint X G') ⟶ (inducedFunctor X (snd G G')).obj ((heckeProductFunctor D).obj A) :=
    fun A => ⟨𝟙 A.algebra, θ A⟩
  have hnat : ∀ {A C : HeckePoint X G PUnit.{u + 1}} (m : A ⟶ C),
      (⟨m.map, D.atPointMap ((algSpec k).map m.map.op) (m.points_eq ⟨⟩)⟩ :
        (⟨A.algebra, D.atPoint (A.points ⟨⟩)⟩ : BunPoint X G') ⟶
          ⟨C.algebra, D.atPoint (C.points ⟨⟩)⟩) ≫ app C =
        app A ≫ (inducedFunctor X (snd G G')).map ((heckeProductFunctor D).map m) :=
    fun {A C} m => by
    have h : (θ C).compOver (D.atPointMap ((algSpec k).map m.map.op) (m.points_eq ⟨⟩))
          (f' := X ◁ (algSpec k).map m.map.op) (by rw [hid, Category.id_comp]) =
        (inducedMapOver (snd G G') (prodMapOver m.source
          (D.atPointMap ((algSpec k).map m.map.op) (m.points_eq ⟨⟩)))).compOver (θ A)
            (by rw [hid, Category.comp_id]) := by
      refine compOver_eq_of_induced (snd G G') _ _ ?_
      rw [reassoc_of% hθ C, toInducedAlong_inducedMapOver_assoc, hθ A]
      exact (prodMapOver_hom_snd _ _).symm
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨{ app := app
           naturality := fun A C m => hnat m
           isHomLift' := fun A => isHomLift_id_of_map_eq (bunStack X G') (app A) rfl rfl rfl }⟩

end Stack

end SatakeTheory.Tori

end
