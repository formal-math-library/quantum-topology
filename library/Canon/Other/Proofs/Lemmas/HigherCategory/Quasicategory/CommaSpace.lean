import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy

/-!
# Comma spaces of maps of simplicial sets

The comma space of a map consists of the simplices of the source with a path from their image; it
is natural in the map, so that a map of diagrams has a diagram of comma spaces. Unlike for the
spaces of invertible paths, the paths are arbitrary.

## Main definitions

* `SSet.commaDiagram`, `SSet.commaDiagramStart`, `SSet.commaDiagramEnd`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u v w

namespace SSet

variable {W X Y : SSet.{u}}

/-- The simplices of `X` with paths from their images under `f`. -/
noncomputable def commaSpace (f : X ⟶ Y) : (X ⊗ (ihom (Δ[1] : SSet.{u})).obj Y).Subcomplex where
  obj m := {z | (Canon.evalVertex (stdSimplex.obj₀Equiv.symm 0) Y).app m z.2 = f.app m z.1}
  map {m m'} g z hz := by
    show (Canon.evalVertex _ Y).app m' (((ihom (Δ[1] : SSet.{u})).obj Y).map g z.2) =
      f.app m' (X.map g z.1)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, show _ = _ from hz]

namespace commaSpace

variable {f : X ⟶ Y}

/-- The start of a point of the comma space. -/
noncomputable def start (f : X ⟶ Y) : (commaSpace f : SSet.{u}) ⟶ X :=
  (commaSpace f).ι ≫ fst _ _

/-- The path of a point of the comma space. -/
noncomputable def path (f : X ⟶ Y) : (commaSpace f : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
  (commaSpace f).ι ≫ snd _ _

/-- The end of the path. -/
noncomputable def finish (f : X ⟶ Y) : (commaSpace f : SSet.{u}) ⟶ Y :=
  path f ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm 1) Y

/-- The cylinder of the paths of a family in the comma space. -/
noncomputable def cylinder (a : W ⟶ (commaSpace f : SSet.{u})) : Δ[1] ⊗ W ⟶ Y :=
  uncurry (a ≫ path f)

theorem atTime_zero_cylinder (a : W ⟶ (commaSpace f : SSet.{u})) :
    atTime 0 W ≫ cylinder a = (a ≫ start f) ≫ f := by
  rw [cylinder, ← Canon.comp_evalVertex]
  exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by exact (a.app m w).2

theorem atTime_one_cylinder (a : W ⟶ (commaSpace f : SSet.{u})) :
    atTime 1 W ≫ cylinder a = a ≫ finish f := by
  rw [cylinder, ← Canon.comp_evalVertex, Category.assoc]
  rfl

/-- The family in the comma space given by starts and a cylinder. -/
noncomputable def ofCylinder (x : W ⟶ X) (h : Δ[1] ⊗ W ⟶ Y) (h₀ : atTime 0 W ≫ h = x ≫ f) :
    W ⟶ (commaSpace f : SSet.{u}) :=
  Subcomplex.lift (lift x (curry h)) (by
    rintro m - ⟨w, rfl⟩
    show (curry h ≫ Canon.evalVertex _ Y).app m w = (x ≫ f).app m w
    rw [Canon.comp_evalVertex, uncurry_curry]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) w)

@[simp]
theorem ofCylinder_start (x : W ⟶ X) (h : Δ[1] ⊗ W ⟶ Y) (h₀ : atTime 0 W ≫ h = x ≫ f) :
    ofCylinder x h h₀ ≫ start f = x := rfl

@[simp]
theorem cylinder_ofCylinder (x : W ⟶ X) (h : Δ[1] ⊗ W ⟶ Y) (h₀ : atTime 0 W ≫ h = x ≫ f) :
    cylinder (ofCylinder x h h₀) = h :=
  uncurry_curry h

/-- Families in the comma space are known by their starts and cylinders. -/
theorem hom_ext {a b : W ⟶ (commaSpace f : SSet.{u})} (h : a ≫ start f = b ≫ start f)
    (h' : cylinder a = cylinder b) : a = b := by
  rw [← cancel_mono (commaSpace f).ι]
  exact CartesianMonoidalCategory.hom_ext _ _ h (uncurry_injective h')

end commaSpace

variable {J : Type v} [Category.{w} J] {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)

/-- The diagram of comma spaces of a map of diagrams. -/
noncomputable def commaDiagram : J ⥤ SSet.{u} where
  obj j := commaSpace (φ.app j)
  map {i j} g := Subcomplex.lift
    ((commaSpace (φ.app i)).ι ≫ (F.map g ⊗ₘ (ihom (Δ[1] : SSet.{u})).map (G.map g))) (by
      rintro m - ⟨z, rfl⟩
      refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Canon.ihom_map_evalVertex (G.map g) (stdSimplex.obj₀Equiv.symm 0)) m) z.1.2) ?_
      exact (congrArg ((G.map g).app m) z.2).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) m) z.1.1).symm)
  map_id i := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id i) m) z.1.1
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg
        (ihom (Δ[1] : SSet.{u})).map (G.map_id i)).trans ((ihom _).map_id _)) m) z.1.2
  map_comp g h := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp g h) m) z.1.1
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg
        (ihom (Δ[1] : SSet.{u})).map (G.map_comp g h)).trans ((ihom _).map_comp _ _)) m) z.1.2

/-- The starts of the paths, as a map of diagrams. -/
noncomputable def commaDiagramStart : commaDiagram φ ⟶ F where
  app j := commaSpace.start (φ.app j)
  naturality _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The ends of the paths, as a map of diagrams. -/
noncomputable def commaDiagramEnd : commaDiagram φ ⟶ G where
  app j := commaSpace.finish (φ.app j)
  naturality _ _ g := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.ihom_map_evalVertex (G.map g) (stdSimplex.obj₀Equiv.symm 1)) m) z.1.2

end SSet
