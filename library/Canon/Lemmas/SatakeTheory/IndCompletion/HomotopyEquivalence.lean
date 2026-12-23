import Canon.InfinityFoundations.HomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Homotopy equivalences in simplicial categories

In a simplicial category a homotopy between two morphisms is an edge of the simplicial set of
maps.  Simplicial sets form such a category, and there these edges are the maps out of the
cylinder: so the homotopy equivalences of simplicial sets are the morphisms with an inverse up to
edges.  Simplicial functors carry inverses up to edges to such inverses, hence those with values
in simplicial sets carry them to homotopy equivalences.

## Main results

* `nonempty_edge_iff`: homotopies of maps of simplicial sets are edges.
* `isHomotopyEquivalence_iff_edge`: homotopy equivalences as morphisms of a simplicial category.
* `isHomotopyEquivalence_mapHom`: simplicial functors preserve them.
* `isHomotopyEquivalence_whiskerLeft`: a homotopy equivalence induces homotopy equivalences of the
  simplicial sets of maps.
-/

universe v u u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

namespace SatakeTheory.HomotopyEquivalence

section SSet

variable {A B : SSet.{v}}

/-- The maps out of the cylinder `A ⊗ Δ[1]` are the one-simplices of the simplicial set of maps
out of `A`. -/
def cylinderEquiv : (A ⊗ Δ[1] ⟶ B) ≃ (sHom A B) _⦋1⦌ where
  toFun H := show Functor.HomObj A B (coyoneda.obj (op (op ⦋1⦌))) from
    { app := fun c a ↦ TypeCat.ofHom fun x ↦
        H.app c ((x, SSet.stdSimplex.objEquiv.symm a.unop) : (A ⊗ Δ[1] : SSet).obj c)
      naturality := fun φ a ↦ by
        ext x
        exact NatTrans.naturality_apply H φ
          ((x, SSet.stdSimplex.objEquiv.symm a.unop) : (A ⊗ Δ[1] : SSet).obj _) }
  invFun e :=
    { app := fun c ↦ TypeCat.ofHom fun x ↦
        (show Functor.HomObj A B (coyoneda.obj (op (op ⦋1⦌))) from e).app c
          (SSet.stdSimplex.objEquiv x.2).op x.1
      naturality := fun c d φ ↦ by
        ext x
        exact ConcreteCategory.congr_hom
          ((show Functor.HomObj A B (coyoneda.obj (op (op ⦋1⦌))) from e).naturality φ
            (SSet.stdSimplex.objEquiv x.2).op) x.1 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The edge given by a map out of the cylinder starts at its restriction to the initial end. -/
theorem δ_one_cylinderEquiv (H : A ⊗ Δ[1] ⟶ B) :
    (sHom A B).δ 1 (cylinderEquiv H) = homEquiv' A B (SSet.ι₀ ≫ H) := by
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext x
  refine congrArg (H.app c) (Prod.ext rfl ?_)
  change SSet.stdSimplex.objEquiv.symm ((SimplexCategory.δ (1 : Fin 2)).op ≫ a).unop = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The edge given by a map out of the cylinder ends at its restriction to the final end. -/
theorem δ_zero_cylinderEquiv (H : A ⊗ Δ[1] ⟶ B) :
    (sHom A B).δ 0 (cylinderEquiv H) = homEquiv' A B (SSet.ι₁ ≫ H) := by
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext x
  refine congrArg (H.app c) (Prod.ext rfl ?_)
  change SSet.stdSimplex.objEquiv.symm ((SimplexCategory.δ (0 : Fin 2)).op ≫ a).unop = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- Two maps of simplicial sets are homotopic exactly when an edge joins them in the simplicial
set of maps. -/
theorem nonempty_edge_iff (f g : A ⟶ B) :
    Nonempty (SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) ↔ Nonempty (SSet.Homotopy f g) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨H, hH⟩ := cylinderEquiv.surjective e.edge
    exact ⟨{
      h := H
      rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩
      h₀ := (homEquiv' A B).injective
        ((δ_one_cylinderEquiv H).symm.trans ((congrArg _ hH).trans e.src_eq))
      h₁ := (homEquiv' A B).injective
        ((δ_zero_cylinderEquiv H).symm.trans ((congrArg _ hH).trans e.tgt_eq)) }⟩
  · rintro ⟨H⟩
    exact ⟨.mk (cylinderEquiv H.h) ((δ_one_cylinderEquiv H.h).trans (congrArg _ H.h₀))
      ((δ_zero_cylinderEquiv H.h).trans (congrArg _ H.h₁))⟩

/-- A map of simplicial sets is a homotopy equivalence exactly when it has an inverse up to
edges in the simplicial category of simplicial sets. -/
theorem isHomotopyEquivalence_iff_edge (f : A ⟶ B) :
    InfinityFoundations.IsHomotopyEquivalence f ↔
      ∃ g : B ⟶ A, Nonempty (SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) ∧
        Nonempty (SSet.Edge (homEquiv' B B (g ≫ f)) (homEquiv' B B (𝟙 B))) := by
  simp only [nonempty_edge_iff]
  rfl

end SSet

section Functor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type u'} [Category.{v} D] [SimplicialCategory D]

/-- The morphism that a simplicial functor assigns to a morphism. -/
def mapHom (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) : F.obj X ⟶ F.obj Y :=
  (eHomEquiv SSet.{v}).symm (eHomEquiv SSet.{v} f ≫ F.map X Y)

theorem eHomEquiv_mapHom (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    eHomEquiv SSet.{v} (mapHom F f) = eHomEquiv SSet.{v} f ≫ F.map X Y :=
  Equiv.apply_symm_apply _ _

theorem homEquiv'_mapHom (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    homEquiv' _ _ (mapHom F f) = (F.map X Y).app _ (homEquiv' X Y f) :=
  congrArg (SSet.unitHomEquiv _) (eHomEquiv_mapHom F f)

theorem mapHom_id (F : EnrichedFunctor SSet.{v} C D) (X : C) : mapHom F (𝟙 X) = 𝟙 (F.obj X) :=
  (eHomEquiv SSet.{v}).injective (by rw [eHomEquiv_mapHom]; simp)

theorem mapHom_comp (F : EnrichedFunctor SSet.{v} C D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHom F (f ≫ g) = mapHom F f ≫ mapHom F g :=
  (eHomEquiv SSet.{v}).injective (by
    rw [eHomEquiv_mapHom, eHomEquiv_comp, eHomEquiv_comp, eHomEquiv_mapHom, eHomEquiv_mapHom]
    simp)

/-- A simplicial functor carries edges between morphisms to edges. -/
theorem nonempty_edge_mapHom (F : EnrichedFunctor SSet.{v} C D) {X Y : C} {f g : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g))) :
    Nonempty (SSet.Edge (homEquiv' _ _ (mapHom F f)) (homEquiv' _ _ (mapHom F g))) := by
  obtain ⟨e⟩ := h
  rw [homEquiv'_mapHom, homEquiv'_mapHom]
  exact ⟨e.map (F.map X Y)⟩

/-- Simplicial functors with values in simplicial sets carry the homotopy equivalences of a
simplicial category, the morphisms with an inverse up to edges, to homotopy equivalences of
simplicial sets. -/
theorem isHomotopyEquivalence_mapHom (F : EnrichedFunctor SSet.{v} C SSet.{v}) {X Y : C}
    (f : X ⟶ Y) (hf : ∃ g : Y ⟶ X,
      Nonempty (SSet.Edge (homEquiv' X X (f ≫ g)) (homEquiv' X X (𝟙 X))) ∧
        Nonempty (SSet.Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 Y)))) :
    InfinityFoundations.IsHomotopyEquivalence (mapHom F f) := by
  obtain ⟨g, h, h'⟩ := hf
  refine (isHomotopyEquivalence_iff_edge _).2 ⟨mapHom F g, ?_, ?_⟩
  · rw [← mapHom_comp, ← mapHom_id]
    exact nonempty_edge_mapHom F h
  · rw [← mapHom_comp, ← mapHom_id]
    exact nonempty_edge_mapHom F h'

end Functor

section Hom

variable {K : SSet.{v}} {x y : K _⦋0⦌}

/-- The initial vertex of the map that names an edge. -/
theorem yonedaEquiv_symm_edge_zero (e : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = x := by
  refine (SSet.yonedaEquiv_symm_app_objEquiv_symm e.edge
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans ?_
  rw [← SimplexCategory.δ_one_eq_const]
  exact e.src_eq

/-- The final vertex of the map that names an edge. -/
theorem yonedaEquiv_symm_edge_one (e : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = y := by
  refine (SSet.yonedaEquiv_symm_app_objEquiv_symm e.edge
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans ?_
  rw [← SimplexCategory.δ_zero_eq_const]
  exact e.tgt_eq

/-- The initial end of the cylinder, mapped by an edge. -/
theorem ι₀_whiskerLeft_edge (L : SSet.{v}) (e : SSet.Edge x y) :
    SSet.ι₀ ≫ L ◁ SSet.yonedaEquiv.symm e.edge = (ρ_ L).inv ≫ L ◁ K.unitHomEquiv.symm x := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, SSet.ι₀_snd_assoc,
    SSet.const_comp, yonedaEquiv_symm_edge_zero]
  rfl

/-- The final end of the cylinder, mapped by an edge. -/
theorem ι₁_whiskerLeft_edge (L : SSet.{v}) (e : SSet.Edge x y) :
    SSet.ι₁ ≫ L ◁ SSet.yonedaEquiv.symm e.edge = (ρ_ L).inv ≫ L ◁ K.unitHomEquiv.symm y := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd, SSet.ι₁_snd_assoc,
    SSet.const_comp, yonedaEquiv_symm_edge_one]
  rfl

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composition with the ends of an edge gives homotopic maps of simplicial sets of maps. -/
theorem nonempty_homotopy_whiskerLeft (Z : C) {X Y : C} {f g : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Y f) (homEquiv' X Y g))) :
    Nonempty (SSet.Homotopy (eHomWhiskerLeft SSet.{v} Z f) (eHomWhiskerLeft SSet.{v} Z g)) := by
  obtain ⟨e⟩ := h
  refine ⟨{ h := (sHom Z X) ◁ SSet.yonedaEquiv.symm e.edge ≫ sHomComp Z X Y
            rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩
            h₀ := ?_
            h₁ := ?_ }⟩
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ι₀_whiskerLeft_edge _ e)).trans ?_)
    simp [eHomWhiskerLeft, homEquiv']
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ι₁_whiskerLeft_edge _ e)).trans ?_)
    simp [eHomWhiskerLeft, homEquiv']

/-- A homotopy equivalence `f : X ⟶ Y` of a simplicial category induces homotopy equivalences
`Map(Z, X) ⟶ Map(Z, Y)` of simplicial sets. -/
theorem isHomotopyEquivalence_whiskerLeft (Z : C) {X Y : C} (f : X ⟶ Y) (hf : ∃ g : Y ⟶ X,
      Nonempty (SSet.Edge (homEquiv' X X (f ≫ g)) (homEquiv' X X (𝟙 X))) ∧
        Nonempty (SSet.Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 Y)))) :
    InfinityFoundations.IsHomotopyEquivalence (eHomWhiskerLeft SSet.{v} Z f) := by
  obtain ⟨g, h, h'⟩ := hf
  refine ⟨eHomWhiskerLeft SSet.{v} Z g, ?_, ?_⟩
  · rw [← eHomWhiskerLeft_comp, ← eHomWhiskerLeft_id]
    exact nonempty_homotopy_whiskerLeft Z h
  · rw [← eHomWhiskerLeft_comp, ← eHomWhiskerLeft_id]
    exact nonempty_homotopy_whiskerLeft Z h'

end Hom

end SatakeTheory.HomotopyEquivalence
