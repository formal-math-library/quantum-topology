import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.LanglandsTheory.Sections.UnderPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.LevelMaps
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Evaluation of families of sections on a fixed space

Let the points of a space be points over the operations between the values of a diagram of
operators.  Then every arrow of a family on correspondences over the diagram is an arrow between
tuples of sections on the space, functorially.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

section Placed

variable {J O : Type w} [Category.{0} J] [Category.{0} O] (D : J ⥤ O) {𝒳 : Type u₁}
  [Category.{v₁} 𝒳] (P : 𝒳 ⥤ O)

/-- An object over a value of a diagram. -/
structure Placed where
  /-- The place in the diagram. -/
  place : J
  /-- The object. -/
  obj : 𝒳
  obj_eq : P.obj obj = D.obj place

namespace Placed

variable {D P}

/-- An arrow over a value of the diagram. -/
@[ext]
structure Hom (x y : Placed D P) where
  /-- The arrow of the diagram. -/
  place : x.place ⟶ y.place
  /-- The arrow. -/
  hom : x.obj ⟶ y.obj
  isHomLift : P.IsHomLift (D.map place) hom

instance : Category (Placed D P) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by rw [D.map_id]; exact IsHomLift.id x.obj_eq⟩
  comp f g := ⟨f.place ≫ g.place, f.hom ≫ g.hom, by
    have := f.isHomLift
    have := g.isHomLift
    rw [D.map_comp]
    infer_instance⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end Placed

end Placed

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}

variable (D ω β a) in
/-- The points of a space as points over all operations between values of a diagram. -/
structure PlacedPoints where
  /-- The points. -/
  points : K ⊗ nerve (Operation (D ⋙ π)) ⟶ W
  points_toOperation : points ≫ ω = snd _ _ ≫ nerveMap (Operation.along D π)
  points_base : points ≫ β = fst _ _ ≫ a

namespace PlacedPoints

variable (H : PlacedPoints D ω β a) {n : ℕ}

/-- The points over the parts of a chain. -/
def path (σ : ComposableArrows J n) : K ⊗ nerve (SubOperation (D ⋙ π) σ) ⟶ W :=
  K ◁ nerveMap (SubOperation.toOperation σ) ≫ H.points

theorem path_toOperation (σ : ComposableArrows J n) : H.path σ ≫ ω =
    snd _ _ ≫ nerveMap (SubOperation.along D π σ) ≫
      nerveMap (SubOperation.toOperation (σ ⋙ D)) := by
  rw [path, Category.assoc, H.points_toOperation, whiskerLeft_snd_assoc]
  rfl

theorem path_base (σ : ComposableArrows J n) : H.path σ ≫ β = fst _ _ ≫ a := by
  rw [path, Category.assoc, H.points_base, whiskerLeft_fst_assoc]

theorem whiskerLeft_path (σ : ComposableArrows J n) {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1)) :
    K ◁ nerveMap (SubOperation.restrict σ τ) ≫ H.path σ =
      H.path (σ.whiskerLeft τ.monotone.functor) := by
  rw [path, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rfl

variable [Quasicategory B] (hq : IsCoCartesianFamily p)

/-- **The values of a section** over the values of a chain. -/
def values {σ : ComposableArrows J n} {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) :
    PartValues (D ⋙ π) (sectionsIndex p a) σ where
  functor := valuesAlong hs (SubOperation.along D π σ) (H.path σ) (H.path_toOperation σ)
    (H.path_base σ)
  obj_eq x := index_obj_valuesAlong _ _ _ _ _ x
  isHomLift f := isHomLift_valuesAlong hs (SubOperation.along D π σ) _ _ _ f
  isUniversalArrow f h := isUniversalArrow_valuesAlong hs (SubOperation.along D π σ) _ _ _ hq f h

variable (ω β p) in
/-- The homotopy category of a family on correspondences. -/
abbrev FamilyHo : Type w :=
  ((SSet.truncation 2).obj (correspondenceFamily ω β p)).HomotopyCategory

variable (D ω β p) in
/-- Objects and arrows of the family over the diagram. -/
abbrev PlacedSections : Type w :=
  Placed D (indexFunctor (correspondenceFamily.proj ω β p))

/-- The object of a section over a place. -/
def ofSection (σ : ComposableArrows J 0) {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) : PlacedSections D ω β p where
  place := σ.obj 0
  obj := HomotopyCategory.mk (V := (SSet.truncation 2).obj (correspondenceFamily ω β p))
    (⟨σ ⋙ D, s, hs⟩ : (correspondenceFamily ω β p) _⦋0⦌)
  obj_eq := rfl

/-- The face of an arrow opposite to a vertex. -/
abbrev edgeFace (i : Fin 2) : Fin (0 + 1) →o Fin (1 + 1) :=
  (SimplexCategory.δ (n := 0) i).toOrderHom

/-- The arrow of a section over an arrow of places. -/
def ofEdge (σ : ComposableArrows J 1) {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) :
    ofSection (σ.whiskerLeft (edgeFace 1).monotone.functor) (hs.restrict ω β p (edgeFace 1)) ⟶
      ofSection (σ.whiskerLeft (edgeFace 0).monotone.functor)
        (hs.restrict ω β p (edgeFace 0)) where
  place := σ.map (homOfLE (Fin.zero_le 1))
  hom := HomotopyCategory.homMk (Edge.mk (X := correspondenceFamily ω β p) ⟨σ ⋙ D, s, hs⟩
    rfl rfl).toTruncated
  isHomLift := isHomLift_homMk _ _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The values of a restricted section. -/
theorem values_restrict {σ : ComposableArrows J n} {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1)) :
    H.values hq (σ := σ.whiskerLeft τ.monotone.functor) (hs.restrict ω β p τ) =
      (H.values hq hs).restrict τ := by
  have key : ∀ {A A' : PartValues (D ⋙ π) (sectionsIndex p a) (σ.whiskerLeft τ.monotone.functor)},
      A.functor = A'.functor → A = A' := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
    rfl
  have hω := H.path_toOperation (σ.whiskerLeft τ.monotone.functor)
  have hβ := H.path_base (σ.whiskerLeft τ.monotone.functor)
  have h := valuesAlong_comp hs (SubOperation.along D π σ) (H.path σ) (H.path_toOperation σ)
    (H.path_base σ) (SubOperation.restrict σ τ) (by rw [whiskerLeft_path]; exact hω)
    (by rw [whiskerLeft_path]; exact hβ)
  simp only [whiskerLeft_path] at h
  exact key ((valuesAlong_restrict hs (SubOperation.restrict σ τ ⋙ SubOperation.along D π σ) _ hω hβ
    τ (SubOperation.along D π (σ.whiskerLeft τ.monotone.functor)) rfl hω).trans h)

/-- **An evaluation**: a functor with projections onto the values of sections, that takes the arrow
of a section to the arrow between the tuples of its values. -/
structure Evaluation where
  /-- The functor. -/
  functor : PlacedSections D ω β p ⥤ SectionsHo p a
  /-- The projections. -/
  proj {σ : ComposableArrows J 0} {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) (b : Fin ((D ⋙ π).obj (σ.obj 0)).card) :
    functor.obj (ofSection σ hs) ⟶ (H.values hq hs).functor.obj (PartValues.position 0 b)
  isLevelTuple {σ : ComposableArrows J 0} {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) :
    (H.values hq hs).IsLevelTuple 0 (proj hs)
  isLevelMap {σ : ComposableArrows J 1} {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) :
    (H.values hq hs).IsLevelMap (Fin.zero_le 1)
      (fun b => proj (σ := σ.whiskerLeft (edgeFace 1).monotone.functor)
        (hs.restrict ω β p (edgeFace 1)) b ≫ eqToHom (by rw [values_restrict]; rfl))
      (fun b => proj (σ := σ.whiskerLeft (edgeFace 0).monotone.functor)
        (hs.restrict ω β p (edgeFace 0)) b ≫ eqToHom (by rw [values_restrict]; rfl))
      (functor.map (ofEdge σ hs))

end PlacedPoints

end SatakeTheory
