import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.StatementNotions.Supercohomology.CellMaps

/-!
# Cells on enlarged objects

Let the objects `X` of a simplicial category have natural enlargements `X ⟶ L X`, and consider cells
on `L X` as other cells on `X`.  If the latter are classified up to weak equivalence by data that do
not distinguish the two images of `L X` in `L (L X)`, then the objects with cells on the enlargement
are equivalent to the objects with cells.

## Main results

* `HigherFusion.SimplicialCells.isWeakEquivalence_thickening`: this statement.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion.SimplicialCells

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {L : W ⟶ W}
  (η : SimplicialTransformation (𝟙 W) L) {C K D : SimplicialCells W}

/-- The unit of the enlargement at an object. -/
abbrev unitAt {n : SimplexCategoryᵒᵖ} (X : (W.obj n).carrier) : X ⟶ (L.app n).1.obj X :=
  (η.app n).app X

theorem unitAt_naturality {n : SimplexCategoryᵒᵖ} {X Y : (W.obj n).carrier} (f : X ⟶ Y) :
    f ≫ unitAt η Y = unitAt η X ≫ (L.app n).1.map f :=
  (η.app n).naturality f

theorem comap_pull_unitAt {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : (W.obj m).carrier}
    (c : C.cells X) : (C.comap L).pull φ (X := X) (C.push (unitAt η X) c) =
      C.push (unitAt η ((W.map φ).1.obj X)) (C.pull φ c) :=
  eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (C.pull_push φ _ c)).trans
    (C.push_heq rfl (obj_naturality L φ X) (η.map φ X) HEq.rfl)))

/-- Cells on the objects give cells on their enlargements. -/
def enlarge (σ : (C.comap L).Map K) : C.total ⟶ K.total where
  app n := ⟨{ obj := fun X => ⟨X.base, σ.app (C.push (unitAt η X.base) X.cells)⟩
              map := fun {X Y} f => ⟨f.1, by
                refine (σ.push f.1 _).symm.trans (congrArg σ.app ?_)
                refine (C.push_comp _ _ X.cells).symm.trans ?_
                rw [← unitAt_naturality, C.push_comp, f.2]⟩ }, fun X => rfl⟩
  naturality m n φ := by
    have h (X : C.Total m) : (⟨(W.map φ).1.obj X.base, σ.app (C.push (unitAt η _)
        (C.pull φ X.cells))⟩ : K.Total n) = ⟨(W.map φ).1.obj X.base,
          K.pull φ (σ.app (C.push (unitAt η X.base) X.cells))⟩ := by
      rw [← comap_pull_unitAt]
      exact congrArg _ (σ.pull φ _)
    exact Subtype.ext (Functor.hext h fun X Y f => Total.hom_heq (h X) (h Y) HEq.rfl)

/-- The enlargement carries cells along. -/
def transport (K : SimplicialCells W) : K.total ⟶ K.total where
  app n := ⟨{ obj := fun X => ⟨(L.app n).1.obj X.base, K.push (unitAt η X.base) X.cells⟩
              map := fun {X Y} f => ⟨(L.app n).1.map f.1, by
                rw [← K.push_comp, ← unitAt_naturality, K.push_comp, f.2]⟩
              map_id := fun X => Subtype.ext ((L.app n).1.map_id X.base)
              map_comp := fun f g => Subtype.ext ((L.app n).1.map_comp f.1 g.1) },
    fun X => Subtype.ext ((L.app n).2 X.base)⟩
  naturality m n φ := by
    have h (X : K.Total m) : (⟨(L.app n).1.obj ((W.map φ).1.obj X.base), K.push (unitAt η _)
        (K.pull φ X.cells)⟩ : K.Total n) = ⟨(W.map φ).1.obj ((L.app m).1.obj X.base),
          K.pull φ (K.push (unitAt η X.base) X.cells)⟩ := by
      refine Total.ext_heq (obj_naturality L φ X.base).symm ?_
      rw [K.pull_push]
      exact (K.push_heq rfl (obj_naturality L φ X.base) (η.map φ X.base) HEq.rfl).symm
    refine Subtype.ext (Functor.hext h fun X Y f => Total.hom_heq (h X) (h Y) ?_)
    exact Functor.hcongr_hom (SimplicialTransformation.naturality_functor L φ) f.1

/-- The enlargement as a transformation. -/
def toTransport (K : SimplicialCells W) : SimplicialTransformation (𝟙 K.total) (transport η K) where
  app _ := { app := fun X => ⟨unitAt η X.base, rfl⟩
             naturality := fun _ _ f => Subtype.ext (unitAt_naturality η f.1) }
  map φ X := Total.hom_heq rfl (obj_naturality (transport η K) φ X) (η.map φ X.base)

variable {ε : K.Map (C.comap L)} {σ : (C.comap L).Map K}

/-- Cells on the objects, considered as cells on the enlargements and carried to the second
enlargement: the unit is a transformation to them. -/
def toEnlarge
    (hσ : ∀ {n} {X : (W.obj n).carrier} (c : (C.comap L).cells X), ε.app (σ.app c) = c) :
    SimplicialTransformation (𝟙 C.total) (enlarge η σ ≫ ε.total ≫ C.comapTotal L) where
  app _ := { app := fun X => ⟨unitAt η X.base, (hσ _).symm⟩
             naturality := fun _ _ f => Subtype.ext (unitAt_naturality η f.1) }
  map φ X := Total.hom_heq rfl (obj_naturality (enlarge η σ ≫ ε.total ≫ C.comapTotal L) φ X)
    (η.map φ X.base)

/-- **Objects with cells on the enlargement are equivalent to objects with cells** if a weak
equivalence `π` does not distinguish the two images of the cells in the second enlargement. -/
theorem isWeakEquivalence_thickening
    (hσ : ∀ {n} {X : (W.obj n).carrier} (c : (C.comap L).cells X), ε.app (σ.app c) = c)
    (π : K.Map D) (hπ : IsWeakEquivalence (spaceMap π.total))
    (h : ∀ {n} {X : (W.obj n).carrier} (c : K.cells X),
      D.push (unitAt η X) (π.app c) = π.app (σ.app (C.push (unitAt η _) (ε.app c)))) :
    IsWeakEquivalence (spaceMap (ε.total ≫ C.comapTotal L)) := by
  have e : (ε.total ≫ C.comapTotal L ≫ enlarge η σ) ≫ π.total = transport η K ≫ π.total := by
    have h (n : SimplexCategoryᵒᵖ) (X : K.Total n) :
        (((ε.total ≫ C.comapTotal L ≫ enlarge η σ) ≫ π.total).app n).1.obj X =
          ((transport η K ≫ π.total).app n).1.obj X :=
      congrArg (Total.mk _) ((h X.cells).symm.trans (π.push _ _).symm)
    ext n
    exact Subtype.ext (Functor.hext (h n) fun X Y f => Total.hom_heq (h n X) (h n Y) HEq.rfl)
  have h₁ : IsWeakEquivalence (spaceMap (enlarge η σ) ≫ spaceMap (ε.total ≫ C.comapTotal L)) :=
    (isWeakEquivalence_id _).of_homotopyClass_eq (toEnlarge η hσ).homotopyClass_eq
  have h₂ : IsWeakEquivalence (spaceMap (transport η K)) :=
    (isWeakEquivalence_id _).of_homotopyClass_eq (toTransport η K).homotopyClass_eq
  have h₃ : IsWeakEquivalence
      ((spaceMap (ε.total ≫ C.comapTotal L) ≫ spaceMap (enlarge η σ)) ≫ spaceMap π.total) := by
    have h := h₂.comp hπ
    rw [← spaceMap_comp, ← e] at h
    exact h
  exact h₁.of_comp_of_comp (hπ.of_comp_right h₃)

end HigherFusion.SimplicialCells
