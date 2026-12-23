import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.Recolour

/-!
# Pointed maps out of points of finitely many colours

A pointed map out of the configurations of points with finitely many colours, into a Segal space
with Kan levels, is one pointed map for each colour.

## Main definitions

* `TangleGeneral.DimensionZero.restrictColours f C x`: pointed maps, read on configurations whose
  colours are changed by `f`.

## Main results

* `TangleGeneral.DimensionZero.isIso_piLift_evVertex`: families over a discrete space of colours
  are products.
* `TangleGeneral.DimensionZero.isWeakEquivalence_evColours_one`: pointed maps out of points of one
  colour are endomorphisms of the base object.
* `TangleGeneral.DimensionZero.isWeakEquivalence_piLift_restrictColours`: pointed maps out of
  points of finitely many colours are products.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  HigherCat MonoidalClosed
open TangleGeneral.Local
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

section Discrete

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X]

/-- The colour of the first vertex of a simplex of colours. -/
def firstColour {L : SimplexCategoryᵒᵖ} (u : (colourSpace X).obj L) : X :=
  colourOf X u (stdSimplex.vertex 0)

/-- Simplices of a discrete space of colours are constant. -/
theorem colourOf_eq_const {L : SimplexCategoryᵒᵖ} (u : (colourSpace X).obj L) :
    colourOf X u = .const _ (firstColour u) :=
  ContinuousMap.ext fun _ => PreconnectedSpace.constant inferInstance (colourOf X u).continuous

/-- The colour of a simplex of a discrete space of colours is that of its faces. -/
theorem firstColour_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (u : (colourSpace X).obj L) :
    firstColour ((colourSpace X).map f u) = firstColour u := by
  rw [firstColour, colourOf_map, colourOf_eq_const]
  rfl

/-- A constant simplex of colours has the given colour. -/
theorem firstColour_const {W : SSet.{0}} {L : SimplexCategoryᵒᵖ} (a : X) (w : W.obj L) :
    firstColour ((SSet.const (colourVertex a) : W ⟶ colourSpace X).app L w) = a :=
  firstColour_map _ _

/-- Simplices of a discrete space of colours are determined by their colours. -/
theorem firstColour_injective (L : SimplexCategoryᵒᵖ) :
    Function.Injective (firstColour : (colourSpace X).obj L → X) := fun u v h =>
  ((TopCat.of X).toSSetObjEquiv L).injective
    ((colourOf_eq_const u).trans ((congrArg _ h).trans (colourOf_eq_const v).symm))

/-- **Families over a discrete space of colours are products.** -/
theorem isIso_piLift_evVertex (B : SSet.{0}) :
    IsIso (Limits.Pi.lift fun a : X => evVertex (colourVertex a) B) := by
  let g : colourSpace X ⊗ (∏ᶜ fun _ : X => B) ⟶ B :=
    { app := fun L => TypeCat.ofHom fun z =>
        (Limits.Pi.π (fun _ : X => B) (firstColour z.1)).app L z.2
      naturality := fun L L' f => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        refine (congrArg (fun a => (Limits.Pi.π (fun _ : X => B) a).app L' _)
          (firstColour_map f z.1)).trans ?_
        exact NatTrans.naturality_apply (Limits.Pi.π (fun _ : X => B) (firstColour z.1)) f z.2 }
  refine ⟨curry g, uncurry_injective ?_, Limits.Pi.hom_ext _ _ fun a => ?_⟩
  · rw [uncurry_natural_left, uncurry_curry]
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.lift_π
      (fun a : X => evVertex (colourVertex a) B) (firstColour z.1)) L) z.2).trans ?_
    exact congrArg ((uncurry (𝟙 ((ihom (colourSpace X)).obj B))).app L) (Prod.ext
      (firstColour_injective L
        (firstColour_const (W := (ihom (colourSpace X)).obj B) (firstColour z.1) z.2)) rfl)
  · rw [Category.assoc, Limits.Pi.lift_π, Category.id_comp, comp_evVertex, uncurry_curry]
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact congrArg (fun b => (Limits.Pi.π (fun _ : X => B) b).app L z) (firstColour_const a z)

end Discrete

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
  (C : NUpleSimplicialSpace.{0} d) (x : C.Obj)

/-- Pointed maps out of coloured configurations, read on the configurations whose colours are
changed by a continuous map. -/
def restrictColours (f : C(X, Y)) :
    pointedMapSpace (emptyColoured Y d) C x ⟶ pointedMapSpace (emptyColoured X d) C x :=
  pointedMapSpace.map (𝟙 _) (recolour d f)
    ((emptyColoured_recolour f).trans (Category.id_comp _).symm) C x

/-- The value at a changed colour. -/
theorem restrictColours_evColours (f : C(X, Y)) (a : X) :
    restrictColours C x f ≫ evColours X C x ≫ evVertex (colourVertex a) (kEnd d C x) =
      evColours Y C x ≫ evVertex (colourVertex (f a)) (kEnd d C x) := by
  rw [evColours_evVertex, evColours_evVertex, restrictColours, pointedMapSpace.map_comp]
  congr 1
  exact (Category.assoc _ _ _).trans (insertAt_colouredPointMap_recolour f a)

/-- **Pointed maps out of points of one colour are the endomorphisms of the base object**: the
value at the point at the origin is a weak equivalence. -/
theorem isWeakEquivalence_evColours_one (hS : IsNUpleSegal C)
    (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    IsWeakEquivalence
      (evColours (Fin 1) C x ≫ evVertex (colourVertex (0 : Fin 1)) (kEnd d C x)) := by
  have := isIso_piLift_evVertex (X := Fin 1) (kEnd d C x)
  refine (isWeakEquivalence_evColours (Fin 1) C x hS hK).comp ?_
  rw [← Limits.Pi.lift_π (fun a : Fin 1 => evVertex (colourVertex a) (kEnd d C x)) 0]
  exact (isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_of_isIso (Limits.productUniqueIso fun _ : Fin 1 => kEnd d C x).hom)

/-- **Pointed maps out of points of finitely many colours are products**: one pointed map out of
the points of one colour for each colour. -/
theorem isWeakEquivalence_piLift_restrictColours [Finite X] [DiscreteTopology X]
    (hS : IsNUpleSegal C) (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    IsWeakEquivalence (Limits.Pi.lift fun a : X => restrictColours C x (.const (Fin 1) a)) := by
  have hX := Local.kanComplex_pointedMapSpace (emptyColoured (Fin 1) d) hK x
  have hE := Local.kanComplex_pointedMapSpace (representableBoundaryι.{0} (cellIndex d d)) hK x
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_pi_map fun _ : X => isWeakEquivalence_evColours_one C x hS hK) ?_
  have := isIso_piLift_evVertex (X := X) (kEnd d C x)
  convert (isWeakEquivalence_evColours X C x hS hK).comp (isWeakEquivalence_of_isIso
    (Limits.Pi.lift fun a : X => evVertex (colourVertex a) (kEnd d C x))) using 1
  refine Limits.Pi.hom_ext _ _ fun a => ?_
  simp [restrictColours_evColours]

end TangleGeneral.DimensionZero
