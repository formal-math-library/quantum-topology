/-
Half-braidings in the free linearisation of a monoidal bicategory.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Supplements.FreeLinear.Monoidal

/-!
# Half-braidings in the free linearisation

A half-braiding in a monoidal bicategory `M` is one in the free linearisation of `M`.  The
operations on half-braidings and their cells are the same in both, by definition, and an equation
between cells holds in `M` as soon as it holds in the linearisation.

## Main definitions

* `Supplements.FreeLinear.squaresOf`, `Supplements.FreeLinear.monoidalityOf`,
  `Supplements.FreeLinear.cellOf`: the cells of half-braidings and of the 1-morphisms between
  them, in the linearisation.
* `Supplements.FreeLinear.halfBraiding`: a half-braiding in the linearisation.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements.FreeLinear

variable (k : Type w₀) [Field k] {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

section Cells

variable {a b c a' b' a'' : B} {h : BraidFamily M.toTensorAssociator a}
  {h' : BraidFamily M.toTensorAssociator a'} {h'' : BraidFamily M.toTensorAssociator a''}
  {l : BraidFamily M.toTensorAssociator b} {l' : BraidFamily M.toTensorAssociator b'}

/-- Naturality squares in the linearisation. -/
def squaresOf (n : FamilySquares M.toTensorAssociator h) :
    FamilySquares (monoidal k M).toTensorAssociator h :=
  fun g => isoOf k (n g)

/-- Monoidality cells in the linearisation. -/
def monoidalityOf (R : ∀ x y, MonoidalityCell M.toTensorAssociator h x y) (x y : TwoHull k B) :
    MonoidalityCell (monoidal k M).toTensorAssociator h x y :=
  isoOf k (R x y)

/-- Cells over a 1-morphism in the linearisation. -/
def cellOf {f : a ⟶ a'} (γ : CellOver M.toTensorAssociator h h' f) :
    CellOver (monoidal k M).toTensorAssociator h h' f :=
  fun x => isoOf k (γ x)

/-- Cells that agree in the linearisation are equal. -/
theorem cellOf_injective {f : a ⟶ a'} {γ δ : CellOver M.toTensorAssociator h h' f}
    (H : cellOf k γ = cellOf k δ) : γ = δ :=
  funext fun x => Iso.ext (Combination.of_injective (congrArg Iso.hom (congrFun H x)))

set_option maxRecDepth 1000 in
/-- The naturality squares of a tensor product in the linearisation. -/
theorem tensorFamilySquares_of (n : FamilySquares M.toTensorAssociator h)
    (m : FamilySquares M.toTensorAssociator l) :
    @tensorFamilySquares _ _ (monoidal k M).toTensorAssociator _ _ _ _ (squaresOf k n)
      (squaresOf k m) = @squaresOf k _ _ _ _ _ _ (tensorFamilySquares n m) :=
  (rfl)

set_option maxRecDepth 6000 in
/-- The monoidality cells of a tensor product in the linearisation. -/
theorem tensorMonoidality_of (R : ∀ x y, MonoidalityCell M.toTensorAssociator h x y)
    (R' : ∀ x y, MonoidalityCell M.toTensorAssociator l x y) :
    tensorMonoidality (monoidal k M).pentagonator (monoidalityOf k R) (monoidalityOf k R') =
      (monoidalityOf k (tensorMonoidality M.pentagonator R R') :) :=
  (rfl)

variable (M) in
set_option maxRecDepth 4000 in
/-- The cells over an associator in the linearisation. -/
theorem associatorCell_of (h : BraidFamily M.toTensorAssociator a)
    (l : BraidFamily M.toTensorAssociator b) (m : BraidFamily M.toTensorAssociator c) :
    associatorCell (monoidal k M).pentagonator h l m =
      (cellOf k (associatorCell M.pentagonator h l m) :) :=
  (rfl)

/-- The cells over an identity in the linearisation. -/
theorem idCell_of (h : BraidFamily M.toTensorAssociator a) :
    idCell (S := (monoidal k M).toTensorAssociator) h = (cellOf k (idCell h) :) :=
  (rfl)

/-- The cells over a composite in the linearisation. -/
theorem compCell_of {f : a ⟶ a'} {g : a' ⟶ a''} (γ : CellOver M.toTensorAssociator h h' f)
    (δ : CellOver M.toTensorAssociator h' h'' g) :
    compCell (S := (monoidal k M).toTensorAssociator) (cellOf k γ) (cellOf k δ) =
      (cellOf k (compCell γ δ) :) :=
  (rfl)

set_option maxRecDepth 1000 in
/-- The cells over a tensor product in the linearisation. -/
theorem tensorCell_of {f : a ⟶ a'} {g : b ⟶ b'} (γ : CellOver M.toTensorAssociator h h' f)
    (δ : CellOver M.toTensorAssociator l l' g) :
    tensorCell (S := (monoidal k M).toTensorAssociator) (cellOf k γ) (cellOf k δ) =
      (cellOf k (tensorCell γ δ) :) :=
  (rfl)

set_option maxRecDepth 1000 in
/-- The cells over a braiding in the linearisation. -/
theorem braidingCell_of (n : FamilySquares M.toTensorAssociator h)
    (R : ∀ x y, MonoidalityCell M.toTensorAssociator h x y)
    (l : BraidFamily M.toTensorAssociator b) :
    braidingCell (squaresOf k n) (monoidalityOf k R) l =
      (cellOf k (braidingCell n R l) :) :=
  (rfl)

/-- Cells are monoidal when they are so in the linearisation. -/
theorem cellMonoidal_of {R : ∀ x y, MonoidalityCell M.toTensorAssociator h x y}
    {R' : ∀ x y, MonoidalityCell M.toTensorAssociator h' x y}
    {f : a ⟶ a'} {γ : CellOver M.toTensorAssociator h h' f}
    (H : CellMonoidal (S := (monoidal k M).toTensorAssociator) (monoidalityOf k R)
      (monoidalityOf k R') (cellOf k γ)) : CellMonoidal R R' γ :=
  fun x y => Combination.of_injective (H x y)

/-- A 2-morphism is compatible with cells if and only if it is so in the linearisation. -/
theorem cellCompatible_of {f g : a ⟶ a'} {γ : CellOver M.toTensorAssociator h h' f}
    {δ : CellOver M.toTensorAssociator h h' g} {η : f ⟶ g} :
    CellCompatible (S := (monoidal k M).toTensorAssociator) (cellOf k γ) (cellOf k δ)
      (Combination.of k η) ↔ CellCompatible γ δ η :=
  ⟨fun H x => Combination.of_injective (H x), fun H x => congrArg (Combination.of k) (H x)⟩

set_option maxRecDepth 1000 in
/-- Monoidality cells are coherent if and only if they are so in the linearisation. -/
theorem cocycle_of {n : FamilySquares M.toTensorAssociator h}
    {R : ∀ x y, MonoidalityCell M.toTensorAssociator h x y} {x y z : B} :
    cocycleA (monoidal k M).pentagonator (squaresOf k n) (monoidalityOf k R) x y z =
        cocycleB (monoidal k M).pentagonator (monoidalityOf k R) x y z ↔
      cocycleA M.pentagonator n R x y z = cocycleB M.pentagonator R x y z :=
  ⟨fun H => Combination.of_injective H, fun H => congrArg (Combination.of k) H⟩

end Cells

/-- A half-braiding in the linearisation. -/
def halfBraiding {a : B} (h : TwoHalfBraiding M a) :
    TwoHalfBraiding (monoidal k M) (show TwoHull k B from a) where
  braid :=
    { app := h.app
      naturality g := squaresOf k h.squares g
      naturality_naturality η := Combination.ext fun φ => congrArg (Combination.eval η)
        (funext fun η => congrArg φ (h.braid.naturality_naturality η))
      naturality_id x := congrArg (Combination.of k) (h.braid.naturality_id x)
      naturality_comp f g := congrArg (Combination.of k) (h.braid.naturality_comp f g) }
  isEquivalence x := by
    obtain ⟨e, he⟩ := h.isEquivalence x
    exact ⟨⟨e.hom, e.inv, isoOf k e.unit, isoOf k e.counit,
      Iso.ext (congrArg (Combination.of k) e.left_triangle_hom)⟩, he⟩
  monoidality := monoidalityOf k h.monoidality
  monoidality_naturality g g' := congrArg (Combination.of k) (h.monoidality_naturality g g')
  cocycle x y z := (cocycle_of k (M := M)).2 (h.cocycle x y z)

end Supplements.FreeLinear

end
