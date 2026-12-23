import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Lemmas.Published5.SliceWordUnique

/-!
# Slices of a drawing as slices of sliced diagrams

The word of a drawing of a ribbon graph has the slices `Autonomous.WordCat.Slab`, and sliced
diagrams have the slices `Canon.SlicedTangle.Slice`. They have the same crossings, minima, maxima
and coupons.

## Main definitions

* `Links5.SliceWord.slice`: a slice of a drawing as a slice of a sliced diagram.
-/

noncomputable section

open CategoryTheory

namespace Links5.SliceWord

universe u v

open Canon Published5 SlicedTangle Autonomous.WordCat
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The colour of a coupon of a drawing, between the products of the two lines of ends. -/
def boxColour {X Y : List (ribbonSig V).Label}
    (f : RibbonGraphB.tensorList (X.map fun a => RibbonDiagramB.signedObj a.down) ⟶
      RibbonGraphB.tensorList (Y.map fun a => RibbonDiagramB.signedObj a.down)) :
    CouponColour V (X.map ULift.down) (Y.map ULift.down) :=
  (lineObjIso _).inv ≫ eqToHom (by simp [lineObj, Function.comp_def]) ≫ f ≫
    eqToHom (by simp [lineObj, Function.comp_def]) ≫ (lineObjIso _).hom

/-- The elementary tangle of an elementary piece of a drawing. -/
def letter : Gen (ribbonSig V) → Generator V (CouponColour V)
  | .box (.crossing front a b) => .crossing a.down b.down front
  | .box (.coupon _ _ f) => .coupon (boxColour f)
  | .cup a => .cup a.down
  | .cap a => .cap (TangleEnd.flip a.down)

/-- The slice of a sliced diagram that is shown by a slice of a drawing. -/
def slice (σ : Slab (ribbonSig V)) : Slice V (CouponColour V) :=
  ⟨σ.left.map ULift.down, letter σ.gen, σ.right.map ULift.down⟩

/-- The colour of a coupon is kept. -/
theorem labelArrow_boxColour {X Y : List (ribbonSig V).Label}
    (f : RibbonGraphB.tensorList (X.map fun a => RibbonDiagramB.signedObj a.down) ⟶
      RibbonGraphB.tensorList (Y.map fun a => RibbonDiagramB.signedObj a.down)) :
    labelArrow ⟨X.map ULift.down, Y.map ULift.down, boxColour f⟩ = Arrow.mk f := by
  have e : labelColour ⟨X.map ULift.down, Y.map ULift.down, boxColour f⟩ =
      eqToHom (by simp [lineObj, Function.comp_def]) ≫ f ≫
        eqToHom (by simp [lineObj, Function.comp_def]) := by
    simp [labelColour, boxColour]
  rw [labelArrow, e, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

/-- A label is determined by its lines of ends and by its colour as an arrow. -/
theorem eq_of_labelArrow_eq {l l' : CouponLabel V (CouponColour V)} (hb : l.bottom = l'.bottom)
    (ht : l.top = l'.top) (h : labelArrow l = labelArrow l') : l = l' := by
  obtain ⟨s, t, f⟩ := l
  obtain ⟨s', t', f'⟩ := l'
  obtain rfl : s = s' := hb
  obtain rfl : t = t' := ht
  simpa [labelArrow, labelColour, Arrow.mk_inj] using h

/-- A slice has the same labels above it in both languages. -/
theorem tgt_slice (σ : Slab (ribbonSig V)) : (slice σ).tgt = σ.tgt.map ULift.down := by
  obtain ⟨l, g, r⟩ := σ
  rcases g with g | a | a
  · cases g using RibbonBox.cases <;>
      simp [slice, letter, Slice.tgt, Slab.tgt, Generator.tgt, Gen.cod]
  all_goals simp [slice, letter, Slice.tgt, Slab.tgt, Generator.tgt, Gen.cod, TangleEnd.flip]

end Links5.SliceWord
