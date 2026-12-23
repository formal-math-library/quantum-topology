import Canon.Lemmas.SatakeTheory.Tori.Lift.SectionFamily
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Maps to the family of sections over one object

Let `π : D ⥤ O` be a fibred category and `p : E ⟶ N(D)` a map.  Maps from `K` to the family of
sections of `p` along `π` over an object `o` are given by families of sections of `p` over the fibre
category of `π` at `o`.

## Main definitions and results

* `SatakeTheory.SectionFamily.ofFiber`: the maps to the family over one object of the base.
* `SatakeTheory.SectionFamily.eval_ofFiber`: their values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
  InfinityCat

namespace SatakeTheory.SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {E K : SSet.{u}} {p : E ⟶ nerve D}
  {π : D ⥤ O} {o : O}

variable (K π o) in
/-- The chains over a constant chain of the base are chains of the fibre category. -/
def toFiber :
    (matchedPairs (SSet.const (nerveEquiv.symm o) : K ⟶ nerve O) (nerveMap π) : SSet.{u}) ⟶
      nerve (π.Fiber o) where
  app n := ↾fun z => Fiber.inducedFunctor (F := (z.1.2 : ComposableArrows D n.unop.len))
    (show _ ⋙ π = (Functor.const _).obj o from z.2.symm)
  naturality _ _ _ := rfl

/-- A chain over a constant chain is the image of its chain of the fibre category. -/
theorem toFiber_comp : toFiber K π o ≫ nerveMap Fiber.fiberInclusion =
    (matchedPairs (SSet.const (nerveEquiv.symm o) : K ⟶ nerve O) (nerveMap π)).ι ≫ snd _ _ :=
  rfl

/-- The fibre category lies over its object. -/
theorem nerveMap_fiberInclusion_comp : nerveMap (Fiber.fiberInclusion (p := π) (S := o)) ≫
    nerveMap π = SSet.const (nerveEquiv.symm o) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z =>
    congrArg (fun F => (z : ComposableArrows (π.Fiber o) n.unop.len) ⋙ F)
      Fiber.fiberInclusion_comp_eq_const

section OfFiber

variable (H : nerve (π.Fiber o) ⊗ K ⟶ E) (hH : H ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion)

/-- Values over the fibre category, as values on the fibre product. -/
def ofFiberPairs :
    (matchedPairs (SSet.const (nerveEquiv.symm o) : K ⟶ nerve O) (nerveMap π) : SSet.{u}) ⟶ E :=
  CartesianMonoidalCategory.lift (toFiber K π o) ((matchedPairs _ _).ι ≫ fst _ _) ≫ H

include hH in
/-- The values lie over their arguments. -/
theorem ofFiberPairs_comp : ofFiberPairs H ≫ p =
    (matchedPairs (SSet.const (nerveEquiv.symm o) : K ⟶ nerve O) (nerveMap π)).ι ≫ snd _ _ := by
  rw [ofFiberPairs, Category.assoc, hH, lift_fst_assoc, toFiber_comp]

/-- The map to the family over an object that is given by values over its fibre category. -/
def ofFiber : K ⟶ sectionFamily (nerveMap π) p :=
  SectionFamily.lift (ofFiberPairs H) (ofFiberPairs_comp H hH)

/-- The values of the map. -/
theorem eval_ofFiber {n : SimplexCategoryᵒᵖ} (z : K.obj n) (y : (nerve (π.Fiber o)).obj n) (h) :
    eval ((ofFiber H hH).app n z) ((nerveMap Fiber.fiberInclusion).app n y) h = H.app n (y, z) :=
  eval_lift (ofFiberPairs H) (ofFiberPairs_comp H hH) z
    ((nerveMap Fiber.fiberInclusion).app n y) h h.symm

end OfFiber

end SatakeTheory.SectionFamily
