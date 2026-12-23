import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.SatakeTheory.Existence.Strata.ExactFunctor

/-!
# Homotopy categories of stable infinity-categories

The homotopy category of a stable infinity-category is triangulated by cofibre sequences, and a
functor that preserves small colimits is exact on homotopy categories.

See more: Lurie, *Higher algebra*, Theorem 1.1.2.14.

## Main definitions and results

* `SatakeTheory.StableHomotopy`: the triangulated category.
* `SatakeTheory.StableHomotopy.map`, `SatakeTheory.StableHomotopy.isExactFunctor_map`.
-/

universe w u

open CategoryTheory Limits Pretriangulated Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory

/-- The homotopy category of a stable infinity-category, triangulated by cofibre sequences. -/
def StableHomotopy {C : SSet.{u}} (_ : IsStableCategory C) : Type u :=
  hoFunctor.obj C

namespace StableHomotopy

variable {C D E : SSet.{u}} (hC : IsStableCategory C) (hD : IsStableCategory D)

instance : Category (StableHomotopy hC) :=
  inferInstanceAs (Category (hoFunctor.obj C))

instance : HasZeroObject (StableHomotopy hC) :=
  have := hC.quasicategory
  hasZeroObject_hoFunctor hC.exists_zero

instance : Preadditive (StableHomotopy hC) :=
  hoPreadditive hC

instance : HasShift (StableHomotopy hC) ℤ :=
  suspensionHasShift hC

instance (n : ℤ) : (shiftFunctor (StableHomotopy hC) n).Additive :=
  letI := hoPreadditive hC
  letI := suspensionHasShift hC
  additive_shiftFunctor_hoFunctor hC n

instance : Pretriangulated (StableHomotopy hC) :=
  letI := hoPreadditive hC
  letI := suspensionHasShift hC
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  cofiberPretriangulated hC (suspensionShiftIso hC)

/-- The functor of homotopy categories. -/
def map (F : C ⟶ D) : StableHomotopy hC ⥤ StableHomotopy hD :=
  (hoFunctor.map F).toFunctor

variable {hC hD}

/-- The functor of a composite. -/
theorem map_comp {hE : IsStableCategory E} (F : C ⟶ D) (G : D ⟶ E) :
    map hC hE (F ≫ G) = map hC hD F ⋙ map hD hE G :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F G)

/-- Equivalent functors are isomorphic on homotopy categories. -/
theorem nonempty_iso {F G : C ⟶ D} (h : AreNaturallyEquivalent F G) :
    Nonempty (map hC hD F ≅ map hC hD G) :=
  have := hC.quasicategory
  have := hD.quasicategory
  h.nonempty_iso_hoFunctor

/-- An equivalence is one on homotopy categories. -/
theorem isEquivalence_map {F : C ⟶ D} (h : IsEquivalence F) : (map hC hD F).IsEquivalence :=
  isEquivalence_hoFunctor_map h

/-- A functor that preserves small colimits is triangulated on homotopy categories. -/
theorem exists_isTriangulated_map [UnivLE.{w, u}] {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) :
    ∃ _ : (map hC hD F).CommShift ℤ, (map hC hD F).IsTriangulated := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := hasZeroObject_hoFunctor hD.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  have := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  exact exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero
    (suspensionShiftIso hC) (suspensionShiftIso hD) hC.exists_zero
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
    (fun _ => Iff.rfl) fun _ => Iff.rfl

/-- **A functor that preserves small colimits is exact** on homotopy categories. -/
theorem isExactFunctor_map [UnivLE.{w, u}] {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F) :
    IsExactFunctor (map hC hD F) := by
  obtain ⟨_, h⟩ := exists_isTriangulated_map (hC := hC) (hD := hD) hF
  exact fun T hT => ⟨_, h.map_distinguished T hT⟩

variable (hC) in
/-- The shifts of an object are those of the triangulated category. -/
theorem nonempty_shift_iso {n : ℤ} {x y : C _⦋0⦌} (h : IsShift C n x y) :
    Nonempty ((shiftFunctor (StableHomotopy hC) n).obj (hoObj x) ≅ hoObj y) :=
  let := suspensionHasShift hC
  (isShift_iff (suspensionShiftIso hC) hC n x y).1 h

end StableHomotopy

end SatakeTheory

end
