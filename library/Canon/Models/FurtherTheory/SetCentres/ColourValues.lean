import Canon.InfinityCat.LeftModuleOperad
import Mathlib.Algebra.Group.End

/-!
# The action of all maps of a set on the set

The maps of a set to itself, at an algebra point, and its elements, at a module point, are
multiplied along the morphisms of the operad of left modules.  An element is the constant map with
this value, so that the action of a map on it is a composite of maps.

## Main definitions

* `FurtherTheory.SetCentres.ColourValue A S i`: the values at a point.
* `FurtherTheory.SetCentres.fibreProd f v`: the products over the fibres of a morphism.
* `FurtherTheory.SetCentres.baseValue a₀ S i`: the values without factors.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FurtherTheory.SetCentres

variable (A : Type)

/-- The values at a point: the maps of the set to itself, which are constant at a module
point. -/
abbrev ColourValue {n : ℕ} (S : Set (Fin n)) (i : Fin n) : Type :=
  {α : Function.End A // i ∈ S → ∃ a : A, α = fun _ => a}

variable {A} {x y z : leftModuleOperad.Pair}

/-- The product over a fibre, from the first to the last point. -/
def fibreProd (f : x.Hom y) (v : ∀ i, ColourValue A x.2 i) (j : Fin y.1) : ColourValue A y.2 j :=
  ⟨((f.fibre j).map fun i => (v i).1).prod, fun hj => by
    obtain ⟨l, s, hl, hs, -⟩ := f.exists_fibre_eq hj
    obtain ⟨a, ha⟩ := (v s).2 hs
    refine ⟨((l.map fun i => (v i).1).prod : Function.End A) a, ?_⟩
    rw [hl, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ha]
    rfl⟩

/-- The product over a fibre with one point. -/
theorem fibreProd_of_singleton {f : x.Hom y} (v : ∀ i, ColourValue A x.2 i) {i : Fin x.1}
    {j : Fin y.1} (h : f.fibre j = [i]) : (fibreProd f v j).1 = (v i).1 :=
  (congrArg (fun l : List (Fin x.1) => (l.map fun i => (v i).1).prod) h).trans
    List.prod_singleton

/-- The products over the fibres of an identity. -/
theorem fibreProd_id (v : ∀ i, ColourValue A x.2 i) :
    fibreProd (leftModuleOperad.Pair.Hom.id x) v = v :=
  funext fun _ => Subtype.ext (fibreProd_of_singleton v rfl)

/-- The products over the fibres of a composite. -/
theorem fibreProd_comp (f : x.Hom y) (g : y.Hom z) (v : ∀ i, ColourValue A x.2 i) :
    fibreProd (leftModuleOperad.Pair.Hom.comp f g) v = fibreProd g (fibreProd f v) := by
  refine funext fun k => Subtype.ext ?_
  change (((g.fibre k).flatMap f.fibre).map _).prod = ((g.fibre k).map _).prod
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  rfl

/-- The product over a fibre only depends on the values there. -/
theorem fibreProd_congr {f : x.Hom y} {v v' : ∀ i, ColourValue A x.2 i} {j : Fin y.1}
    (h : ∀ i, f.map i = some j → v i = v' i) : fibreProd f v j = fibreProd f v' j :=
  Subtype.ext (congrArg List.prod (List.map_congr_left fun i hi =>
    congrArg Subtype.val (h i ((f.mem_fibre i j).1 hi))))

/-- The values without factors: the identity, and the base point at a module point. -/
def baseValue (a₀ : A) {n : ℕ} (S : Set (Fin n)) (i : Fin n) : ColourValue A S i :=
  open Classical in
  if h : i ∈ S then ⟨fun _ => a₀, fun _ => ⟨a₀, rfl⟩⟩ else ⟨1, fun hi => absurd hi h⟩

/-- At a module point the value without factors is the base point. -/
theorem baseValue_of_mem (a₀ : A) {n : ℕ} {S : Set (Fin n)} {i : Fin n} (h : i ∈ S) :
    (baseValue a₀ S i).1 = fun _ => a₀ :=
  congrArg Subtype.val (dif_pos h)

/-- At an algebra point the value without factors is the identity. -/
theorem baseValue_of_notMem (a₀ : A) {n : ℕ} {S : Set (Fin n)} {i : Fin n} (h : i ∉ S) :
    (baseValue a₀ S i).1 = 1 :=
  congrArg Subtype.val (dif_neg h)

/-- The products of values without factors are such values. -/
theorem fibreProd_baseValue (a₀ : A) (f : x.Hom y) :
    fibreProd f (baseValue a₀ x.2) = baseValue a₀ y.2 := by
  have h₁ : ∀ l : List (Fin x.1), (∀ i ∈ l, i ∉ x.2) →
      (l.map fun i => (baseValue a₀ x.2 i).1).prod = 1 := fun l hl =>
    List.prod_eq_one fun α hα => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hα
      exact baseValue_of_notMem a₀ (hl i hi)
  refine funext fun j => Subtype.ext ?_
  by_cases hj : j ∈ y.2
  · obtain ⟨l, s, hl, hs, hls⟩ := f.exists_fibre_eq hj
    change ((f.fibre j).map _).prod = _
    rw [hl, List.map_append, List.prod_append, h₁ l hls, one_mul, List.map_singleton,
      List.prod_singleton]
    exact (baseValue_of_mem a₀ hs).trans (baseValue_of_mem a₀ hj).symm
  · exact (h₁ _ fun i hi his => hj (f.mem_of_map_eq his ((f.mem_fibre i j).1 hi))).trans
      (baseValue_of_notMem a₀ hj).symm

end FurtherTheory.SetCentres

end
