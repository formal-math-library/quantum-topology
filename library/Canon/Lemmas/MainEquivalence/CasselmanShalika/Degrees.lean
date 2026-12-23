import Canon.Lemmas.MainEquivalence.CasselmanShalika.Doubling
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# The degrees of an object built by triangles

The degrees of an object of a triangulated category for a homological functor are those in which
this functor does not vanish.  Long exact sequences compare the degrees of an object with a finite
filtration and those of its pieces.

## Main definitions

* `SatakeTheory.MainEquivalence.degrees`

## Main results

* `SatakeTheory.MainEquivalence.IsFilteredBy.update_of_distTriang`: one more piece as a quotient.
* `SatakeTheory.MainEquivalence.IsFilteredBy.update_of_distTriang'`: one more piece as a subobject.
-/

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated

variable {C A : Type*} [Category* C] [Category* A] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A] (F : C ⥤ A)
  [F.ShiftSequence ℤ]

/-- The degrees in which a homological functor does not vanish on an object. -/
def degrees (X : C) : Set ℤ :=
  {n | ¬ IsZero ((F.shift n).obj X)}

variable {F}

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Abelian A] in
/-- Isomorphic objects have the same degrees. -/
theorem degrees_congr {X Y : C} (e : X ≅ Y) : degrees F X = degrees F Y :=
  Set.ext fun n => not_congr ((F.shift n).mapIso e).isZero_iff

variable [F.IsHomological]

/-- The degrees of a direct sum are those of its summands. -/
theorem degrees_pt {J : Type*} [Fintype J] {N : J → C} {b : Bicone N} (hb : b.IsBilimit) :
    degrees F b.pt = ⋃ j, degrees F (N j) := by
  ext n
  have := Functor.additive_of_iso (F.isoShift n)
  simp only [degrees, Set.mem_iUnion, Set.mem_ofPred_eq, ← not_forall]
  refine not_congr ⟨fun h j => ?_, fun h => ?_⟩
  · rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← bicone_ι_π_self b j,
      Functor.map_comp, h.eq_of_tgt ((F.shift n).map (b.ι j)) 0, zero_comp]
  · rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← IsBilimit.total hb,
      Functor.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Functor.map_comp, (h j).eq_of_tgt ((F.shift n).map (b.π j)) 0, zero_comp]

variable {T : Triangle C} (hT : T ∈ distTriang C) {n : ℤ}

include hT

/-- The degrees of the middle of a triangle are degrees of one of the ends. -/
theorem mem_degrees₂ (hn : n ∈ degrees F T.obj₂) : n ∈ degrees F T.obj₁ ∨ n ∈ degrees F T.obj₃ := by
  by_contra! h
  exact hn ((F.homologySequence_exact₂ T hT n).isZero_of_both_isZero (not_not.1 h.1)
    (not_not.1 h.2))

/-- The degrees of the third object of a triangle are degrees of the second, or precede one of the
first. -/
theorem mem_degrees₃ (hn : n ∈ degrees F T.obj₃) :
    n ∈ degrees F T.obj₂ ∨ n + 1 ∈ degrees F T.obj₁ := by
  by_contra! h
  exact hn ((F.homologySequence_exact₃ T hT n (n + 1) rfl).isZero_of_both_isZero (not_not.1 h.1)
    (not_not.1 h.2))

/-- The degrees of the first object of a triangle are degrees of the second, or follow one of the
third. -/
theorem mem_degrees₁ (hn : n ∈ degrees F T.obj₁) :
    n ∈ degrees F T.obj₂ ∨ n - 1 ∈ degrees F T.obj₃ := by
  by_contra! h
  exact hn ((F.homologySequence_exact₁ T hT (n - 1) n (by lia)).isZero_of_both_isZero
    (not_not.1 h.2) (not_not.1 h.1))

variable {J : Type*} [DecidableEq J] {P : J → Set ℤ} {j : J}

/-- One more piece as a quotient. -/
theorem IsFilteredBy.update_of_distTriang (h : IsFilteredBy (degrees F T.obj₁) P) (hj : P j = ∅) :
    IsFilteredBy (degrees F T.obj₂) (Function.update P j (degrees F T.obj₃)) :=
  h.update hj (fun _ => mem_degrees₂ hT) (fun _ hn => (mem_degrees₁ hT hn).imp_right .inl)
    fun _ hn => (mem_degrees₃ hT hn).imp_right .inr

/-- One more piece as a subobject. -/
theorem IsFilteredBy.update_of_distTriang' (h : IsFilteredBy (degrees F T.obj₃) P) (hj : P j = ∅) :
    IsFilteredBy (degrees F T.obj₂) (Function.update P j (degrees F T.obj₁)) :=
  h.update hj (fun _ hn => (mem_degrees₂ hT hn).symm)
    (fun _ hn => (mem_degrees₃ hT hn).imp_right .inr)
    fun _ hn => (mem_degrees₁ hT hn).imp_right .inl

end SatakeTheory.MainEquivalence
