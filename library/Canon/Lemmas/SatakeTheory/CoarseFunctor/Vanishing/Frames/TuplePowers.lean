import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleEntries
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleLabels

/-!
# Maps of labels for tuples with a common point

A map of labels gives a map of the families of the sets of entries of tuples together with a point
`x`.  Tuples with further entries are the products with powers of the family with one entry.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.relabel`: maps of labels.
* `SatakeTheory.CoarseFunctor.FramedFamily.existsUnique_comp_relabel`: tuples with further entries.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections) {I J : Type u} [Finite I] [Nonempty I] [Finite J]
  [Nonempty J]

/-- The entries for the images of labels. -/
def relabel (φ : J → I) : withPoint x (.tuples X I) ⟶ withPoint x (.tuples X J) :=
  withPointMap x (SubsetFamily.relabel φ)

theorem relabel_comp_toAll {φ : J → I} (hφ : Function.Surjective φ) :
    relabel x φ ≫ toAll _ = toAll _ := by
  refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
  ext R p
  exact Subtype.ext (Subtype.ext (congrArg ({x.1 R} ∪ ·) (hφ.range_comp p.2)))

/-- A map of tuples is determined by the entries. -/
theorem eq_relabel {φ : J → I} {s : withPoint x (.tuples X I) ⟶ withPoint x (.tuples X J)}
    (h : ∀ j, s ≫ entry x J j = entry x I (φ j)) : s = relabel x φ :=
  (bijective_comp_entry x J _).1 (funext h)

variable (K : Type u) [Unique K] {n : ℕ}

/-- **Tuples are powers** of the family with one entry. -/
theorem existsUnique_comp_relabel_const (φ : Fin n ≃ I) {Z : FramedFamily x}
    (g : Fin n → (Z ⟶ withPoint x (.tuples X K))) :
    ∃! s : Z ⟶ withPoint x (.tuples X I), ∀ i, s ≫ relabel x (fun _ => φ i) = g i := by
  obtain ⟨s, hs⟩ := (bijective_comp_entry x I Z).2 fun i => g (φ.symm i) ≫ entry x K default
  have hs' (i) : s ≫ entry x I (φ i) = g i ≫ entry x K default :=
    (congrFun hs _).trans (congrArg (g · ≫ _) (φ.symm_apply_apply i))
  refine ⟨s, fun i => (bijective_comp_entry x K Z).1 (funext fun j => ?_), fun t ht =>
    (bijective_comp_entry x I Z).1 (funext fun j => ?_)⟩
  · obtain rfl := Subsingleton.elim default j
    exact hs' i
  · obtain ⟨i, rfl⟩ := φ.surjective j
    exact (congrArg (· ≫ entry x K default) (ht i)).trans (hs' i).symm

/-- **Tuples with further entries** are products. -/
theorem existsUnique_comp_relabel (φ : J ⊕ Fin n ≃ I) {Z : FramedFamily x}
    (f : Z ⟶ withPoint x (.tuples X J)) (g : Fin n → (Z ⟶ withPoint x (.tuples X K))) :
    ∃! s : Z ⟶ withPoint x (.tuples X I), s ≫ relabel x (φ ∘ Sum.inl) = f ∧
      ∀ i, s ≫ relabel x (fun _ => φ (.inr i)) = g i := by
  obtain ⟨s, hs⟩ := (bijective_comp_entry x I Z).2 fun i =>
    Sum.elim (fun j => f ≫ entry x J j) (fun i => g i ≫ entry x K default) (φ.symm i)
  have hs' (i : J ⊕ Fin n) : s ≫ entry x I (φ i) =
      Sum.elim (fun j => f ≫ entry x J j) (fun i => g i ≫ entry x K default) i :=
    (congrFun hs _).trans (congrArg _ (φ.symm_apply_apply i))
  refine ⟨s, ⟨(bijective_comp_entry x J Z).1 (funext fun j => hs' (.inl j)), fun i =>
    (bijective_comp_entry x K Z).1 (funext fun j => ?_)⟩, fun t ht =>
      (bijective_comp_entry x I Z).1 (funext fun j => ?_)⟩
  · obtain rfl := Subsingleton.elim default j
    exact hs' (.inr i)
  · obtain ⟨j | i, rfl⟩ := φ.surjective j
    · exact (congrArg (· ≫ entry x J j) ht.1).trans (hs' (.inl j)).symm
    · exact (congrArg (· ≫ entry x K default) (ht.2 i)).trans (hs' (.inr i)).symm

attribute [local instance] Hom.monoid Hom.commMonoid

theorem prod_univ_entry_comp_toAll [Fintype J] :
    ∏ j, entry x J j ≫ toAll _ = toAll (withPoint x (.tuples X J)) := by
  rw [← Finset.prod_map_toList]
  exact prod_entry_comp_toAll x J fun j => Finset.mem_toList.2 (Finset.mem_univ j)

theorem relabel_const_comp_toAll (i : I) :
    relabel x (fun _ : K => i) ≫ toAll _ = entry x I i ≫ toAll _ := by
  rw [← relabel_comp_toAll x (φ := fun _ : PUnit.{u + 1} => (default : K)) fun j =>
    ⟨PUnit.unit, Subsingleton.elim _ _⟩]
  rfl

/-- The set of entries of a tuple as a product. -/
theorem prod_relabel_const (φ : Fin n ≃ I) :
    ∏ i, relabel x (fun _ : K => φ i) ≫ toAll _ = toAll _ := by
  cases nonempty_fintype I
  rw [← prod_univ_entry_comp_toAll x (J := I), ← φ.prod_comp]
  exact Finset.prod_congr rfl fun i _ => relabel_const_comp_toAll x K (φ i)

/-- The set of entries of a tuple with further entries. -/
theorem relabel_mul_prod (φ : J ⊕ Fin n ≃ I) : (relabel x (φ ∘ Sum.inl) ≫ toAll _) *
    ∏ i, relabel x (fun _ : K => φ (.inr i)) ≫ toAll _ = toAll _ := by
  cases nonempty_fintype J
  cases nonempty_fintype I
  let q : withPoint x (.tuples X I) ⟶ withPoint x (.tuples X J) := relabel x (φ ∘ Sum.inl)
  let ψ : (withPoint x (.tuples X J) ⟶ all x) →* (withPoint x (.tuples X I) ⟶ all x) :=
    { toFun f := q ≫ f
      map_one' := MonObj.comp_one q
      map_mul' := MonObj.comp_mul q }
  rw [← prod_univ_entry_comp_toAll x (J := I), ← prod_univ_entry_comp_toAll x (J := J),
    ← φ.prod_comp, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (map_prod ψ _ _)
    (Finset.prod_congr rfl fun i _ => relabel_const_comp_toAll x K (φ (.inr i)))

end SatakeTheory.CoarseFunctor.FramedFamily

end
