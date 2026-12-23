/-
The diagram on the cuts of an interval for one and two cuts.
-/
import Canon.StatementNotions.AInfinityTensorProduct

/-!
# One and two cuts

## Main results

* `PLBlob.CutDiagram.labelled_singleton`, `PLBlob.CutDiagram.labelled_pair`: the labelled cuts.
* `PLBlob.CutDiagram.nonempty_iso_singleton`: the values at one cut.
-/

open CategoryTheory Limits MonoidalCategory

universe v u

noncomputable section

namespace PLBlob.CutDiagram

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}

theorem labelled_singleton (t : C) (β : ({t} : Finset C) → Obj) :
    labelled {t} β = [(t, β ⟨t, Finset.mem_singleton_self t⟩)] := by
  have : (Finset.univ : Finset ({t} : Finset C)) = {⟨t, Finset.mem_singleton_self t⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.1 x.2)
  rw [labelled, this, Finset.sort_singleton]
  rfl

theorem labelled_pair {s t : C} (h : s < t) (β : ({s, t} : Finset C) → Obj) :
    labelled {s, t} β = [(s, β ⟨s, by simp⟩), (t, β ⟨t, by simp⟩)] := by
  have : (Finset.univ : Finset ({s, t} : Finset C)) =
      [(⟨s, by simp⟩ : ({s, t} : Finset C)), ⟨t, by simp⟩].toFinset := by
    ext x
    simp [Subtype.ext_iff, eq_comm]
  rw [labelled, this, (List.toFinset_sort (· ≤ ·) (by simp [h.ne])).2 (by simp [h.le])]
  rfl

theorem pieces_congr {l l' : List (C × Obj)} (e : l = l') (h : l.Pairwise (·.1 < ·.1))
    (h' : l'.Pairwise (·.1 < ·.1)) : pieces H E S l h = pieces H E S l' h' := by
  subst e
  rfl

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]

/-- The sum over the labels of one cut. -/
theorem nonempty_iso_singleton [HasCoproductsOfShape Obj V] (t : C) :
    Nonempty (∐ summand H E S {t} ≅ ∐ fun x => S (t, x) ⊗ E (t, x)) :=
  ⟨Sigma.whiskerEquiv (Equiv.funUnique ({t} : Finset C) Obj)
    fun β => eqToIso (pieces_congr (labelled_singleton t β) _ (List.pairwise_singleton _ _)).symm⟩

end PLBlob.CutDiagram

end
