import Canon.Published5.PointedGraph
import Mathlib.Analysis.Real.Sqrt

/-!
# Stars

A star has a centre and one edge from it to each of its leaves. Every leaf has the same weight, and
the centre that of a leaf times the square root of the number of leaves, which is the norm.

## Main definitions

* `Links5.starGraph`: the star with given leaves, based at any vertex.
-/

noncomputable section

namespace Links5

open Published5

variable {ι : Type}

/-- The edges of a star: one edge joins the centre `none` with every leaf. -/
abbrev StarEdge (u v : Option ι) : Type := PLift (v.isSome = !u.isSome)

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The weight of a vertex of a star, up to a common factor: `1` for a leaf and the square root of
the number of leaves for the centre. -/
def starWeight (v : Option ι) : ℝ :=
  if v.isSome then 1 else √(Fintype.card ι)

omit [DecidableEq ι] in
theorem starWeight_pos (v : Option ι) : 0 < starWeight v := by
  rw [starWeight]
  split_ifs
  · exact one_pos
  · exact Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

variable (b : Option ι)

/-- **The star** with a centre, called `none`, and a leaf `some i` for every `i`, based at the
vertex `b`. -/
def starGraph : PointedGraph where
  Vertex := Option ι
  Edge := StarEdge
  rev e := ⟨by rw [e.down, Bool.not_not]⟩
  rev_rev _ := rfl
  base := b
  odd v := v.isSome ^^ b.isSome
  odd_base := Bool.xor_self _
  odd_of_edge e := by rw [e.down, Bool.not_xor]
  connected v := by
    have h : ∀ u v : Option ι, v.isSome = !u.isSome →
        Relation.ReflTransGen (fun u v : Option ι => Nonempty (StarEdge u v)) u v :=
      fun _ _ h => .single ⟨⟨h⟩⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    cases b <;> cases v
    · exact .refl
    · exact h _ _ rfl
    · exact h _ _ rfl
    · exact (h _ none rfl).trans (h _ _ rfl)
  weight v := starWeight v / starWeight b
  weight_pos v := div_pos (starWeight_pos v) (starWeight_pos b)
  weight_base := div_self (starWeight_pos b).ne'
  norm := √(Fintype.card ι)
  norm_pos := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  sum_weight u := by
    have h : ∀ v : Option ι, (Fintype.card (StarEdge u v) : ℝ) =
        if v.isSome = !u.isSome then 1 else 0 := fun v => by
      split_ifs with h
      · exact Nat.cast_eq_one.2 (Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun _ => rfl⟩)
      · exact Nat.cast_eq_zero.2 (Fintype.card_eq_zero_iff.2 ⟨fun e => h e.down⟩)
    simp only [h, div_eq_mul_inv, ← mul_assoc, ite_mul, one_mul, zero_mul]
    cases u <;> simp [Fintype.sum_option, starWeight]

@[simp]
theorem norm_starGraph : (starGraph b).norm = √(Fintype.card ι) := rfl

/-- The weight of the centre is that of a leaf times the norm. -/
theorem weight_starGraph_none (i : ι) :
    (starGraph b).weight none = √(Fintype.card ι) * (starGraph b).weight (some i) := by
  change starWeight none / _ = _ * (starWeight (some i) / _)
  rw [← mul_div_assoc]
  simp [starWeight]

end Links5
