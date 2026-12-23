/-
Independence of the products of horizontal operators.
-/
import Canon.Lemmas.SkeinStructure.Independence.Monomials
import Mathlib.Data.Prod.Lex

/-!
# Products of the operators along the horizontal line

If the products of the operators `P x` over lists sorted by an order are independent, then so are
in particular the products of the commuting operators `P (m, 0)` over non-decreasing lists of
non-zero integers.

## Main results

* `SkeinStructure.IsFockAction.linearIndependent_horizontal`: their independence for operators
  with the bracket of the torus acting as in `IsFockAction`.
-/

noncomputable section

namespace SkeinStructure

open EllipticHall

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {s q : Kˣ} {P : ℤ × ℤ → Module.End K V} {e : YoungDiagram → V} {α β : K}

/-- The products of the operators `P (m, 0)` over non-decreasing lists of non-zero integers are
linearly independent. -/
theorem IsFockAction.linearIndependent_horizontal [CharZero K] (h : IsFockAction s q P e α β) :
    LinearIndependent K fun l : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} =>
      (l.1.map fun m => P (m, 0)).prod := by
  let r : ℤ × ℤ → ℤ × ℤ → Prop := fun x y => toLex x ≤ toLex y
  have : Std.Antisymm r := ⟨fun x y hxy hyx => toLex.injective (le_antisymm hxy hyx)⟩
  let f : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} →
      {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} := fun l =>
    ⟨l.1.map fun m => (m, 0), List.pairwise_map.2 (l.2.1.imp fun {a b} hab => by
        simp only [r, Prod.Lex.le_iff, ofLex_toLex]
        rcases hab.lt_or_eq with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', le_rfl⟩), by simpa using l.2.2⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (List.map_injective_iff.2 (fun m n h' => (Prod.ext_iff.1 h').1)
      (Subtype.ext_iff.1 hab))
  convert (h.linearIndependent_sorted r).comp f hf using 1
  funext l
  simp [f, List.map_map, Function.comp_def]

end SkeinStructure
