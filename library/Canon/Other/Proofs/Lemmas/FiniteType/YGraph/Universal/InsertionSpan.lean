import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.PureSeries

/-!
# Products of commutators minus one

A braid times `d` factors "commutator of pure braids minus one" is a combination of the braids
with Borromean braids inserted at `d` places, so its classes are combinations of insertion
brackets.

## Main results

* `Canon.BraidGroup.classMap_mul_prod_mem_span`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The span of the insertion products with `d` factors. -/
def insertionSpan (n d : ℕ) : Submodule ℚ (MonoidAlgebra ℚ (BraidGroup n)) :=
  Submodule.span ℚ {x | ∃ β g, insertionProduct (d := d) β g = x}

/-- An element of the group moves to the left through an insertion product. -/
theorem mul_of_mem_insertionSpan {d : ℕ} {x : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ insertionSpan n d) (h : BraidGroup n) :
    x * MonoidAlgebra.of ℚ _ h ∈ insertionSpan n d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, g, rfl⟩ := hx
    refine Submodule.subset_span ⟨β * h, fun i => h⁻¹ * g i, ?_⟩
    set F : BraidGroup n → MonoidAlgebra ℚ (BraidGroup n) := fun c =>
      MonoidAlgebra.of ℚ _ (c * borromeanBraid n * c⁻¹) - 1
    have key : ∀ (l : List (BraidGroup n)),
        MonoidAlgebra.of ℚ _ h * (l.map fun c => F (h⁻¹ * c)).prod =
          (l.map F).prod * MonoidAlgebra.of ℚ _ h := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        have hc : MonoidAlgebra.of ℚ _ h * F (h⁻¹ * c) = F c * MonoidAlgebra.of ℚ _ h := by
          simp only [F, mul_sub, sub_mul, mul_one, one_mul, ← map_mul]
          refine congrArg (MonoidAlgebra.of ℚ _ · - _) ?_
          group
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, hc,
          mul_assoc, ih, mul_assoc]
    have e := key (List.ofFn g)
    rw [List.map_ofFn, List.map_ofFn] at e
    rw [insertionProduct, insertionProduct, map_mul, mul_assoc, mul_assoc]
    exact congrArg _ e
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- A commutator of pure braids minus one adds a factor. -/
theorem mul_sub_one_mem_insertionSpan {d : ℕ} {x : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ insertionSpan n d) {k : BraidGroup n}
    (hk : k ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) :
    x * (MonoidAlgebra.of ℚ _ k - 1) ∈ insertionSpan n (d + 1) := by
  have hk' : k ∈ Subgroup.normalClosure ({borromeanBraid n} : Set (BraidGroup n)) := by
    refine commutator_pureBraidGroup_le_normalClosure n ?_
    rw [Subgroup.top_lowerCentralSeries_one, Subgroup.map_subtype_commutator]
    exact hk
  clear hk
  revert x
  induction hk' using Subgroup.closure_induction with
  | mem k hk =>
    intro x hx
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hk
    obtain ⟨c, rfl⟩ := isConj_iff.1 hc
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, g, rfl⟩ := hx
      refine Submodule.subset_span ⟨β, Fin.snoc g c, ?_⟩
      rw [insertionProduct, insertionProduct, List.ofFn_succ', List.concat_eq_append,
        List.prod_append, List.prod_singleton, ← mul_assoc]
      simp
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | one => intro x _; simp [← MonoidAlgebra.one_def]
  | mul a b _ _ ha hb =>
    intro x hx
    rw [map_mul, show x * (MonoidAlgebra.of ℚ _ a * MonoidAlgebra.of ℚ _ b - 1) =
      x * (MonoidAlgebra.of ℚ _ a - 1) * MonoidAlgebra.of ℚ _ b +
        x * (MonoidAlgebra.of ℚ _ b - 1) by noncomm_ring]
    exact add_mem (mul_of_mem_insertionSpan (ha hx) b) (hb hx)
  | inv a _ ha =>
    intro x hx
    have h := ha (mul_of_mem_insertionSpan hx a⁻¹)
    rw [mul_sub, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, mul_one] at h
    rw [mul_sub, mul_one, ← neg_sub]
    exact neg_mem h

/-- The classes of a braid times `d` factors "commutator of pure braids minus one" are spanned by
insertion brackets. -/
theorem classMap_mul_prod_mem_span (φ : Fin n → ℤ) (β : BraidGroup n) (l : List (BraidGroup n))
    (hl : ∀ k ∈ l, k ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) :
    classMap n φ (MonoidAlgebra.of ℚ _ β * (l.map fun k => MonoidAlgebra.of ℚ _ k - 1).prod) ∈
      Submodule.span ℚ (insertionBrackets l.length) := by
  have key : MonoidAlgebra.of ℚ _ β * (l.map fun k => MonoidAlgebra.of ℚ _ k - 1).prod ∈
      insertionSpan n l.length := by
    induction l using List.reverseRecOn with
    | nil =>
      exact Submodule.subset_span ⟨β, Fin.elim0, by simp [insertionProduct]⟩
    | append_singleton l k ih =>
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc,
        List.length_append, List.length_singleton]
      exact mul_sub_one_mem_insertionSpan (ih fun k hk => hl k (List.mem_append_left _ hk))
        (hl k (by simp))
  have h := Submodule.mem_map_of_mem (f := classMap n φ) key
  rw [insertionSpan, Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨β', g, rfl⟩, rfl⟩
  exact ⟨n, φ, β', g, rfl⟩

end Canon.BraidGroup

end
