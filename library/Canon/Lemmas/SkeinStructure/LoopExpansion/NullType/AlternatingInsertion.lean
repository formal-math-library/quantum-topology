import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.EulerFiltration

/-!
# Alternating sums of inserted factors

In the completed algebra of diagrams a series with factors inserted, each in one of two forms
that differ by excess one, has alternating sums of excess the number of the varied factors.

## Main statements

* `SkeinStructure.NullType.component_mul_mem_eulerSpan`: products add the filtration.
* `SkeinStructure.NullType.alternating_insertion_mem_eulerSpan`: the alternating sums.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace GradedCompletion

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {A : Finset S} {p q : ℕ}

/-- The filtration of series adds under the product. -/
theorem component_mul_mem_eulerSpan {x y : GradedCompletion (degreePart k κ)}
    (hx : ∀ d, component (degreePart k κ) d x ∈ eulerSpan k κ A p)
    (hy : ∀ d, component (degreePart k κ) d y ∈ eulerSpan k κ A q) (d : ℕ) :
    component (degreePart k κ) d (x * y) ∈ eulerSpan k κ A (p + q) := by
  rw [component_mul]
  exact Submodule.sum_mem _ fun c _ => mul_mem_eulerSpan (hx c.1) (hy c.2)

variable {ι : Type*} [DecidableEq ι]

/-- The alternating sum over the subsets of `U`, the factors numbered by a list that has `U`
among its members. -/
theorem alternating_mul_prod_mem_eulerSpan
    (w : ι → Bool → GradedCompletion (degreePart k κ))
    (hw : ∀ i b d, component (degreePart k κ) d (w i b) ∈ eulerSpan k κ A 0)
    (hdiff : ∀ i d, component (degreePart k κ) d (w i true) -
      component (degreePart k κ) d (w i false) ∈ eulerSpan k κ A 1) :
    ∀ (l : List ι), l.Nodup → ∀ (U : Finset ι), U ⊆ l.toFinset →
      ∀ (p : ℕ) (G : GradedCompletion (degreePart k κ)),
      (∀ d, component (degreePart k κ) d G ∈ eulerSpan k κ A p) → ∀ d,
        ∑ J ∈ U.powerset, (-1 : k) ^ J.card •
            component (degreePart k κ) d (G * (l.map fun i => w i (decide (i ∈ J))).prod) ∈
          eulerSpan k κ A (p + U.card)
  | [], _, U, hU, p, G, hG, d => by
    rw [List.toFinset_nil, Finset.subset_empty] at hU
    subst hU
    simpa using hG d
  | i :: l, hnd, U, hU, p, G, hG, d => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hnd
    have hcons : ∀ J : Finset ι, ((i :: l).map fun j => w j (decide (j ∈ J))).prod =
        w i (decide (i ∈ J)) * (l.map fun j => w j (decide (j ∈ J))).prod := fun J => by
      rw [List.map_cons, List.prod_cons]
    simp only [hcons, ← mul_assoc]
    by_cases hiU : i ∈ U
    · obtain ⟨V, hiV, rfl⟩ : ∃ V, i ∉ V ∧ insert i V = U :=
        ⟨U.erase i, Finset.notMem_erase i U, Finset.insert_erase hiU⟩
      have hV : V ⊆ l.toFinset := fun j hj => by
        have := hU (Finset.mem_insert_of_mem hj)
        rw [List.toFinset_cons, Finset.mem_insert] at this
        exact this.resolve_left fun e => hiV (e ▸ hj)
      rw [Finset.card_insert_of_notMem hiV, Finset.sum_powerset_insert hiV,
        ← Finset.sum_add_distrib]
      have hG' : ∀ d, component (degreePart k κ) d (G * (w i false - w i true)) ∈
          eulerSpan k κ A (p + 1) := component_mul_mem_eulerSpan hG fun d => by
        rw [map_sub, ← neg_sub]
        exact Submodule.neg_mem _ (hdiff i d)
      have ih := alternating_mul_prod_mem_eulerSpan w hw hdiff l hl V hV (p + 1) _ hG' d
      rw [show p + (V.card + 1) = p + 1 + V.card by omega]
      refine Eq.subst (motive := fun x => x ∈ _) (Finset.sum_congr rfl fun J hJ => ?_) ih
      have hiJ : i ∉ J := fun h => hiV (Finset.mem_powerset.mp hJ h)
      have hmap : (l.map fun j => w j (decide (j ∈ insert i J))) =
          l.map fun j => w j (decide (j ∈ J)) := List.map_congr_left fun j hj => by
        simp [ne_of_mem_of_not_mem hj hi]
      rw [Finset.card_insert_of_notMem hiJ, hmap, decide_eq_false hiJ,
        decide_eq_true (Finset.mem_insert_self i J), pow_succ, mul_neg_one, neg_smul,
        ← sub_eq_add_neg, ← smul_sub, ← map_sub, mul_sub, sub_mul]
    · have hV : U ⊆ l.toFinset := fun j hj => by
        have := hU hj
        rw [List.toFinset_cons, Finset.mem_insert] at this
        exact this.resolve_left fun e => hiU (e ▸ hj)
      have ih := alternating_mul_prod_mem_eulerSpan w hw hdiff l hl U hV p (G * w i false)
        (fun d => by simpa using component_mul_mem_eulerSpan hG (hw i false) d) d
      refine Eq.subst (motive := fun x => x ∈ _) (Finset.sum_congr rfl fun J hJ => ?_) ih
      rw [decide_eq_false fun h => hiU (Finset.mem_powerset.mp hJ h)]

/-- **Inserting `n` factors, each in two forms that differ by excess one.** The alternating sum
over the forms of the factors in `U` has excess at least the number of these factors. -/
theorem alternating_insertion_mem_eulerSpan {n : ℕ} {G : GradedCompletion (degreePart k κ)}
    (hG : ∀ d, component (degreePart k κ) d G ∈ eulerSpan k κ A 0)
    (w : Fin n → Bool → GradedCompletion (degreePart k κ))
    (hw : ∀ i b d, component (degreePart k κ) d (w i b) ∈ eulerSpan k κ A 0)
    (hdiff : ∀ i d, component (degreePart k κ) d (w i true) -
      component (degreePart k κ) d (w i false) ∈ eulerSpan k κ A 1)
    (U : Finset (Fin n)) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : k) ^ J.card •
        component (degreePart k κ) d (G * (List.ofFn fun i => w i (decide (i ∈ J))).prod) ∈
      eulerSpan k κ A U.card := by
  simpa [List.ofFn_eq_map] using alternating_mul_prod_mem_eulerSpan w hw hdiff (List.finRange n)
    (List.nodup_finRange n) U (fun i _ => List.mem_toFinset.mpr (List.mem_finRange i)) 0 G hG d

end SkeinStructure.NullType

end
