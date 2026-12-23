/-
The Frobenius–Perron dimension of a braided G-crossed fusion category is bounded by its rank.
-/
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.Lemmas.TensorCat.GradingFPdimBound
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedBound

/-!
# The dimension of a braided `G`-crossed fusion category is bounded by its rank

Let `G` be a finite group and `C` a fusion category over an algebraically closed field `k` of
characteristic zero with a braided `G`-crossed structure.  The component `C₁` of degree `1` is
a braided fusion category (`TensorCat.BraidedGCrossed.nonempty_braidedCategory_component_one`)
with at most as many classes of simple objects as `C`, so its Frobenius–Perron dimension is
bounded in terms of the rank of `C` (`TensorCat.exists_FPdimCat_le_of_rank_braided`); and
`FPdim(C) ≤ |G| * FPdim(C₁)` (`TensorCat.Grading.FPdimCat_le_card_mul`).

* `TensorCat.BraidedGCrossed.exists_FPdimCat_le`: for every `r` the Frobenius–Perron dimensions
  of the fusion categories of rank `r` with a braided `G`-crossed structure are bounded.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace TensorCat

/-- **The Frobenius–Perron dimension of a braided `G`-crossed fusion category is bounded by its
rank.**  For a finite group `G` and every `r` there is a bound for the Frobenius–Perron
dimension of the fusion categories with `r` classes of simple objects, over an algebraically
closed field of characteristic zero, that have a braided `G`-crossed structure: the component
of degree `1` is a braided fusion category with at most `r` classes of simple objects, and the
dimension of the category is at most `|G|` times the dimension of this component. -/
theorem BraidedGCrossed.exists_FPdimCat_le (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type w') [Group G] [Finite G] (r : ℕ) :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsFusion k C], BraidedGCrossed k G C → rank C = r → FPdimCat k C ≤ L := by
  choose L hL using fun q : ℕ => exists_FPdimCat_le_of_rank_braided.{w, v, u} k q
  refine ⟨(Nat.card G : ℝ) * ∑ q ∈ Finset.range (r + 1), |L q|, fun C _ _ _ _ _ S hrank => ?_⟩
  have hF : IsFusion k (S.grading.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  obtain ⟨B⟩ := S.nonempty_braidedCategory_component_one
  -- the component of degree `1` has at most `r` classes of simple objects
  have hrk : rank (S.grading.component 1).FullSubcategory ≤ r := by
    obtain ⟨e, -⟩ := SimpleClass.exists_equiv_fullSubcategory k (S.grading.component 1)
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    rw [← hrank, rank, rank, Nat.card_congr e]
    exact Finite.card_subtype_le _
  refine (S.grading.FPdimCat_le_card_mul k).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine ((hL _ (S.grading.component 1).FullSubcategory rfl).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun q => |L q|) (fun q _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hrk))

end TensorCat
