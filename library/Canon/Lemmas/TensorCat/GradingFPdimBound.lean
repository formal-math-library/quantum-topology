/-
The Frobenius–Perron dimension of a graded fusion category is at most the order of the group
times the dimension of the component of degree one.
-/
import Canon.Lemmas.TensorCat.GradingFPdim

/-!
# A bound for the Frobenius–Perron dimension of a graded fusion category

Let `C` be a fusion category over an algebraically closed field `k` with a grading `γ` by a
finite group `G`, which need not be faithful.  The components of `γ` that are not zero all have
the Frobenius–Perron dimension of the component `C₁` of degree `1`
(`TensorCat.Grading.sum_FPdim_sq_mul_left`), and there are at most `|G|` of them:

* `TensorCat.Grading.FPdimCat_le_card_mul`: `FPdim(C) ≤ |G| * FPdim(C₁)`.

For a faithful grading this is an equality, `TensorCat.Grading.card_mul_FPdimCat_component_one`.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- In a grading of a fusion category by a finite group, faithful or not, the Frobenius–Perron
dimension of the category is at most the order of the group times the Frobenius–Perron
dimension of the component of degree `1`: a component that is not zero has the dimension of the
component of degree `1`. -/
theorem Grading.FPdimCat_le_card_mul {G : Type w'} [Group G] [Finite G] (γ : Grading G C)
    [IsFusion k (γ.component 1).FullSubcategory] :
    FPdimCat k C ≤ (Nat.card G : ℝ) * FPdimCat k (γ.component 1).FullSubcategory := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite G
  choose deg hdeg using fun a : SimpleClass C => γ.exists_component_of_simple a.out
  have h1 : FPdimCat k (γ.component 1).FullSubcategory =
      ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0) := by
    rw [FPdimCat_fullSubcategory k (γ.component 1)]
    refine Finset.sum_congr rfl fun b _ => if_congr ⟨fun hb => ?_, fun hb => ?_⟩ rfl rfl
    · exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg b) hb
    · rw [← hb]
      exact hdeg b
  have h2 : FPdimCat k C =
      ∑ g : G, ∑ b : SimpleClass C, (if deg b = g then FPdim b.out ^ 2 else 0) := by
    rw [FPdimCat, finsum_eq_sum_of_fintype, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by simp
  -- the sum over a degree is the sum over the degree `1`, or it is zero
  have h3 : ∀ g : G, ∑ b : SimpleClass C, (if deg b = g then FPdim b.out ^ 2 else 0) ≤
      ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0) := fun g => by
    by_cases hg : ∃ a : SimpleClass C, deg a = g
    · obtain ⟨a, rfl⟩ := hg
      have h := γ.sum_FPdim_sq_mul_left k hdeg a 1
      rw [mul_one] at h
      exact h.ge
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun b _ => ?_))
        (Finset.sum_nonneg fun b _ => by split_ifs <;> positivity)
      rw [if_neg fun hb => hg ⟨b, hb⟩]
  rw [h2, h1, Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum fun g _ => h3 g).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end TensorCat
