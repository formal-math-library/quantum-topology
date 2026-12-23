/-
Rank-finiteness for braided fusion categories over an algebraically closed field of
characteristic zero, from a bound of the Frobenius–Perron dimension.
-/
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedAssembly

/-!
# Rank-finiteness for braided fusion categories over a field, from a bound of the dimension

`TensorCat.exists_bound_isBraidedEquivalent_of_forall_FPdimCat_le`: over an algebraically closed
field `k` of characteristic zero, if the Frobenius–Perron dimension of the braided fusion
categories of rank `r` is bounded, then among sufficiently many of them two are braided
equivalent. The ingredients are Ocneanu rigidity (`Ocneanu.exists_bound_fusion_of_FPdimCat_le`),
the finiteness of the set of braidings of a fusion category
(`TensorCat.finite_braidedCategory_and_card_le`) and two pigeonhole arguments
(`TensorCat.exists_isBraidedEquivalent_of_card_le`). For `k = ℂ` this is
`TensorCat.exists_bound_isBraidedEquivalent_of_FPdimCat_le`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- **Rank-finiteness for braided fusion categories, from a bound of the dimension.**  Let `k`
be an algebraically closed field of characteristic zero. If the Frobenius–Perron dimension of
the braided fusion categories over `k` with `r` classes of simple objects is at most `L`, then
some bound `N` exists such that among any `N + 1` of them two are braided equivalent. -/
theorem exists_bound_isBraidedEquivalent_of_forall_FPdimCat_le (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (r : ℕ) (L : ℝ)
    (hL : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [IsFusion k C], rank C = r → FPdimCat k C ≤ L) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = r) →
      ∃ i j, i ≠ j ∧ IsBraidedEquivalent k (D i) (D j) := by
  classical
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_FPdimCat_le.{w, v, u} k r L
  refine ⟨B * (⌊L ^ 2⌋₊ ^ r), fun D _ _ _ _ _ _ hrank => ?_⟩
  have hFP : ∀ i, FPdimCat k (D i) ≤ L := fun i => hL (D i) (hrank i)
  -- a tensor equivalence class with many members
  obtain ⟨f, hf, hrel⟩ := exists_injective_forall_rel_of_bound
    (fun i j => IsTensorEquivalent k (D i) (D j)) (fun _ _ h => h.symm)
    (fun _ _ _ h h' => h.trans h') B _
    (fun g => hB (fun i => D (g i)) (fun i => hrank (g i)) fun i => hFP (g i)) id
  -- finitely many braidings on its first member
  have h₁ := finite_braidedCategory_and_card_le k (D (f 0))
  have hK₁ : ⌊FPdimCat k (D (f 0)) ^ 2⌋₊ ^ rank (D (f 0)) ≤ ⌊L ^ 2⌋₊ ^ r := by
    rw [hrank]
    exact Nat.pow_le_pow_left (Nat.floor_le_floor (pow_le_pow_left₀
      (FrobeniusPerron.FPdimCat_nonneg k) (hFP _) 2)) r
  obtain ⟨i, j, hij, h⟩ := exists_isBraidedEquivalent_of_card_le k _ (fun i => D (f i))
    (fun i => by
      by_cases hi : (0 : Fin _) = i
      · subst hi
        exact IsTensorEquivalent.refl k _
      · exact hrel 0 i hi)
    ⟨h₁.1, h₁.2.trans hK₁⟩
  exact ⟨f i, f j, hf.ne hij, h⟩

end TensorCat
