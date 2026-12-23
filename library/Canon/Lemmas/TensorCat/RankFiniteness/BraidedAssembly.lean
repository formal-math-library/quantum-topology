/-
Rank-finiteness for braided fusion categories, from a bound of the Frobenius–Perron dimension.
-/
import Canon.Lemmas.SUnitEquation.UnitEquation
import Canon.Lemmas.TensorCat.RankFiniteness.Assembly

/-!
# Rank-finiteness for braided fusion categories, from a bound of the dimension

* `TensorCat.exists_FPdimCat_le_of_rank_modular`: the Frobenius–Perron dimension of a modular
  category over an algebraically closed field of characteristic zero is bounded in terms of its
  rank: the bound of `TensorCat.IsModular.FPdimCat_le_of_finite_unitEquation` with Evertse's
  theorem on the unit equation.
* `TensorCat.IsTensorEquivalent.exists_braided_isBraidedEquivalent`: a braiding pulls back along
  a tensor equivalence.
* `TensorCat.exists_isBraidedEquivalent_of_card_le`: among `K + 1` braided categories that are
  tensor equivalent to a category with at most `K` braidings, two are braided equivalent.
* `TensorCat.exists_bound_isBraidedEquivalent_of_FPdimCat_le`: if the Frobenius–Perron dimension
  of the braided fusion categories over `ℂ` of rank `r` is bounded, then among sufficiently
  many of them two are braided equivalent: Ocneanu rigidity
  (`Ocneanu.exists_bound_fusion_of_FPdimCat_le`), the finiteness of the set of braidings of a
  fusion category (`finite_braidedCategory_and_card_le`) and two pigeonhole arguments.
-/

open CategoryTheory MonoidalCategory

universe w v u v₁ u₁ v₂ u₂

namespace TensorCat

/-- **The Frobenius–Perron dimension of a modular category is bounded by its rank.**  For every
`n` there is a bound for the Frobenius–Perron dimension of the modular categories with `n`
classes of simple objects over an algebraically closed field `k` of characteristic zero. -/
theorem exists_FPdimCat_le_of_rank_modular (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C),
      IsModular k θ → rank C = n → FPdimCat k C ≤ L :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ hmod hrank => hmod.FPdimCat_le_of_finite_unitEquation
    (SUnitEquation.finite_sum_eq_one_of_mem_adjoin _ (Nat.factorial_pos _) n) hrank⟩

section Transport

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A braiding pulls back along a tensor equivalence: if `C` is tensor equivalent to a braided
category `D`, then `C` has a braiding for which it is braided equivalent to `D`. -/
theorem IsTensorEquivalent.exists_braided_isBraidedEquivalent [BraidedCategory D]
    (h : IsTensorEquivalent k C D) :
    ∃ b : BraidedCategory C, @IsBraidedEquivalent k _ C _ _ _ _ D _ _ _ _ b _ := by
  obtain ⟨F, hM, hF, hE⟩ := h
  let b : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  let hb : F.Braided := braidedOfFullyFaithful F
  exact ⟨b, F, hb, hF, hE⟩

end Transport

/-- **Pigeonhole on the pulled back braidings.**  If the category `D 0` has at most `K`
braidings, then among `K + 1` braided categories that are tensor equivalent to `D 0` two are
braided equivalent. -/
theorem exists_isBraidedEquivalent_of_card_le (k : Type w) [Field k] (K : ℕ)
    (D : Fin (K + 1) → Type u) [∀ i, Category.{v} (D i)]
    [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
    [∀ i, BraidedCategory (D i)] (hD : ∀ i, IsTensorEquivalent k (D 0) (D i))
    (h₁ : Finite (BraidedCategory (D 0)) ∧ Nat.card (BraidedCategory (D 0)) ≤ K) :
    ∃ i j, i ≠ j ∧ IsBraidedEquivalent k (D i) (D j) := by
  classical
  have key : ∀ (c : BraidedCategory (D 0)) (i j : Fin (K + 1)),
      @IsBraidedEquivalent k _ (D 0) _ _ _ _ (D i) _ _ _ _ c _ →
      @IsBraidedEquivalent k _ (D 0) _ _ _ _ (D j) _ _ _ _ c _ →
      IsBraidedEquivalent k (D i) (D j) := fun c i j hi hj => hi.symm.trans hj
  choose b hb using fun i => (hD i).exists_braided_isBraidedEquivalent k
  have := h₁.1
  have := Fintype.ofFinite (BraidedCategory (D 0))
  -- two of the categories with the same pulled back braiding
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le h₁.2)
  exact ⟨i, j, hij, key (b j) i j (hbij ▸ hb i) (hb j)⟩

/-- **Rank-finiteness for braided fusion categories, from a bound of the dimension.**  If the
Frobenius–Perron dimension of the braided fusion categories over `ℂ` with `r` classes of simple
objects is at most `L`, then some bound `N` exists such that among any `N + 1` of them two are
braided equivalent. -/
theorem exists_bound_isBraidedEquivalent_of_FPdimCat_le (r : ℕ) (L : ℝ)
    (hL : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [IsFusion ℂ C], rank C = r → FPdimCat ℂ C ≤ L) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear ℂ (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, IsFusion ℂ (D i)],
      (∀ i, rank (D i) = r) →
      ∃ i j, i ≠ j ∧ IsBraidedEquivalent ℂ (D i) (D j) := by
  classical
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_FPdimCat_le.{0, v, u} ℂ r L
  refine ⟨B * (⌊L ^ 2⌋₊ ^ r), fun D _ _ _ _ _ _ hrank => ?_⟩
  have hFP : ∀ i, FPdimCat ℂ (D i) ≤ L := fun i => hL (D i) (hrank i)
  -- a tensor equivalence class with many members
  obtain ⟨f, hf, hrel⟩ := exists_injective_forall_rel_of_bound
    (fun i j => IsTensorEquivalent ℂ (D i) (D j)) (fun _ _ h => h.symm)
    (fun _ _ _ h h' => h.trans h') B _
    (fun g => hB (fun i => D (g i)) (fun i => hrank (g i)) fun i => hFP (g i)) id
  -- finitely many braidings on its first member
  have h₁ := finite_braidedCategory_and_card_le ℂ (D (f 0))
  have hK₁ : ⌊FPdimCat ℂ (D (f 0)) ^ 2⌋₊ ^ rank (D (f 0)) ≤ ⌊L ^ 2⌋₊ ^ r := by
    rw [hrank]
    exact Nat.pow_le_pow_left (Nat.floor_le_floor (pow_le_pow_left₀
      (FrobeniusPerron.FPdimCat_nonneg ℂ) (hFP _) 2)) r
  obtain ⟨i, j, hij, h⟩ := exists_isBraidedEquivalent_of_card_le ℂ _ (fun i => D (f i))
    (fun i => by
      by_cases hi : (0 : Fin _) = i
      · subst hi
        exact IsTensorEquivalent.refl ℂ _
      · exact hrel 0 i hi)
    ⟨h₁.1, h₁.2.trans hK₁⟩
  exact ⟨f i, f j, hf.ne hij, h⟩

end TensorCat
