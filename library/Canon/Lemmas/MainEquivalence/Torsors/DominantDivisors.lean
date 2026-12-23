import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# Divisors with dominant values

A divisor on a curve with values in the coweights of a torus describes a bundle under the torus.
After a sum with a very dominant multiple of one point and with a principal divisor all its values
are dominant.

## Main results

* `CurveField.exists_forall_nonneg_add_ord`: a divisor is effective up to a multiple of a point and
  a function.
* `CurveField.exists_forall_nonneg_coweight`: the same for coweights.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- **Functions with poles at one point**: a divisor is effective after a sum with a large multiple
of a point and a principal divisor. -/
theorem exists_forall_nonneg_add_ord (D : Place k K →₀ ℤ) (x : Place k K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ g : Kˣ, ∀ y,
      0 ≤ (D + Finsupp.single x (n : ℤ)) y + ord y (g : K) := by
  refine ⟨genus k K + (degree D).natAbs, fun n hn => ?_⟩
  have h := chi_divisorLattice (D + Finsupp.single x (n : ℤ))
  have hd : degree (D + Finsupp.single x (n : ℤ)) = degree D + n := by
    rw [degree, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
      Finsupp.sum_single_index rfl]
    rfl
  have hH : H0 (divisorLattice (D + Finsupp.single x (n : ℤ))) ≠ ⊥ := fun h0 => by
    rw [chi, h0, finrank_bot, hd] at h
    omega
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  refine ⟨Units.mk0 g hg0, fun y => ?_⟩
  have := (mem_H0.1 hg y).resolve_left hg0
  rw [Units.val_mk0]
  omega

variable {M ι : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [Finite ι]

/-- **Dominant representatives**: a divisor with values in the coweights has dominant values after a
sum with a very dominant multiple of a point and a principal divisor. -/
theorem exists_forall_nonneg_coweight {α : ι → M}
    {μ : M →+ ℤ} (hμ : ∀ i, 0 < μ (α i)) (D : Place k K →₀ (M →+ ℤ)) (x : Place k K) (c : ℕ) :
    ∃ (l : M →+ ℤ) (g : Multiplicative M →* Kˣ), (∀ i, c ≤ l (α i)) ∧
      ∀ y i, 0 ≤ (D + Finsupp.single x l) y (α i) + ord y (g (.ofAdd (α i)) : K) := by
  classical
  have := Fintype.ofFinite ι
  let b := Free.chooseBasis ℤ M
  let J := Free.ChooseBasisIndex ℤ M
  let N : ℤ := 1 + ∑ i, ∑ j, |b.coord j (α i)|
  let ν : Option J → M →+ ℤ := fun o => o.elim μ fun j => (b.coord j).toAddMonoidHom + N • μ
  have hν (o : Option J) (i : ι) : 0 < ν o (α i) := by
    cases o with
    | none => exact hμ i
    | some j =>
      have h₁ : |b.coord j (α i)| < N := by
        have := (Finset.single_le_sum (f := fun j => |b.coord j (α i)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, |b.coord j (α i)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        omega
      have h₂ := neg_abs_le (b.coord j (α i))
      show 0 < b.coord j (α i) + N * μ (α i)
      nlinarith [hμ i, abs_nonneg (b.coord j (α i))]
  let A : Option J → Place k K →₀ ℤ := fun o => o.elim
    (D.mapRange (fun l => -(N * ∑ j, l (b j))) (by simp)) fun j =>
      D.mapRange (fun l => l (b j)) rfl
  have hA (y : Place k K) (m : M) : D y m = ∑ o, A o y * ν o m := by
    have hm : D y m = ∑ j, b.coord j m * D y (b j) := by
      conv_lhs => rw [← b.sum_repr m, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_zsmul (D y) _ _
    rw [hm, Fintype.sum_option]
    show _ = -(N * ∑ j, D y (b j)) * μ m + ∑ j, D y (b j) * (b.coord j m + N * μ m)
    rw [Finset.sum_congr rfl fun j _ => show D y (b j) * (b.coord j m + N * μ m) =
      b.coord j m * D y (b j) + N * μ m * D y (b j) by ring, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  choose n₀ hn₀ using fun o => exists_forall_nonneg_add_ord (A o) x
  let n := c + ∑ o, n₀ o
  choose g hg using fun o => hn₀ o n
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans
      (Nat.le_add_left _ c))
  have hord (y : Place k K) (m : M) : ord y ((∏ o, g o ^ ν o m : Kˣ) : K) =
      ∑ o, ν o m * ord y (g o : K) := by
    induction (Finset.univ : Finset (Option J)) using Finset.induction_on with
    | empty => simp [ord_one]
    | insert o s ho ih =>
      rw [Finset.prod_insert ho, Finset.sum_insert ho, Units.val_mul, ord_mul _ (Units.ne_zero _)
        (Units.ne_zero _), ih, Units.val_zpow_eq_zpow_val, ord_zpow]
  refine ⟨n • ∑ o, ν o, ∏ o, (zpowersHom Kˣ (g o)).comp (AddMonoidHom.toMultiplicative (ν o)),
    fun i => ?_, fun y i => ?_⟩
  · have h₁ : ∑ o, ν o (α i) = (∑ o, ν o) (α i) := (AddMonoidHom.finsetSum_apply _ _ _).symm
    have h₂ := Finset.single_le_sum (f := fun o => ν o (α i)) (fun o _ => (hν o i).le)
      (Finset.mem_univ none)
    show (c : ℤ) ≤ n • (∑ o, ν o) (α i)
    rw [← h₁, nsmul_eq_mul]
    have : (c : ℤ) ≤ n := by exact_mod_cast Nat.le_add_right _ _
    nlinarith [hν none i]
  · have hg' : ((∏ o, (zpowersHom Kˣ (g o)).comp (AddMonoidHom.toMultiplicative (ν o)))
        (.ofAdd (α i)) : Kˣ) = ∏ o, g o ^ ν o (α i) := MonoidHom.finsetProd_apply _ _ _
    rw [hg', hord, Finsupp.add_apply, AddMonoidHom.add_apply, hA]
    have hs : Finsupp.single x (n • ∑ o, ν o) y (α i) =
        ∑ o, Finsupp.single x (n : ℤ) y * ν o (α i) := by
      rw [← Finset.mul_sum]
      by_cases hxy : x = y
      · subst hxy
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same, ← AddMonoidHom.finsetSum_apply]
        exact nsmul_eq_mul _ _
      · simp [Finsupp.single_eq_of_ne' hxy]
    rw [hs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun o _ => ?_
    have := mul_nonneg (hν o i).le (hg o y)
    rw [Finsupp.add_apply] at this
    linarith

end CurveField
