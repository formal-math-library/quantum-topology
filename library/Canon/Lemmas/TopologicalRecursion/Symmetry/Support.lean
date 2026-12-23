/-
The numbers of the topological recursion with a given genus and number of points are finitely many.
-/
import Canon.Lemmas.TopologicalRecursion.Symmetry.Numbers

/-!
# The support of the numbers of the topological recursion

The number with the indices `(a₁, m₁), …, (aₙ, mₙ)` vanishes if `m₁ + ⋯ + mₙ > 3h - 3 + n`, the
dimension of the moduli space of curves.

## Main definition

* `TopologicalRecursion.Symmetry.orderGE`: the series without coefficients below `N`.

## Main result

* `TopologicalRecursion.Symmetry.number_eq_zero`: the bound.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

variable {ι : Type*} {c : ι → PowerSeries ℂ} {β : ι × ℕ → ι × ℕ → ℂ}

/-- The series without coefficients below `N`. -/
def orderGE (N : ℤ) : Submodule ℂ (LaurentSeries ℂ) where
  carrier := {f | ∀ k < N, f.coeff k = 0}
  add_mem' hf hg k hk := by rw [HahnSeries.coeff_add, hf k hk, hg k hk, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf k hk := by rw [HahnSeries.coeff_smul, hf k hk, smul_zero]

theorem orderGE_antitone {M N : ℤ} (h : M ≤ N) {f : LaurentSeries ℂ} (hf : f ∈ orderGE N) :
    f ∈ orderGE M :=
  fun k hk => hf k (hk.trans_le h)

theorem mul_mem_orderGE {M N : ℤ} {f g : LaurentSeries ℂ} (hf : f ∈ orderGE M)
    (hg : g ∈ orderGE N) : f * g ∈ orderGE (M + N) := fun k hk => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := (Finset.mem_antidiagonal.1 hp).2.2
  rcases lt_or_ge p.1 M with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem single_mem_orderGE (N : ℤ) (r : ℂ) : HahnSeries.single N r ∈ orderGE N := fun _ hk =>
  HahnSeries.coeff_single_of_ne hk.ne

theorem ofPowerSeries_mem_orderGE (f : PowerSeries ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ f ∈ orderGE 0 := fun k hk =>
  HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => by simp at hn; omega

theorem C_mul_mem_orderGE {N : ℤ} (r : ℂ) {f : LaurentSeries ℂ} (hf : f ∈ orderGE N) :
    HahnSeries.C r * f ∈ orderGE N := by
  simpa using mul_mem_orderGE (single_mem_orderGE 0 r) hf

theorem field_mem_orderGE (j : ι × ℕ) (a : ι) : field β j a ∈ orderGE (-(j.2 : ℤ) - 1) := by
  refine Submodule.add_mem _ ?_ (orderGE_antitone (by omega) (ofPowerSeries_mem_orderGE _))
  split_ifs
  · exact single_mem_orderGE _ _
  · exact Submodule.zero_mem _

theorem dual_mem_orderGE (l : ι × ℕ) (a : ι) : dual l a ∈ orderGE l.2 := by
  rw [dual]
  split_ifs
  · exact single_mem_orderGE _ _
  · exact Submodule.zero_mem _

theorem mode_eq_zero {i : ι × ℕ} {f : LaurentSeries ℂ} {N : ℤ} (hf : f ∈ orderGE N)
    (hN : -(i.2 : ℤ) < N) : mode c i f = 0 := by
  rw [mode, mul_mem_orderGE (ofPowerSeries_mem_orderGE (c i.1)) hf _ (by omega), mul_zero]

theorem finsum_mem_orderGE {α : Type*} {N : ℤ} {f : α → LaurentSeries ℂ}
    (h : ∀ j, f j ∈ orderGE N) : ∑ᶠ j, f j ∈ orderGE N :=
  finsum_induction (· ∈ orderGE N) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) h

/-- The degrees of the indices of a subset. -/
theorem sum_subtuple {n : ℕ} (J : Finset (Fin n)) (i : Fin n → ι × ℕ) :
    ∑ k, (J.subtuple i k).2 = ∑ k ∈ J, (i k).2 := by
  rw [← Finset.sum_coe_sort J fun k => (i k).2]
  exact Fintype.sum_equiv (J.orderIsoOfFin rfl).toEquiv _ _ fun k => rfl

/-- The order of a factor of the recursion, from the bound for the numbers. -/
theorem factor_mem_orderGE {k m : ℕ} (hkm : ¬(k = 0 ∧ m = 0))
    (ih : 2 < 2 * k + (m + 1) → ∀ i : Fin (m + 1) → ι × ℕ,
      3 * k + (m + 1) < (∑ l, (i l).2) + 3 → number c β k (m + 1) i = 0) (i : Fin m → ι × ℕ) :
    factor c β k i ∈ Set.pi Set.univ fun _ : ι => (orderGE ((∑ l, (i l).2 : ℕ) + 1 - 3 * k - m) :
      Set (LaurentSeries ℂ)) := by
  rintro a -
  rw [factor]
  split_ifs with h1
  · obtain ⟨rfl, rfl⟩ := h1
    refine orderGE_antitone ?_ (dual_mem_orderGE _ a)
    rw [Fin.sum_univ_one]
    simp
  · refine finsum_mem_orderGE fun j => ?_
    by_cases hj : 3 * k + (m + 1) < (∑ l, ((Fin.cons j i : Fin (m + 1) → ι × ℕ) l).2) + 3
    · rw [ih (by omega) _ hj, map_zero, zero_mul]
      exact Submodule.zero_mem _
    · refine C_mul_mem_orderGE _ (orderGE_antitone ?_ (field_mem_orderGE j a))
      rw [Fin.sum_univ_succ] at hj
      simp only [Fin.cons_zero, Fin.cons_succ] at hj
      omega

/-- **The numbers vanish above the dimension of the moduli space.** -/
theorem number_eq_zero {h n : ℕ} (hn : 2 < 2 * h + n) {i : Fin n → ι × ℕ}
    (hi : 3 * h + n < (∑ k, (i k).2) + 3) : number c β h n i = 0 := by
  induction hN : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | h N ih =>
    subst hN
    obtain - | n := n
    · rw [number.eq_1]
    rw [Fin.sum_univ_succ] at hi
    set t := Fin.tail i with ht
    have hi' : 3 * h + (n + 1) < ((i 0).2 + ∑ k, (t k).2) + 3 := hi
    rw [number_succ c β hn]
    refine mode_eq_zero (N := (∑ k, (t k).2 : ℕ) + 2 - 3 * h - n) (Submodule.add_mem _ ?_
      (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun J _ => ?_)) (by omega)
    · rw [double]
      split_ifs with h0 h1
      · exact Submodule.zero_mem _
      · obtain ⟨rfl, rfl⟩ := h1
        refine Submodule.add_mem _ (orderGE_antitone ?_ (single_mem_orderGE _ _))
          (orderGE_antitone ?_ (single_mem_orderGE _ _)) <;> simp
      · refine finsum_mem_orderGE fun j => ?_
        by_cases hj : 3 * (h - 1) + (n + 2) < (∑ l, ((Fin.cons j.1 (Fin.cons j.2 t) :
            Fin (n + 2) → ι × ℕ) l).2) + 3
        · rw [ih _ (by omega) (by omega) hj rfl, map_zero, zero_mul]
          exact Submodule.zero_mem _
        · refine C_mul_mem_orderGE _ (orderGE_antitone ?_
            (mul_mem_orderGE (field_mem_orderGE j.1 _) (field_mem_orderGE j.2 _)))
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hj
          simp only [Fin.cons_zero, Fin.cons_succ] at hj
          omega
    · split_ifs with hJ
      · exact Submodule.zero_mem _
      have h1 := k.isLt
      have h2 : J.card + Jᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have h3 : ∑ l ∈ J, (t l).2 + ∑ l ∈ Jᶜ, (t l).2 = ∑ l, (t l).2 :=
        Finset.sum_add_sum_compl J _
      refine orderGE_antitone ?_ (mul_mem_orderGE
        (factor_mem_orderGE (by omega) (fun h5 i' hi' => ih _ (by omega) h5 hi' rfl)
          (J.subtuple t) _ trivial)
        (factor_mem_orderGE (by omega) (fun h5 i' hi' => ih _ (by omega) h5 hi' rfl)
          (Jᶜ.subtuple t) _ trivial))
      rw [sum_subtuple, sum_subtuple]
      omega

end TopologicalRecursion.Symmetry
