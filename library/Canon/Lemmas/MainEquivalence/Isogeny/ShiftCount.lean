import Mathlib.Data.Int.LeastGreatest
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Counting the shifts of a graded space

## Main results

* `MainEquivalence.natCard_le_of_linearEquiv_pi`: sums of shifts of a finite graded space that embed
  in a sum of `n` such spaces have at most `n` terms.
-/

open Module

namespace MainEquivalence

variable {K J : Type*} [Field K]

/-- The dimension of a product with finitely many factors that do not vanish. -/
theorem finrank_pi_eq_sum {U : J → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)]
    [∀ j, Module.Finite K (U j)] (s : Finset J) (h : ∀ j ∉ s, Subsingleton (U j)) :
    Module.Finite K (∀ j, U j) ∧ finrank K (∀ j, U j) = ∑ j ∈ s, finrank K (U j) := by
  classical
  let f : (∀ j, U j) →ₗ[K] ∀ j : s, U j := LinearMap.pi fun j => LinearMap.proj j.1
  let e := LinearEquiv.ofBijective f ⟨fun a b hab => funext fun j =>
    if hj : j ∈ s then congrFun hab ⟨j, hj⟩ else (h j hj).elim _ _, fun a =>
      ⟨fun j => if hj : j ∈ s then a ⟨j, hj⟩ else 0, funext fun j => dif_pos j.2⟩⟩
  exact ⟨.equiv e.symm, e.finrank_eq.trans ((finrank_pi_fintype K).trans
    (Finset.sum_coe_sort s fun j => finrank K (U j)))⟩

/-- **Sums of shifts of a finite graded space** that embed in `n` such spaces have at most `n`
terms. -/
theorem natCard_le_of_linearEquiv_pi {n : ℕ} {ν : J → ℤ}
    (hν : ∀ i, Finite {j // ν j ≤ i}) {V : ℤ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] {W : Fin n → ℤ → Type*} [∀ l i, AddCommGroup (W l i)]
    [∀ l i, Module K (W l i)] (hV : ∀ i, Module.Finite K (V i))
    (hV' : Finite {i // Nontrivial (V i)}) (h₀ : ∃ i, Nontrivial (V i))
    (e : ∀ l i, Nonempty ((∀ j, W l (i - ν j)) ≃ₗ[K] ∀ j, V (i - ν j)))
    (g : ∀ i, ∃ f : (∀ j, V (i - ν j)) →ₗ[K] ∀ l, W l i, Function.Injective f) :
    Finite J ∧ Nat.card J ≤ n := by
  obtain hJ | ⟨⟨j₁⟩⟩ := isEmpty_or_nonempty J
  · exact ⟨inferInstance, by simp⟩
  obtain ⟨a, ha, ha'⟩ := Set.exists_min_image {i | Nontrivial (V i)} id hV' h₀
  obtain ⟨b, hb, hb'⟩ := Set.exists_max_image {i | Nontrivial (V i)} id hV' h₀
  obtain ⟨j₀, hj₀, hj₀'⟩ := Set.exists_min_image {j | ν j ≤ ν j₁} ν (hν _) ⟨j₁, le_refl (ν j₁)⟩
  replace hj₀ (j) : ν j₀ ≤ ν j := (le_total (ν j) (ν j₁)).elim (hj₀' j) hj₀.trans
  -- the factors that do not vanish
  have hs (i) : ∃ s : Finset J, ∀ j, j ∈ s ↔ a ≤ i - ν j :=
    ⟨Set.Finite.toFinset (s := {j | ν j ≤ i - a}) (hν _), fun j => by simp [le_sub_comm]⟩
  choose s hs using hs
  have hV₀ (i) (hi : ¬ a ≤ i) : Subsingleton (V i) :=
    not_nontrivial_iff_subsingleton.1 fun h => hi (ha' i h)
  have eV (i) := finrank_pi_eq_sum (K := K) (U := fun j => V (i - ν j)) (s i) fun j hj =>
    hV₀ _ (mt (hs i j).2 hj)
  have hW₀ (l i) (hi : ¬ a ≤ i) : Subsingleton (W l i) := by
    have h (j) : Subsingleton (V (i + ν j₀ - ν j)) := hV₀ _ (by have := hj₀ j; omega)
    have := (e l (i + ν j₀)).some.toEquiv.subsingleton
    have := (Function.surjective_eval (β := fun j => W l (i + ν j₀ - ν j)) j₀).subsingleton
    rwa [add_sub_cancel_right] at this
  have hW (l i) : Module.Finite K (W l i) := by
    have := (eV (i + ν j₀)).1
    have := Module.Finite.equiv (e l (i + ν j₀)).some.symm
    have := Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := fun j =>
      W l (i + ν j₀ - ν j)) j₀) (Function.surjective_eval j₀)
    rwa [add_sub_cancel_right] at this
  have eW (l i) := finrank_pi_eq_sum (K := K) (U := fun j => W l (i - ν j)) (s i) fun j hj =>
    hW₀ l _ (mt (hs i j).2 hj)
  -- the dimensions agree
  have low (l i) (h : finrank K (W l i) ≠ finrank K (V i)) : a ≤ i := by_contra fun hi => h (by
    have := hW₀ l i hi
    have := hV₀ i hi
    rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton])
  have hw (l i) : finrank K (W l i) = finrank K (V i) := by
    by_contra h
    obtain ⟨m, hm, hm'⟩ := Int.exists_least_of_bdd ⟨a, low l⟩ ⟨i, h⟩
    have h₁ := (eW l (m + ν j₀)).2.symm.trans ((e l (m + ν j₀)).some.finrank_eq.trans (eV _).2)
    rw [← Finset.sum_filter_add_sum_filter_not _ (ν · = ν j₀),
      ← Finset.sum_filter_add_sum_filter_not (s _) (ν · = ν j₀) fun j => finrank K (V _),
      Finset.sum_congr (s₁ := Finset.filter (¬ ν · = ν j₀) _) rfl fun j hj => not_not.1 fun h => by
        have := hm' _ h
        have := hj₀ j
        have := (Finset.mem_filter.1 hj).2
        omega, Nat.add_right_cancel_iff,
      Finset.sum_eq_card_nsmul (b := finrank K (W l m)) fun j hj => by
        rw [(Finset.mem_filter.1 hj).2, add_sub_cancel_right],
      Finset.sum_eq_card_nsmul (b := finrank K (V m)) fun j hj => by
        rw [(Finset.mem_filter.1 hj).2, add_sub_cancel_right]] at h₁
    refine hm (Nat.eq_of_mul_eq_mul_left ?_ h₁)
    exact Finset.card_pos.2 ⟨j₀, Finset.mem_filter.2 ⟨(hs _ _).2 (by simpa using low l m hm), rfl⟩⟩
  have count (i) : ∑ j ∈ s i, finrank K (V (i - ν j)) ≤ n * finrank K (V i) := by
    obtain ⟨f, hf⟩ := g i
    have := LinearMap.finrank_le_finrank_of_injective hf
    rw [(eV i).2, finrank_pi_fintype] at this
    simpa [hw] using this
  -- there are no shifts
  have shift (i) (hi : Nontrivial (V i)) (j) : Nontrivial (V (i + ν j)) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    have h₁ := (Finset.single_le_sum (f := fun l => finrank K (V (i + ν j - ν l)))
      (fun _ _ => Nat.zero_le _) ((hs _ j).2 (by simpa using ha' i hi))).trans (count _)
    rw [finrank_zero_of_subsingleton (M := V (i + ν j)), mul_zero, add_sub_cancel_right] at h₁
    exact (finrank_pos (R := K) (M := V i)).not_ge h₁
  have hν₀ (j) : ν j = 0 :=
    le_antisymm (by simpa using hb' _ (shift b hb j)) (by simpa using ha' _ (shift a ha j))
  let : Fintype J := ⟨s a, fun j => (hs a j).2 (by rw [hν₀ j, sub_zero])⟩
  have h := count a
  rw [Finset.sum_eq_card_nsmul (b := finrank K (V a)) fun j _ => by rw [hν₀ j, sub_zero]] at h
  have : Nontrivial (V a) := ha
  exact ⟨inferInstance,
    Nat.card_eq_fintype_card.trans_le (Nat.le_of_mul_le_mul_right h finrank_pos)⟩

end MainEquivalence
