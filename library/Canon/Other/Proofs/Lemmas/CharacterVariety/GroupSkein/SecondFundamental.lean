import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Tensor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The linear relations between permutations of tensor factors of the plane

On a tensor power of the plane every linear relation between the permutations of the factors
follows from the vanishing of the alternating sum over the permutations of three factors. Hence a
family indexed by permutations that satisfies these alternating relations extends to a linear map
on the span of the permutation matrices.

The weight `∑ i, i * σ i` orders the permutations. A permutation with a decreasing triple is the
leading term of an alternating relation, and every other permutation is the leading term of its
fibre over a basis vector.
-/

open Equiv Finset

namespace Canon.CharacterVariety.GroupSkein

variable {n : ℕ}

/-- The weight `∑ i, i * σ i` of a permutation. -/
def permWeight (σ : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, (i : ℕ) * (σ i : ℕ)

/-- Undoing an inversion increases the weight. -/
theorem permWeight_lt_mul_swap (σ : Perm (Fin n)) {i j : Fin n} (hij : i < j) (h : σ j < σ i) :
    permWeight σ < permWeight (σ * swap i j) := by
  have key : ∀ τ : Perm (Fin n), permWeight τ = (i : ℕ) * (τ i : ℕ) + ((j : ℕ) * (τ j : ℕ) +
      ∑ k ∈ (univ.erase i).erase j, (k : ℕ) * (τ k : ℕ)) := fun τ => by
    rw [permWeight, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase (univ.erase i) _ (mem_erase.2 ⟨hij.ne', mem_univ j⟩)]
  have hrest : ∑ k ∈ (univ.erase i).erase j, (k : ℕ) * ((σ * swap i j) k : ℕ) =
      ∑ k ∈ (univ.erase i).erase j, (k : ℕ) * (σ k : ℕ) := sum_congr rfl fun k hk => by
    simp only [mem_erase] at hk
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hk.2.1 hk.1]
  rw [key, key, hrest, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right]
  have hij' : (i : ℕ) < j := hij
  have h' : (σ j : ℕ) < σ i := h
  nlinarith

/-- A permutation without decreasing triple is increasing on its left-to-right maxima and on the
other indices. -/
theorem increasing_of_avoids {σ : Perm (Fin n)}
    (h : ¬∃ a b c, a < b ∧ b < c ∧ σ b < σ a ∧ σ c < σ b) {i j : Fin n} (hij : i < j)
    (hA : (∀ k < i, σ k < σ i) ↔ ∀ k < j, σ k < σ j) : σ i < σ j := by
  by_cases hj : ∀ k < j, σ k < σ j
  · exact hj i hij
  obtain ⟨k, hk⟩ : ∃ k, k < i ∧ σ i ≤ σ k := by simpa using mt hA.1 hj
  by_contra hlt
  exact h ⟨k, i, j, hk.1, hij, lt_of_le_of_ne hk.2 (σ.injective.ne hk.1.ne'),
    lt_of_le_of_ne (not_lt.1 hlt) (σ.injective.ne hij.ne')⟩

/-- A permutation without decreasing triple has the strictly largest weight among those that pull
the indicator of its left-to-right maxima back to the same map. -/
theorem exists_leading_of_avoids {σ : Perm (Fin n)}
    (h : ¬∃ a b c, a < b ∧ b < c ∧ σ b < σ a ∧ σ c < σ b) :
    ∃ x : Fin n → Fin 2, ∀ τ : Perm (Fin n), x ∘ τ = x ∘ σ → τ ≠ σ →
      permWeight τ < permWeight σ := by
  classical
  let x : Fin n → Fin 2 := fun v => if ∀ k < σ.symm v, σ k < v then 1 else 0
  have hx : ∀ i, x (σ i) = if ∀ k < i, σ k < σ i then 1 else 0 := fun i => by
    simp [x]
  have hinc : ∀ i j, i < j → x (σ i) = x (σ j) → σ i < σ j := fun i j hij e => by
    refine increasing_of_avoids h hij ?_
    rw [hx, hx] at e
    by_cases hi : ∀ k < i, σ k < σ i <;> by_cases hj : ∀ k < j, σ k < σ j
    · exact iff_of_true hi hj
    · simp [if_pos hi, if_neg hj] at e
    · simp [if_neg hi, if_pos hj] at e
    · exact iff_of_false hi hj
  refine ⟨x, fun τ hτ hne => ?_⟩
  obtain ⟨μ, hμ, hmax⟩ := exists_max_image ({π | x ∘ π = x ∘ σ} : Finset (Perm (Fin n)))
    permWeight ⟨σ, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hμ hmax
  suffices huniq : ∀ π : Perm (Fin n), x ∘ π = x ∘ σ →
      (∀ ρ : Perm (Fin n), x ∘ ρ = x ∘ σ → permWeight ρ ≤ permWeight π) → π = σ by
    obtain rfl : μ = σ := huniq μ hμ hmax
    refine lt_of_le_of_ne (hmax τ hτ) fun e => hne (huniq τ hτ fun ρ hρ => e ▸ hmax ρ hρ)
  intro π hπ hπmax
  have hπinc : ∀ i j, i < j → x (σ i) = x (σ j) → π i < π j := fun i j hij e => by
    by_contra hlt
    refine (permWeight_lt_mul_swap π hij (lt_of_le_of_ne (not_lt.1 hlt)
      (π.injective.ne hij.ne'))).not_ge (hπmax _ ?_)
    funext k
    have hk := congrFun hπ
    simp only [Function.comp_apply] at hk
    rw [Function.comp_apply, Function.comp_apply, Perm.mul_apply, hk]
    rcases eq_or_ne k i with rfl | hki
    · rw [swap_apply_left, e]
    rcases eq_or_ne k j with rfl | hkj
    · rw [swap_apply_right, e]
    · rw [swap_apply_of_ne_of_ne hki hkj]
  refine Perm.ext fun i => ?_
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (π i) (σ i) with hlt | heq | hgt
    · obtain ⟨j, hj⟩ := σ.surjective (π i)
      have hj' : x (σ i) = x (σ j) := by rw [hj]; exact (congrFun hπ i).symm
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact absurd (π.injective ((ih j hji).trans hj)) hji.ne
      · exact hj.symm
      · exact absurd (hj ▸ hinc i j hij hj') hlt.asymm
    · exact heq
    · obtain ⟨j, hj⟩ := π.surjective (σ i)
      have hj' : x (σ i) = x (σ j) := by rw [← hj]; exact congrFun hπ j
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact absurd (σ.injective ((ih j hji).symm.trans hj)) hji.ne
      · exact hj
      · exact absurd (hj ▸ hπinc i j hij hj') hgt.asymm

/-- The alternating sum over the permutations of three tensor factors of the plane vanishes. -/
theorem alternating_permMatrix (σ : Perm (Fin n)) {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    permMatrix σ - permMatrix (σ * swap a b) - permMatrix (σ * swap a c) -
        permMatrix (σ * swap b c) + permMatrix (σ * (swap a b * swap b c)) +
      permMatrix (σ * (swap b c * swap a b)) = 0 := by
  ext y x
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, permMatrix_apply]
  let g : Fin n → Fin 2 := x ∘ σ
  let δ : (Fin n → Fin 2) → ℂ := fun z => if y = z then 1 else 0
  show δ g - δ (g ∘ swap a b) - δ (g ∘ swap a c) - δ (g ∘ swap b c) +
    δ ((g ∘ swap a b) ∘ swap b c) + δ ((g ∘ swap b c) ∘ swap a b) = 0
  have hval : g a = g b ∨ g b = g c ∨ g a = g c := by omega
  rcases hval with e | e | e
  · have h1 : g ∘ swap a b = g := by funext i; grind
    have h2 : (g ∘ swap a b) ∘ swap b c = g ∘ swap b c := by rw [h1]
    have h3 : (g ∘ swap b c) ∘ swap a b = g ∘ swap a c := by funext i; grind
    rw [h2, h1, h3]
    ring
  · have h1 : g ∘ swap b c = g := by funext i; grind
    have h2 : (g ∘ swap a b) ∘ swap b c = g ∘ swap a c := by funext i; grind
    have h3 : (g ∘ swap b c) ∘ swap a b = g ∘ swap a b := by rw [h1]
    rw [h2, h3, h1]
    ring
  · have h1 : g ∘ swap a c = g := by funext i; grind
    have h2 : (g ∘ swap a b) ∘ swap b c = g ∘ swap a b := by funext i; grind
    have h3 : (g ∘ swap b c) ∘ swap a b = g ∘ swap b c := by funext i; grind
    rw [h2, h3, h1]
    ring

/-- Every linear relation between the permutation matrices holds between the values of a family
that satisfies the alternating relations. -/
theorem sum_smul_eq_zero_of_alternating {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Perm (Fin n) → M)
    (hf : ∀ (σ : Perm (Fin n)) (a b c : Fin n), a ≠ b → b ≠ c → a ≠ c →
      f σ - f (σ * swap a b) - f (σ * swap a c) - f (σ * swap b c) +
          f (σ * (swap a b * swap b c)) + f (σ * (swap b c * swap a b)) = 0)
    (c : Perm (Fin n) → ℂ) (hc : ∑ σ, c σ • permMatrix σ = 0) : ∑ σ, c σ • f σ = 0 := by
  classical
  let Φ := Fintype.linearCombination ℂ (permMatrix (n := n))
  let F := Fintype.linearCombination ℂ f
  have hΦ : ∀ d, Φ d = ∑ σ, d σ • permMatrix σ := fun d => Fintype.linearCombination_apply ℂ _ d
  suffices H : ∀ k m, (univ.sup (permWeight (n := n))) + 1 ≤ m + k →
      ∀ d, Φ d = 0 → (∀ σ, d σ ≠ 0 → m ≤ permWeight σ) → F d = 0 from
    (Fintype.linearCombination_apply ℂ _ c).symm.trans
      (H (univ.sup (permWeight (n := n)) + 1) 0 (by simp) c ((hΦ c).trans hc) fun _ _ =>
          Nat.zero_le _)
  intro k
  induction k with
  | zero =>
    intro m hm d _ hsupp
    have : d = 0 := funext fun σ => by
      by_contra hσ
      have := le_sup (f := permWeight (n := n)) (mem_univ σ)
      have := hsupp σ hσ
      omega
    rw [this, map_zero]
  | succ k ih =>
    intro m hm d hd hsupp
    -- a correction for each leading term with a decreasing triple
    have hcorr : ∀ σ : Perm (Fin n), ∃ r : Perm (Fin n) → ℂ, Φ r = 0 ∧ F r = 0 ∧
        (∀ τ, r τ ≠ 0 → τ = σ ∨ permWeight σ < permWeight τ) ∧
        ((∃ a b c, a < b ∧ b < c ∧ σ b < σ a ∧ σ c < σ b) → r σ = 1) := by
      intro σ
      by_cases h : ∃ a b c, a < b ∧ b < c ∧ σ b < σ a ∧ σ c < σ b
      swap
      · exact ⟨0, map_zero _, map_zero _, fun τ hτ => absurd rfl hτ, fun h' => absurd h' h⟩
      obtain ⟨a, b, c, hab, hbc, hba, hcb⟩ := h
      let e : Perm (Fin n) → Perm (Fin n) → ℂ := fun π => Pi.single π 1
      refine ⟨e σ - e (σ * swap a b) - e (σ * swap a c) - e (σ * swap b c) +
        e (σ * (swap a b * swap b c)) + e (σ * (swap b c * swap a b)), ?_, ?_, ?_⟩
      · simp only [map_add, map_sub, Φ, e, Fintype.linearCombination_apply_single, one_smul]
        exact alternating_permMatrix σ hab.ne hbc.ne (hab.trans hbc).ne
      · simp only [map_add, map_sub, F, e, Fintype.linearCombination_apply_single, one_smul]
        exact hf σ a b c hab.ne hbc.ne (hab.trans hbc).ne
      · have w1 := permWeight_lt_mul_swap σ hab hba
        have w2 := permWeight_lt_mul_swap σ (hab.trans hbc) (hcb.trans hba)
        have w3 := permWeight_lt_mul_swap σ hbc hcb
        have w4 : permWeight σ < permWeight (σ * (swap a b * swap b c)) := by
          rw [← mul_assoc]
          refine w1.trans (permWeight_lt_mul_swap _ hbc ?_)
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right,
            swap_apply_of_ne_of_ne (hab.trans hbc).ne' hbc.ne']
          exact hcb.trans hba
        have w5 : permWeight σ < permWeight (σ * (swap b c * swap a b)) := by
          rw [← mul_assoc]
          refine w3.trans (permWeight_lt_mul_swap _ hab ?_)
          rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left,
            swap_apply_of_ne_of_ne hab.ne (hab.trans hbc).ne]
          exact hcb.trans hba
        refine ⟨fun τ hτ => ?_, fun _ => ?_⟩
        · by_contra! hlt
          obtain ⟨hne, hle⟩ := hlt
          apply hτ
          have hother : ∀ π, permWeight σ < permWeight π → e π τ = 0 := fun π hπ =>
            Pi.single_eq_of_ne (by rintro rfl; omega) _
          simp only [Pi.add_apply, Pi.sub_apply, hother _ w1, hother _ w2, hother _ w3,
            hother _ w4, hother _ w5, sub_zero, add_zero]
          exact Pi.single_eq_of_ne hne _
        · have hother : ∀ π, permWeight σ < permWeight π → e π σ = 0 := fun π hπ =>
            Pi.single_eq_of_ne (by rintro rfl; omega) _
          simp only [Pi.add_apply, Pi.sub_apply, hother _ w1, hother _ w2, hother _ w3,
            hother _ w4, hother _ w5, sub_zero, add_zero]
          exact Pi.single_eq_same _ _
    choose r hrΦ hrF hrsupp hrone using hcorr
    let S : Finset (Perm (Fin n)) :=
      {σ | permWeight σ = m ∧ ∃ a b c, a < b ∧ b < c ∧ σ b < σ a ∧ σ c < σ b}
    let d' := d - ∑ σ ∈ S, d σ • r σ
    have hFd : F d' = F d := by simp [d', map_sum, hrF]
    have hΦd : Φ d' = 0 := by simp [d', map_sum, hrΦ, hd]
    -- below level `m` nothing has changed, and at level `m` only avoiding terms are left
    have hlow : ∀ τ, permWeight τ ≤ m → τ ∉ S → d' τ = d τ := fun τ hτ hτS => by
      simp only [d', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_self]
      refine sum_eq_zero fun σ hσ => mul_eq_zero_of_right _ ?_
      by_contra h
      rcases hrsupp σ τ h with rfl | hlt
      · exact hτS hσ
      · have := (mem_filter.1 hσ).2.1
        omega
    have hS : ∀ τ ∈ S, d' τ = 0 := fun τ hτ => by
      simp only [d', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_eq_single τ]
      · rw [hrone τ (mem_filter.1 hτ).2.2, mul_one, sub_self]
      · intro σ hσ hne
        refine mul_eq_zero_of_right _ ?_
        by_contra h
        rcases hrsupp σ τ h with rfl | hlt
        · exact hne rfl
        · have h1 := (mem_filter.1 hσ).2.1
          have h2 := (mem_filter.1 hτ).2.1
          omega
      · exact fun h => absurd hτ h
    rw [← hFd]
    refine ih (m + 1) (by omega) d' hΦd fun σ hσ => ?_
    by_contra! hlt
    have hle : permWeight σ ≤ m := by omega
    have hσS : σ ∉ S := fun h => hσ (hS σ h)
    have hσm : permWeight σ = m := le_antisymm hle (hsupp σ (hlow σ hle hσS ▸ hσ))
    obtain ⟨x, hx⟩ := exists_leading_of_avoids (σ := σ) fun h =>
      hσS (mem_filter.2 ⟨mem_univ σ, hσm, h⟩)
    have hentry := congrFun (congrFun ((hΦ d').symm.trans hΦd) (x ∘ σ)) x
    simp only [Matrix.sum_apply, Matrix.smul_apply, permMatrix_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Matrix.zero_apply] at hentry
    rw [sum_eq_single σ] at hentry
    · exact hσ (by simpa using hentry)
    · intro τ _ hne
      refine ite_eq_right_iff.2 fun e => ?_
      have hτ : permWeight τ < m := hσm ▸ hx τ e.symm hne
      rw [hlow τ hτ.le fun hτS => hτ.ne (mem_filter.1 hτS).2.1]
      exact not_not.1 fun h => hτ.not_ge (hsupp τ h)
    · simp

/-- A family indexed by permutations with the alternating relations on three tensor factors
extends to a linear map on the span of the permutation matrices. -/
theorem exists_linearMap_permMatrix {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Equiv.Perm (Fin n) → M)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (a b c : Fin n), a ≠ b → b ≠ c → a ≠ c →
      f σ - f (σ * Equiv.swap a b) - f (σ * Equiv.swap a c) - f (σ * Equiv.swap b c) +
          f (σ * (Equiv.swap a b * Equiv.swap b c)) +
        f (σ * (Equiv.swap b c * Equiv.swap a b)) = 0) :
    ∃ L : permSpan n →ₗ[ℂ] M, ∀ σ, L ⟨permMatrix σ, permMatrix_mem_permSpan σ⟩ = f σ := by
  classical
  let Φ : (Perm (Fin n) → ℂ) →ₗ[ℂ] permSpan n :=
    (Fintype.linearCombination ℂ permMatrix).codRestrict _ fun d => by
      rw [Fintype.linearCombination_apply]
      exact sum_mem fun σ _ => Submodule.smul_mem _ _ (permMatrix_mem_permSpan σ)
  have hsurj : LinearMap.range Φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun u => ?_
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 u.2
    exact ⟨d, Subtype.ext ((Fintype.linearCombination_apply ℂ _ d).trans hd)⟩
  obtain ⟨s, hs⟩ := Φ.exists_rightInverse_of_surjective hsurj
  let F := Fintype.linearCombination ℂ f
  have hker : ∀ d, Φ d = 0 → F d = 0 := fun d hd => by
    rw [Fintype.linearCombination_apply]
    exact sum_smul_eq_zero_of_alternating f hf d
      ((Fintype.linearCombination_apply ℂ _ d).symm.trans (congrArg Subtype.val hd))
  refine ⟨F.comp s, fun σ => ?_⟩
  set u : permSpan n := ⟨permMatrix σ, permMatrix_mem_permSpan σ⟩
  have hu : Φ (s u - Pi.single σ 1) = 0 := by
    rw [map_sub, show Φ (s u) = u from DFunLike.congr_fun hs u, sub_eq_zero]
    refine Subtype.ext ?_
    simp [u, Φ, Fintype.linearCombination_apply_single]
  have := hker _ hu
  rw [map_sub, sub_eq_zero, Fintype.linearCombination_apply_single, one_smul] at this
  exact this

end Canon.CharacterVariety.GroupSkein
