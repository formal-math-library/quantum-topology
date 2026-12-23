/-
Powers of quasi-commuting operators that form a regular sequence in every order.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Basic

/-!
# Quasi-commuting operators with regular powers

If the `ℓ`-th powers of quasi-commuting operators `W` form a regular sequence in every order, so do
the operators `W` together with the remaining powers.

* `ShortProofs.QuiverFinite.RegularPowers.mem_of_pow_apply_mem`: `W_c ^ ℓ` is injective modulo the
  images of `W_a`, `a ∈ A`, and of `W_b ^ ℓ`, `b ∈ B`.
* `ShortProofs.QuiverFinite.RegularPowers.mem_image_of_sum_eq_zero`: a relation
  `∑ W_j v_j = 0` puts every `v_j` in the sum of the images of the other operators.
-/

noncomputable section

open Finset

namespace ShortProofs.QuiverFinite.RegularPowers

variable {k M ι : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  (W : ι → Module.End k M) (ℓ : ℕ)

/-- The sum of the images of `W_a`, `a ∈ A`, and of `W_b ^ ℓ`, `b ∈ B`. -/
def image (A B : Finset ι) : Submodule k M :=
  (⨆ a ∈ A, LinearMap.range (W a)) ⊔ ⨆ b ∈ B, LinearMap.range (W b ^ ℓ)

variable {W ℓ} (hW : ∀ a b, ∃ r : k, W a * W b = r • (W b * W a))
  (hC : ∀ (c : ι) (B : Finset ι), c ∉ B → ∀ x, (W c ^ ℓ) x ∈ image W ℓ ∅ B → x ∈ image W ℓ ∅ B)

include hW in
/-- Powers of quasi-commuting operators quasi-commute. -/
theorem pow_quasiCommute (a b : ι) (n m : ℕ) :
    ∃ r : k, W a ^ n * W b ^ m = r • (W b ^ m * W a ^ n) := by
  have h : ∀ x y : Module.End k M, (∃ r : k, x * y = r • (y * x)) →
      ∀ m : ℕ, ∃ r : k, x * y ^ m = r • (y ^ m * x) := fun x y hxy m => by
    obtain ⟨r, hr⟩ := hxy
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s * r, by
        rw [pow_succ, ← mul_assoc, hs, smul_mul_assoc, mul_assoc, hr, mul_smul_comm, smul_smul,
          ← mul_assoc]⟩
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := h (W a) (W b) (hW a b) m
    exact ⟨r * s, by
      rw [pow_succ', mul_assoc, hr, mul_smul_comm, ← mul_assoc, hs, smul_mul_assoc, smul_smul,
        mul_assoc]⟩

include hW in
/-- The powers map the image into itself. -/
theorem pow_apply_mem_image (c : ι) (n : ℕ) {A B : Finset ι} {x : M} (hx : x ∈ image W ℓ A B) :
    (W c ^ n) x ∈ image W ℓ A B := by
  suffices image W ℓ A B ≤ (image W ℓ A B).comap (W c ^ n) from this hx
  have key : ∀ (a : ι) (m : ℕ),
      LinearMap.range (W a ^ m) ≤ (LinearMap.range (W a ^ m)).comap (W c ^ n) := by
    rintro a m _ ⟨y, rfl⟩
    obtain ⟨r, hr⟩ := pow_quasiCommute hW c a n m
    exact ⟨r • (W c ^ n) y, by
      rw [← Module.End.mul_apply (f := W c ^ n), hr, map_smul]; rfl⟩
  refine sup_le (iSup₂_le fun a ha => ?_) (iSup₂_le fun b hb => ?_)
  · refine ((pow_one (W a)) ▸ key a 1).trans (Submodule.comap_mono ?_)
    exact (le_biSup (fun a => LinearMap.range (W a)) ha).trans le_sup_left
  · exact (key b ℓ).trans (Submodule.comap_mono
      ((le_biSup (fun b => LinearMap.range (W b ^ ℓ)) hb).trans le_sup_right))

/-- An element of the image with one more `W_a` splits off. -/
theorem exists_of_mem_insert [DecidableEq ι] {a : ι} {A B : Finset ι} {x : M}
    (hx : x ∈ image W ℓ (insert a A) B) : ∃ y, x - W a y ∈ image W ℓ A B := by
  rw [image, Finset.iSup_insert, sup_assoc, Submodule.mem_sup] at hx
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := hx
  exact ⟨y, by rwa [add_sub_cancel_left]⟩

/-- An element of the image with one more `W_b ^ ℓ` splits off. -/
theorem exists_of_mem_insert_pow [DecidableEq ι] {b : ι} {A B : Finset ι} {x : M}
    (hx : x ∈ image W ℓ A (insert b B)) : ∃ y, x - (W b ^ ℓ) y ∈ image W ℓ A B := by
  rw [image, Finset.iSup_insert, sup_left_comm, Submodule.mem_sup] at hx
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := hx
  exact ⟨y, by rwa [add_sub_cancel_left]⟩

include hW hC in
/-- **`W_c ^ ℓ` is injective modulo the images of the others.** -/
theorem mem_of_pow_apply_mem (hℓ : ℓ ≠ 0) (A B : Finset ι) (hAB : Disjoint A B) (c : ι)
    (hA : c ∉ A) (hB : c ∉ B) {x : M} (hx : (W c ^ ℓ) x ∈ image W ℓ A B) :
    x ∈ image W ℓ A B := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  induction A using Finset.induction_on generalizing B c x with
  | empty => exact hC c B hB x hx
  | insert a A ha ih =>
    obtain ⟨hAa, hcA⟩ : c ≠ a ∧ c ∉ A := by simpa using hA
    obtain ⟨haB, hAB⟩ := Finset.disjoint_insert_left.1 hAB
    have hAB' : Disjoint A (insert a B) := Finset.disjoint_insert_right.2 ⟨ha, hAB⟩
    have up : ∀ {z : M}, z ∈ image W (n + 1) A B → z ∈ image W (n + 1) A (insert a B) :=
      fun {z} hz =>
        (show image W (n + 1) A B ≤ image W (n + 1) A (insert a B) from
          sup_le_sup_left (biSup_mono fun b hb => Finset.mem_insert_of_mem hb) _) hz
    obtain ⟨y, hy⟩ := exists_of_mem_insert hx
    have h1 : (W c ^ (n + 1)) ((W a ^ n) x) ∈ image W (n + 1) A (insert a B) := by
      obtain ⟨r, hr⟩ := pow_quasiCommute hW c a (n + 1) n
      rw [← Module.End.mul_apply (f := W c ^ (n + 1)), hr, LinearMap.smul_apply,
        Module.End.mul_apply]
      refine Submodule.smul_mem _ _ ?_
      have e : (W a ^ n) ((W c ^ (n + 1)) x) =
          (W a ^ n) ((W c ^ (n + 1)) x - W a y) + (W a ^ (n + 1)) y := by
        rw [map_sub, pow_succ (W a), Module.End.mul_apply, sub_add_cancel]
      rw [e]
      refine add_mem (up (pow_apply_mem_image hW a n hy)) (Submodule.mem_sup_right ?_)
      exact le_biSup (fun b => LinearMap.range (W b ^ (n + 1))) (Finset.mem_insert_self a B)
        ⟨y, rfl⟩
    have hcB : c ∉ insert a B := by simp [hAa, hB]
    obtain ⟨z, hz⟩ := exists_of_mem_insert_pow (ih (insert a B) hAB' c hcA hcB h1)
    have h2 : (W a ^ (n + 1)) (x - W a z) ∈ image W (n + 1) A B := by
      have e : (W a ^ (n + 1)) (x - W a z) = W a ((W a ^ n) x - (W a ^ (n + 1)) z) := by
        simp only [map_sub, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
      rw [e]
      simpa using pow_apply_mem_image hW a 1 hz
    have h3 : x - W a z ∈ image W (n + 1) A B := ih B hAB a ha haB h2
    rw [← sub_add_cancel x (W a z)]
    refine add_mem ?_ (Submodule.mem_sup_left
      (le_biSup (fun b => LinearMap.range (W b)) (Finset.mem_insert_self a A) ⟨z, rfl⟩))
    exact (show image W (n + 1) A B ≤ image W (n + 1) (insert a A) B from
      sup_le_sup_right (biSup_mono fun b hb => Finset.mem_insert_of_mem hb) _) h3

include hW hC in
/-- In a relation `∑ W_j v_j = 0` every `v_j` lies in the images of the other operators. -/
theorem mem_image_of_sum_eq_zero [Fintype ι] [DecidableEq ι] (hℓ : ℓ ≠ 0) {v : ι → M}
    (h : ∑ j, W j (v j) = 0) (c : ι) : v c ∈ image W ℓ (univ.erase c) ∅ := by
  refine mem_of_pow_apply_mem hW hC hℓ _ ∅ (Finset.disjoint_empty_right _) c
    (Finset.notMem_erase c _) (Finset.notMem_empty c) ?_
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [pow_succ, Module.End.mul_apply]
  refine pow_apply_mem_image hW c n ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), add_eq_zero_iff_eq_neg] at h
  rw [h]
  exact neg_mem (Submodule.sum_mem _ fun j hj => Submodule.mem_sup_left
    (le_biSup (fun a => LinearMap.range (W a)) hj ⟨v j, rfl⟩))

end ShortProofs.QuiverFinite.RegularPowers

end
