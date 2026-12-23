import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Deciding whether a permutation of a small type is one cycle

A permutation `ψ` of a type with `n` elements has all points on one cycle exactly when the first
`n - 1` iterates of a point do not return to it. When the points are numbered, so that `ψ` is
given by a function `f` on numbers, this is the Boolean test `CycleCheck.oneCycle n f`, which the
kernel can evaluate. Sums over the functions `Fin m → Bool` are sums over the numbers below
`2 ^ m`, read in binary.

* `Equiv.Perm.forall_sameCycle_iff_forall_pow_apply_ne`
* `CycleCheck.forall_sameCycle_iff_oneCycle`
* `CycleCheck.sum_bool_fun_eq_sum_range`
* `CycleCheck.map_perm_of_pinned`
-/

namespace Equiv.Perm

variable {T : Type*}

/-- All points of a type with `n` elements lie on one cycle of `ψ` if and only if the iterates
`ψ ^ k` of `ψ` with `0 < k < n` move a given point. -/
theorem forall_sameCycle_iff_forall_pow_apply_ne [Fintype T] (ψ : Perm T) (x₀ : T) :
    (∀ x y, ψ.SameCycle x y) ↔
      ∀ k : ℕ, 0 < k → k < Fintype.card T → (ψ ^ k) x₀ ≠ x₀ := by
  constructor
  · intro h k hk0 hkn hk
    have hsurj : Function.Surjective fun j : Fin k => (ψ ^ (j : ℕ)) x₀ := by
      intro y
      obtain ⟨i, -, hi⟩ := (h x₀ y).exists_pow_eq'
      have hq : ∀ q : ℕ, (ψ ^ (k * q)) x₀ = x₀ := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hk, ih]
      refine ⟨⟨i % k, Nat.mod_lt i hk0⟩, ?_⟩
      change (ψ ^ (i % k)) x₀ = y
      rw [← hi]
      conv_rhs => rw [← Nat.mod_add_div i k, pow_add, Perm.mul_apply, hq]
    have := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_fin] at this
    omega
  · intro h
    have hinj : Function.Injective fun j : Fin (Fintype.card T) => (ψ ^ (j : ℕ)) x₀ := by
      have key : ∀ i j : ℕ, i < j → j < Fintype.card T → (ψ ^ i) x₀ ≠ (ψ ^ j) x₀ := by
        intro i j hij hj heq
        refine h (j - i) (by omega) (by omega) ?_
        apply (ψ ^ i).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, ← heq]
      intro a b hab
      rcases lt_trichotomy (a : ℕ) b with hlt | heq | hgt
      · exact absurd hab (key a b hlt b.2)
      · exact Fin.ext heq
      · exact absurd hab.symm (key b a hgt a.2)
    have hsurj : Function.Surjective fun j : Fin (Fintype.card T) => (ψ ^ (j : ℕ)) x₀ :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩).2
    have hx : ∀ y, ψ.SameCycle x₀ y := fun y => by
      obtain ⟨j, hj⟩ := hsurj y
      exact ⟨(j : ℕ), by rw [zpow_natCast]; exact hj⟩
    intro x y
    exact (hx x).symm.trans (hx y)

end Equiv.Perm

namespace CycleCheck

/-- `avoid f c k x`: the `k` points `x`, `f x`, `f (f x)`, … are all different from `c`. -/
def avoid (f : ℕ → ℕ) (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => x != c && avoid f c k (f x)

/-- The search returns `true` exactly when none of the first `k` iterates of `f` at `x` is
`c`. -/
theorem avoid_eq_true_iff (f : ℕ → ℕ) (c k x : ℕ) :
    avoid f c k x = true ↔ ∀ j < k, f^[j] x ≠ c := by
  induction k generalizing x with
  | zero => simp [avoid]
  | succ k ih =>
    rw [avoid, Bool.and_eq_true, ih, bne_iff_ne]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · exact h0
      · rw [Function.iterate_succ_apply]
        exact h j (by omega)
    · intro h
      refine ⟨h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this

/-- The test that the function `f` on numbers, read as a permutation of the numbers below `n`,
has all of them on one cycle: the iterates `f 0`, `f (f 0)`, … of `0` return to `0` after `n`
steps and not before. -/
def oneCycle (n : ℕ) (f : ℕ → ℕ) : Bool :=
  avoid f 0 (n - 1) (f 0)

variable {T : Type*}

/-- If the points of `T` are numbered by `code` and `ψ` acts on the numbers as `f`, all points
lie on one cycle of `ψ` if and only if the test `oneCycle` succeeds. -/
theorem forall_sameCycle_iff_oneCycle [Fintype T] (ψ : Equiv.Perm T) (code : T → ℕ)
    (hcode : Function.Injective code) (f : ℕ → ℕ) (hf : ∀ x, code (ψ x) = f (code x)) (x₀ : T)
    (hx₀ : code x₀ = 0) :
    (∀ x y, ψ.SameCycle x y) ↔ oneCycle (Fintype.card T) f = true := by
  have hpow : ∀ k : ℕ, code ((ψ ^ k) x₀) = f^[k] 0 := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih, Function.iterate_succ_apply']
  rw [ψ.forall_sameCycle_iff_forall_pow_apply_ne x₀, oneCycle, avoid_eq_true_iff]
  constructor
  · intro h j hj hj0
    refine h (j + 1) (by omega) (by omega) (hcode ?_)
    rw [hpow, hx₀, Function.iterate_succ_apply, hj0]
  · intro h k hk0 hkn hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    refine h j (by omega) ?_
    rw [← Function.iterate_succ_apply, ← hpow, hk, hx₀]

/-- A sum over the functions `Fin m → Bool` is the sum over the numbers below `2 ^ m`, each read
as the function that sends `u` to its binary digit of index `u`. -/
theorem sum_bool_fun_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ)
    (G : (Fin m → Bool) → M) :
    ∑ t, G t = ∑ c ∈ Finset.range (2 ^ m), G fun u : Fin m => c.testBit (u : ℕ) := by
  let E : Fin (2 ^ m) ≃ (Fin m → Bool) :=
    finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)
  have hE : ∀ c : Fin (2 ^ m), E c = fun u : Fin m => (c : ℕ).testBit (u : ℕ) := by
    intro c
    funext u
    change finTwoEquiv ⟨(c : ℕ) / 2 ^ (u : ℕ) % 2, _⟩ = _
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one ((c : ℕ) / 2 ^ (u : ℕ)) with h | h
    · simp [h, finTwoEquiv]
    · simp [h, finTwoEquiv]
  rw [← Equiv.sum_comp E G, ← Fin.sum_univ_eq_sum_range (fun c => G fun u : Fin m => c.testBit (u : ℕ))]
  exact Finset.sum_congr rfl fun c _ => by rw [hE]

/-- The values, in a numbering, of a permutation `R` at the points where it is not prescribed
are a rearrangement of the numbers of the points that are not prescribed values. -/
theorem map_perm_of_pinned [DecidableEq T] (code : T → ℕ) (hcode : Function.Injective code)
    (R : Equiv.Perm T) (pins : List (T × T)) (hpin : ∀ p ∈ pins, R p.1 = p.2) (srcs : List T)
    (tgts : List ℕ) (hnd : srcs.Nodup) (hdisj : ∀ s ∈ srcs, ∀ p ∈ pins, s ≠ p.1)
    (hcover : ∀ y : T, (∀ p ∈ pins, y ≠ p.2) → code y ∈ tgts)
    (hlen : tgts.length ≤ srcs.length) :
    (srcs.map fun s => code (R s)).Perm tgts := by
  refine List.Subperm.perm_of_length_le (List.subperm_of_subset ?_ ?_) (by simpa using hlen)
  · exact hnd.map (hcode.comp R.injective)
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    refine hcover _ fun p hp h => hdisj s hs p hp (R.injective ?_)
    rw [h, hpin p hp]

end CycleCheck
