import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith

/-!
# Counting cycles through an equivariant embedding

Let `f` be a permutation of a finite type `X` and `g` a permutation of `Y`, and let `ι : Y → X` be
an injective map with `f ∘ ι = ι ∘ g`.  The cycles of `f` that meet the image of `ι` then
correspond to the cycles of `g`.  If moreover `f ^ k` fixes every point outside the image, the
remaining cycles have at most `k` elements each, which bounds the number of cycles of `f` from
below:

* `Equiv.Perm.sameCycle_iff_of_embedding`: two points of `Y` lie on one cycle of `g` exactly when
  their images lie on one cycle of `f`;
* `Equiv.Perm.card_add_mul_card_cycles_le`: `|X| + k · #cycles g ≤ |Y| + k · #cycles f`.
-/

namespace Equiv.Perm

variable {X Y : Type*}

/-- An equivariant map intertwines all powers. -/
theorem zpow_apply_of_equivariant {f : Perm X} {g : Perm Y} {ι : Y → X}
    (hι : ∀ y, f (ι y) = ι (g y)) (k : ℤ) (y : Y) : (f ^ k) (ι y) = ι ((g ^ k) y) := by
  induction k using Int.induction_on generalizing y with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, mul_apply, mul_apply, hι, ih]
  | pred k ih =>
    have hinv : f⁻¹ (ι y) = ι (g⁻¹ y) := by
      rw [inv_eq_iff_eq, hι]
      simp
    rw [zpow_sub_one, zpow_sub_one, mul_apply, mul_apply, hinv, ih]

/-- Along an injective equivariant map, lying on one cycle can be tested in the image. -/
theorem sameCycle_iff_of_embedding {f : Perm X} {g : Perm Y} {ι : Y → X}
    (hι : ∀ y, f (ι y) = ι (g y)) (hinj : Function.Injective ι) (y y' : Y) :
    f.SameCycle (ι y) (ι y') ↔ g.SameCycle y y' := by
  constructor
  · rintro ⟨k, hk⟩
    rw [zpow_apply_of_equivariant hι] at hk
    exact ⟨k, hinj hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_apply_of_equivariant hι, hk]⟩

/-- **Cycles outside an invariant part.** Let `ι : Y → X` be injective and equivariant for the
permutations `g` of `Y` and `f` of the finite type `X`, and suppose `f ^ k` fixes every point
outside the image of `ι`.  Then `|X| + k · #cycles g ≤ |Y| + k · #cycles f`: the cycles of `f`
off the image have at most `k` elements each. -/
theorem card_add_mul_card_cycles_le [Finite X] (f : Perm X) (g : Perm Y) (ι : Y → X)
    (hι : ∀ y, f (ι y) = ι (g y)) (hinj : Function.Injective ι) (k : ℕ) (hk0 : 0 < k)
    (hk : ∀ x, x ∉ Set.range ι → (f ^ k) x = x) :
    Nat.card X + k * Nat.card (Quotient (SameCycle.setoid g)) ≤
      Nat.card Y + k * Nat.card (Quotient (SameCycle.setoid f)) := by
  classical
  have : Finite Y := Finite.of_injective ι hinj
  -- the cycles of `g` inside the cycles of `f`
  let J : Quotient (SameCycle.setoid g) → Quotient (SameCycle.setoid f) :=
    Quotient.map ι fun y y' hyy' => (sameCycle_iff_of_embedding hι hinj y y').mpr hyy'
  have hJ : Function.Injective J := by
    intro q q'
    induction q using Quotient.inductionOn with
    | _ y =>
    induction q' using Quotient.inductionOn with
    | _ y' =>
    intro e
    exact Quotient.sound ((sameCycle_iff_of_embedding hι hinj y y').mp (Quotient.exact e))
  -- a point on the cycle of a point of the image lies in the image
  have hmem : ∀ (y : Y) (x : X), f.SameCycle (ι y) x → x ∈ Set.range ι := by
    rintro y x ⟨n, rfl⟩
    exact ⟨(g ^ n) y, (zpow_apply_of_equivariant hι n y).symm⟩
  -- every point is in the image or among the first `k` points of a cycle off the image
  let G : Y ⊕ (↥(Set.range J)ᶜ × Fin k) → X := fun p =>
    match p with
    | Sum.inl y => ι y
    | Sum.inr (q, j) => (f ^ (j : ℕ)) (Quotient.out q.1)
  have hG : Function.Surjective G := by
    intro x
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨Sum.inl y, rfl⟩
    · have hq : (Quotient.mk (SameCycle.setoid f) x) ∈ (Set.range J)ᶜ := by
        rintro ⟨q', hq'⟩
        induction q' using Quotient.inductionOn with
        | _ y => exact hx (hmem y x (Quotient.exact hq'))
      have hrep : f.SameCycle (Quotient.out (Quotient.mk (SameCycle.setoid f) x)) x :=
        Quotient.mk_out (s := SameCycle.setoid f) x
      have hrep' : Quotient.out (Quotient.mk (SameCycle.setoid f) x) ∉ Set.range ι := by
        rintro ⟨y, hy⟩
        rw [← hy] at hrep
        exact hx (hmem y x hrep)
      obtain ⟨n, hn⟩ := hrep.exists_nat_pow_eq
      have hfix : ((f ^ k) ^ (n / k)) (Quotient.out (Quotient.mk (SameCycle.setoid f) x)) =
          Quotient.out (Quotient.mk (SameCycle.setoid f) x) :=
        pow_apply_eq_self_of_apply_eq_self (hk _ hrep') _
      refine ⟨Sum.inr (⟨_, hq⟩, ⟨n % k, Nat.mod_lt n hk0⟩), ?_⟩
      show (f ^ (n % k)) (Quotient.out (Quotient.mk (SameCycle.setoid f) x)) = x
      have e : (f ^ n) (Quotient.out (Quotient.mk (SameCycle.setoid f) x)) =
          (f ^ (n % k)) (Quotient.out (Quotient.mk (SameCycle.setoid f) x)) := by
        conv_lhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, mul_apply, hfix]
      rw [← e, hn]
  have h1 := Nat.card_le_card_of_surjective G hG
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at h1
  have h2 : Nat.card (Quotient (SameCycle.setoid f)) =
      Nat.card (Set.range J) + Nat.card ↥(Set.range J)ᶜ := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl (Set.range J)).symm
  have h3 : Nat.card (Set.range J) = Nat.card (Quotient (SameCycle.setoid g)) :=
    (Nat.card_congr (Equiv.ofInjective J hJ)).symm
  rw [h2, h3]
  nlinarith

end Equiv.Perm
