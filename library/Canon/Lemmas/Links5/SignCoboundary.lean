/-
Signs for the action of a free abelian group are coboundaries on the doubles.
-/
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ratios of signs under a free abelian group

The group `ℤ^ι` acts on a set `X`, and `η m x y` is the ratio of the signs by which `m` changes
something at `x` and at `y`.  The signs themselves form a central extension of `ℤ^ι`, in which the
squares commute with everything.  So the signs of the doubles can be chosen multiplicatively, and
for a free action they are a coboundary.

## Main results

* `Links5.exists_sign_of_double`: the statement.
-/

open Equiv

namespace Links5

variable {ι X : Type*} [AddAction (ι → ℤ) X]

/-- The permutation `p` of the double cover `X × ℤˣ` lifts the action of `m`, with the signs `η` as
the ratios of its signs at two points. -/
def IsSignLift (η : (ι → ℤ) → X → X → ℤˣ) (m : ι → ℤ) (p : Perm (X × ℤˣ)) : Prop :=
  ∃ u : X → ℤˣ, (∀ x ε, p (x, ε) = (m +ᵥ x, u x * ε)) ∧ ∀ x y, η m x y = u x * u y

variable {η : (ι → ℤ) → X → X → ℤˣ} {m n : ι → ℤ} {p q : Perm (X × ℤˣ)}

/-- Lifts are composed. -/
theorem IsSignLift.mul (h₂ : ∀ m n x y, η (m + n) x y = η n (m +ᵥ x) (m +ᵥ y) * η m x y)
    (hq : IsSignLift η n q) (hp : IsSignLift η m p) : IsSignLift η (m + n) (q * p) := by
  obtain ⟨u, hu, hu'⟩ := hp
  obtain ⟨v, hv, hv'⟩ := hq
  refine ⟨fun x => v (m +ᵥ x) * u x, fun x ε => ?_, fun x y => ?_⟩
  · rw [Perm.mul_apply, hu, hv, vadd_vadd, add_comm n, mul_assoc]
  · rw [h₂, hv', hu', mul_mul_mul_comm]

/-- Lifts are inverted. -/
theorem IsSignLift.inv (h₂ : ∀ m n x y, η (m + n) x y = η n (m +ᵥ x) (m +ᵥ y) * η m x y)
    (h₀ : ∀ x y, η 0 x y = 1) (hp : IsSignLift η m p) : IsSignLift η (-m) p⁻¹ := by
  obtain ⟨u, hu, hu'⟩ := hp
  refine ⟨fun x => u (-m +ᵥ x), fun x ε => ?_, fun x y => ?_⟩
  · rw [Perm.inv_eq_iff_eq, hu, vadd_neg_vadd, ← mul_assoc, Int.units_mul_self, one_mul]
  · have h := h₂ (-m) m x y
    rw [neg_add_cancel, h₀, hu'] at h
    rw [← Int.units_inv_eq_self (_ * _), eq_inv_iff_mul_eq_one, mul_comm, ← h]

/-- The square of a lift commutes with all lifts. -/
theorem IsSignLift.commute (h₂ : ∀ m n x y, η (m + n) x y = η n (m +ᵥ x) (m +ᵥ y) * η m x y)
    (hp : IsSignLift η m p) (hq : IsSignLift η n q) : Commute (p ^ 2) q := by
  obtain ⟨u, hu, hu'⟩ := hp
  obtain ⟨v, hv, hv'⟩ := hq
  refine Perm.ext fun ⟨x, ε⟩ => ?_
  simp only [Perm.mul_apply, pow_two, hu, hv, vadd_vadd]
  refine Prod.ext (congrArg (· +ᵥ x) (by abel)) (Units.ext ?_)
  have h : u (n +ᵥ x) * u ((m + n) +ᵥ x) * (v x * v (m +ᵥ x)) =
      v (m +ᵥ x) * v ((m + m) +ᵥ x) * (u x * u (m +ᵥ x)) := by
    rw [add_comm m n, ← vadd_vadd n m, ← vadd_vadd m m, ← hu', ← hv', ← hv', ← hu', ← h₂, ← h₂,
      add_comm]
  have h' := congrArg Units.val h
  have hc := congrArg Units.val (Int.units_mul_self (v (m +ᵥ x)))
  push_cast at h' hc ⊢
  linear_combination (v (m +ᵥ x) : ℤ) * ε * h' - (u (n +ᵥ x) * u ((m + n) +ᵥ x) * v x -
    v ((m + m) +ᵥ x) * u x * u (m +ᵥ x) : ℤ) * ε * hc

/-- **Signs on the doubles are a coboundary.**  The signs `η` are multiplicative in pairs of points
and in the group, which acts freely, as the equivariant map `N` to it shows. -/
theorem exists_sign_of_double [Finite ι] (N : X → ι → ℤ) (hN : ∀ m x, N (m +ᵥ x) = m + N x)
    (h₁ : ∀ m x y z, η m x z = η m x y * η m y z)
    (h₂ : ∀ m n x y, η (m + n) x y = η n (m +ᵥ x) (m +ᵥ y) * η m x y) :
    ∃ τ : X → ℤˣ, ∀ m x y,
      τ ((m + m) +ᵥ x) * τ ((m + m) +ᵥ y) = η (m + m) x y * (τ x * τ y) := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty X with hX | ⟨⟨o⟩⟩
  · exact ⟨fun _ => 1, fun _ x => hX.elim x⟩
  have hself : ∀ m x, η m x x = 1 := fun m x => by
    have := h₁ m x x x
    rwa [left_eq_mul] at this
  have hsymm : ∀ m x y, η m x y = η m y x := fun m x y => by
    have := h₁ m x y x
    rwa [hself, eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at this
  have h₀ : ∀ x y, η 0 x y = 1 := fun x y => by
    have := h₂ 0 0 x y
    rwa [add_zero, zero_vadd, zero_vadd, left_eq_mul] at this
  have hlift : ∀ m : ι → ℤ, ∃ p, IsSignLift η m p := fun m => by
    refine ⟨⟨fun z => (m +ᵥ z.1, η m o z.1 * z.2), fun z => (-m +ᵥ z.1, η m o (-m +ᵥ z.1) * z.2),
      fun z => ?_, fun z => ?_⟩, fun x => η m o x, fun _ _ => rfl, fun x y => ?_⟩
    · simp [← mul_assoc]
    · simp [← mul_assoc]
    · rw [h₁ m x o y, hsymm m x o]
  choose t ht using fun i : ι => hlift (Pi.single i 1)
  let Φ : (ι → Multiplicative ℤ) →* Perm (X × ℤˣ) :=
    MonoidHom.noncommPiCoprod (fun i => zpowersHom _ (t i ^ 2)) fun i j _ a b => by
      simp only [zpowersHom_apply]
      exact (((ht i).commute h₂ (ht j)).pow_right 2).zpow_zpow _ _
  let H : Subgroup (ι → Multiplicative ℤ) :=
    { carrier := {a | IsSignLift η (fun i => (a i).toAdd + (a i).toAdd) (Φ a)}
      mul_mem' := fun {a b} ha hb => by
        have := IsSignLift.mul h₂ ha hb
        show IsSignLift η _ (Φ _)
        rw [map_mul]
        convert this using 1
        funext i
        simp only [Pi.mul_apply, toAdd_mul, Pi.add_apply]
        ring
      one_mem' := by
        have e : (fun i => ((1 : ι → Multiplicative ℤ) i).toAdd +
            ((1 : ι → Multiplicative ℤ) i).toAdd) = 0 := funext fun i => by simp
        show IsSignLift η _ (Φ _)
        rw [map_one, e]
        exact ⟨fun _ => 1, fun x ε => by rw [one_mul, zero_vadd]; rfl,
          fun x y => by rw [h₀, one_mul]⟩
      inv_mem' := fun {a} ha => by
        have := IsSignLift.inv h₂ h₀ ha
        show IsSignLift η _ (Φ _)
        rw [map_inv]
        convert this using 1
        funext i
        simp only [Pi.inv_apply, toAdd_inv, Pi.neg_apply]
        ring }
  have hH : ∀ a, a ∈ H := fun a => Subgroup.pi_mem_of_mulSingle_mem a fun i => by
    have h1 : Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ)) ∈ H := by
      show IsSignLift η _ (Φ _)
      rw [show Φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) = t i * t i by
        simp [Φ, MonoidHom.noncommPiCoprod_mulSingle, pow_two]]
      convert (ht i).mul h₂ (ht i) using 1
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    have := H.zpow_mem h1 (a i).toAdd
    rwa [← Pi.mulSingle_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at this
  let n : X → ι → ℤ := fun x i => N x i / 2
  let z : X → X := fun x => -(n x + n x) +ᵥ x
  let c : (ι → ℤ) → ι → Multiplicative ℤ := fun m i => Multiplicative.ofAdd (m i)
  refine ⟨fun x => (Φ (c (n x)) (z x, 1)).2, fun m x y => ?_⟩
  have hΦ : ∀ x, Φ (c (n x)) (z x, 1) = (x, (Φ (c (n x)) (z x, 1)).2) := fun x => by
    obtain ⟨u, hu, -⟩ := hH (c (n x))
    rw [hu]
    exact Prod.ext (vadd_neg_vadd _ _) rfl
  obtain ⟨u, hu, hu'⟩ := hH (c m)
  have hm : ∀ x, (Φ (c (n ((m + m) +ᵥ x))) (z ((m + m) +ᵥ x), 1)).2 =
      u x * (Φ (c (n x)) (z x, 1)).2 := fun x => by
    have e : n ((m + m) +ᵥ x) = m + n x := funext fun i => by
      simp only [n, hN, Pi.add_apply]
      omega
    have e' : z ((m + m) +ᵥ x) = z x := by
      simp only [z, e, vadd_vadd]
      congr 1
      abel
    rw [e, e', show c (m + n x) = c m * c (n x) from funext fun i => ofAdd_add _ _, map_mul,
      Perm.mul_apply, hΦ, hu]
  simp only [hm]
  rw [show η (m + m) x y = u x * u y from hu' x y, mul_mul_mul_comm]

end Links5
