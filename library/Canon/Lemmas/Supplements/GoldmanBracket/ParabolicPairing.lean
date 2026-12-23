/-
The cup product of parabolic cocycles on a chain with boundary.
-/
import Canon.Lemmas.Goldman.Parabolic.RelatorChain

/-!
# The pairing of parabolic cocycles

Let `c` be a bar chain of a group with boundary `∑ⱼ [ℓ j]`.  For an invariant symmetric form on a
representation the cup product on `c` of two cocycles, with a term at each `ℓ j`, is skew on the
cocycles that are coboundaries on every `ℓ j`, and it depends on their classes only.

## Main results

* `Supplements.relativeCup`: the pairing.
* `Supplements.relativeCup_add_swap`: it is skew.
* `Supplements.relativeCup_congr_left`: it depends on the classes only.
-/

open Goldman

noncomputable section

namespace Supplements

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {π : Type} [Group π]
  {r : ℕ}

/-- A function of one group element, summed over the boundary of a chain `c` with boundary
`∑ⱼ [ℓ j]`, is its sum over the `ℓ j`. -/
theorem linearCombination_coboundary {M : Type*} [AddCommGroup M] {c : π × π →₀ ℤ}
    {ℓ : Fin r → π}
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (f : π → M) :
    Finsupp.linearCombination ℤ (fun ab : π × π => f ab.2 - f (ab.1 * ab.2) + f ab.1) c =
      ∑ j, f (ℓ j) := by
  have h := congrArg (fun z : π →₀ ℤ => Finsupp.linearCombination ℤ f z)
    ((d₂₁_trivial_apply c).symm.trans hc)
  simp only [map_sum, Finsupp.linearCombination_single, one_smul] at h
  rw [← h, Finsupp.apply_linearCombination]
  congr 2
  funext ab
  simp

/-- The cup product of two cocycles on a chain `c` with boundary `∑ⱼ [ℓ j]`, with a term at each
`ℓ j`. -/
def relativeCup (ρ : Representation k π V) (B : LinearMap.BilinForm k V) (c : π × π →₀ ℤ)
    (ℓ : Fin r → π) (ξ : Fin r → V) (u v : π → V) : k :=
  Finsupp.linearCombination ℤ (fun ab : π × π => B (u ab.1) (ρ ab.1 (v ab.2))) c +
    ∑ j, B (ξ j) (v (ℓ j))

variable {ρ : Representation k π V} {B : LinearMap.BilinForm k V} {c : π × π →₀ ℤ} {ℓ : Fin r → π}
  {ξ ξ' η : Fin r → V} {u v : π → V}

/-- The pairing is additive in the first cocycle. -/
theorem relativeCup_add_left (ξ η : Fin r → V) (u u' v : π → V) :
    relativeCup ρ B c ℓ (ξ + η) (u + u') v =
      relativeCup ρ B c ℓ ξ u v + relativeCup ρ B c ℓ η u' v := by
  simp only [relativeCup, Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib,
    Finsupp.linearCombination_apply, Finsupp.sum, smul_add]
  ring

/-- The pairing is homogeneous in the first cocycle. -/
theorem relativeCup_smul_left (t : k) (ξ : Fin r → V) (u v : π → V) :
    relativeCup ρ B c ℓ (t • ξ) (t • u) v = t * relativeCup ρ B c ℓ ξ u v := by
  simp only [relativeCup, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, Finsupp.linearCombination_apply, Finsupp.sum, mul_smul_comm]

/-- The terms at the `ℓ j` do not depend on the choice of the vectors `ξ j`. -/
theorem relativeCup_congr (hB : ∀ γ X Y, B (ρ γ X) (ρ γ Y) = B X Y)
    (hξ : ∀ j, ξ j - ρ (ℓ j) (ξ j) = ξ' j - ρ (ℓ j) (ξ' j))
    (hη : ∀ j, v (ℓ j) = η j - ρ (ℓ j) (η j)) :
    relativeCup ρ B c ℓ ξ u v = relativeCup ρ B c ℓ ξ' u v := by
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  have h1 : ρ (ℓ j) (ξ j - ξ' j) = ξ j - ξ' j := by
    rw [map_sub, eq_comm, ← sub_eq_zero, ← sub_eq_zero.2 (hξ j)]
    abel
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, hη, map_sub, ← hB (ℓ j) _ (η j), h1,
    sub_self]

/-- **The pairing is skew** on cocycles that are coboundaries on every `ℓ j`. -/
theorem relativeCup_add_swap
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ γ X Y, B (ρ γ X) (ρ γ Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X)
    (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (hv : ∀ x y, v (x * y) = v x + ρ x (v y))
    (hξ : ∀ j, u (ℓ j) = ξ j - ρ (ℓ j) (ξ j)) (hη : ∀ j, v (ℓ j) = η j - ρ (ℓ j) (η j)) :
    relativeCup ρ B c ℓ ξ u v + relativeCup ρ B c ℓ η v u = 0 := by
  have key : (fun ab : π × π => B (u ab.1) (ρ ab.1 (v ab.2)) + B (v ab.1) (ρ ab.1 (u ab.2))) =
      fun ab => (fun g => -B (u g) (v g)) ab.2 - (fun g => -B (u g) (v g)) (ab.1 * ab.2) +
        (fun g => -B (u g) (v g)) ab.1 := by
    funext ab
    simp only [hu, hv, map_add, LinearMap.add_apply, hB]
    rw [hs (v ab.1)]
    ring
  have h := linearCombination_coboundary hc fun g => -B (u g) (v g)
  rw [← key] at h
  have h1 : relativeCup ρ B c ℓ ξ u v + relativeCup ρ B c ℓ η v u =
      ∑ j, -B (u (ℓ j)) (v (ℓ j)) + ∑ j, (B (ξ j) (v (ℓ j)) + B (η j) (u (ℓ j))) := by
    rw [← h, relativeCup, relativeCup, Finset.sum_add_distrib]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_add, Finset.sum_add_distrib]
    ring
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [hξ, hη, map_sub, LinearMap.sub_apply, hB]
  rw [hs (η j) (ξ j), hs (η j)]
  ring

/-- A coboundary pairs to zero with every cocycle. -/
theorem relativeCup_coboundary
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ γ X Y, B (ρ γ X) (ρ γ Y) = B X Y) (X : V)
    (hv : ∀ x y, v (x * y) = v x + ρ x (v y)) :
    relativeCup ρ B c ℓ (fun _ => X) (fun γ => X - ρ γ X) v = 0 := by
  have key : (fun ab : π × π => B (X - ρ ab.1 X) (ρ ab.1 (v ab.2))) =
      fun ab => (fun g => -B X (v g)) ab.2 - (fun g => -B X (v g)) (ab.1 * ab.2) +
        (fun g => -B X (v g)) ab.1 := by
    funext ab
    simp only [hv, map_add, map_sub, LinearMap.sub_apply, hB]
    ring
  rw [relativeCup, key, linearCombination_coboundary hc fun g => -B X (v g),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => neg_add_cancel _

/-- **The pairing depends on the class of the first cocycle only.** -/
theorem relativeCup_congr_left
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ γ X Y, B (ρ γ X) (ρ γ Y) = B X Y) (hv : ∀ x y, v (x * y) = v x + ρ x (v y))
    {u' : π → V} (hξ : ∀ j, u (ℓ j) = ξ j - ρ (ℓ j) (ξ j))
    (hξ' : ∀ j, u' (ℓ j) = ξ' j - ρ (ℓ j) (ξ' j)) (hη : ∀ j, v (ℓ j) = η j - ρ (ℓ j) (η j))
    {X : V} (hX : ∀ γ, u' γ = u γ + (X - ρ γ X)) :
    relativeCup ρ B c ℓ ξ' u' v = relativeCup ρ B c ℓ ξ u v := by
  have h1 : u' = u + fun γ => X - ρ γ X := funext hX
  rw [relativeCup_congr (ξ' := ξ + fun _ => X) hB (fun j => ?_) hη, h1, relativeCup_add_left,
    relativeCup_coboundary hc hB X hv, add_zero]
  rw [← hξ', hX, hξ, Pi.add_apply, map_add]
  abel

end Supplements
