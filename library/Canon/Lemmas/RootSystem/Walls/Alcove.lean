/-
The Weyl alcove and its closure in the terms of the walls of the linkage relation.
-/
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights
import Canon.Lemmas.RootSystem.Walls.ClosedAlcove

/-!
# The upper wall of the Weyl alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  The Weyl alcove
`C.alcove ℓ` is the set of the dominant weights `x` with `x + ρ` strictly below one hyperplane,
its upper wall: `⟨v, θ^∨⟩ = ℓ / D` for the highest root `θ` when the lacing number `D` divides
`ℓ`, and `⟨v, φ^∨⟩ = ℓ` for the highest short root `φ` otherwise.  This file names the root
and the level of the upper wall, so that the two cases of the alcove are treated at once, and
restates the facts on the closed alcove in these terms.

* `QuantumGroup.CartanDatum.alcoveRoot`, `QuantumGroup.CartanDatum.alcoveLevel`: the root and
  the level of the upper wall, with `alcove_eq_alcoveOf`.
* `QuantumGroup.CartanDatum.IsSimple.isWallAt_alcoveRoot`: the upper wall is a wall of the
  linkage relation at `ℓ`.
* `QuantumGroup.CartanDatum.IsSimple.notSeparatedAt_of_corootPairing_le`: no wall separates a
  weight of the alcove strictly from a point of the closed alcove.
* `QuantumGroup.CartanDatum.IsSimple.mem_alcove_of_notSeparatedAt`: a regular weight that no
  wall separates from a weight of the alcove lies in the alcove.
* `QuantumGroup.CartanDatum.IsSimple.eq_alcoveRoot_of_isWallAt`: a dominant weight on the upper
  wall lies on no other wall.

The point `ρ - ϖ_j` of the closed alcove, on the wall of the simple root `α_j` only, is
`IsSimple.eq_single_of_isWallAt_neg_single`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The root bounding the Weyl alcove at `ℓ`: the highest root when the lacing number divides
`ℓ`, and the highest short root otherwise. -/
noncomputable def alcoveRoot (ℓ : ℕ) : I → ℤ :=
  if C.lacingNumber ∣ ℓ then C.highestRoot else C.highestShortRoot

/-- The level of the upper wall of the Weyl alcove at `ℓ`: the quotient of `ℓ` by the lacing
number when the lacing number divides `ℓ`, and `ℓ` otherwise. -/
noncomputable def alcoveLevel (ℓ : ℕ) : ℕ :=
  if C.lacingNumber ∣ ℓ then ℓ / C.lacingNumber else ℓ

variable {C} {ℓ : ℕ}

/-- A statement on the root and the level of the upper wall of the Weyl alcove at `ℓ` is the
statement on the highest root and `ℓ / D` when the lacing number `D` divides `ℓ`, and on the
highest short root and `ℓ` otherwise. -/
theorem alcoveRoot_alcoveLevel_iff (P : (I → ℤ) → ℕ → Prop) :
    P (C.alcoveRoot ℓ) (C.alcoveLevel ℓ) ↔
      if C.lacingNumber ∣ ℓ then P C.highestRoot (ℓ / C.lacingNumber)
      else P C.highestShortRoot ℓ := by
  rw [alcoveRoot, alcoveLevel]
  split_ifs <;> rfl

/-- The Weyl alcove at `ℓ` is the alcove below the upper wall: the set of the dominant weights
`x` with `⟨x + ρ, β^∨⟩ < m` for the root `β` and the level `m` of the upper wall. -/
theorem alcove_eq_alcoveOf : C.alcove ℓ = C.alcoveOf (C.alcoveRoot ℓ) (C.alcoveLevel ℓ) := by
  rw [alcove, alcoveRoot, alcoveLevel]
  split_ifs <;> rfl

/-- No wall separates a weight of the Weyl alcove strictly from a point of the closed alcove:
a point `v + ρ` with nonnegative coordinates that is not above the upper wall. -/
theorem IsSimple.notSeparatedAt_of_corootPairing_le (hC : C.IsSimple) {x v : I → ℤ}
    (hx : x ∈ C.alcove ℓ) (hv : ∀ i, 0 ≤ v i + 1)
    (hvw : C.corootPairing (C.alcoveRoot ℓ) (v + C.rho) ≤ C.alcoveLevel ℓ) :
    C.NotSeparatedAt ℓ x v :=
  hC.notSeparatedAt_of_mem_alcove hx hv
    ((alcoveRoot_alcoveLevel_iff fun β m => C.corootPairing β (v + C.rho) ≤ m).1 hvw)

variable [DecidableEq I]

/-- The upper wall of the Weyl alcove at `ℓ` of the Cartan datum of a simple Lie algebra is a
wall of the linkage relation at `ℓ`. -/
theorem IsSimple.isWallAt_alcoveRoot (hC : C.IsSimple) (ℓ : ℕ) :
    C.IsWallAt ℓ (C.alcoveRoot ℓ) (C.alcoveLevel ℓ) :=
  (alcoveRoot_alcoveLevel_iff fun β m => C.IsWallAt ℓ β m).2 (hC.isWallAt_upper ℓ)

/-- A regular weight that no wall separates strictly from a weight of the Weyl alcove lies in
the alcove: it is strictly above the walls `⟨v, α_i^∨⟩ = 0` of the simple roots and strictly
below the upper wall. -/
theorem IsSimple.mem_alcove_of_notSeparatedAt (hC : C.IsSimple) {z x : I → ℤ}
    (hz : z ∈ C.alcove ℓ) (hns : C.NotSeparatedAt ℓ z x) (hreg : C.IsRegularAt ℓ x) :
    x ∈ C.alcove ℓ := by
  rw [alcove_eq_alcoveOf] at hz ⊢
  obtain ⟨hfin, hind, hdom, hlt⟩ := hz
  refine ⟨hfin, hind, fun i => ?_, ?_⟩
  · have hw := C.isWallAt_single_zero ℓ i
    have h1 : 0 < C.corootPairing (Pi.single i 1) (z + C.rho) := by
      rw [corootPairing_single_left]
      exact add_pos_of_nonneg_of_pos (hdom i) zero_lt_one
    have h2 := hns.le_of_lt hw h1
    have h3 := hreg _ _ hw
    rw [corootPairing_single_left] at h2 h3
    have h4 : (x + C.rho) i = x i + 1 := rfl
    omega
  · have hw := hC.isWallAt_alcoveRoot ℓ
    exact lt_of_le_of_ne (hns.le_of_gt hw hlt) (hreg _ _ hw)

/-- A dominant weight `y` with `y + ρ` on the upper wall of the Weyl alcove at `ℓ` lies on no
other wall: every wall at `ℓ` through `y + ρ` is the upper wall. -/
theorem IsSimple.eq_alcoveRoot_of_isWallAt (hC : C.IsSimple) {y : I → ℤ} (hy : C.IsDominant y)
    (hyw : C.corootPairing (C.alcoveRoot ℓ) (y + C.rho) = C.alcoveLevel ℓ) {β : I → ℤ} {n : ℤ}
    (hw : C.IsWallAt ℓ β n) (h : C.corootPairing β (y + C.rho) = n) :
    β = C.alcoveRoot ℓ ∧ n = C.alcoveLevel ℓ :=
  (alcoveRoot_alcoveLevel_iff fun γ m => β = γ ∧ n = m).2
    (hC.eq_upper_of_isWallAt hy
      ((alcoveRoot_alcoveLevel_iff fun γ m => C.corootPairing γ (y + C.rho) = m).1 hyw) hw h)

end QuantumGroup.CartanDatum
