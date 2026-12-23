/-
The Kirby colour of `sl₂` at `ζ = -1`, on all closed braids.
-/
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.QuantumInvariant.Sl2SignLimit

/-!
# The Kirby colour of `sl₂` at `ζ = -1`

At `ζ = -1` the parameter `v = ζ ^ 2` of quantum `sl₂` is `1` and the box of the Kirby colour is
`{0, 1, 2, 3}`.  The braiding is the flip with the sign `-1` on the pairs of vectors of odd
weight (`Canon.Lemmas.QuantumInvariant.Sl2SignLimit`), so the invariants of closed braids are
products over the components: the closure of a braid word coloured by `Ω(-1)` has the invariant
`∏ (10 + 20 (-1) ^ f)`, the product over the components, `f` being the framing.

## Main results

* `WRT.Lie.mem_box_typeA_one_neg_one_iff`: the box of `sl₂` at `ζ = -1`.
* `WRT.Lie.kirbyValue_typeA_one_neg_one`: the invariant of a closed braid coloured by `Ω(-1)` is
  the product over the components of `30` for an even framing and `-10` for an odd one.
* `WRT.Lie.colouredValue_typeA_one_neg_one`: the invariant of a closed braid with arbitrary
  colours at `ζ = -1`.
-/

open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

open IsStrongKirbyLevel

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The box of the Kirby colour of `sl₂` at `ζ = -1`: the weights `0, 1, 2, 3`. -/
theorem mem_box_typeA_one_neg_one_iff (μ : Fin 1 → ℤ) :
    μ ∈ box (typeA 1) (-1) ↔ 0 ≤ μ 0 ∧ μ 0 < 4 := by
  have ho : orderOf ((-1 : ℂ) ^ 4) = 1 := by norm_num
  rw [mem_box_typeA_one_iff, ho]
  norm_num

/-- **The Kirby colour of `sl₂` at `ζ = -1`.**  In every colour module of `sl₂` at `ζ = -1`, the
invariant of the closure of a braid word with all components coloured by `Ω(-1)` is the product
over the components of `30 = 1 + 4 + 9 + 16` for a component of even framing and of
`-10 = 1 - 4 + 9 - 16` for a component of odd framing. -/
theorem kirbyValue_typeA_one_neg_one (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∏ k : ReshetikhinTuraev.Component w,
        if Even (ReshetikhinTuraev.linkingMatrix w k k) then (30 : ℂ) else -10 := by
  classical
  exact h.1.eval_neg_one_braidValue_sl2_dim_four h.2.1 w (box (typeA 1) (-1))
    mem_box_typeA_one_neg_one_iff h.2.2

/-- At the level `ζ = -1` of `sl₂` the invariant of a closed braid whose components, named by a
bijection `e`, carry colours `κ a` with Laurent polynomials as coefficients is the product over
the components `a` of the sums, over the basis, of the values of the coefficients at `X = -1`,
the basis vectors of odd colour with the sign `(-1) ^ f`, `f` being the framing of `a`. -/
theorem colouredValue_typeA_one_neg_one (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (κ : Fin m → (Fin 1 → ℤ) → RatFunc ℂ)
    (hκ : ∀ a μ, κ a μ ∈ laurentRing ℂ) :
    colouredValue (typeA 1) (-1) ρ col w₀ w e κ =
      ∏ a, ∑ b, RatFunc.eval (RingHom.id ℂ) (-1) (κ a (col b)) *
        (if Odd (col b 0) then (-1 : ℂ) ^ ReshetikhinTuraev.linkingMatrix w (e a) (e a)
          else 1) :=
  h.1.eval_neg_one_braidValue_sl2_of_bijective h.2.1 w he κ hκ

end Lie

end WRT
