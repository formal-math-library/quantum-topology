import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex

/-!
# The transposed complex of graded faces

Reading the boundary coefficients backwards, in degrees counted down from a bound `m`, gives
coefficients that square to zero.

## Main results

* `Canon.BasedChainComplex.IsSquareZero.transpose`
-/

noncomputable section

open Matrix Finset

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {m : ℕ}

/-- The transposed coefficients square to zero in the degrees counted down from `m`. -/
theorem IsSquareZero.transpose {R S : Type*} [CommRing R] [CommRing S] {a : σ → σ → R}
    (ha : IsSquareZero deg a) (hm : ∀ s, deg s ≤ m) (f : R →+* S) :
    IsSquareZero (fun s => m - deg s) fun r s => f (a s r) := fun r s h => by
  dsimp only at h ⊢
  have := hm r; have := hm s
  rw [← map_zero f, ← ha s r (by omega), map_sum]
  exact sum_congr (filter_congr fun t _ => by have := hm t; constructor <;> omega)
    fun t _ => by rw [map_mul, mul_comm]

end Canon.BasedChainComplex
