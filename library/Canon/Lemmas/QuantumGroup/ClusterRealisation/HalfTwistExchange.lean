import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateRun
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistMutable
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistParity
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistSeed

/-!
# The half twist is an isomorphism of the quiver with the mutated one

## Main result

* `mutatedExchange_halfTwist`: the permutation of the half twist carries the exchange matrix to
  that of the mutated seed.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

variable {n : ℕ}

/-- A relabelled triangle has the relabelled quiver. -/
theorem triangleQuiver_perm (σ : Equiv.Perm (TwiceVertex n))
    {T S : TriangleVertex (n + 1) → TwiceVertex n} (h : ∀ p, σ (T p) = S p)
    (a b : TwiceVertex n) : triangleQuiver S (σ a) (σ b) = triangleQuiver T a b := by
  simp only [triangleQuiver, amalgamate, Matrix.of_apply, Finset.sum_filter, ← h,
    σ.apply_eq_iff_eq]

/-- **The half twist carries the quiver to the mutated one.** -/
theorem mutatedExchange_halfTwist (hn : 1 ≤ n) {σ : Equiv.Perm (TwiceVertex n)}
    (hσ : IsHalfTwistPermutation n σ) (a b : TwiceVertex n) :
    mutatedExchange (twiceExchange n) (halfTwistMutations n) (σ a) (σ b) =
      twiceExchange n a b := by
  have hω : ∀ x y, quiverForm (twiceMatrix n) y x = -quiverForm (twiceMatrix n) x y :=
    fun x y => quiverForm_twiceMatrix_skew y x
  have hC : ∀ i j, (quiverForm (twiceMatrix n) (unitSeed n i) (unitSeed n j) : ℚ) =
      2 * twiceExchange n j i := by
    intro i j
    rw [show quiverForm (twiceMatrix n) = TorusModel.form (twiceMatrix n) from rfl,
      unitSeed, unitSeed, TorusModel.form_single, twiceExchange]
    ring
  have h := QuasiRFactorisation.form_greenRun hω (halfTwistMutations n)
    (fun w hw i => twiceExchange_integral (not_isFrozen_of_mem_halfTwistMutations w hw) i)
    hC (σ b) (σ a)
  rw [seedAfter_halfTwistMutations, form_stageFour hn] at h
  simp only [Matrix.add_apply, triangleQuiver_perm σ (hσ _)] at h
  rw [← Matrix.add_apply, ← Matrix.add_apply, ← Matrix.add_apply, ← twiceMatrix_eq_sum] at h
  rw [twiceExchange, h]
  ring

end QuantumGroup.ClusterRealisation
