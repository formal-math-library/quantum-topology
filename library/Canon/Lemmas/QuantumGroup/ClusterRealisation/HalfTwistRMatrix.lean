import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistConj
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistExchange
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistMonomial
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRTwistOrder

/-!
# The R-matrix as the half twist, on the images of the generators

The flip of the image of the quasi R-matrix is the product of the quantum dilogarithms of the
arguments of the half twist, and the flip of the Cartan shift is its final tropical seed; so the
birational map of the half twist is `P ∘ Ad_R`.

## Main result

* `exists_halfTwist_algEquiv`: the automorphism of the skew field and its properties.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein QuasiRFactorisation

variable {n : ℕ} {k : Type*} [Field k] {v : kˣ}

/-- The exponents of the pairs along the half twist have positive degree. -/
theorem totalDegree_halfTwistPairs_pos {c : DiscVertex n ⊕ DiscVertex n → ℤ}
    (hc : c ∈ halfTwistPairs n) : 0 < totalDegree n c := by
  rw [halfTwistPairs_eq_map] at hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  obtain ⟨h, h'⟩ := mem_twistPairs.1 ht
  show 0 < ∑ x, Sum.elim (pathExponent true t.1.1 t.1.2) (pathExponent false t.1.1.rev t.2) x
  simp [Fintype.sum_sum_type, sum_pathExponent true t.1.1 (j := t.1.2) (by omega),
    sum_pathExponent false t.1.1.rev (j := t.2) (by omega)]
  omega

/-- The birational map of the half twist is the flip of the conjugation by the R-matrix, given
that the arguments of its mutations are the pairs of partial products of a common node. -/
theorem exists_halfTwist_algEquiv
    (hn : 1 ≤ n) (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    {σ : Equiv.Perm (TwiceVertex n)} (hσ : IsHalfTwistPermutation n σ)
    (hargs : (GreenRun.args (-quiverForm (twiceMatrix n)) (unitSeed n)
        (halfTwistMutations n)).map (exponentPullback n) = halfTwistPairs n) :
    ∃ Φ : TwiceField k v n ≃ₐ[k] TwiceField k v n,
      (∀ a, Φ (twiceCoordinate v a) =
        coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k)) (twiceExchange n)
          (twiceCoordinate v) (halfTwistMutations n) (σ a)) ∧
      (∀ x : TwiceTorus k v n, ∃ A B : TwiceTorus k v n, A ≠ 0 ∧
        TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B) ∧
      (∀ x : TwiceTorus k v n, ∃ y : Completion k v n, (∀ d, y.coeff d ∈ (inclusion v n).range) ∧
        flipCompletion v (quasiRMatrix (n := n) v * toCompletion v (adCartan v (inclusion v n x))) =
          y * flipCompletion v (quasiRMatrix (n := n) v)) ∧
      ∀ x A B : TwiceTorus k v n,
        TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B →
        toCompletion v (inclusion v n A) *
            flipCompletion v (quasiRMatrix (n := n) v *
              toCompletion v (adCartan v (inclusion v n x))) =
          toCompletion v (inclusion v n B) *
            flipCompletion v (quasiRMatrix (n := n) v) := by
  have hpos : ∀ c ∈ GreenRun.args (-quiverForm (twiceMatrix n)) (fun i => Pi.single i 1)
      (halfTwistMutations n), 0 < twiceDegree n c := fun c hc =>
    totalDegree_halfTwistPairs_pos (hargs ▸ List.mem_map_of_mem hc)
  have hq := isGeneric_sq hv
  obtain ⟨Φ, hΦ, hcompl, hrel⟩ := exists_algEquiv_adCartan form_doubleMatrix_swap hv (halfTwistMutations n)
    (fun w hw i => twiceExchange_integral (not_isFrozen_of_mem_halfTwistMutations w hw) i) hpos σ
    (mutatedExchange_halfTwist hn hσ) (quasiRMatrix (n := n) v)
    (by
      rw [flipCompletion_quasiRMatrix_image_eq_halfTwist hq]
      refine congrArg List.prod ((List.map_congr_left fun c hc =>
        dilogSeries_toCompletion_e hq (totalDegree_halfTwistPairs_pos hc)).trans ?_)
      rw [← hargs]
      rfl)
    (swapExponent_cartanShift_pullback _ fun a => by
      rw [swapExponent_cartanShift_unit hn hσ a, ← seedAfter_halfTwistMutations]
      rfl)
  refine ⟨Φ, hΦ, fun x => ?_, hcompl, hrel⟩
  obtain ⟨P, Q, hQ, h⟩ :=
    QuantumTorus.FractionField.exists_eq_inv_mul (Φ (TwiceTorus.toField v n x))
  have hne : QuantumTorus.toFractionField v _ Q ≠ 0 := fun h0 =>
    hQ ((map_eq_zero_iff _ QuantumTorus.toFractionField_injective).1 h0)
  exact ⟨Q, P, hQ, by rw [h]; exact mul_inv_cancel_left₀ hne _⟩

end QuantumGroup.ClusterRealisation
