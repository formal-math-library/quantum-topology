import Canon.Lemmas.SmallIndexSubfactors.Duality.Classes

/-!
# The rotation keeps the branches apart by their weights

An absorbing minimal projection `p` of `A 0 k` (one with `x * p` a multiple of `p` for every `x`,
like a simple branch) is orthogonal to every other minimal projection. So for even `k` the
rotation of a minimal projection pairs to zero with it, unless their traces agree.

## Main results

* `SmallIndexSubfactors.mul_eq_zero_of_absorbing`: the orthogonality.
* `SmallIndexSubfactors.tr_rotation_mul_eq_zero`: the pairing with the rotation.
-/

open LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- An absorbing minimal projection kills every other minimal projection. -/
theorem mul_eq_zero_of_absorbing {B : StarSubalgebra ℂ 𝔄} {p q : 𝔄}
    (hp : IsMinimalProjection B p) (hq : IsMinimalProjection B q)
    (hc : ∀ x ∈ B, ∃ c : ℂ, x * p = c • p) (hne : q ≠ p) : q * p = 0 := by
  obtain ⟨a, ha⟩ := hc q hq.1
  have hstar : p * q = star a • p := by
    have := congrArg star ha
    rwa [star_mul, star_smul, hp.2.1.isSelfAdjoint.star_eq, hq.2.1.isSelfAdjoint.star_eq] at this
  have hinj : ∀ {u v : ℂ}, u • p = v • p → u = v := fun h => smul_left_injective ℂ hp.2.2.1 h
  have hreal : star a = a := hinj <| by
    calc star a • p = p * q * p := by rw [hstar, smul_mul_assoc, hp.2.1.isIdempotentElem.eq]
      _ = a • p := by rw [mul_assoc, ha, mul_smul_comm, hp.2.1.isIdempotentElem.eq]
  have hidem : a * a = a := hinj <| by
    rw [← smul_smul, ← ha, ← mul_smul_comm, ← ha, ← mul_assoc, hq.2.1.isIdempotentElem.eq]
  rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linear_combination hidem) with h | h
  · rw [ha, h, zero_smul]
  · exfalso
    rw [sub_eq_zero] at h
    rw [h, one_smul] at ha
    obtain ⟨b, hb⟩ := hq.2.2.2 p hp.1
    rw [ha, hstar, hreal, h, one_smul] at hb
    have hb1 : b = 1 := by
      by_contra hb1
      have h3 : p * p = (b * b) • q := by
        rw [hb, smul_mul_smul_comm, hq.2.1.isIdempotentElem.eq]
      rw [hp.2.1.isIdempotentElem.eq, hb] at h3
      rcases mul_eq_zero.1 (show b * (b - 1) = 0 by
        linear_combination -(smul_left_injective ℂ hq.2.2.1 h3)) with h | h
      · exact hp.2.2.1 (by rw [hb, h, zero_smul])
      · exact hb1 (sub_eq_zero.1 h)
    exact hne (by rw [hb, hb1, one_smul])

/-- At an even level the rotation of a minimal projection pairs to zero with an absorbing minimal
projection of another trace. -/
theorem tr_rotation_mul_eq_zero (hst : L.IsStandard) {k : ℕ} (hk : Even k) {p q : 𝔄}
    (hp : IsMinimalProjection (L.alg 0 k) p) (hq : IsMinimalProjection (L.alg 0 k) q)
    (hc : ∀ x ∈ L.alg 0 k, ∃ c : ℂ, x * p = c • p) (hne : L.tr q ≠ L.tr p) :
    L.tr (rotation L k q * p) = 0 := by
  have hr := (isMinimalProjection_rotation_iff hst hq.1).2 hq
  rw [Nat.even_iff.1 hk, Nat.zero_add] at hr
  rw [mul_eq_zero_of_absorbing hp hr hc fun h => hne (by rw [← h, tr_rotation hq.1]), map_zero]

end SmallIndexSubfactors
