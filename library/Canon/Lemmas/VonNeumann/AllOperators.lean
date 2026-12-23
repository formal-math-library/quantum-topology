import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# All bounded operators: isometries onto a line, and the trace

Lemmas on the algebra of all bounded operators on a complex Hilbert space `K`.

* `VonNeumannAlgebra.exists_eq_smul_one_of_mul_star_eq_rankOne`: if some isometry `w` of `K` has
  the projection onto a line as its range projection `w * star w`, then `K` is that line and every
  operator on `K` is a scalar.
* `VonNeumannAlgebra.rankOne_ne_smul_one`: on a space with two orthonormal vectors the projection
  onto the line of the first one is not a scalar operator.
* `VonNeumannAlgebra.not_exists_mul_star_eq_rankOne`: on such a space no isometry has that
  projection as its range projection.
* `VonNeumannAlgebra.rankOne_mul_rankOne_ne`: two operators on such a space that do not commute.
* `VonNeumannAlgebra.apply_eq_sum_inner_div_card`: a linear functional on the operators of a
  finite-dimensional space that takes the same value on `A * B` and `B * A` and the value `1` at
  the identity is the normalised trace.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- If an isometry `w` of a Hilbert space `K` has range projection `w * star w` equal to the
projection onto the line of a vector `ξ`, then every operator on `K` is a scalar multiple of the
identity. -/
theorem exists_eq_smul_one_of_mul_star_eq_rankOne {ξ : K} {w : K →L[ℂ] K}
    (h1 : star w * w = 1) (h2 : w * star w = InnerProductSpace.rankOne ℂ ξ ξ) (T : K →L[ℂ] K) :
    ∃ c : ℂ, T = c • (1 : K →L[ℂ] K) := by
  -- every vector is a multiple of `ζ = star w ξ`
  set ζ : K := star w ξ with hζ
  have hw : ∀ η : K, w η = ⟪ξ, w η⟫_ℂ • ξ := by
    intro η
    have h3 : w * star w * w = w := by rw [mul_assoc, h1, mul_one]
    have h4 := congrArg (fun S : K →L[ℂ] K => S η) h3
    simp only [h2, mul_apply_eq_comp, InnerProductSpace.rankOne_apply] at h4
    exact h4.symm
  have hη : ∀ η : K, η = ⟪ξ, w η⟫_ℂ • ζ := by
    intro η
    have h5 := congrArg (fun S : K →L[ℂ] K => S η) h1
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h5
    rw [hζ, ← map_smul, ← hw η]
    exact h5.symm
  refine ⟨⟪ξ, w (T ζ)⟫_ℂ, ?_⟩
  ext η
  simp only [smul_apply, one_apply_eq_self]
  have e1 : T η = ⟪ξ, w η⟫_ℂ • T ζ := by
    conv_lhs => rw [hη η, map_smul]
  have e2 : T ζ = ⟪ξ, w (T ζ)⟫_ℂ • ζ := hη (T ζ)
  calc T η = ⟪ξ, w η⟫_ℂ • T ζ := e1
    _ = ⟪ξ, w η⟫_ℂ • ⟪ξ, w (T ζ)⟫_ℂ • ζ := by rw [← e2]
    _ = ⟪ξ, w (T ζ)⟫_ℂ • ⟪ξ, w η⟫_ℂ • ζ := smul_comm _ _ _
    _ = ⟪ξ, w (T ζ)⟫_ℂ • η := by rw [← hη η]

omit [CompleteSpace K] in
/-- The projection onto the line of the first of two orthonormal vectors is not a scalar
operator. -/
theorem rankOne_ne_smul_one {ξ η : K} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hξη : ⟪ξ, η⟫_ℂ = 0) (c : ℂ) :
    InnerProductSpace.rankOne ℂ ξ ξ ≠ c • (1 : K →L[ℂ] K) := by
  intro h
  have h1 := congrArg (fun S : K →L[ℂ] K => S ξ) h
  have h2 := congrArg (fun S : K →L[ℂ] K => S η) h
  simp only [InnerProductSpace.rankOne_apply, smul_apply, one_apply_eq_self, hξη, zero_smul,
    inner_self_eq_norm_sq_to_K, hξ] at h1 h2
  have hη0 : η ≠ 0 := fun h0 => by rw [h0, norm_zero] at hη; exact zero_ne_one hη
  have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hξ; exact zero_ne_one hξ
  have hc : c = 0 := by
    rcases smul_eq_zero.mp h2.symm with h | h
    · exact h
    · exact absurd h hη0
  rw [hc, zero_smul] at h1
  simp at h1
  exact hξ0 h1

/-- On a space with two orthonormal vectors `ξ`, `η` no isometry has the projection onto the line
of `ξ` as its range projection. -/
theorem not_exists_mul_star_eq_rankOne {ξ η : K} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hξη : ⟪ξ, η⟫_ℂ = 0) :
    ¬ ∃ v : K →L[ℂ] K, star v * v = 1 ∧ v * star v = InnerProductSpace.rankOne ℂ ξ ξ := by
  rintro ⟨v, h1, h2⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mul_star_eq_rankOne h1 h2
    (InnerProductSpace.rankOne ℂ ξ ξ)
  exact rankOne_ne_smul_one hξ hη hξη c hc

omit [CompleteSpace K] in
/-- For two orthonormal vectors `ξ`, `η` the rank-one operators `η ↦ ξ` and `ξ ↦ η` do not
commute. -/
theorem rankOne_mul_rankOne_ne {ξ η : K} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hξη : ⟪ξ, η⟫_ℂ = 0) :
    InnerProductSpace.rankOne ℂ ξ η * InnerProductSpace.rankOne ℂ η ξ ≠
      InnerProductSpace.rankOne ℂ η ξ * InnerProductSpace.rankOne ℂ ξ η := by
  intro h
  have h1 := congrArg (fun S : K →L[ℂ] K => S ξ) h
  have hηξ : ⟪η, ξ⟫_ℂ = 0 := by rw [← inner_conj_symm, hξη, map_zero]
  simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hξ,
    hη, hηξ, map_smul, zero_smul] at h1
  have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hξ; exact zero_ne_one hξ
  apply hξ0
  simpa using h1

omit [CompleteSpace K] in
/-- **Uniqueness of the normalised trace.** A linear functional `φ` on the operators of a
finite-dimensional Hilbert space with `φ (A * B) = φ (B * A)` and `φ 1 = 1` is the average of
the diagonal coefficients in any orthonormal basis. -/
theorem apply_eq_sum_inner_div_card {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ K)
    (φ : (K →L[ℂ] K) →ₗ[ℂ] ℂ) (h1 : φ 1 = 1) (hc : ∀ A B : K →L[ℂ] K, φ (A * B) = φ (B * A))
    (T : K →L[ℂ] K) : φ T = (∑ i, ⟪b i, T (b i)⟫_ℂ) / (Fintype.card ι : ℂ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exfalso
    have h0 : (1 : K →L[ℂ] K) = 0 := by
      apply ContinuousLinearMap.coe_injective
      exact b.toBasis.ext fun i => (hι.false i).elim
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  set u : K := b i₀ with hu
  have hu1 : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  set c : ℂ := φ (InnerProductSpace.rankOne ℂ u u) with hcdef
  have key : ∀ x y : K, φ (InnerProductSpace.rankOne ℂ x y) = ⟪y, x⟫_ℂ * c := by
    intro x y
    have e1 : InnerProductSpace.rankOne ℂ x u * InnerProductSpace.rankOne ℂ u y =
        InnerProductSpace.rankOne ℂ x y := by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne, hu1, one_smul]
    have e2 : InnerProductSpace.rankOne ℂ u y * InnerProductSpace.rankOne ℂ x u =
        ⟪y, x⟫_ℂ • InnerProductSpace.rankOne ℂ u u := by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne]
    rw [← e1, hc, e2, map_smul, smul_eq_mul]
  have hT : ∀ S : K →L[ℂ] K, φ S = (∑ i, ⟪b i, S (b i)⟫_ℂ) * c := by
    intro S
    have e3 : S = ∑ i, InnerProductSpace.rankOne ℂ (S (b i)) (b i) := by
      calc S = S * ∑ i, InnerProductSpace.rankOne ℂ (b i) (b i) := by
            rw [b.sum_rankOne_eq_id]
            rfl
        _ = ∑ i, InnerProductSpace.rankOne ℂ (S (b i)) (b i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne]
    conv_lhs => rw [e3]
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => key _ _
  have hn : (Fintype.card ι : ℂ) * c = 1 := by
    have h2 := hT 1
    rw [h1] at h2
    have h3 : ∀ i, ⟪b i, (1 : K →L[ℂ] K) (b i)⟫_ℂ = 1 := by
      intro i
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
      simp
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h2
    exact h2.symm
  have hn0 : (Fintype.card ι : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hn
  rw [hT T, eq_div_iff hn0, mul_assoc, mul_comm c, hn, mul_one]

end VonNeumannAlgebra
