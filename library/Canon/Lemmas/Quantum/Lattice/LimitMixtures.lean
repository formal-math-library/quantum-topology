/-
Limit states as limits of mixtures of vectors of low energy.
-/
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence

/-!
# Limit states and mixtures

The limit states of a quantum lattice system are the limits of mixtures of vectors, each a
combination of eigenvectors with energy in the given set. Mixtures of the eigenvectors alone would
not do: an automorphism that carries one spectral projection to another carries the states of value
one along, but not the mixtures of eigenvectors.

* `Quantum.Lattice.mem_limitStates_iff_mixture`
* `Quantum.Lattice.exists_isState_comp_ne_eigenvector_mixture`
-/

open Filter Topology Set
open Quantum.SpectralFlow
open scoped ComplexOrder InnerProductSpace

namespace Quantum.Lattice

open CStarAlgebra (IsState)

/-- The limit states are the limits of the mixtures of vectors that are combinations of eigenvectors
with energy in the given set: on the volume `Λ (n k)` the state `η k` is a convex combination of
vector states, written as a sum over vectors whose squared lengths are the weights. -/
theorem mem_limitStates_iff_mixture {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : ℕ → Finset V) (I : ℕ → Set ℝ) (ω : A →ₗ[ℂ] ℂ) :
    ω ∈ limitStates hι Φ Λ I ↔ ∃ (n : ℕ → ℕ) (η : ℕ → A →ₗ[ℂ] ℂ), Tendsto n atTop atTop ∧
      (∀ k, IsState (η k) ∧
        ∃ v : (∀ x : Λ (n k), Fin (d x)) → EuclideanSpace ℂ (∀ x : Λ (n k), Fin (d x)),
          (∀ i, v i ∈ ⨆ e ∈ I (n k),
            Module.End.eigenspace (volumeHamiltonian Φ (Λ (n k))).toLinearMap (e : ℂ)) ∧
          ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∀ a, η k (ι (Λ (n k)) a) = ∑ i, ⟪v i, a (v i)⟫_ℂ) ∧
      ∀ a, Tendsto (fun k => η k a) atTop (𝓝 (ω a)) := by
  have key : ∀ (n : ℕ) (η : A →ₗ[ℂ] ℂ), IsState η →
      (η (ι (Λ n) (spectralProjection (volumeHamiltonian Φ (Λ n)) (I n))) = 1 ↔
        ∃ v : (∀ x : Λ n, Fin (d x)) → EuclideanSpace ℂ (∀ x : Λ n, Fin (d x)),
          (∀ i, v i ∈ ⨆ e ∈ I n,
            Module.End.eigenspace (volumeHamiltonian Φ (Λ n)).toLinearMap (e : ℂ)) ∧
          ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∀ a, η (ι (Λ n) a) = ∑ i, ⟪v i, a (v i)⟫_ℂ) := by
    intro n η hη
    have h := isState_apply_starProjection_eq_one_iff
      (⨆ e ∈ I n, Module.End.eigenspace (volumeHamiltonian Φ (Λ n)).toLinearMap (e : ℂ))
      (η ∘ₗ (ι (Λ n)).toAlgHom.toLinearMap)
    have hs : IsState (η ∘ₗ (ι (Λ n)).toAlgHom.toLinearMap) :=
      ⟨fun a => by simpa [map_star] using hη.apply_star_mul_self_nonneg (ι (Λ n) a), by
        simpa using hη.apply_one⟩
    exact ⟨fun h1 => h.1 ⟨hs, h1⟩, fun h1 => (h.2 h1).2⟩
  constructor
  · rintro ⟨n, η, hn, hη, hlim⟩
    exact ⟨n, η, hn, fun k => ⟨(hη k).1, (key _ _ (hη k).1).1 (hη k).2⟩, hlim⟩
  · rintro ⟨n, η, hn, hη, hlim⟩
    exact ⟨n, η, hn, fun k => ⟨(hη k).1, (key _ _ (hη k).1).2 (hη k).2⟩, hlim⟩

/-- **Eigenvectors alone do not suffice.** On a finite-dimensional space every state is a mixture of
eigenvectors of the Hamiltonian `0`. The Hamiltonians `s P` for `0 ≤ s ≤ 1`, where `P` is the
projection onto a proper nonzero subspace, have all their energies in `[0, 1]`, but no automorphism
carries the mixtures of eigenvectors at `s = 0` to those at `s = 1`. -/
theorem exists_isState_comp_ne_eigenvector_mixture {n : Type*} [Fintype n]
    {K : Submodule ℂ (EuclideanSpace ℂ n)} (h0 : K ≠ ⊥) (h1 : K ≠ ⊤)
    (α : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) :
    ∃ ω : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] ℂ, IsState ω ∧
      ¬ ∃ v : n → EuclideanSpace ℂ n, (∀ i, ∃ e : ℂ, K.starProjection (v i) = e • v i) ∧
        ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∀ a, ω (α a) = ∑ i, ⟪v i, a (v i)⟫_ℂ := by
  obtain ⟨u, hu, hu0⟩ := K.ne_bot_iff.1 h0
  obtain ⟨w, hw, hw0⟩ := Kᗮ.ne_bot_iff.1 (mt K.orthogonal_eq_bot_iff.1 h1)
  have hPu : K.starProjection u = u := Submodule.starProjection_eq_self_iff.2 hu
  have hPw : K.starProjection w = 0 := (Submodule.starProjection_apply_eq_zero_iff K).2 hw
  have hwu : ⟪w, u⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hu hw
  have h2 : ⟪w, u + w⟫_ℂ ≠ 0 := by rwa [inner_add_right, hwu, zero_add, inner_self_ne_zero]
  have h3 : ⟪u + w, u⟫_ℂ ≠ 0 := by rwa [inner_add_left, hwu, add_zero, inner_self_ne_zero]
  -- the vector state of `u + w`
  obtain ⟨η, hη, h⟩ := exists_isState_apply_eq_one (p := (ℂ ∙ (u + w)).starProjection)
    isStarProjection_starProjection fun h => h2 (by
      rw [← (Submodule.starProjection_eq_self_iff (K := ℂ ∙ (u + w))).2
        (Submodule.mem_span_singleton_self _), h, zero_apply, inner_zero_right])
  obtain ⟨x, hx, hn, hx'⟩ := (isState_apply_starProjection_eq_one_iff _ η).1 ⟨hη, h⟩
  refine ⟨η ∘ₗ α.symm.toAlgEquiv.toLinearMap, ⟨fun a => ?_, ?_⟩, ?_⟩
  · refine (hη.apply_star_mul_self_nonneg (α.symm a)).trans_eq (congrArg η ?_)
    exact ((α.symm.map_mul' _ _).trans (congrArg (· * α.symm a) (α.symm.map_star' a))).symm
  · simpa using hη.apply_one
  rintro ⟨v, hv, -, h⟩
  -- the matrix unit from `w` to `u` has value zero at every mixture of eigenvectors
  have hT : ∑ i, ⟪w, x i⟫_ℂ * ⟪x i, u⟫_ℂ = ∑ i, ⟪w, v i⟫_ℂ * ⟪v i, u⟫_ℂ := by
    simpa [hx', inner_smul_right] using h ((innerSL ℂ w).smulRight u)
  have hv0 : ∀ i, ⟪w, v i⟫_ℂ * ⟪v i, u⟫_ℂ = 0 := fun i => by
    obtain ⟨e, he⟩ := hv i
    rcases eq_or_ne e 0 with rfl | he0
    · rw [← hPu, ← Submodule.inner_starProjection_left_eq_right, he, zero_smul, inner_zero_left,
        mul_zero]
    · have h2 : e * ⟪w, v i⟫_ℂ = 0 := by
        rw [← inner_smul_right, ← he, ← Submodule.inner_starProjection_left_eq_right, hPw,
          inner_zero_left]
      rw [(mul_eq_zero.1 h2).resolve_left he0, zero_mul]
  choose c hc using fun i => Submodule.mem_span_singleton.1 (hx i)
  have hc0 : ∑ i, ‖c i‖ ^ 2 = 0 := by
    have h4 : (∑ i, (‖c i‖ : ℂ) ^ 2) * (⟪w, u + w⟫_ℂ * ⟪u + w, u⟫_ℂ) = 0 := by
      rw [← Finset.sum_eq_zero fun i _ => hv0 i, ← hT, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc i, inner_smul_right, inner_smul_left, ← Complex.mul_conj']
      ring
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right (mul_ne_zero h2 h3)
  refine zero_ne_one (α := ℝ) ?_
  rw [← hn, ← zero_mul (‖u + w‖ ^ 2), ← hc0, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← hc i, norm_smul, mul_pow]

end Quantum.Lattice
