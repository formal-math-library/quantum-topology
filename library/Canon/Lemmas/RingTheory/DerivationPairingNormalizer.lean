/-
A derivation normalising a Lie algebra of derivations, in the pairing with the enveloping algebra.
-/
import Canon.Lemmas.RingTheory.DerivationPairing

/-!
# A derivation normalising the acting Lie algebra

In the setting of `DerivationPairing` let `D` be a derivation with `[D, ρ X] = ρ (θ X)` and values
without constant term, and let `A` act on a representation `τ` with `[A, τ X] = τ (θ X)`.  Then
`D` takes the polynomial of the coefficient `(φ, x)` to that of `(φ, A x)` minus that of
`(φ ∘ A, x)`.

## Main results

* `DerivationPairing.apply_eq_sub_of_normalizer`
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace DerivationPairing

variable {K : Type*} [Field K] [CharZero K] {σ : Type*} {n : Type*} [LieRing n] [LieAlgebra K n]
  {ρ : n →ₗ⁅K⁆ Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
  {V : Type*} [AddCommGroup V] [Module K V] (τ : n →ₗ⁅K⁆ Module.End K V)
  (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (A : Module.End K V)
  (θ : n →ₗ[K] n) (hD : ∀ x, ⁅D, ρ x⁆ = ρ (θ x)) (hA : ∀ x, ⁅A, τ x⁆ = τ (θ x))

include hD hA

/-- `D` and `A` commute with the enveloping algebra up to one and the same element. -/
theorem exists_commutator (u : UniversalEnvelopingAlgebra K n) :
    ∃ u', (∀ f, toEnd ρ u (D f) = D (toEnd ρ u f) - toEnd ρ u' f) ∧
      ∀ x, UniversalEnvelopingAlgebra.lift K τ u (A x) =
        A (UniversalEnvelopingAlgebra.lift K τ u x) -
          UniversalEnvelopingAlgebra.lift K τ u' x := by
  have hu : u ∈ Submodule.span K (Set.range fun p : n × ℕ =>
      UniversalEnvelopingAlgebra.ι K p.1 ^ p.2) := by
    rw [UniversalEnvelopingAlgebra.span_range_ι_pow K n]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨y, k⟩, rfl⟩ := hv
    induction k with
    | zero => exact ⟨0, fun f => by simp, fun x => by simp⟩
    | succ k ih =>
      obtain ⟨v', h1, h2⟩ := ih
      refine ⟨UniversalEnvelopingAlgebra.ι K (θ y) * UniversalEnvelopingAlgebra.ι K y ^ k +
        UniversalEnvelopingAlgebra.ι K y * v', fun f => ?_, fun x => ?_⟩
      · have e : ∀ g, ρ y (D g) = D (ρ y g) - ρ (θ y) g := fun g => by
          rw [← hD, Derivation.commutator_apply]
          abel
        simp only [pow_succ', map_add, map_mul, Module.End.mul_apply, toEnd_ι_apply,
          LinearMap.add_apply, h1, map_sub, e]
        abel
      · have e : ∀ z, τ y (A z) = A (τ y z) - τ (θ y) z := fun z => by
          rw [← hA, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
            Module.End.mul_apply, Module.End.mul_apply]
          abel
        simp only [pow_succ', map_add, map_mul, Module.End.mul_apply,
          UniversalEnvelopingAlgebra.lift_ι_apply, LinearMap.add_apply, h2, map_sub, e]
        abel
  | zero => exact ⟨0, fun f => by simp, fun x => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨v', a1, a2⟩ := hv
    obtain ⟨w', b1, b2⟩ := hw
    refine ⟨v' + w', fun f => ?_, fun x => ?_⟩
    · simp only [map_add, LinearMap.add_apply, a1, b1]
      abel
    · simp only [map_add, LinearMap.add_apply, a2, b2]
      abel
  | smul c v _ hv =>
    obtain ⟨v', a1, a2⟩ := hv
    exact ⟨c • v', fun f => by simp [a1, smul_sub], fun x => by simp [a2, smul_sub]⟩

variable [Fintype σ] [DecidableEq σ] {h : σ → ℕ} {b : Module.Basis σ K n}
  (hdeg : ∀ i j, ∀ a ∈ (ρ (b i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hpos : ∀ i, 0 < h i) (hδ : ∀ i j, constantCoeff (ρ (b i) (X j)) = if i = j then 1 else 0)
  (hD0 : ∀ g, constantCoeff (D g) = 0)

include hdeg hpos hδ hD0

/-- **A normalising derivation on a matrix coefficient.** -/
theorem apply_eq_sub_of_normalizer {φ : Module.Dual K V} {x : V} {f g₁ g₂ : MvPolynomial σ K}
    (hf : ∀ u, pairing ρ f u = φ (UniversalEnvelopingAlgebra.lift K τ u x))
    (hg₁ : ∀ u, pairing ρ g₁ u = φ (UniversalEnvelopingAlgebra.lift K τ u (A x)))
    (hg₂ : ∀ u, pairing ρ g₂ u = (φ ∘ₗ A) (UniversalEnvelopingAlgebra.lift K τ u x)) :
    D f = g₁ - g₂ := by
  refine sub_eq_zero.1 (eq_zero_of_forall_pairing_eq_zero hdeg hpos hδ fun u => ?_)
  obtain ⟨u', h1, h2⟩ := exists_commutator τ D A θ hD hA u
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, pairing_apply ρ (D f), h1,
    map_sub, hD0, zero_sub, ← pairing_apply, hf, hg₁, hg₂, h2, map_sub, LinearMap.comp_apply]
  abel

end DerivationPairing

end
