/-
The Euler factors of a representation of a Galois group.
-/
import Canon.NumberTheory.Zeta.HasseWeil
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RepresentationTheory.Invariants

/-!
# Artin's Euler factors

The arithmetic Frobenius elements at a prime `Q` form a coset of the inertia group `I` of `Q`, so
the mean of their operators is one of them after the projection onto the invariants of `I`.

## Main results

* `Representation.exists_artinEulerFactor_eq`: the Euler factor is `det(1 - ρ(φ)T | V^I)`.
* `Representation.artinEulerFactor_of_inertia_eq_bot`: at an unramified prime it is
  `det(1 - ρ(φ)T | V)`.
-/

open Polynomial
open scoped Pointwise

namespace Representation

section Charpoly

variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- The reversed characteristic polynomials of the two products of linear maps agree. -/
theorem reverse_charpoly_comp_comm (f : V →ₗ[E] W) (g : W →ₗ[E] V) :
    (g ∘ₗ f).charpoly.reverse = (f ∘ₗ g).charpoly.reverse := by
  classical
  let b := Module.finBasis E V
  let c := Module.finBasis E W
  have h := Matrix.charpoly_mul_comm' (LinearMap.toMatrix c b g) (LinearMap.toMatrix b c f)
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_toMatrix] at h
  have h1 := congrArg Polynomial.reverse h
  rwa [Polynomial.reverse_X_pow_mul, Polynomial.reverse_X_pow_mul] at h1

end Charpoly

variable {A B G E V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B] [Field E] [CharZero E] [AddCommGroup V]
  [Module E V] [FiniteDimensional E V]

/-- The Frobenius elements at a prime form a coset of its inertia group. -/
theorem isArithFrobAt_mul_iff {Q : Ideal B} {φ : G} (hφ : IsArithFrobAt A φ Q) (τ : G) :
    IsArithFrobAt A (τ * φ) Q ↔ τ ∈ Q.inertia G := by
  refine ⟨fun h => by simpa using h.mul_inv_mem_inertia hφ, fun h x => ?_⟩
  have h1 := add_mem (h (φ • x)) (hφ x)
  simpa [mul_smul] using h1

omit [CharZero E] [FiniteDimensional E V] in
/-- The mean over the Frobenius elements is one of them after the projection onto the invariants. -/
theorem frobeniusMean_eq (ρ : Representation E G V) {Q : Ideal B} {φ : G}
    (hφ : IsArithFrobAt A φ Q) [Fintype (Q.inertia G)]
    [Invertible (Fintype.card (Q.inertia G) : E)] :
    ρ.frobeniusMean A Q = averageMap (ρ.comp (Q.inertia G).subtype) * ρ φ := by
  have hS : {σ : G | IsArithFrobAt A σ Q} = (· * φ) '' (Q.inertia G : Set G) := by
    ext σ
    refine ⟨fun h => ⟨σ * φ⁻¹, ?_, inv_mul_cancel_right σ φ⟩, ?_⟩
    · exact (isArithFrobAt_mul_iff hφ _).1 (by rwa [inv_mul_cancel_right])
    · rintro ⟨τ, hτ, rfl⟩
      exact (isArithFrobAt_mul_iff hφ τ).2 hτ
  rw [frobeniusMean, hS, Nat.card_image_of_injective (mul_left_injective φ),
    finsum_mem_image (mul_left_injective φ).injOn, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype]
  have hc : Nat.card (Q.inertia G : Set G) = Fintype.card (Q.inertia G) :=
    Nat.card_eq_fintype_card
  rw [hc]
  simp [GroupAlgebra.average, Finset.sum_mul]

variable [Finite G]

omit [CharZero E] [FiniteDimensional E V] in
/-- The mean over the Frobenius elements at a conjugate prime. -/
theorem frobeniusMean_smul (ρ : Representation E G V) (Q : Ideal B) (g : G) :
    ρ.frobeniusMean A (g • Q) = ρ g * ρ.frobeniusMean A Q * ρ g⁻¹ := by
  have hS : {σ : G | IsArithFrobAt A σ (g • Q)} =
      (fun σ => g * σ * g⁻¹) '' {σ : G | IsArithFrobAt A σ Q} := by
    ext σ
    refine ⟨fun h => ⟨g⁻¹ * σ * g, ?_, by group⟩, ?_⟩
    · have := IsArithFrobAt.conj h g⁻¹
      rwa [inv_smul_smul, inv_inv] at this
    · rintro ⟨τ, hτ, rfl⟩
      exact IsArithFrobAt.conj hτ g
  have hinj : Function.Injective fun σ => g * σ * g⁻¹ := fun σ τ h =>
    mul_left_cancel (mul_right_cancel h)
  have hF : {σ : G | IsArithFrobAt A σ Q}.Finite := Set.toFinite _
  rw [frobeniusMean, hS, Nat.card_image_of_injective hinj, finsum_mem_image hinj.injOn,
    frobeniusMean, finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [map_mul]

/-- The Euler factor at a prime in terms of any prime over it. -/
theorem artinEulerFactor_eq_reverse_charpoly [Algebra.IsInvariant A B G] (ρ : Representation E G V)
    {p : Ideal A} (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    ρ.artinEulerFactor B p = (ρ.frobeniusMean A Q).charpoly.reverse := by
  have hQ : ∀ R ∈ p.primesOver B, (ρ.frobeniusMean A R).charpoly.reverse =
      (ρ.frobeniusMean A Q).charpoly.reverse := by
    rintro R ⟨hR, hRp⟩
    obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G Q R
      ((Ideal.LiesOver.over (P := Q) (p := p)).symm.trans hRp.over)
    rw [frobeniusMean_smul, mul_assoc]
    refine (reverse_charpoly_comp_comm _ _).trans ?_
    show (ρ.frobeniusMean A Q * ρ g⁻¹ * ρ g).charpoly.reverse = _
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hS : (p.primesOver B).Finite := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G p Q]
    exact Set.finite_range _
  have h0 : hS.toFinset.card ≠ 0 :=
    (Finset.card_pos.2 ⟨Q, hS.mem_toFinset.2 ⟨‹_›, ‹_›⟩⟩).ne'
  rw [artinEulerFactor, finsum_mem_congr rfl fun R hR => by rw [hQ R hR],
    finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ hS, ← Nat.cast_smul_eq_nsmul E, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0), one_smul]

/-- **Artin's Euler factor** is that of the action of a Frobenius element on the invariants of the
inertia group. -/
theorem exists_artinEulerFactor_eq [Algebra.IsInvariant A B G] (ρ : Representation E G V)
    {p : Ideal A} {Q : Ideal B} [Q.IsPrime] [Q.LiesOver p] {φ : G} (hφ : IsArithFrobAt A φ Q) :
    ∃ f : Module.End E (invariants (ρ.comp (Q.inertia G).subtype)),
      (∀ v, (f v : V) = ρ φ v) ∧ ρ.artinEulerFactor B p = f.charpoly.reverse := by
  have : Fintype (Q.inertia G) := Fintype.ofFinite _
  have : Invertible (Fintype.card (Q.inertia G) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set W := invariants (ρ.comp (Q.inertia G).subtype)
  have hM : ∀ v, ρ.frobeniusMean A Q v ∈ W := fun v => by
    rw [frobeniusMean_eq ρ hφ]
    exact averageMap_invariant _ (ρ φ v)
  have hW : ∀ v ∈ W, ρ.frobeniusMean A Q v = ρ φ v := fun v hv => by
    rw [frobeniusMean_eq ρ hφ]
    refine averageMap_id _ (ρ φ v) fun τ => ?_
    have hτ : φ⁻¹ * τ * φ ∈ Q.inertia G := fun x => by
      have h := Ideal.smul_mem_pointwise_smul φ⁻¹ _ _ (τ.2 (φ • x))
      rw [inv_smul_eq_iff.2 (MulAction.mem_stabilizer_iff.1 hφ.mem_stabilizer).symm] at h
      simpa [smul_sub, mul_smul] using h
    have h1 : ρ (φ⁻¹ * τ * φ) v = v := hv ⟨_, hτ⟩
    have h2 := congrArg (ρ φ) h1
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      map_mul] at h2
    exact h2
  refine ⟨(ρ.frobeniusMean A Q).codRestrict W hM ∘ₗ W.subtype, fun v => hW v v.2, ?_⟩
  rw [← reverse_charpoly_comp_comm, artinEulerFactor_eq_reverse_charpoly ρ Q]
  rfl

/-- At an unramified prime the Euler factor is that of a Frobenius element. -/
theorem artinEulerFactor_of_inertia_eq_bot [Algebra.IsInvariant A B G] (ρ : Representation E G V)
    {p : Ideal A} {Q : Ideal B} [Q.IsPrime] [Q.LiesOver p] {φ : G} (hφ : IsArithFrobAt A φ Q)
    (hQ : Q.inertia G = ⊥) : ρ.artinEulerFactor B p = ρ.charpolyRev φ := by
  have hS : {σ : G | IsArithFrobAt A σ Q} = {φ} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hφ, fun σ hσ => ?_⟩
    have h : σ * φ⁻¹ ∈ Q.inertia G :=
      (isArithFrobAt_mul_iff hφ _).1 (by rw [inv_mul_cancel_right]; exact hσ)
    rw [hQ, Subgroup.mem_bot] at h
    exact mul_inv_eq_one.1 h
  rw [artinEulerFactor_eq_reverse_charpoly ρ Q, charpolyRev_eq_reverse_charpoly, frobeniusMean, hS]
  simp

end Representation
