import Canon.Lemmas.DerivedGeometry.Covectors.TangentVectors
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Tangent vectors along a smooth map are combinations of fields

On a smooth algebra over a base the derivations at a point that vanish on the base are linear
combinations of values of derivations that vanish on the base.

## Main results

* `DerivedGeometry.exists_derivations_of_tangentVector`
* `DerivedGeometry.sum_mul_eq_of_forall_derivation`: linear functions.
-/

noncomputable section

open KaehlerDifferential

namespace DerivedGeometry

variable {k S R K : Type*} [CommRing k] [CommRing S] [Algebra k S] [CommRing R] [Algebra k R]
  [CommRing K] [Algebra k K]

/-- **Tangent vectors along a smooth map** are combinations of fields along it. -/
theorem exists_derivations_of_tangentVector {σ : S →ₐ[k] R} (hσ : σ.toRingHom.Smooth)
    {φ : R →ₐ[k] K} {D : R →ₗ[k] K} (hD : D ∈ tangentVectors φ) (h0 : ∀ s, D (σ s) = 0) :
    ∃ (r : ℕ) (δ : Fin r → Derivation k R R) (a : Fin r → K), (∀ i s, δ i (σ s) = 0) ∧
      ∀ x, D x = ∑ i, a i * φ (δ i x) := by
  let _ := σ.toRingHom.toAlgebra
  have : IsScalarTower k S R := IsScalarTower.of_algebraMap_eq fun c => (σ.commutes c).symm
  have : Algebra.Smooth S R := hσ
  let _ := φ.toRingHom.toAlgebra
  let _ := ((algebraMap R K).comp (algebraMap S R)).toAlgebra
  have : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D' : Derivation S R K := Derivation.mk' (M := K)
    { toFun := D, map_add' := map_add D, map_smul' := fun s x => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (hD _ _).trans ((congrArg (_ + φ x * ·) (h0 s)).trans (by
          rw [mul_zero, add_zero]
          rfl)) } hD
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R Ω[R⁄S]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  refine ⟨r, fun i =>
      ((LinearMap.proj i ∘ₗ s).compDer (KaehlerDifferential.D S R)).restrictScalars k,
    fun i => D'.liftKaehlerDifferential (p (Pi.single i 1)), fun i x => ?_, fun x => ?_⟩
  · change s (KaehlerDifferential.D S R (algebraMap S R x)) i = 0
    rw [Derivation.map_algebraMap, map_zero, Pi.zero_apply]
  · have h1 : D'.liftKaehlerDifferential (p (s (KaehlerDifferential.D S R x))) = D x := by
      rw [show p (s (KaehlerDifferential.D S R x)) = KaehlerDifferential.D S R x from
        LinearMap.congr_fun hs _, Derivation.liftKaehlerDifferential_comp_D]
      rfl
    rw [← h1]
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ => R) (s (KaehlerDifferential.D S R x))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (Pi.single i (s (KaehlerDifferential.D S R x) i) : Fin r → R) =
        s (KaehlerDifferential.D S R x) i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2, map_smul, map_smul, Algebra.smul_def, mul_comm]
    rfl

/-- The value of a combination of derivations. -/
theorem sum_smul_derivation_apply {n : ℕ} (a : Fin n → R) (d : Fin n → Derivation k R R) (x : R) :
    (∑ l, a l • d l) x = ∑ l, a l * d l x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := R) (M := R)) _ _) x).trans
    (Finset.sum_apply _ _ _)

/-- **Linear functions of tangent vectors along a smooth map**: if fields along the map are dual to
given functions, and a function vanishes on the fields that kill these, it is determined by its
values on the dual fields. -/
theorem sum_mul_eq_of_forall_derivation {σ : S →ₐ[k] R} (hσ : σ.toRingHom.Smooth) {φ : R →ₐ[k] K}
    {n m : ℕ} (e : Fin m → R) {ζ : Fin m → K} {c : Fin n → R} {d : Fin n → Derivation k R R}
    (hd : ∀ l s, d l (σ s) = 0) (hd' : ∀ l j, d l (c j) = if l = j then 1 else 0)
    (h : ∀ b : Derivation k R R, (∀ s, b (σ s) = 0) → (∀ j, b (c j) = 0) →
      ∑ i, φ (b (e i)) * ζ i = 0)
    {D : R →ₗ[k] K} (hD : D ∈ tangentVectors φ) (h0 : ∀ s, D (σ s) = 0) :
    ∑ i, D (e i) * ζ i = ∑ l, D (c l) * ∑ i, φ (d l (e i)) * ζ i := by
  obtain ⟨r, δ, a, hδ, hD⟩ := exists_derivations_of_tangentVector hσ hD h0
  have key (j : Fin r) : ∑ i, φ (δ j (e i)) * ζ i =
      ∑ l, φ (δ j (c l)) * ∑ i, φ (d l (e i)) * ζ i := by
    have happ (x : R) : (δ j - ∑ l, δ j (c l) • d l) x = δ j x - ∑ l, δ j (c l) * d l x :=
      congrArg (δ j x - ·) (sum_smul_derivation_apply _ _ _)
    have h1 := h (δ j - ∑ l, δ j (c l) • d l) (fun s => by simp [happ, hδ, hd])
      (fun i => by simp [happ, hd'])
    simp only [happ, map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h1
    rw [h1]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [hD, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp only [← Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (key j)

end DerivedGeometry

end
