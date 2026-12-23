/-
The pairing of the skein module of a knot complement with the polynomials in the longitude.
-/
import Canon.Lemmas.Skein.KnotPairing.Factorisation
import Canon.Lemmas.Skein.SolidTorusJonesWenzl

/-!
# The meridian seen through the longitude

For `v` in the skein module of a knot complement and an integer `k`, the value in the sphere of
`S_k` of the longitude applied to the meridian times `v` is `-(A^(2k+2) + A^(-2k-2))` times that
of `S_k` of the longitude applied to `v`: in the solid torus filling the tube the longitude of
the knot bounds no disc and its meridian does.

## Main results

* `Skein.inclusion_peripheralAction_meridian`: this relation.
* `Skein.inclusion_peripheralAction_longitude`: the three-term relation for the longitude.
-/

open Polynomial Skein.QuantumTorus
open scoped Manifold

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- In the solid torus the meridian times `S_n` of the core is a multiple of `S_n` of the core. -/
theorem solidTorusPush_meridian_mul (n : ℕ) :
    solidTorusPush R A (torusThreaded R A (0, 1) *
        aeval (torusThreaded R A (1, 0)) (Chebyshev.S R (n : ℤ))) =
      (-((A : R) ^ (2 * n + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2))) •
        solidTorusPush R A (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R (n : ℤ))) := by
  set c : R := -((A : R) ^ (2 * n + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2))
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  refine (UnknotComplement.map_shell_eq_zero_iff (fun _ => rfl) Lens.preserves_shell R A
    (torusIdentification R A) (torusIdentification_torusThreaded R A) _).2 ?_
  rw [← solidTorusClass_eq_zero_iff, map_sub, map_smul, map_mul,
    torusIdentification_torusThreaded, ← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply,
    AlgEquiv.coe_toAlgHom, torusIdentification_torusThreaded, map_sub, map_smul, solidTorusClass_mul,
    meridian_smul_solidTorusClass_aeval_chebyshevS, sub_self]

/-- The peripheral action of a threaded curve class is the collar action of that torus curve. -/
theorem peripheralAction_threaded (v : ℤ × ℤ) :
    peripheralAction h R A (threaded A detForm v) = collarAction h R A (torusThreaded R A v) := by
  obtain ⟨p, q⟩ := v
  rw [← torusIdentification_torusThreaded R A p q]
  exact congrArg (collarAction h R A) ((torusIdentification R A).symm_apply_apply _)

/-- The peripheral action of a polynomial in the threaded longitude is the collar action of the
polynomial in the longitude. -/
theorem peripheralAction_aeval_longitude (P : R[X]) :
    peripheralAction h R A (aeval (threaded A detForm (0, 1)) P) =
      collarAction h R A (aeval (torusThreaded R A (0, 1)) P) := by
  rw [← aeval_algHom_apply, ← aeval_algHom_apply, peripheralAction_threaded h R A]

include h

/-- The meridian, seen through `S_n` of the longitude, is a scalar. -/
theorem inclusion_collarAction_meridian_nat (n : ℕ) (v : KnotSkeinModule K R A) :
    inclusionToSphere K R A (collarAction h R A
        (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R (n : ℤ)) * torusThreaded R A (1, 0)) v) =
      (-((A : R) ^ (2 * n + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2))) •
        inclusionToSphere K R A (collarAction h R A
          (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R (n : ℤ))) v) := by
  have hdet : (0 : ℤ) * 0 - 1 * ((1 : ℕ) : ℤ) = -1 := by norm_num
  obtain ⟨G, hG⟩ := exists_factor_inclusion_collarAction h R A v
  rw [hG, hG, ← map_smul, Lens.map_gluing_mul R A hdet, Lens.map_gluing_aeval R A hdet,
    Lens.map_gluing_torusThreaded R A hdet, Lens.map_gluing_torusThreaded R A hdet]
  norm_num only [mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero, Nat.cast_one]
  exact congrArg G (solidTorusPush_meridian_mul R A n)

/-- **The meridian relation.** -/
theorem inclusion_peripheralAction_meridian (k : ℤ) (v : KnotSkeinModule K R A) :
    inclusionToSphere K R A (peripheralAction h R A
        (aeval (threaded A detForm (0, 1)) (Chebyshev.S R k))
        (peripheralAction h R A (threaded A detForm (1, 0)) v)) =
      (-(((A ^ (2 * k + 2) : Rˣ) : R) + ((A ^ (-(2 * k + 2)) : Rˣ) : R))) •
        inclusionToSphere K R A (peripheralAction h R A
          (aeval (threaded A detForm (0, 1)) (Chebyshev.S R k)) v) := by
  have hnat : ∀ n : ℕ, inclusionToSphere K R A (peripheralAction h R A
        (aeval (threaded A detForm (0, 1)) (Chebyshev.S R (n : ℤ)))
        (peripheralAction h R A (threaded A detForm (1, 0)) v)) =
      (-(((A ^ (2 * (n : ℤ) + 2) : Rˣ) : R) + ((A ^ (-(2 * (n : ℤ) + 2)) : Rˣ) : R))) •
        inclusionToSphere K R A (peripheralAction h R A
          (aeval (threaded A detForm (0, 1)) (Chebyshev.S R (n : ℤ))) v) := fun n => by
    rw [← Module.End.mul_apply, peripheralAction_aeval_longitude, peripheralAction_threaded,
      ← map_mul, inclusion_collarAction_meridian_nat h R A n v]
    congr 3
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · match n with
    | 0 => simpa using hnat 0
    | 1 => simp [Chebyshev.S_neg_one]
    | n + 2 =>
      have e : -((n + 2 : ℕ) : ℤ) = -(n : ℤ) - 2 := by push_cast; ring
      have e2 : (2 : ℤ) * (-(n : ℤ) - 2) + 2 = -(2 * (n : ℤ) + 2) := by ring
      have hs : ∀ w, inclusionToSphere K R A (peripheralAction h R A
            (aeval (threaded A detForm (0, 1)) (-Chebyshev.S R (n : ℤ))) w) =
          (-1 : R) • inclusionToSphere K R A (peripheralAction h R A
            (aeval (threaded A detForm (0, 1)) (Chebyshev.S R (n : ℤ))) w) := fun w => by
        let Φ : R[X] →ₗ[R] SphereSkeinModule R A :=
          (inclusionToSphere K R A).comp (((peripheralAction h R A).toLinearMap.flip w).comp
            (aeval (threaded A detForm (0, 1))).toLinearMap)
        have h1 := Φ.map_smul (-1 : R) (Chebyshev.S R (n : ℤ))
        rw [neg_one_smul R (Chebyshev.S R (n : ℤ))] at h1
        simp only [Φ, LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply] at h1
        exact h1
      rw [e, Chebyshev.S_neg_sub_two]
      refine (hs _).trans
        ((congrArg (fun x : SphereSkeinModule R A => (-1 : R) • x) (hnat n)).trans ?_)
      refine (smul_comm _ _ _).trans
        (congrArg₂ (fun (r : R) (x : SphereSkeinModule R A) => r • x) ?_ (hs v).symm)
      rw [e2, neg_neg, add_comm]

/-- **The longitude relation.** -/
theorem inclusion_peripheralAction_longitude (k : ℤ) (v : KnotSkeinModule K R A) :
    inclusionToSphere K R A (peripheralAction h R A
        (aeval (threaded A detForm (0, 1)) (Chebyshev.S R k))
        (peripheralAction h R A (threaded A detForm (0, 1)) v)) =
      inclusionToSphere K R A (peripheralAction h R A
          (aeval (threaded A detForm (0, 1)) (Chebyshev.S R (k + 1))) v) +
        inclusionToSphere K R A (peripheralAction h R A
          (aeval (threaded A detForm (0, 1)) (Chebyshev.S R (k - 1))) v) := by
  have e : Chebyshev.S R k * X = Chebyshev.S R (k + 1) + Chebyshev.S R (k - 1) := by
    rw [Chebyshev.S_add_one]
    ring
  let Φ : R[X] →ₗ[R] SphereSkeinModule R A :=
    (inclusionToSphere K R A).comp (((peripheralAction h R A).toLinearMap.flip v).comp
      (aeval (threaded A detForm (0, 1))).toLinearMap)
  have h1 := Φ.map_add (Chebyshev.S R (k + 1)) (Chebyshev.S R (k - 1))
  rw [← e] at h1
  simp only [Φ, LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply] at h1
  rw [← h1, map_mul, map_mul, aeval_X, Module.End.mul_apply]

end Skein
