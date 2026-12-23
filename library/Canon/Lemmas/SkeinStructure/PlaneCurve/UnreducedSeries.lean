/-
The unreduced HOMFLY series of a closed braid as a trace.
-/
import Canon.Homfly.SeriesExpansion
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.QuantumSpecialization

/-!
# The unreduced HOMFLY series and the trace of braids

A homomorphism of `ℤ[a, a⁻¹]((q))` to a field which takes `a` to `v` and `q⁻¹ - q` to `s - s⁻¹`
takes the unreduced series of a link to its value in the plane, and that of a closed braid to
the framed trace of the braid at `x = v`, which does not see the framing.

## Main results

* `SkeinStructure.PlaneCurve.map_unreducedSeries`: the series of a link.
* `SkeinStructure.PlaneCurve.map_unreducedSeries_of_isClosure`: the series of a closed braid.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly
open LaurentPolynomial (T)
open scoped Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {K : Type*} [Field K] {v s : Kˣ} (φ : LaurentSeries (LaurentPolynomial ℤ) →+* K)

/-- **A homomorphism takes the unreduced series of a link to its value in the plane.** -/
theorem map_unreducedSeries (hv : φ (HahnSeries.C (T 1)) = (v : K))
    (hz : IsUnit ((s : K) - (s : K)⁻¹)) (hs : φ qInvSubQ.val = (s : K) - (s : K)⁻¹) {k : ℕ}
    (L : Knot.Link (𝓡 3) R3 k.succ) :
    φ (unreducedSeries L.toSphere) = linkValue v hz L := by
  set e : LaurentPolynomial (LaurentPolynomial ℤ) →+* K :=
    φ.comp (LaurentPolynomial.eval₂ HahnSeries.C qInvSubQ) with he
  have hT : e (T 1) = (s : K) - (s : K)⁻¹ := by
    rw [he, RingHom.comp_apply, LaurentPolynomial.eval₂_T, zpow_one, hs]
  have hP := polynomial_isHomflyPolynomial.map e (IsRegular.of_ne_zero (hT ▸ hz.ne_zero)).left
  have hu : Units.map (e : LaurentPolynomial (LaurentPolynomial ℤ) →* K) laurentV⁻¹ = v⁻¹ := by
    rw [map_inv]
    refine congrArg (·⁻¹) (Units.ext ?_)
    show e (LaurentPolynomial.C (T 1)) = (v : K)
    rw [he, RingHom.comp_apply, LaurentPolynomial.eval₂_C, hv]
  rw [hu, hT] at hP
  have hvi : φ (HahnSeries.C (T (-1))) = (v : K)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hv, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, map_one, map_one]
  rw [linkValue_eq_mul_homfly v hz hP k L, unreducedSeries, reducedSeries, map_mul, map_mul,
    map_sub, map_sub, hv, hvi, map_units_inv φ qInvSubQ, hs, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, hz.unit_spec]
  show _ * _ * e (polynomial L.toSphere) = _
  ring

/-- **A homomorphism takes the unreduced series of a closed braid to the trace of the braid.** -/
theorem map_unreducedSeries_of_isClosure (hv : φ (HahnSeries.C (T 1)) = (v : K))
    (hv2 : (v : K) ^ 2 ≠ 1) (hz : IsUnit ((s : K) - (s : K)⁻¹))
    (hs : φ qInvSubQ.val = (s : K) - (s : K)⁻¹) {n k : ℕ} {β : Braid.BraidGroup n}
    {L : Knot.Link (𝓡 3) R3 k.succ} (hL : Braid.IsClosure β L) :
    φ (unreducedSeries L.toSphere) = skeinTrace v v s n (SkeinAlgebra.ofBraid _ _ β) := by
  let _ : Invertible (1 : K) := invertibleOne
  have htr := Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace
    ((s : K) - (s : K)⁻¹) 1 (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)))
  rw [map_unreducedSeries φ hv hz hs L, linkValue_eq_of_isClosure v s hz hv2 htr hL,
    skeinTrace_ofBraid v v s htr]

end SkeinStructure.PlaneCurve
