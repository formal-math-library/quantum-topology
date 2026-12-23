/-
Twice the charge between the sides as the two edges of a corner.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermReading
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.PushedEdge

/-!
# The charge between the sides as two edges

In straightened coordinates minus twice the mean of the charge, at a point mirrored to the second
side and a point of the first, is the sum of the edge of the pair in the two orders, with the sign
of the coordinates as factor.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.cornerEdge`: the edge of a pair in an order.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.neg_two_smul_meanPullback_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function AngularForm
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold)
open QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation (IsSeamFrame)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ} {g : Coord N → ℝ} {U : Set (Coord (n + 2))} {G : Coord (n + 2) → Coord N}
  {ν : Coord N}

/-- **The edge of a pair** with the first point mirrored, read in the order `o`. -/
def cornerEdge (g : Coord N → ℝ) (U : Set (Coord (n + 2))) (G : Coord (n + 2) → Coord N)
    (ν : Coord N) (o : Bool) (cd : Coord (n + 2) → ℝ) (y : Coord (n + 2) × Coord (n + 2)) :
    (Coord (n + 2) × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  (scaledDirect (seamMap G ν (heightForm (n + 1))) (imageDeriv G ν)
      (fieldAngular g U cd (imageDeriv G ν)) 1 0 (readOrder o y).1
      (readOrder o y).2).compContinuousLinearMap
    ((0 : Coord (n + 2) × Coord (n + 2) →L[ℝ] Coord (n + 2)).prod (readOrder o))

/-- With a constant factor it is the angular form of the difference in that order. -/
theorem cornerEdge_apply (o : Bool) (c : ℝ) (y : Coord (n + 2) × Coord (n + 2))
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) :
    cornerEdge g U G ν o (fun _ => c) y v =
      pairAngular g U c G ν (readOrder o y) fun i => readOrder o (v i) := by
  simp only [cornerEdge, pairAngular, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, scaledDirect_apply, seamMap, seamImage, one_smul, zero_add]
  simp

/-- The angular form of a difference is linear in the factor. -/
theorem pairAngular_mul (a c : ℝ) (p : Coord (n + 2) × Coord (n + 2)) :
    pairAngular g U (a * c) G ν p = a • pairAngular g U c G ν p := by
  simp only [pairAngular, fieldAngular, mul_smul]
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM _).map_smul a _

variable {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → Coord N} {t : P.M → ℝ} {W : Set P.M}
  (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hs : ∀ x, A.s x = 0) {y₀ : P.M} {ψ : Coord (n + 2) → Coord (n + 2)}
  (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) y₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U W)
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ x)) = heightForm (n + 1) x)
  (hEq : EqOn G (es ∘ (extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U) {S₀ : ℝ}

include hfr heW hs hU hψ hinj hψt hψW hℓ hEq in
/-- **Minus twice the charge is the sum of the two edges.** -/
theorem neg_two_smul_meanPullback_eq {x y : Coord (n + 2)} (hx : mirror x ∈ U) (hy : y ∈ U)
    (hxy : rangeProj (imageDeriv G ν y) (seamImage G ν (mirror x) - seamImage G ν y) ≠ 0)
    (hyx : rangeProj (imageDeriv G ν (mirror x))
      (seamImage G ν y - seamImage G ν (mirror x)) ≠ 0)
    (hSx : straightSign A y₀ ψ (mirror x) = S₀) (hSy : straightSign A y₀ ψ y = S₀)
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) :
    -2 * chartReading y₀ ψ (meanPullback A A.e A.e) (mirror x, y)
        (fun i => (mirror (v i).1, (v i).2)) =
      cornerEdge A.g U G ν false (fun _ => -S₀) (x, y) v +
        cornerEdge A.g U G ν true (fun _ => -((-1) ^ n * S₀)) (x, y) v := by
  rw [chartReading_meanPullback hfr heW hs hU hψ hinj hψt hψW hℓ hEq hx hy hxy hyx hSx hSy,
    cornerEdge_apply, cornerEdge_apply, show -S₀ = -1 * S₀ by ring,
    show -((-1 : ℝ) ^ n * S₀) = -(-1) ^ n * S₀ by ring, pairAngular_mul, pairAngular_mul,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
  simp only [smul_eq_mul, readOrder, mirrorFst, cond_true, cond_false,
    show (-1 : ℝ) ^ (n + 2) = (-1) ^ n by rw [pow_succ, pow_succ]; ring]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_prodMap',
    ContinuousLinearMap.id_apply, Prod.map, Prod.swap_prod_mk]
  ring

end QuantisationTheory.BVBFV.CrossPropagator

end
