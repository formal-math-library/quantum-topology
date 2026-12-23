/-
The joined propagator with values on the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairDifferential

/-!
# The joined propagator on the seam

At a pair with one point on the seam the joined propagator is given the value of the propagator of
the piece of the other point at the copy of the seam point in it, on the projected vectors: for the
first point when the other lies in the first piece, for the second when it lies in the second.  All
other pairs with a point on the seam get zero.

## Main definitions

* `QuantisationTheory.BVBFV.seamExtendedEta`: the values.

## Main results

* `QuantisationTheory.BVBFV.seamExtendedEta_off`, `seamExtendedEta_seam_inl`,
  `seamExtendedEta_seam_inr`, `seamExtendedEta_inl_seam`, `seamExtendedEta_inr_seam`,
  `seamExtendedEta_seam_seam`: the cases.
* `QuantisationTheory.BVBFV.eq_comp_prodMap_of_comp_eq`: forms read through inverse differentials.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A form is the pulled back one read through left inverses of bijective maps. -/
theorem eq_comp_prodMap_of_comp_eq {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {q : ℕ} {A : E →L[ℝ] F} {B : E' →L[ℝ] F'}
    {D : F →L[ℝ] E} {D' : F' →L[ℝ] E'} (hA : Bijective A) (hB : Bijective B)
    (hD : ∀ v, D (A v) = v) (hD' : ∀ v, D' (B v) = v) {a : (F × F') [⋀^Fin q]→L[ℝ] ℝ}
    {b : (E × E') [⋀^Fin q]→L[ℝ] ℝ} (h : a.compContinuousLinearMap (A.prodMap B) = b) :
    a = b.compContinuousLinearMap (D.prodMap D') := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  choose v hv using fun i => hA.2 (w i).1
  choose v' hv' using fun i => hB.2 (w i).2
  obtain rfl : w = fun i => (A (v i), B (v' i)) := funext fun i => Prod.ext (hv i).symm (hv' i).symm
  rw [← h]
  simp [comp_def, Prod.map, hD, hD']

/-- The inverse of a bijective map is a left inverse. -/
theorem inverse_apply_of_bijective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {A : E →L[ℝ] F}
    (hA : Bijective A) (v : E) : A.inverse (A v) = v := by
  obtain ⟨e, rfl⟩ : ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = A := by
    have : FiniteDimensional ℝ F := (LinearEquiv.ofBijective A.toLinearMap hA).finiteDimensional
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  (p : P.M → G.S) (eta : P.PairForm n)

/-- The differential of the foot, into the seam. -/
def footTangent (x : P.M) : PointVector n →L[ℝ] SeamVector n :=
  mfderiv (𝓡∂ (n + 1)) (𝓡 n) p x

open Classical in
/-- **The joined propagator with its values on the seam.** -/
def seamExtendedEta : P.PairForm n := fun x =>
  if x.1 ∈ range G.seam then
    if x.2 ∈ range G.seam then 0
    else show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      joinedValue G (fun y => (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
          c₁.gaugeData.eta (seamPointFst G (p x.1), y)).compContinuousLinearMap
        (((seamTangentFst G (p x.1)).comp (footTangent G p x.1)).prodMap
          (foldTangentFst G y).inverse)) (fun _ => 0) x.2
  else if x.2 ∈ range G.seam then show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
    joinedValue G (fun _ => 0) (fun y => (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        c₂.gaugeData.eta (y, seamPointSnd G (p x.2))).compContinuousLinearMap
      ((foldTangentSnd G y).inverse.prodMap
        ((seamTangentSnd G (p x.2)).comp (footTangent G p x.2)))) x.1
  else eta x

variable {x y : P.M}

/-- Off the seam it is the propagator. -/
theorem seamExtendedEta_off {z : P.M × P.M} (h₁ : z.1 ∉ range G.seam) (h₂ : z.2 ∉ range G.seam) :
    seamExtendedEta G c₁ c₂ p eta z = eta z := by
  exact (if_neg h₁).trans (if_neg h₂)

/-- A seam point and a point of the first piece. -/
theorem seamExtendedEta_seam_inl (hx : x ∈ range G.seam) {y : P₁.M}
    (hy : y ∉ range (seamPointFst G)) :
    seamExtendedEta G c₁ c₂ p eta (x, G.fold (Sum.inl y)) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        c₁.gaugeData.eta (seamPointFst G (p x), y)).compContinuousLinearMap
      (((seamTangentFst G (p x)).comp (footTangent G p x)).prodMap
        (foldTangentFst G y).inverse) := by
  have h : G.fold (Sum.inl y) ∉ range G.seam := inl_notMem_preimage_seam G hy
  refine (if_pos hx).trans ((if_neg h).trans ?_)
  exact joinedValue_inl (α := (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
    G _ _ hy

/-- A seam point and a point of the second piece. -/
theorem seamExtendedEta_seam_inr (hx : x ∈ range G.seam) {y : P₂.M}
    (hy : y ∉ range (seamPointSnd G)) :
    seamExtendedEta G c₁ c₂ p eta (x, G.fold (Sum.inr y)) = 0 := by
  have h : G.fold (Sum.inr y) ∉ range G.seam := inr_notMem_preimage_seam G hy
  refine (if_pos hx).trans ((if_neg h).trans ?_)
  exact joinedValue_inr (α := (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
    G _ _ hy

/-- A point of the first piece and a seam point. -/
theorem seamExtendedEta_inl_seam {x : P₁.M} (hx : x ∉ range (seamPointFst G))
    (hy : y ∈ range G.seam) :
    seamExtendedEta G c₁ c₂ p eta (G.fold (Sum.inl x), y) = 0 := by
  have h : G.fold (Sum.inl x) ∉ range G.seam := inl_notMem_preimage_seam G hx
  refine (if_neg h).trans ((if_pos hy).trans ?_)
  exact joinedValue_inl (α := (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
    G _ _ hx

/-- A point of the second piece and a seam point. -/
theorem seamExtendedEta_inr_seam {x : P₂.M} (hx : x ∉ range (seamPointSnd G))
    (hy : y ∈ range G.seam) :
    seamExtendedEta G c₁ c₂ p eta (G.fold (Sum.inr x), y) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        c₂.gaugeData.eta (x, seamPointSnd G (p y))).compContinuousLinearMap
      ((foldTangentSnd G x).inverse.prodMap
        ((seamTangentSnd G (p y)).comp (footTangent G p y))) := by
  have h : G.fold (Sum.inr x) ∉ range G.seam := inr_notMem_preimage_seam G hx
  refine (if_neg h).trans ((if_pos hy).trans ?_)
  exact joinedValue_inr (α := (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
    G _ _ hx

/-- Two seam points. -/
theorem seamExtendedEta_seam_seam (hx : x ∈ range G.seam) (hy : y ∈ range G.seam) :
    seamExtendedEta G c₁ c₂ p eta (x, y) = 0 := by
  exact (if_pos hx).trans (if_pos hy)

end QuantisationTheory.BVBFV

end
