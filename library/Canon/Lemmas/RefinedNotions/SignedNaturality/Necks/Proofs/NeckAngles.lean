/-
The angles of the generators of a long neck.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.RegularNecks

/-!
# The angles of the generators of a long neck

A generator of the model is a generator of the surface and a crossing of two circles of the torus.
Its angles are those of the generator and that of the crossing.  The upper crossing of the first two
circles of a thin triple is odd.

## Main results

* `RefinedNotions.SignedNaturality.crossingFrame_overGenerator`: the angles.
* `RefinedNotions.SignedNaturality.floor_crossAngle`: the upper crossing.
* `RefinedNotions.SignedNaturality.addedSign_second`: the signs of the generators of the second and
  third families.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Orientation FurtherProofs.NeckTriangles
open FarFloer.Signs hiding crossAngle
open RefinedNotions.SignedNecks
open FloerTheory.TorusTwist (pointDiffeo pointDiffeo_mk)
open Supplements.ContactIndependence (withAngle)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.SignedNaturality

section Angles

variable {n : ℕ} (hn : 2 ≤ n) {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) {i j : Fin n}
include hn

/-- The parameters of a point of the torus of a family of the model. -/
theorem torusParam_gluePoint {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) {p : AngleTorus} (hp : p ∈ range (δ i)) :
    torusParam ((modelMultiDiagram D c hc hdis hδ).curve i) (gluePoint (oldMap c) (x, newMap c p)) =
      Fin.snoc (torusParam (D.curve i) x)
        (torusParam (fun _ : Fin 1 => δ i) (pointDiffeo.symm p) 0) := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  obtain ⟨t, rfl⟩ := hp
  have hJ := isJoinedFamily_model hc hdis hδ i
  have e : pointDiffeo.symm (δ i t) = SymmetricProductSpace.mk fun _ : Fin 1 => δ i t :=
    pointDiffeo.injective ((pointDiffeo.apply_symm_apply _).trans
      (pointDiffeo_mk fun _ => δ i t).symm)
  have h1 := torusParam_apply ((areCrossing_torus hn hδ).isSmoothFamily i).1 fun _ => t
  have h2 := torusParam_apply (D.isCurveFamily_curve i) σ
  have h3 := torusParam_apply ((modelMultiDiagram D c hc hdis hδ).isCurveFamily_curve i)
    (Fin.snoc σ t)
  have h4 : gluePoint (oldMap c) (SymmetricProductSpace.mk (fun k => D.curve i k (σ k)),
      newMap c (δ i t)) = SymmetricProductSpace.mk fun k =>
        (modelMultiDiagram D c hc hdis hδ).curve i k ((Fin.snoc σ t : Fin (D.d + 1) → Circle) k) :=
    gluePoint_mk_eq (fun k => (congrArg _ (Fin.snoc_castSucc _ _ _)).trans (hJ.castSucc k _))
      ((congrArg _ (Fin.snoc_last _ _)).trans (hJ.last _))
  rw [e, h1, h2]
  exact (congrArg (torusParam ((modelMultiDiagram D c hc hdis hδ).curve i)) h4).trans h3

/-- **The angles of a generator** of the model. -/
theorem crossingFrame_overGenerator (x : D.Generator i j) {p : AngleTorus}
    (hp : p ∈ range (δ i) ∩ range (δ j)) :
    (crossingFrame ((modelMultiDiagram D c hc hdis hδ).curve i)
      ((modelMultiDiagram D c hc hdis hδ).curve j) (overGenerator hc hdis hδ x hp).1).1 =
        withAngle ((crossingFrame (fun _ : Fin 1 => δ i) (fun _ => δ j) (pointDiffeo.symm p)).1 0)
          (crossingFrame (D.curve i) (D.curve j) x.1).1 := by
  have A := areCrossing_torus hn hδ
  have hs : pointDiffeo (pointDiffeo.symm p) = p := pointDiffeo.apply_symm_apply p
  exact (crossingFrame_join (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (A.isSmoothFamily i).1 (A.isSmoothFamily j).1
    ((modelMultiDiagram D c hc hdis hδ).isCurveFamily_curve i) (isJoinedFamily_model hc hdis hδ i)
    (isJoinedFamily_model hc hdis hδ j) x.2
    ⟨mem_torus_iff_pointDiffeo.2 (hs.symm ▸ hp.1), mem_torus_iff_pointDiffeo.2 (hs.symm ▸ hp.2)⟩
    (torusParam_gluePoint hn hc hdis hδ x.2.1 hp.1) (torusParam_gluePoint hn hc hdis hδ x.2.2 hp.2)).1

end Angles

variable {T : MarkedCircles}

/-- The parity of a generator of the model. -/
theorem endParity_overGenerator {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3}
    (x : D.Generator i j) {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j)) :
    endParity (crossingFrame ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (overGenerator hc hdis T.isTorusSystem x hp).1).1 =
        endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 +
          ((⌊crossAngle T i j p / π⌋ : ℤ) : ZMod 2) :=
  (congrArg endParity (crossingFrame_overGenerator (by norm_num) hc hdis T.isTorusSystem x hp)).trans
    (endParity_withAngle _ _)

/-- The slope of the thin circles at their upper crossing. -/
theorem deriv_thinHeight_neg_half_pi : deriv thinHeight (-(π / 2)) = 1 := by
  have h : thinHeight =ᶠ[nhds (-(π / 2))] fun θ => θ + π / 2 := by
    filter_upwards [Metric.ball_mem_nhds (-(π / 2)) (show (0 : ℝ) < 1 / 4 by norm_num)] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_neg_eq_add] at hθ
    simpa [thinHeight] using OneHandle.lensHeight_int_mul_pi_add 0 hθ.le
  rw [h.deriv_eq]
  simp

variable (hT : T.IsThinTriple)
include hT

/-- **The upper crossing** of the first two circles of a thin triple is odd. -/
theorem floor_crossAngle : ⌊crossAngle T 0 1 (AngleTorus.proj (-(π / 2 : ℝ))) / π⌋ = -1 := by
  have A := areCrossing_torus (by norm_num) T.isTorusSystem
  obtain ⟨-, t, ht⟩ := hT.crossing_mem
  have hx : pointDiffeo.symm (AngleTorus.proj (-(π / 2 : ℝ))) =
      SymmetricProductSpace.mk fun _ : Fin 1 => T.circle 1 t :=
    pointDiffeo.injective ((pointDiffeo.apply_symm_apply _).trans
      (ht.symm.trans (pointDiffeo_mk fun _ => T.circle 1 t).symm))
  have hp := torusParam_apply (A.isSmoothFamily 1).1 fun _ => t
  have key : (crossingRatio (fun _ : Fin 1 => T.circle 0) (fun _ => T.circle 1)
      (pointDiffeo.symm (AngleTorus.proj (-(π / 2 : ℝ)))) 0).im < 0 := by
    rw [crossingRatio, hx, hp]
    obtain ⟨h, R, q, h0, h1, hq, rfl⟩ := hT.exists_eq
    have e₀ (s : Circle) : velocity torusLower s = 1 := AngleTorus.deriv_chartAt_fst 1 s
    have et : t = Circle.exp (-(π / 2)) := congrArg Prod.fst ht
    show (velocity torusLower _ / velocity (thinLower h) t).im < 0
    rw [e₀, velocity_thinLower, et, Circle.arg_exp (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), deriv_thinHeight_neg_half_pi, one_div, Complex.inv_im]
    refine div_neg_of_neg_of_pos (by simpa using h0) (Complex.normSq_pos.2 fun h => ?_)
    simpa using congrArg Complex.re h
  rw [crossAngle, SignedNecks.crossingFrame_one, floor_arg_div_pi key.ne, if_pos key]

/-- **The signs of the generators** of the second and third families contain their parities. -/
theorem addedSign_second {D : MultiDiagram 3} (q : AngleTorus) (y : D.Generator 1 2) :
    addedSign T 1 2 q y =
      neckSign T q y * (-1) ^ (endParity (crossingFrame (D.curve 1) (D.curve 2) y.1).1).val := by
  rw [addedSign, if_pos rfl, paritySign, floor_crossAngle hT]
  congr 3
  push_cast
  rw [show (-1 : ZMod 2) = 1 from rfl, one_mul]

end RefinedNotions.SignedNaturality
