/-
The dimension of monopoles on cylinders whose metrics move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeDimension
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.MonopoleFloer.Lines.Basic

/-!
# Dimensions on moving cylinders

On a cylinder whose metric moves for a bounded time the constant spinors of the slices are one
spinor.  So the dimension of the monopoles is the difference of the degrees of their limits, as on
the cylinders themselves.  Neither the perturbations nor the beginning of the ends matter.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.hasDimension_of_hasDegree`: this dimension.
-/

open scoped ContDiff Manifold Quaternion
open Manifold MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V}

/-- **The dimension** of the monopoles on a moving cylinder is the difference of the degrees of
their limits, for any perturbations and allowed pairs, and also if the ends begin at other times. -/
theorem hasDimension_of_isShift (hPQ : P.direction = Q.direction) {s s' : V}
    {c : (Q.datum s).Change} {c' : (Q.datum s').Change} {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ τ < -R, P.frame τ = Q.frame s) (hs' : ∀ τ > R, P.frame τ = Q.frame s')
    {W : P.lineSpinors.Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum}
    (hW : (SpincBundle.Cobordism.change (D := Q.datum s) (D' := Q.datum s')
      (P.lineEnds hPQ hR hs hs' (Q.isTame s) (Q.isTame s')) c c').IsShift W) {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {F : P.lineSpinors.Family Λ}
    (hF : F.IsCylindrical W) {C : Λ → (ℝ × Y → PairSpace) → Φ}
    (hC : P.lineSpinors.theory.IsCondition C) {l : Λ} {v : ℝ × Y → PairSpace}
    {x y : MonopoleFloer.Field Y} (hx : c.datum.IsNondegenerate x)
    (hy : c'.datum.IsNondegenerate y) {k k' : ℤ} (hk : c.datum.HasDegree x k)
    (hk' : c'.datum.HasDegree y k') (hv : SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) v (fun
      | .inl _ => x
      | .inr _ => y)) :
    (F.problem C).HasDimension (l, v) (k - k' + finrank ℝ Λ - finrank ℝ Φ) := by
  obtain ⟨a, R, hW⟩ := hW
  refine SpincBundle.Family.hasDimension_of_hasDegree W.isEndSystem
    (φ := fun p => toSpinor (P.datum 0).isLocalFrameOn (P.datum 0).contMDiff_field
      (P.datum 0).field_ne_zero 1 p.2) (R' := R) (d := fun
        | .inl _ => k
        | .inr _ => k') ?_ ?_ ?_ hF.hasEnds.isAdapted (by rintro (_ | _); exacts [hx, hy])
          (by rintro (_ | _); exacts [hk, hk']) (hF.posDef l) hC hv ?_
  · exact (isSmooth_cylinder_toSpinor (P.datum 0).isLocalFrameOn (P.datum 0).contMDiff_field
      (P.datum 0).field_ne_zero (Φ := fun _ => 1)).2 contMDiff_const
  · exact fun p => (norm_toSpinor _ _ _).trans norm_one
  · have h1 (r : V) (t : ℝ) (w : Y) : spinorPair (toSpinor (P.datum 0).isLocalFrameOn
        (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero 1 w) =
          (Q.datum r).pathEquiv (0, fun _ => (0, fun _ => 1)) (t, w) := by
      rw [P.pathEquiv_datum hPQ r 0]
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
      exact Fin.cases rfl (fun i => (zero_div 2).symm) i
    let f (p : ℝ × Y) := spinorPair (toSpinor (P.datum 0).isLocalFrameOn
      (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero 1 p.2)
    rintro (_ | _) t ht w
    exacts [(congrArg f (hW (.inl ()) (t, w) ht)).trans (h1 s t w),
      (congrArg f (hW (.inr ()) (t, w) ht)).trans (h1 s' t w)]
  · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Int.cast_sub]
    show (k : ℝ) - k' = -(-1 * k + 1 * k')
    ring

/-- The same with the ends of the moving cylinder. -/
theorem hasDimension_of_hasDegree (hPQ : P.direction = Q.direction) {s s' : V}
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame (Q.datum s).isLocalFrameOn (Q.datum s).field q)
    (hq' : IsTame (Q.datum s').isLocalFrameOn (Q.datum s').field q') {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ τ < -R, P.frame τ = Q.frame s) (hs' : ∀ τ > R, P.frame τ = Q.frame s') {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {F : P.lineSpinors.Family Λ}
    (hF : F.IsCylindrical (P.lineEnds hPQ hR hs hs' hq hq')) {C : Λ → (ℝ × Y → PairSpace) → Φ}
    (hC : P.lineSpinors.theory.IsCondition C) {l : Λ} {v : ℝ × Y → PairSpace}
    {x y : MonopoleFloer.Field Y} (hx : ((Q.datum s).perturb hq).IsNondegenerate x)
    (hy : ((Q.datum s').perturb hq').IsNondegenerate y) {k k' : ℤ}
    (hk : ((Q.datum s).perturb hq).HasDegree x k) (hk' : ((Q.datum s').perturb hq').HasDegree y k')
    (hv : SpincBundle.IsAsymptotic (P.lineEnds hPQ hR hs hs' hq hq').toEnd v (fun
      | .inl _ => x
      | .inr _ => y)) :
    (F.problem C).HasDimension (l, v) (k - k' + finrank ℝ Λ - finrank ℝ Φ) :=
  P.hasDimension_of_isShift hPQ (c := ⟨q, hq, _, (Q.datum s).gaugeField_mem⟩)
    (c' := ⟨q', hq', _, (Q.datum s').gaugeField_mem⟩) hR hs hs'
    (W := P.lineEnds hPQ hR hs hs' hq hq') ⟨fun _ => 0, 0, fun k p _ => by
      rw [mul_zero, add_zero]
      rcases k with k | k <;> rfl⟩ hF hC hx hy hk hk' hv

end FurtherProofs.MonopoleKnot.DataPath
