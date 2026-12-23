/-
The limits of operators at monopoles which move continuously.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.MonopoleFloer.Signs.PairTerms

/-!
# Limits which move continuously

The metric and the one-form of a datum move along a path.  Each monopole gives a limit of operators
over the cylinder.  If the monopoles move continuously, then so do their limits.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.isMovingLimit_of_tendsto`
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The limit of a monopole is the part of order zero of its extended Hessian. -/
private theorem SliceDatum.IsLimitAt.isPairTerm {D : SliceDatum} {v : D.Slice → Fin 3 → ℝ}
    {x : MonopoleFloer.Field D.Slice} {s : D.Limit} (h : D.IsLimitAt v x s) :
    D.IsPairTerm (fun _ => (v, 0)) x s.term := by
  obtain ⟨h, hx, t, ht, rfl⟩ := h
  have h1 : Limit.term (.inl t) = (D.perturb h).limitTerm hx := congrArg Prod.snd ht
  rw [h1]
  exact isPairTerm_limitTerm (D := D.perturb h) hx

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- **The limits of monopoles** which move continuously do so, too. -/
theorem isMovingLimit_of_tendsto {z : ℝ → MonopoleFloer.Field Y} (hzt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
      Tendsto (fun p => fieldNorm (P.datum 0).frame k (z p - z t)) (𝓝[Icc 0 1] t) (𝓝 0))
    {x : ∀ v : unitInterval, (P.datum v).Limit}
    (hx : ∀ v : unitInterval, (P.datum v).IsLimitAt (P.form v) (z v) (x v)) :
    P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) x := by
  have hs (v : unitInterval) : IsSmoothField (z v) := (hx v).isPairTerm.2.1
  have h1 (v : unitInterval) : (P.sliceChange v 0).arrowCongr (P.sliceChange v 0) (x v).term =
      (P.datum 0).limitTerm (hs v) :=
    (congrArg _ ((hx v).isPairTerm.eq (SliceDatum.isPairTerm_limitTerm (D := P.datum v) (hs v))
      fun _ _ => rfl)).trans (P.arrowCongr_limitTerm _ _ _)
  obtain ⟨C, hC, h2⟩ := (P.datum 0).exists_norm_isPairTerm_sub_le
  obtain ⟨K, hK, h3⟩ := exists_norm_le_fieldNorm (P.datum 0).isLocalFrameOn
  refine (continuous_congr h1).2 (continuous_iff_continuousAt.2 fun v => ?_)
  have h4 : Tendsto (fun p : unitInterval =>
      C * (K * fieldNorm (P.datum 0).frame 2 (z p - z v))) (𝓝 v) (𝓝 0) := by
    have h := (hzt v v.2 2).comp (tendsto_nhdsWithin_iff.2
      ⟨continuous_subtype_val.tendsto v, .of_forall fun p : unitInterval => p.2⟩)
    simpa using (h.const_mul K).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h4
  refine h2 (SliceDatum.isPairTerm_limitTerm (hs p)) (SliceDatum.isPairTerm_limitTerm (hs v))
    (mul_nonneg hK (Real.sqrt_nonneg _)) (h3 _ (isSmoothField_sub (hs p) (hs v))) fun w _ => ?_
  have h5 (x : MonopoleFloer.Field Y) : fieldDerivative (P.datum 0).perturbation ![w] x = 0 :=
    fieldDerivative_const_succ ..
  rw [h5, h5, sub_zero, fieldNorm_zero_field (P.datum 0).isLocalFrameOn]
  exact mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end DataPath

end FurtherProofs.MonopoleKnot
