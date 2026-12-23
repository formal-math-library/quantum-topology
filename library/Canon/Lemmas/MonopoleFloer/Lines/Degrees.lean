/-
The dimension of monopoles on lines and the degrees of their limits.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeDimension
import Canon.Lemmas.MonopoleFloer.Lines.Basic

/-!
# Degrees along lines

The dimension of the monopoles on a line is the difference of the degrees of their limits plus a
number that does not depend on the perturbations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_hasDimension`: this dimension.
-/

open scoped Manifold ContDiff Quaternion
open Manifold MonopoleFloer Module MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- **The dimension and the degrees** along a line. -/
theorem exists_hasDimension (V : D.Line D' f f') : ∃ m : ℤ, ∀ (c : D.Change) (c' : D'.Change)
    {Λ Φ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : V.bundle.Family Λ}
    {C : Λ → (ℝ × Y → PairSpace) → Φ} {l : Λ} {v : ℝ × Y → PairSpace}
    {x : MonopoleFloer.Field D.Slice} {y : MonopoleFloer.Field D'.Slice} {k k' : ℤ},
    P.IsAdapted (SpincBundle.Ends.toEnd (V.change c c').ends) →
    (∀ y, ((P.metric l).toFun y).PosDef) → V.bundle.theory.IsCondition C →
    c.datum.IsNondegenerate x → c'.datum.IsNondegenerate y →
    c.datum.HasDegree x k → c'.datum.HasDegree y k' →
    SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd (V.change c c').ends) v
      (Sum.rec (fun _ => x) fun _ => y) →
    (P.problem C).HasDimension (l, v) (k - k' + m + finrank ℝ Λ - finrank ℝ Φ) := by
  obtain ⟨t₁, h1⟩ := D.exists_forall_hasFlow_iff
  obtain ⟨t₁', h1'⟩ := D'.exists_forall_hasFlow_iff
  obtain ⟨t₂, h2⟩ := D.exists_forall_isSliceOperator_unperturbed
  obtain ⟨t₂', h2'⟩ := D'.exists_forall_isSliceOperator_unperturbed
  obtain ⟨t, ht1, ht1', ht2, ht2'⟩ : ∃ t, t₁ ≤ t ∧ t₁' ≤ t ∧ t₂ ≤ t ∧ t₂' ≤ t :=
    ⟨max (max t₁ t₁') (max t₂ t₂'), by simp⟩
  have hc (D : SliceDatum) :
      IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have hV : IsEndSystem V.ends.time fun k =>
    (SpincBundle.Ends.toEnd V.ends k).toMetricEnd := V.ends.isEndSystem
  obtain ⟨w, R, hw, hwt⟩ := V.bundle.exists_isSmooth_eq hV
    (x := fun _ => (0, fun _ => (t : ℍ[ℝ]))) fun k => hc _
  have hm := SpincBundle.memLp_pairProduct (S := V.bundle) (u := w) ⟨hw,
    (SpincBundle.isBounded_of_forall_eq hV hw (fun k => hc _) hwt).exists_bound.imp
      fun C hC y => (hC y).1⟩
  let A := V.bundle.pairs.diracOperator pairSymbol (fieldMulL V.frame.volume _ hm)
  refine ⟨A.toLinearMap.index, ?_⟩
  intro c c' Λ Φ _ _ _ _ _ _ P C l v x y k k' hP hl hC hx hy hk hk' hv
  have hV' : IsEndSystem (V.change c c').ends.time fun k =>
    (SpincBundle.Ends.toEnd (V.change c c').ends k).toMetricEnd := (V.change c c').ends.isEndSystem
  refine SpincBundle.Family.hasDimension_of_boundedFlow hV' hP
    (d := Sum.rec (fun _ => k) fun _ => k') ?_ hw (R' := R) (t := t) ?_ ?_ ?_ hm hl hC hv ?_
  · rintro (_ | _)
    exacts [hx, hy]
  · rintro (_ | _) s hs
    exacts [hwt (.inl ()) s hs, hwt (.inr ()) s hs]
  · rintro (_ | _) hs
    exacts [h2 t ht2 hs, h2' t ht2' hs]
  · rintro (_ | _)
    exacts [(h1 t ht1 k _ (zeroPart_mem_symmOps (D := c.datum) hx.1.smooth)).1 hk,
      (h1' t ht1' k' _ (zeroPart_mem_symmOps (D := c'.datum) hy.1.smooth)).1 hk']
  · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    push_cast
    show _ = (A.toLinearMap.index : ℝ) - (-1 * k + 1 * k')
    ring

end FurtherProofs.MonopoleKnot.SliceDatum.Line
