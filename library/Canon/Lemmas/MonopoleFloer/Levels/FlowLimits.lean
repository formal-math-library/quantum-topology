/-
The limits of flow lines of the perturbed Chern-Simons-Dirac functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# Limits of flow lines

If smooth functions converge uniformly with all derivatives along a frame, then the limit is smooth.
So a flow line tends to smooth pairs at both ends, and the functional at the gauge transforms of
these pairs does not increase.

## Main results

* `FurtherProofs.MonopoleKnot.TendsToField.isSmoothField`: **limits of pairs**.
* `FurtherProofs.MonopoleKnot.SliceDatum.functional_gaugeField_le_of_isFlowLine`: **the functional
  at the ends of a flow line**.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Limits

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l : Filter ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
include he

/-- Sequences whose derivatives converge uniformly are Cauchy sequences. -/
private theorem isSupCauchy_of_forall {f : ℕ → Y → V} (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f n))
    {G : List (Fin 3) → Y → V} (h : ∀ w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y,
      ‖iteratedFrameDeriv e w (f n) y - G w y‖ < ε) (k : ℕ) : IsSupCauchy e univ k f := by
  induction k generalizing f G with
  | zero =>
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact Eventually.of_forall fun _ => le_top
    have h1 := h [] (ε.toReal / 2) (half_pos (ENNReal.toReal_pos hε.ne' hε'))
    rw [← prod_atTop_atTop_eq]
    filter_upwards [h1.prod_mk h1] with p hp
    refine iSup₂_le fun y _ => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_of_le_toReal
      ((norm_sub_le_norm_sub_add_norm_sub _ (G [] y) _).trans ?_)
    rw [norm_sub_rev (G [] y)]
    exact (add_lt_add (hp.1 y) (hp.2 y)).le.trans_eq (add_halves _)
  | succ k ih =>
    have h1 (i : Fin 3) : Tendsto (fun p : ℕ × ℕ => supSize e univ k
        (frameDeriv e i (f p.1 - f p.2))) atTop (𝓝 0) := by
      have h2 := contMDiff_totalSpace_of_isLocalFrameOn he i
      refine (ih (fun t => contMDiff_frameDeriv h2 (hf t)) (G := fun w => G (w ++ [i]))
        fun w => ?_).congr fun p => ?_
      · simpa [iteratedFrameDeriv] using h (w ++ [i])
      · exact congrArg _ (foldr_frameDeriv_sub he (hf p.1) (hf p.2) [i]).symm
    have h3 := Tendsto.add (ih hf h) (tendsto_finsetSum Finset.univ fun i _ => h1 i)
    simpa [IsSupCauchy, IsSupClose, supSize_succ] using h3

variable [T2Space Y] [CompactSpace Y]

/-- **Smooth limits** of smooth functions are smooth. -/
theorem contMDiff_of_tendsSmoothly [CompleteSpace V] [l.NeBot] [l.IsCountablyGenerated]
    {f : ℝ → Y → V} {g : Y → V} (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f t))
    (h : TendsSmoothly e l f g) : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g := by
  obtain ⟨τ, hτ⟩ := exists_seq_tendsto l
  obtain ⟨g', hg', h1⟩ := exists_limit_of_isSupCauchy he (fun n => hf (τ n)) isOpen_univ
    isClosed_univ subset_rfl fun k K _ _ => (isSupCauchy_of_forall he (fun n => hf (τ n))
      (fun w ε hε => hτ.eventually (h w ε hε)) k).mono (subset_univ K)
  rwa [funext fun y => tendsto_nhds_unique ((tendsto_of_tendsSmoothly h y).comp hτ)
    ((h1 0 univ subset_rfl isCompact_univ).tendsto_apply (mem_univ y))]

/-- **Smooth limits** of smooth pairs are smooth. -/
theorem TendsToField.isSmoothField [l.NeBot] [l.IsCountablyGenerated]
    {x : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t))
    (h : TendsToField e l z x) : IsSmoothField x :=
  ⟨contMDiff_of_tendsSmoothly he (fun t => (hz t).1) h.1,
    contMDiff_of_tendsSmoothly he (fun t => (hz t).2) h.2⟩

end Limits

/-- **The functional at the ends of a flow line**, after a gauge transformation. -/
theorem SliceDatum.functional_gaugeField_le_of_isFlowLine {D : SliceDatum}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) :
    D.functional (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g y) ≤
      D.functional (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x) := by
  have hs := isSmoothField_slice hz.smooth
  have hx := hz.tendsto_atBot.isSmoothField D.isLocalFrameOn hs
  have hy := hz.tendsto_atTop.isSmoothField D.isLocalFrameOn hs
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  exact D.functional_le_of_isFlowLine (isSmoothField_gaugeField hn hg hx)
    (isSmoothField_gaugeField hn hg hy)
    (hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame hx hy hg)

end FurtherProofs.MonopoleKnot
