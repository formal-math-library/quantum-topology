/-
The gauge directions are non-zero on a connected manifold of infinite volume.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.WeakPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection

/-!
# The gauge direction determines the function

The gauge direction of a function `k` contains `2 dk`.  So on a connected manifold of infinite
volume it vanishes for `k = 0` alone, whatever the configuration.

## Main results

* `SeibergWitten.Cylinder.eq_zero_of_gaugeImage_eq_zero`: injectivity.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c : M → C₇}
  {hc : MemLp (linearizationField he u c) ∞ (frameVolume e)}

/-- **The gauge direction of a non-zero function is not zero** on a connected manifold of infinite
volume. -/
theorem eq_zero_of_gaugeImage_eq_zero (hvol : frameVolume e univ = ⊤)
    {k : ↥(frameSobolevJets ℝ he)} (hk : gaugeImage he u c hc k = 0) : k = 0 := by
  have hd : ∀ᵐ x ∂frameVolume e, (k.1 x).2 = 0 := by
    filter_upwards [coeFn_gaugeImage hc k, Lp.coeFn_zero TripleSpace 2 (frameVolume e)]
      with x hx hx0
    rw [hk, hx0] at hx
    have h := congrArg (fun z => z.2.1) (tripleEquiv.injective (hx.symm.trans (map_zero _).symm))
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have h1 : (fun x => (k.1 x).1) =ᵐ[frameVolume e] 0 :=
    ae_eq_zero_of_isWeakFrameDeriv_zero hvol (he := he) (Lp.memLp k.1).fst fun i =>
      (k.2 i).congr (ae_of_all _ fun _ => rfl) (hd.mono fun x hx => congrFun hx i)
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hd, h1, Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h2 h3 h4
  rw [show ((0 : ↥(frameSobolevJets ℝ he)) : Lp (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)) = 0 from rfl,
    h4]
  exact Prod.ext h3 h2

end SeibergWitten.Cylinder

end
