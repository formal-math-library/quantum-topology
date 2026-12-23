/-
The values of a path of monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair

/-!
# Continuous paths of monopoles

The members of a path of monopoles change continuously in all Sobolev norms. So their values are
continuous functions of the time and the point of the three-manifold.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.continuousOn`
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {τ : ℝ → V}
  {Z : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y}

/-- **The values of a path of monopoles** are continuous in both variables. -/
theorem IsMonopolePath.continuousOn (h : P.IsMonopolePath τ Z z) :
    ContinuousOn (fun p : ℝ × Y => ((z p.1).1 p.2, (z p.1).2 p.2)) (Icc 0 1 ×ˢ univ) := by
  borelize Y
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsSmoothField (z t) := (h.1 t ht).2.1.1.smooth
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm (P.isLocalFrameOn (τ 0))
  rintro ⟨t, y⟩ ⟨ht, -⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : Tendsto Prod.fst (𝓝[Icc 0 1 ×ˢ univ] (t, y)) (𝓝[Icc 0 1] t) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst
  have h2 := Tendsto.const_mul C (h.2 t ht 2)
  rw [mul_zero] at h2
  have h3 : Tendsto (fun p : ℝ × Y => ((z t).1 p.2, (z t).2 p.2)) (𝓝[Icc 0 1 ×ˢ univ] (t, y))
      (𝓝 ((z t).1 y, (z t).2 y)) :=
    ((((hs t ht).1.continuous.prodMk (hs t ht).2.continuous).comp continuous_snd).tendsto
      (t, y)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (h2.eventually_lt_const (half_pos hε)),
    Metric.tendsto_nhds.1 h3 _ (half_pos hε), self_mem_nhdsWithin] with p h4 h5 hp
  obtain ⟨h6, h7⟩ := hC' (z p.1 - z t) ⟨(hs _ hp.1).1.sub (hs t ht).1,
    (hs _ hp.1).2.sub (hs t ht).2⟩ p.2
  refine (dist_triangle _ ((z t).1 p.2, (z t).2 p.2) _).trans_lt ?_
  have h8 : dist ((z p.1).1 p.2, (z p.1).2 p.2) ((z t).1 p.2, (z t).2 p.2) < ε / 2 := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (h6.trans_lt h4) (h7.trans_lt h4)
  linarith

end FurtherProofs.MonopoleKnot.DataPath
