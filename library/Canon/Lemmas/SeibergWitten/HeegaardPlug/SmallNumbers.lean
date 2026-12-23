/-
Small numbers for the crossings of two families of curves and the short orbit of a plug.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLabel
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Small numbers

Small numbers are fine for a field of a plug: the discs of such a radius about the finitely many
crossings of the curves are disjoint, and the points where the exponential of the complex time is
small lie near the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_isFine`
-/

open Filter HeegaardFloer HeegaardFloer.CurveFamily Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

omit [RiemannSurface S] in
/-- Small discs about a point lie in a given neighbourhood. -/
theorem eventually_chartDisc_subset {p : S} {V : Set S} (hV : V ∈ 𝓝 p) (k : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), chartDisc p (k * ε) ⊆ V := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 ((chartAt ℂ p).tendsto_symm (mem_chart_source ℂ p) hV)
  have h1 : Tendsto (fun ε => k * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul k).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_lt_const hr] with ε hε
  exact image_subset_iff.2 ((ball_subset_ball hε.le).trans h)

/-- **Small numbers** exist. -/
theorem exists_forall_isFine {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hx : Crosses a b)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hct : closedBall 0 2 ⊆ c.target) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → F.IsFine ε := by
  suffices h : ∀ᶠ ε in 𝓝[>] 0, F.IsFine ε by
    obtain ⟨ε₀, hε₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    exact ⟨ε₀, hε₀, fun ε h1 h2 => h ⟨h1, h2⟩⟩
  have hfin : (Manifold3.circleSet a ∩ Manifold3.circleSet b).Finite :=
    FloerAnalysis.finite_curves_inter ha hb hx
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b,
      ball (chartAt ℂ p p) (3 * ε) ⊆ (chartAt ℂ p).target := by
    refine (eventually_all_finite hfin).2 fun p _ => ?_
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : 0 < r / 3))] with ε hε
    exact (ball_subset_ball (by linarith [mem_Iio.1 hε])).trans h
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b,
      ∀ q ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, p ≠ q →
        Disjoint (chartDisc p (3 * ε)) (chartDisc q (3 * ε)) := by
    refine (eventually_all_finite hfin).2 fun p _ => (eventually_all_finite hfin).2 fun q _ => ?_
    by_cases hpq : p = q
    · exact .of_forall fun _ h => (h hpq).elim
    obtain ⟨u, v, hu, hv, huv⟩ := t2_separation_nhds hpq
    filter_upwards [eventually_chartDisc_subset hu 3, eventually_chartDisc_subset hv 3]
      with ε h3 h4 _ using huv.mono h3 h4
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b,
      Disjoint (chartDisc p (3 * ε)) (c.symm '' closedBall 0 1) := by
    have hK : IsCompact (c.symm '' closedBall 0 1) :=
      (isCompact_closedBall 0 1).image_of_continuousOn
        (c.continuousOn_symm.mono ((closedBall_subset_closedBall one_le_two).trans hct))
    refine (eventually_all_finite hfin).2 fun p hp => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    filter_upwards [eventually_chartDisc_subset (hK.isClosed.isOpen_compl.mem_nhds fun h =>
      disjoint_left.1 (hca i) hi (image_mono (closedBall_subset_closedBall one_le_two) h)) 3]
      with ε h using disjoint_left.2 fun q hq => h hq
  have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, ‖F.winding x‖ ≤ ε →
      x ∈ F.short.image (F.short.radius / 4) := by
    have hr := F.short.radius_pos
    have hK : IsCompact (F.short.image (F.short.radius / 4))ᶜ :=
      (F.short.isOpen_image F.isFrame (by linarith)).isClosed_compl.isCompact
    obtain ⟨δ, hδ, h⟩ := hK.exists_forall_le' F.contMDiff_winding.continuous.norm.continuousOn
      (a := 0) fun x hx => norm_pos_iff.2 fun h => by
        obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h
        exact hx ⟨(t, 0), by simpa using hr, rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε x hx
    by_contra hxK
    exact (h x hxK).not_gt (hx.trans_lt hε)
  filter_upwards [Ioo_mem_nhdsGT one_pos, h1, h2, h3, h4] with ε h0 h1 h2 h3 h4
  exact ⟨h0.1, h0.2, h1, fun p q hp hq => h2 p hp q hq, h3, h4⟩

end SeibergWitten.HeegaardPlug
