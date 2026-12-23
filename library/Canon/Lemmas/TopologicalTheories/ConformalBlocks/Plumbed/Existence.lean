/-
Plumbed curves exist for all small parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.BandCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Curve

/-!
# Existence of plumbed curves

Along a smooth path of adapted curves with a further point in each component, near each time and
for all small parameters band curves exist, with one radius, which may be taken arbitrarily
small.  A constant path gives the plumbed curves of one adapted curve.

## Main results

* `FarTopology.ConformalBlocks.exists_bandCurves`: band curves near a time for all small
  parameters.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_isPlumbed_outside`,
  `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_isPlumbed`: plumbed curves exist.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Band curves exist near a time for all small parameters**, for every small radius. -/
theorem exists_bandCurves (G : S.Glueing p q g S') {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (ha : ∀ s, (c s).IsAdapted g)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ (D : BandData G c) (ε t₀ : ℝ)
      (C : ℝ → ℝ → PointedCurve S' m), D.δ = δ ∧ 0 < ε ∧ 0 < t₀ ∧
        ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ t ∈ Ioo 0 t₀, D.IsBandCurve (s, Real.log t) (C s t) := by
  obtain ⟨δ₀, hδ₀, hD⟩ := exists_bandData G hc ha s₀
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₁, hε₁, D, htimes, hDδ⟩ := hD δ hδ
  have hs₀ : s₀ ∈ D.times := htimes ▸ ⟨by linarith, by linarith⟩
  set lam := fun s => frameScale (c s) p q D.P D.Q
  have hl : 0 < lam s₀ := D.scale_pos _ hs₀
  have hcont : ContinuousAt lam s₀ := D.contDiffOn_frameScale.continuousOn.continuousAt
    (D.discp.isOpen_times.mem_nhds hs₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.eventually_const_lt (half_lt_self hl)).and
      (D.discp.isOpen_times.eventually_mem hs₀))
  let b := logParameterBound D.κ (lam s₀ / 2)
  have hbound : ∀ {s t : ℝ}, s ∈ Ioo (s₀ - ε) (s₀ + ε) → t ∈ Ioo 0 (Real.exp b) →
      s ∈ D.times ∧ Real.log t ≤ logParameterBound D.κ (lam s) := fun {s t} hs ht => by
    obtain ⟨hlt, hmem⟩ := hball (show dist s s₀ < ε by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hlog := Real.log_le_log (half_pos hl) hlt.le
    exact ⟨hmem, ((Real.log_lt_iff_lt_exp ht.1).2 ht.2).le.trans
      (min_le_min le_rfl (by linarith))⟩
  have hne : Nonempty (PointedCurve S' m) :=
    ⟨(D.exists_isBandCurve (a := (s₀, logParameterBound D.κ (lam s₀))) hs₀ le_rfl
      (hp s₀)).choose⟩
  have hex : ∀ s t : ℝ, ∃ C : PointedCurve S' m,
      s ∈ Ioo (s₀ - ε) (s₀ + ε) → t ∈ Ioo 0 (Real.exp b) →
        D.IsBandCurve (s, Real.log t) C := fun s t => by
    by_cases h : s ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ t ∈ Ioo 0 (Real.exp b)
    · obtain ⟨C, hC⟩ := D.exists_isBandCurve (a := (s, Real.log t)) (hbound h.1 h.2).1
        (hbound h.1 h.2).2 (hp s)
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨hne.some, fun hs ht => absurd ⟨hs, ht⟩ h⟩
  choose C hC using hex
  exact ⟨D, ε, Real.exp b, C, hDδ, hε, Real.exp_pos b, fun s hs t ht => hC s t hs ht⟩

/-- A band curve has the radius and the coordinate of its data. -/
theorem BandData.IsBandCurve.isBandCurve {G : S.Glueing p q g S'} {c : ℝ → PointedCurve S m}
    {D : BandData G c} {a : ℝ × ℝ} {c' : PointedCurve S' m} (h : D.IsBandCurve a c') :
    ConformalBlocks.IsBandCurve G (c a.1) (Real.exp a.2) D.δ (D.bandCoord a) c' :=
  ⟨Real.exp_pos _, D.isPlumbingRadius h.mem, fun y hy => h.holomorphic_exterior y hy,
    D.bijOn_bandCoord h.mem h.le, h.holomorphic_band,
    fun _ hy => D.bandCoord_left_collar h.mem hy, fun _ hy => D.bandCoord_right_collar h.mem hy,
    fun i => ⟨D.notMem_seam (h.point i).1, (h.point i).2⟩, fun i => .of_eq (h.coord i)⟩

namespace PointedCurve

/-- The constant path is smooth. -/
theorem isSmoothPath_const (c : PointedCurve S m) : IsSmoothPath fun _ : ℝ => c :=
  ⟨fun t x =>
      let ⟨U, hU, hs, hh, hb⟩ := c.isCoordinateFamilyAt_dilation 0 t x
      ⟨_, U, hU, hs, hh, hb⟩, fun _ i =>
    ⟨univ ×ˢ c.coordDomain i, (isOpen_univ.prod (c.insertion.coord i).open_source).mem_nhds
      ⟨trivial, (c.insertion.2 i).2.1⟩, fun _ hq => hq.2,
      (c.contMDiffOn_coord i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2⟩⟩

/-- **Plumbed curves exist for all small parameters**, with the collapse holomorphic outside
any given neighbourhood of the two points. -/
theorem eventually_exists_isPlumbed_outside (G : S.Glueing p q g S') (c : PointedCurve S m)
    (hc : c.IsAdapted g)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    {U : Set S.surface.carrier} (hU : IsOpen U) (hpU : (p : S.surface.carrier) ∈ U)
    (hqU : (q : S.surface.carrier) ∈ U) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c' : PointedCurve S' m, IsPlumbed G c t c' ∧
      ∀ y, G.collapse y ∉ U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
        (M' := c.complexStructure.Curve) G.collapse y := by
  have hmem : ∀ x : S.points, (x : S.surface.carrier) ∈ U → U ∈ 𝓝 (c.point (Sum.inl x)) :=
    fun x hx => hU.mem_nhds (show c.insertion.point (Sum.inl x) ∈ U from (c.point_inl x).symm ▸ hx)
  obtain ⟨εp, hεp, Vp, hVp, Rp, hDp⟩ :=
    exists_isDiscFamily c.isSmoothPath_const 0 (Sum.inl p) (hmem p hpU)
  obtain ⟨εq, hεq, Vq, hVq, Rq, hDq⟩ :=
    exists_isDiscFamily c.isSmoothPath_const 0 (Sum.inl q) (hmem q hqU)
  obtain ⟨δ₀, hδ₀, h⟩ := exists_bandCurves G c.isSmoothPath_const (fun _ => hc) (fun _ => hp) 0
  have hδ : 0 < min δ₀ (min Rp Rq) := lt_min hδ₀ (lt_min hDp.radius_pos hDq.radius_pos)
  obtain ⟨D, ε, t₀, C, hD, hε, ht₀, hC⟩ := h (min δ₀ (min Rp Rq)) ⟨hδ, min_le_left _ _⟩
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have h' := hC 0 ⟨by linarith, by linarith⟩ t ht
  refine ⟨C 0 t, ?_, fun y hy => h'.holomorphic_exterior y fun hy' => hy ?_⟩
  · have h'' := h'.isPlumbed
    rwa [Real.exp_log ht.1] at h''
  have hlt : D.δ / 2 < D.δ := half_lt_self D.δ_pos
  rcases hy' with hy' | hy'
  · exact hVp ((hDp.mem_coordPreimage_iff (s := 0) ⟨by linarith, by linarith⟩
      (closedBall_subset_ball (hlt.trans_le
        (hD.le.trans ((min_le_right _ _).trans (min_le_left _ _))))) _).1 hy').1
  · exact hVq ((hDq.mem_coordPreimage_iff (s := 0) ⟨by linarith, by linarith⟩
      (closedBall_subset_ball (hlt.trans_le
        (hD.le.trans ((min_le_right _ _).trans (min_le_right _ _))))) _).1 hy').1

/-- **Plumbed curves exist for all small parameters.** -/
theorem eventually_exists_isPlumbed (G : S.Glueing p q g S') (c : PointedCurve S m)
    (hc : c.IsAdapted g)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', IsPlumbed G c t c' :=
  (eventually_exists_isPlumbed_outside G c hc hp isOpen_univ trivial trivial).mono
    fun _ ⟨c', h, _⟩ => ⟨c', h⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
