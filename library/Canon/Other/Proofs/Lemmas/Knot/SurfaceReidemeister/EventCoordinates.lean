import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.MarkBase
import Canon.Other.Proofs.Lemmas.Analysis.TangencyUnfolding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Coordinates round an event of a moving link over a surface

Near a point of a surface a moving link is a moving family of plane curves and heights: meetings,
transversality and marked corners are read in these coordinates, and a tangency unfolds there as
one of plane curves does.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- A function smooth near a point agrees there with one that is smooth everywhere. -/
lemma exists_contDiff_eventuallyEq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [HasContDiffBump V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : ∃ g : V → W, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : y ∈ Metric.ball x r
    · exact χ.contDiffAt.smul (hball y hy)
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_le (continuous_id.dist continuous_const) continuous_const
        (g := fun _ => r / 2) (f := fun z : V => dist z x)).isOpen_compl.mem_nhds
          (show ¬ dist y x ≤ r / 2 by rw [Metric.mem_ball, not_lt] at hy; linarith)] with z hz
      rw [χ.zero_of_le_dist (le_of_lt (not_le.1 hz)), zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

/-- Functions equal near a point have equal parameter derivatives near it. -/
lemma eventuallyEq_partialParam {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ × ℝ → V} {q : ℝ × ℝ} (h : f =ᶠ[𝓝 q] g) :
    partialParam f =ᶠ[𝓝 q] partialParam g :=
  h.eventuallyEq_nhds.mono fun z hz => by simp [partialParam, hz.fderiv_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p} (G : SurfaceFamily A) {b : F} {i : Fin G.numComponents}
  {τ t : ℝ}

omit [IsManifold I ∞ F] in
/-- A component over a base stays there at nearby times and parameters. -/
lemma eventually_mem_base (h : G.shadow i (τ, t) ∈ A.base b) :
    ∀ᶠ z in 𝓝 (τ, t), G.shadow i z ∈ A.base b :=
  (G.contMDiff_shadow i).continuous.continuousAt.preimage_mem_nhds
    ((A.isOpen_base b).mem_nhds h)

/-- Near a time and parameter the plane coordinates of a component are those of a globally smooth
moving plane curve. -/
lemma exists_plane_extension (h : G.shadow i (τ, t) ∈ A.base b) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 (τ, t)] G.plane b i :=
  exists_contDiff_eventuallyEq
    ((G.eventually_mem_base h).mono fun z hz => G.contDiffAt_plane (z := z) hz)

omit [IsManifold I ∞ F] in
/-- Over one base two branches meet exactly where their plane coordinates agree. -/
lemma plane_eq_iff {j : Fin G.numComponents} {σ u : ℝ} (h : G.shadow i (τ, t) ∈ A.base b)
    (h' : G.shadow j (σ, u) ∈ A.base b) :
    G.plane b i (τ, t) = G.plane b j (σ, u) ↔ G.shadow i (τ, t) = G.shadow j (σ, u) :=
  ⟨fun e => (extChartAt I b).injOn (A.base_subset b h) (A.base_subset b h')
    (A.model.injective e), fun e => congrArg (surfaceCoord I A.model b) e⟩

/-- Where the projection is immersed its plane velocity does not vanish. -/
lemma partialParam_plane_ne_zero (h : G.shadow i (τ, t) ∈ A.base b)
    (hv : G.velocity τ (i, t) ≠ 0) : partialParam (G.plane b i) (τ, t) ≠ 0 := fun e =>
  hv (A.injective_coordDiff h (by rw [← G.partialParam_plane (a := (i, t)) h, e, map_zero]))

/-- Two branches over one point cross transversally exactly when their plane velocities do. -/
lemma linearIndependent_velocity_plane_iff {a c : Fin G.numComponents × ℝ}
    (hm : G.shadow a.1 (τ, a.2) = G.shadow c.1 (τ, c.2)) (h : G.shadow a.1 (τ, a.2) ∈ A.base b) :
    LinearIndependent ℝ ![G.velocity τ a, G.velocity τ c] ↔
      Link.planeCross (partialParam (G.plane b a.1) (τ, a.2))
        (partialParam (G.plane b c.1) (τ, c.2)) ≠ 0 := by
  rw [G.partialParam_plane h, G.partialParam_plane (hm ▸ h), ← hm]
  exact iff_not_comm.1 (A.coordCross_eq_zero_iff h _ _)

variable {τ₀ : ℝ} {a c : Fin G.numComponents × ℝ}

/-- Near a tangency the two branches meet nowhere on one side in time and twice, crossing in
opposite senses, on the other. -/
theorem IsTangencyAt.exists_unfolding (h : G.IsTangencyAt τ₀ a c) : ∀ ε > 0, ∃ δ ρ κ : ℝ,
    0 < δ ∧ δ ≤ ε ∧ 0 < ρ ∧ ρ ≤ ε ∧ κ ≠ 0 ∧ ∀ᶠ τ in 𝓝 τ₀,
      (∀ s ∈ Icc (a.2 - δ) (a.2 + δ), G.shadow a.1 (τ, s) ∈ A.base (G.shadow a.1 (τ₀, a.2))) ∧
      (∀ t ∈ Icc (c.2 - ρ) (c.2 + ρ), G.shadow c.1 (τ, t) ∈ A.base (G.shadow a.1 (τ₀, a.2))) ∧
      (0 < κ * (τ - τ₀) → ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (c.2 - ρ) (c.2 + ρ),
        G.shadow a.1 (τ, s) ≠ G.shadow c.1 (τ, t)) ∧
      (τ = τ₀ → ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (c.2 - ρ) (c.2 + ρ),
        G.shadow a.1 (τ, s) = G.shadow c.1 (τ, t) → s = a.2 ∧ t = c.2) ∧
      (κ * (τ - τ₀) < 0 → ∃ u v u' v', u ∈ Icc (a.2 - δ) (a.2 + δ) ∧
        v ∈ Icc (a.2 - δ) (a.2 + δ) ∧ u' ∈ Icc (c.2 - ρ) (c.2 + ρ) ∧
        v' ∈ Icc (c.2 - ρ) (c.2 + ρ) ∧ u < v ∧
        G.shadow a.1 (τ, u) = G.shadow c.1 (τ, u') ∧ G.shadow a.1 (τ, v) = G.shadow c.1 (τ, v') ∧
        Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ, u))
            (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) c.1) (τ, u')) *
          Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ, v))
            (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) c.1) (τ, v')) < 0 ∧
        ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (c.2 - ρ) (c.2 + ρ),
          G.shadow a.1 (τ, s) = G.shadow c.1 (τ, t) → s = u ∧ t = u' ∨ s = v ∧ t = v') := by
  obtain ⟨i, s₀⟩ := a
  obtain ⟨j, t₀⟩ := c
  set b := G.shadow i (τ₀, s₀) with hb_def
  have hm : G.shadow i (τ₀, s₀) = G.shadow j (τ₀, t₀) := h.isMeeting.1
  have hb₀ : G.shadow i (τ₀, s₀) ∈ A.base b := A.mem_base b
  have hb₁ : G.shadow j (τ₀, t₀) ∈ A.base b := hm ▸ hb₀
  obtain ⟨f, hf, hfe⟩ := G.exists_plane_extension hb₀
  obtain ⟨g, hg, hge⟩ := G.exists_plane_extension hb₁
  -- derivatives of the extensions are those of the coordinates
  have hd := @eventuallyEq_partialParam (ℝ × ℝ) _ _
  have hv0 : partialParam g (τ₀, t₀) ≠ 0 := by
    rw [(hd hge).self_of_nhds]
    exact G.partialParam_plane_ne_zero hb₁ (h.immersed (j, t₀))
  obtain ⟨k, hk⟩ : ∃ k : ℝ, partialParam f (τ₀, s₀) = k • partialParam g (τ₀, t₀) := by
    have hz := h.dependent
    rw [G.linearIndependent_velocity_plane_iff (a := (i, s₀)) (c := (j, t₀)) hm hb₀, ne_eq,
      not_not] at hz
    rw [(hd hfe).self_of_nhds]
    set u := partialParam (G.plane b i) (τ₀, s₀)
    set v := partialParam g (τ₀, t₀) with hv_def
    replace hz : u.1 * v.2 - u.2 * v.1 = 0 := by rw [hv_def, (hd hge).self_of_nhds]; exact hz
    by_cases hv : v.1 = 0
    · have hv₂ : v.2 ≠ 0 := fun e => hv0 (Prod.ext hv e)
      have hu : u.1 = 0 := (mul_eq_zero.1 (by rw [hv] at hz; linarith :
        u.1 * v.2 = 0)).resolve_right hv₂
      exact ⟨u.2 / v.2, Prod.ext (by simp [hv, hu]) (by simp [div_mul_cancel₀ _ hv₂])⟩
    · refine ⟨u.1 / v.1, Prod.ext (by simp [div_mul_cancel₀ _ hv]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  have hunf := exists_tangency_unfolding hf hg (τ₀ := τ₀) (s₀ := s₀) (t₀ := t₀)
    (by rw [hfe.self_of_nhds, hge.self_of_nhds]; exact (G.plane_eq_iff hb₀ hb₁).2 hm)
    rfl hv0 hk
    (by
      have h₂ := h.curvature_ne k (by
        rw [← (hd hfe).self_of_nhds, ← (hd hge).self_of_nhds]; exact hk)
      rw [← (hd hge).self_of_nhds, ← (hd (hd hfe)).self_of_nhds,
        ← (hd (hd hge)).self_of_nhds] at h₂
      simpa [Link.planeCross] using h₂)
    (by
      have h₃ := h.speed_ne
      rw [← (hd hge).self_of_nhds,
        show partialTime (G.plane b i) (τ₀, s₀) = partialTime f (τ₀, s₀) by
          simp [partialTime, hfe.fderiv_eq],
        show partialTime (G.plane b j) (τ₀, t₀) = partialTime g (τ₀, t₀) by
          simp [partialTime, hge.fderiv_eq]] at h₃
      simpa [Link.planeCross] using h₃)
  -- windows on which the extensions are the coordinates
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, (∀ z, dist z (τ₀, s₀) < r → f z = G.plane b i z ∧
      partialParam f z = partialParam (G.plane b i) z ∧ G.shadow i z ∈ A.base b) ∧
      ∀ z, dist z (τ₀, t₀) < r → g z = G.plane b j z ∧
        partialParam g z = partialParam (G.plane b j) z ∧ G.shadow j z ∈ A.base b := by
    obtain ⟨r₁, hr₁, k₁⟩ := Metric.eventually_nhds_iff.1
      (hfe.and ((hd hfe).and (G.eventually_mem_base hb₀)))
    obtain ⟨r₂, hr₂, k₂⟩ := Metric.eventually_nhds_iff.1
      (hge.and ((hd hge).and (G.eventually_mem_base hb₁)))
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => k₁ (hz.trans_le (min_le_left _ _)),
      fun z hz => k₂ (hz.trans_le (min_le_right _ _))⟩
  intro ε hε
  obtain ⟨δ, ρ, κ, hδ, hδε, hρ, hρε, hκ, hev⟩ := hunf (min ε (r / 2)) (lt_min hε (half_pos hr))
  refine ⟨δ, ρ, κ, hδ, hδε.trans (min_le_left _ _), hρ, hρε.trans (min_le_left _ _), hκ, ?_⟩
  filter_upwards [hev, Metric.ball_mem_nhds τ₀ hr] with τ hτ hτr
  have hin : ∀ {w w₀ d : ℝ}, d ≤ min ε (r / 2) → w ∈ Icc (w₀ - d) (w₀ + d) →
      dist ((τ, w) : ℝ × ℝ) (τ₀, w₀) < r := fun hd hw => by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hτr, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2, hd.trans (min_le_right _ _)]
  have hF : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), f (τ, s) = G.plane b i (τ, s) ∧
      partialParam f (τ, s) = partialParam (G.plane b i) (τ, s) ∧
      G.shadow i (τ, s) ∈ A.base b := fun s hs => hr'.1 _ (hin hδε hs)
  have hG : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), g (τ, t) = G.plane b j (τ, t) ∧
      partialParam g (τ, t) = partialParam (G.plane b j) (τ, t) ∧
      G.shadow j (τ, t) ∈ A.base b := fun t ht => hr'.2 _ (hin hρε ht)
  have hiff : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      (f (τ, s) = g (τ, t) ↔ G.shadow i (τ, s) = G.shadow j (τ, t)) := fun s hs t ht => by
    rw [(hF s hs).1, (hG t ht).1, G.plane_eq_iff (hF s hs).2.2 (hG t ht).2.2]
  refine ⟨fun s hs => (hF s hs).2.2, fun t ht => (hG t ht).2.2,
    fun hs s hsI t htI e => hτ.1 hs s hsI t htI ((hiff s hsI t htI).2 e),
    fun hs s hsI t htI e => hτ.2.1 hs s hsI t htI ((hiff s hsI t htI).2 e), fun hs => ?_⟩
  obtain ⟨u, v, u', v', hu, hv, hu', hv', huv, e₁, e₂, hx, huniq⟩ := hτ.2.2 hs
  refine ⟨u, v, u', v', hu, hv, hu', hv', huv, (hiff u hu u' hu').1 e₁, (hiff v hv v' hv').1 e₂,
    ?_, fun s hsI t htI e => huniq s hsI t htI ((hiff s hsI t htI).2 e)⟩
  simpa [Link.planeCross, (hF u hu).2.1, (hF v hv).2.1, (hG u' hu').2.1, (hG v' hv').2.1] using hx

end SurfaceFamily

end Canon
