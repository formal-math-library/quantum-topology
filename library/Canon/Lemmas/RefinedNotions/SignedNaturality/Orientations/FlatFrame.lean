/-
The frame of a slide is moved until the ring of its nice model is a rectangle in a holomorphic
coordinate.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceFamily
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FlatRing
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Flattening

/-!
# Flat frames

The frame of a slide is carried along by an ambient isotopy that fixes the avoided set, with the
circles of its nice model.  After an isotopy inside the window, the ring between the two curves of
the nice model is a rectangle in a holomorphic coordinate of the surface.

## Main definitions

* `RefinedNotions.movedFrame`: the frame after an isotopy.
* `RefinedNotions.IsFlatFrame`: the ring is a rectangle.

## Main results

* `RefinedNotions.niceAt_movedFrame`: the circles of the nice model move along.
* `RefinedNotions.exists_isFlatFrame`: every frame is flat after an isotopy in its window.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.HS FarFloer.Signs
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- A disc after a positive embedding of a plane set into its domain is a disc. -/
theorem isDisc_comp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ψ : ℂ → S} {O V : Set ℂ}
    (hψ : BP.IsDisc ψ O) {E : ℂ → ℂ} (hV : IsOpen V) (hE : ContDiffOn ℝ ∞ E V) (hi : InjOn E V)
    (hd : ∀ z ∈ V, 0 < (fderiv ℝ E z).det) (hm : MapsTo E V O) : BP.IsDisc (ψ ∘ E) V where
  isOpen := hV
  contMDiffOn := hψ.contMDiffOn.comp hE.contMDiffOn hm
  injOn := hψ.injOn.comp hi hm
  det_pos z hz := BP.det_mfderiv_comp_pos
    ((hE.contDiffAt (hV.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (hm hz))
    (lt_of_lt_of_eq (hd z hz)
      (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv (f := E) (x := z))).symm)
    (hψ.det_pos _ (hm hz))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {K : Set S}

/-- **The frame of a slide after an isotopy** that fixes the avoided set. -/
def movedFrame (B : SlideFrame S d K) (A : AmbientIsotopy 𝓘(ℝ, ℂ) K) : SlideFrame S d K where
  kept := B.kept
  slid := B.slid
  kept_ne := B.kept_ne
  shape := B.shape
  δ := B.δ
  small := B.small
  chart := A.map 1 ∘ B.chart
  domain := B.domain
  window := B.window
  isDisc :=
    ⟨B.isDisc.isOpen, (A.map 1).contMDiff.comp_contMDiffOn B.isDisc.contMDiffOn,
      (A.map 1).injective.comp_injOn B.isDisc.injOn, fun z hz => BP.det_mfderiv_comp_pos
        (B.isDisc.mdifferentiableAt hz) ((A.map 1).contMDiff.mdifferentiable (by simp) _)
        (B.isDisc.det_pos z hz) (isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map
          A.map_zero 1 _ trivial)⟩
  isOpen_window := B.isOpen_window
  window_subset := B.window_subset
  enlarge_subset := B.enlarge_subset
  disjoint_avoid := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ hK
    exact disjoint_left.1 B.disjoint_avoid ⟨z, hz, rfl⟩
      ((A.map 1).injective (A.map_eq_self 1 _ hK) ▸ hK)
  shell l := A.map 1 ∘ B.shell l
  isBandFamily_shell := by
    have hB := B.isBandFamily_shell
    refine ⟨fun l => ⟨(A.map 1).contMDiff.comp (hB.isBand l).contMDiff, fun s t =>
      congrArg (A.map 1) ((hB.isBand l).periodic s t), fun p hp => ?_, fun p q hp hq h =>
      (hB.isBand l).injective p q hp hq ((A.map 1).injective h)⟩, fun i j p q hp hq h =>
      hB.eq_of_apply_eq i j p q hp hq ((A.map 1).injective h), fun l p hp hK =>
      hB.notMem l p hp ((A.map 1).injective (A.map_eq_self 1 _ hK) ▸ hK)⟩
    exact ((hB.isBand l).isLocalDiffeomorphAt p hp).comp (g := A.map 1)
      (hg := (A.map 1).isLocalDiffeomorph _)
  shell_kept := by
    rw [B.shell_kept]
    rfl
  shell_slid := by
    rw [B.shell_slid]
    rfl
  shell_window l h1 h2 p hp := by
    rintro ⟨z, hz, h⟩
    exact B.shell_window l h1 h2 p hp ⟨z, hz, (A.map 1).injective h⟩
  coreCurve l := A.map 1 ∘ B.coreCurve l
  isSmoothEmbedding_coreCurve l :=
    have := HeegaardFloer.SmoothEmbedding.isManifold_real S
    (B.isSmoothEmbedding_coreCurve l).diffeomorph_comp (A.map 1)
  range_coreCurve l := by
    rw [range_comp, B.range_coreCurve, ← range_comp]
    rfl

/-- The circles of the nice model move along. -/
theorem niceAt_movedFrame (B : SlideFrame S d K) (A : AmbientIsotopy 𝓘(ℝ, ℂ) K) (e s : ℝ)
    (l : Fin d) : niceAt (movedFrame B A) e s l = A.map 1 ∘ niceAt B e s l := by
  have hs : (movedFrame B A).slid = B.slid := rfl
  have hk : (movedFrame B A).kept = B.kept := rfl
  simp only [niceAt, hs, hk]
  split_ifs <;> rfl

/-- The frame is **flat** at the depth `e`: the ring between the two curves of the nice model, up
to the old circle, is the rectangle `[0, 2] × [0, 1]` in the holomorphic coordinate `χ`. -/
structure IsFlatFrame (B : SlideFrame S d K) (e δ : ℝ) (E : ℂ → ℂ) (χ : OpenPartialHomeomorph S ℂ) :
    Prop where
  /-- The flat coordinates of the ring in the plane of the pants. -/
  isFlatRing : IsFlatRing B.shape e (frameMargin B) δ E
  /-- The coordinate is holomorphic. -/
  chart_mem : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  /-- The ring is in its domain. -/
  mem_source : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ), B.chart (E z) ∈ χ.source
  /-- It agrees with the flat coordinates. -/
  apply_eq : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ), χ (B.chart (E z)) = z

/-- **Every frame is flat after an isotopy** that fixes the complement of its window. -/
theorem exists_isFlatFrame (B : SlideFrame S d K) {e : ℝ}
    (he : B.shape.IsPictureSmall e (frameMargin B)) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) K, (∀ t, ∀ x ∉ B.chart '' B.window, A.map t x = x) ∧
      ∃ δ > 0, ∃ E χ, IsFlatFrame (movedFrame B A) e δ E χ := by
  obtain ⟨r, hr, E, hE⟩ := exists_isFlatRing he
  set V : Set ℂ := Ioo (-r) (2 + r) ×ℂ Ioo (-r) (1 + r)
  have hV : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hconv : Convex ℝ V := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hmaps : MapsTo E V B.window := fun z hz => thickened_subset_window B (hE.mapsTo hz)
  have hψ : BP.IsDisc (B.chart ∘ E) V := isDisc_comp B.isDisc hV hE.contDiffOn hE.injOn hE.det_pos
    fun z hz => B.window_subset (hmaps hz)
  have hRV : Icc (0 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 ⊆ V := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨A, χ, hχ, hA⟩ := exists_flattening hψ hconv (isCompact_Icc.reProdIm isCompact_Icc) hRV
    (hRV (show (0 : ℂ) ∈ Icc (0 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 by simp [Complex.mem_reProdIm]))
  obtain ⟨W, hW, hRW, hWA⟩ := eventually_nhdsSet_iff_exists.1 hA
  obtain ⟨δ, hδ, hδW⟩ := FlatRing.exists_larger_rectangle (hW.inter hV)
    (subset_inter hRW hRV)
  have hout : (B.chart '' B.window)ᶜ ⊆ (B.chart ∘ E '' V)ᶜ := compl_subset_compl.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨E z, hmaps hz, rfl⟩
  exact ⟨A.restrict ((subset_compl_iff_disjoint_left.2 B.disjoint_avoid).trans hout),
    fun t x hx => A.map_eq_self t x (hout hx), δ, hδ, E, χ, hE.mono fun z hz => (hδW hz).2, hχ,
    fun z hz => (hWA z (hδW hz).1).1, fun z hz => (hWA z (hδW hz).1).2⟩

end RefinedNotions
