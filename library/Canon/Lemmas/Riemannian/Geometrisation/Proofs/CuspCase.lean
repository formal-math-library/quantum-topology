/-
A cusped limit gives a metric of scalar curvature at least -6 and less volume.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.FilledMetric
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.OuterSlope
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.Riemannian.Geometrisation.CuspAreaSmall
import Canon.Lemmas.Riemannian.Geometrisation.CuspCaseFacts
import Canon.Lemmas.Riemannian.Geometrisation.GraftMetric
import Canon.Lemmas.Riemannian.Geometrisation.IsometricImage
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CuspSetup
import Canon.Lemmas.Riemannian.Global.BallVolume

/-!
# The case of a cusped limit

Metrics `g n` on a closed orientable irreducible 3-manifold without collared tori injective on
fundamental groups, with `R ≥ -6` and volumes tending to at most `V`, into which the compact parts
of a hyperbolic manifold with cusps, of volume at most `V`, embed almost isometrically, give a metric with
`R ≥ -6` and volume less than `V`.  Either all cusps fill and the filled hyperbolic manifold is
the manifold, or a bent tube takes the place of the core side of one torus of height `2`.

* `Geometrisation.exists_metric_of_cusped_limit`: the metric of less volume.
-/

open Bundle Metric Set Topology MeasureTheory Filter Function Riemannian
open Hyperbolic (CompleteStructure UpperHalfSpace rayTwo)
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Geometrisation

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {S : CompleteStructure X}
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}

/-- The metric of a replaced core side, on the manifold itself. -/
theorem exists_metric_of_side_self (hor : Manifold.IsOrientableB (𝓡 3) M) (C : S.CuspChart)
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
    {F : X → M} {W : Set X} (hW : IsOpen W) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F W)
    (hFi : InjOn F W)
    (hiso : ∀ a ∈ W, ∀ u v, g.inner (F a) (mfderiv (𝓡 3) (𝓡 3) F a u)
      (mfderiv (𝓡 3) (𝓡 3) F a v) = gH.inner a u v)
    (hband : C.E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4} ⊆ W)
    {V : Set M} (hfr : frontier V ⊆ F '' C.midTorus)
    (hside : ∀ q : Circle × Circle × Ici (1 : ℝ),
      (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 → F (C.E q) ∈ V)
    {k : M → M} (hk : ContinuousOn k V) (hki : InjOn k V)
    {solid : closedBall (0 : ℂ) 1 × Circle → M} (hsc : Continuous solid) (hsi : Injective solid)
    (hseam : ∀ u : Circle × Circle,
      k (F (C.E (u.1, u.2, rayTwo))) = solid (Manifold3.torusToSolidTorus u))
    (hint : ∀ x ∈ V, k x ∈ range solid → x ∈ F '' C.midTorus)
    (hcov : k '' V ∪ range solid = univ)
    {s : ℝ} (hs : s ≤ -6) (hscal : ∀ x ∈ V, s ≤ Global.scal g x) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x),
      (∀ x, s ≤ Global.scal g' x) ∧ Riemannian.volumeMeasure g' univ ≤
        Riemannian.volumeMeasure g V + ENNReal.ofReal (‖C.w‖ * |C.width| / 4) := by
  let e : M ≃ₜ ULift.{u} M := Homeomorph.ulift.symm
  let _ : ChartedSpace E3 (ULift.{u} M) := e.chartedSpace
  have : T2Space (ULift.{u} M) := e.t2Space
  obtain ⟨cs, hm, G, hGs, hGv⟩ := C.exists_metric_of_side (g := g) (N := ULift.{u} M) hp hg hW hF
    hFi hiso hband hfr hside (k := e ∘ k) (e.continuous.comp_continuousOn hk)
    (e.injective.comp_injOn hki) (solid := e ∘ solid) (e.continuous.comp hsc)
    (e.injective.comp hsi) (fun u => congrArg e (hseam u))
    (fun x hx ⟨p, hp'⟩ => hint x hx ⟨p, e.injective hp'⟩)
    (fun p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rcases hcov.ge (mem_univ p) with ⟨x, hx, rfl⟩ | ⟨q, rfl⟩
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr ⟨q, rfl⟩) hs hscal
  have : CompactSpace (ULift.{u} M) := e.compactSpace
  have : ConnectedSpace (ULift.{u} M) := e.surjective.connectedSpace e.continuous
  obtain ⟨Ψ⟩ : Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ ULift.{u} M) := by
    obtain ⟨o₁⟩ := hor
    obtain ⟨o₂⟩ := Manifold.IsOrientableB.of_homeomorph ⟨o₁⟩ e
    obtain ⟨N₁, _, _, _, o₁', Φ₁, -⟩ := Manifold.exists_type_zero_diffeomorph o₁
    obtain ⟨N₂, _, _, _, o₂', Φ₂, -⟩ := Manifold.exists_type_zero_diffeomorph o₂
    have : T2Space N₁ := Φ₁.toHomeomorph.symm.t2Space
    have : T2Space N₂ := Φ₂.toHomeomorph.symm.t2Space
    have : CompactSpace N₁ := Φ₁.toHomeomorph.symm.compactSpace
    have : CompactSpace N₂ := Φ₂.toHomeomorph.symm.compactSpace
    have : ConnectedSpace N₁ :=
      Φ₁.toHomeomorph.symm.surjective.connectedSpace Φ₁.toHomeomorph.symm.continuous
    have : ConnectedSpace N₂ :=
      Φ₂.toHomeomorph.symm.surjective.connectedSpace Φ₂.toHomeomorph.symm.continuous
    obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_of_homeomorph o₁'.toOther o₂'.toOther
      ((Φ₁.toHomeomorph.trans e).trans Φ₂.toHomeomorph.symm)
    exact ⟨Φ₁.symm.trans (Φ.trans Φ₂)⟩
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  have : SecondCountableTopology (ULift.{u} M) :=
    ChartedSpace.secondCountable_of_sigmaCompact E3 (ULift.{u} M)
  obtain ⟨g', hgs, hgv⟩ :=
    Manifold3.CompressibleTorus.exists_metric_scal_volume_of_diffeomorph Ψ G hGs
  exact ⟨g', hgs, volumeMeasure_univ.trans_le (hgv.trans_le hGv)⟩

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **One metric of the sequence.** If an open embedding of a neighbourhood of a compact core is
isometric near the core and its collars, either the manifold has a metric with `R ≥ -6` and less
volume than the hyperbolic one, or one with nearly that bound that has lost the volume of the
core and gained at most a quarter of the largest area. -/
theorem exists_volume_lt_or_core_lost (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (hvol : Riemannian.volume gH < ⊤)
    {k : ℕ} [Nonempty (Fin k)] (D : S.FillingData (Fin k)) (hC : IsCompact (D.core 2)) {a : ℝ}
    (harea : ∀ D' : S.FillingData (Fin k), D'.core 2 = D.core 2 →
      ∀ i, ‖(D'.chart i).w‖ * |(D'.chart i).width| ≤ a)
    {Φ : OpenPartialHomeomorph X M} (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    {W : Set X} (hW : IsOpen W) (hWΦ : W ⊆ Φ.source) (hcore : D.core 2 ⊆ W)
    (hband : ∀ i, (D.chart i).E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4} ⊆ W)
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
    (hiso : ∀ y ∈ W, ∀ u v, g.inner (Φ y) (mfderiv (𝓡 3) (𝓡 3) Φ y u)
      (mfderiv (𝓡 3) (𝓡 3) Φ y v) = gH.inner y u v)
    {s : ℝ} (hs : s ≤ -6) (hscal : ∀ y, s ≤ Global.scal g y) :
    (∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x),
      (∀ y, -6 ≤ Global.scal g' y) ∧ Riemannian.volume g' < Riemannian.volume gH) ∨
    ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x),
      (∀ y, s ≤ Global.scal g' y) ∧
        (Riemannian.volumeMeasure g').real univ +
          (Riemannian.volumeMeasure gH).real (interior (D.core 2)) ≤
            (Riemannian.volumeMeasure g).real univ + a / 4 := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  have hcoreΦ : D.core 2 ⊆ Φ.source := hcore.trans hWΦ
  let Ψ : C(Φ.source, M) := ⟨Φ.source.domRestrict Φ, Φ.isOpenEmbedding_restrict.continuous⟩
  have himg : ∀ A ⊆ Φ.source, Ψ '' (Subtype.val ⁻¹' A) = Φ '' A := fun A hA => by
    show (Φ ∘ Subtype.val) '' _ = _
    rw [image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hA]
  refine (Manifold3.CompressibleTorus.exists_outer_filling_or_volume_lt hor hirr hnt D hC
    Φ.open_source hcoreΦ (Ψ := Ψ) Φ.isOpenEmbedding_restrict hp hg hvol).symm.imp_right ?_
  rintro ⟨i, V, j, c, δ, hV, hδ, hVfr, hVs, hint, hfill⟩
  have hnear : ∀ q : Circle × Circle × Ici (1 : ℝ), 2 ≤ (q.2.2 : ℝ) → (q.2.2 : ℝ) - 2 < δ →
      Φ ((D.chart i).E q) ∈ V := fun q h2 hq => by
    obtain ⟨hU, hiff⟩ := hVs q (abs_lt.2 ⟨by linarith, hq⟩)
    exact hiff.2 h2
  have hmidW : (D.chart i).midTorus ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    refine hband i ⟨q, ?_, rfl⟩
    show (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4
    rw [show (q.2.2 : ℝ) = 2 from hq]
    norm_num
  have hmid := hmidW.trans hWΦ
  have hfr : frontier V ⊆ Φ '' (D.chart i).midTorus := hVfr.trans_eq (himg _ hmid)
  have hside := (D.chart i).mem_of_near_side (hΦ.continuousOn.mono hWΦ) (Φ.injOn.mono hWΦ)
    (hband i) hfr hδ hnear
  obtain ⟨C, k', solid, hrange, hlev, hk, hki, hsc, hsi, hseam, hk', hcov⟩ :=
    Manifold3.CompressibleTorus.exists_chart_solidTorus (D.chart i) (U := Φ.source) (Ψ := Ψ)
      Φ.isOpenEmbedding_restrict.injective (Vd := V)
      (fun u => ⟨hmid ⟨_, rfl, rfl⟩, hnear _ le_rfl (by simpa [rayTwo] using hδ)⟩) hfill
  have hmidC : C.midTorus = (D.chart i).midTorus := hlev {2}
  have hbandC : C.E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4} ⊆ W :=
    (hlev (Icc 2 4)).trans_subset (hband i)
  have hsideC : ∀ q : Circle × Circle × Ici (1 : ℝ),
      (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 → Φ (C.E q) ∈ V := fun q hq => by
    obtain ⟨q', hq', he⟩ := (hlev (Icc 2 4)).le ⟨q, hq, rfl⟩
    exact he ▸ hside q' hq'
  obtain ⟨g', hgs, hgv⟩ := exists_metric_of_side_self hor C hp hg hW (hΦ.mono hWΦ)
    (Φ.injOn.mono hWΦ) hiso hbandC (hmidC.symm ▸ hfr) hsideC hk hki hsc hsi
    (fun u => hseam u (hmid (hmidC.le ⟨_, rfl, rfl⟩)))
    (fun y hy hy' => (himg _ (hmidC.symm ▸ hmid)).le (hk' y hy hy')) hcov hs fun y _ => hscal y
  -- the area is that of a cusp of filling data with the same core
  let chart : Fin k → S.CuspChart := update D.chart i C
  have hlev' : ∀ l (I : Set ℝ), (chart l).E '' {q | (q.2.2 : ℝ) ∈ I} =
      (D.chart l).E '' {q | (q.2.2 : ℝ) ∈ I} := fun l I => by
    rcases eq_or_ne l i with rfl | hl
    · simp only [chart, update_self]
      exact hlev I
    · simp only [chart, update_of_ne hl]
  have hr' : ∀ l, range (chart l).E = range (D.chart l).E := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simp only [chart, update_self]
      exact hrange
    · simp only [chart, update_of_ne hl]
  let D' : S.FillingData (Fin k) := ⟨chart, fun l m hlm => by
    show Disjoint (range (chart l).E) (range (chart m).E)
    rw [hr', hr']
    exact D.disjoint hlm⟩
  have hcore' : D'.core 2 = D.core 2 := by
    ext y
    exact forall_congr' fun l => not_congr (iff_of_eq (congrArg (y ∈ ·) (hlev' l (Ioi 2))))
  have hCa : ‖C.w‖ * |C.width| ≤ a := by
    have h := harea D' hcore' i
    simpa only [D', chart, update_self] using h
  -- the core and the side are disjoint
  have hdisj : Disjoint V (Φ '' interior (D.core 2)) := by
    refine Set.disjoint_left.2 fun p hpV hp' => ?_
    obtain ⟨y, hy, rfl⟩ := hp'
    have hyc := interior_subset hy
    obtain ⟨z, ⟨q, hq, rfl⟩, hz⟩ := (himg _ hmid).le (hint
      ⟨(himg _ hcoreΦ).ge ⟨y, hyc, rfl⟩, hpV⟩)
    obtain rfl := Φ.injOn (hmid ⟨q, hq, rfl⟩) (hcoreΦ hyc) hz
    have hq2 : (q.2.2 : ℝ) = 2 := hq
    let γ : ℝ → X := fun t => (D.chart i).E (q.1, q.2.1, ⟨max 1 t, le_max_left 1 t⟩)
    have hγ : Continuous γ := (D.chart i).isClosedEmbedding.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        ((continuous_const.max continuous_id).subtype_mk _)))
    have hγ2 : γ 2 ∈ interior (D.core 2) := by
      have e : q = (q.1, q.2.1, (⟨max 1 2, mem_Ici.2 (le_max_left 1 2)⟩ : Ici (1 : ℝ))) :=
        Prod.ext rfl (Prod.ext rfl (Subtype.ext (hq2.trans (max_eq_right one_le_two).symm)))
      show (D.chart i).E _ ∈ _
      rw [← e]
      exact hy
    obtain ⟨t, ht, ht2⟩ := ((eventually_mem_nhdsWithin (s := Ioi (2 : ℝ))).and
      (nhdsWithin_le_nhds
        (hγ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hγ2)))).exists
    have := D.apply_mem_core_iff.1 (interior_subset (ht2 : γ t ∈ _))
    exact (not_le.2 (lt_of_lt_of_le (mem_Ioi.1 ht) (le_max_right 1 t))) this
  have hiW : interior (D.core 2) ⊆ W := interior_subset.trans hcore
  have hvcore : (Riemannian.volumeMeasure g).real (Φ '' interior (D.core 2)) =
      (Riemannian.volumeMeasure gH).real (interior (D.core 2)) := by
    rw [measureReal_def, measureReal_def, volumeMeasure_image_eq_of_isometricOn hΦ hW hWΦ hiso
      isOpen_interior.measurableSet hiW]
  refine ⟨g', hgs, ?_⟩
  have := Riemannian.isFiniteMeasure_volumeMeasure g
  have ha : 0 ≤ ‖C.w‖ * |C.width| / 4 := by positivity
  have h1 : (Riemannian.volumeMeasure g').real univ ≤
      (Riemannian.volumeMeasure g).real V + a / 4 := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      hgv
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ha] at h
    exact h.trans (add_le_add le_rfl (by linarith))
  have hopen : IsOpen (Φ '' interior (D.core 2)) :=
    Φ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hcoreΦ)
  have h2 : (Riemannian.volumeMeasure g).real V +
      (Riemannian.volumeMeasure g).real (Φ '' interior (D.core 2)) ≤
        (Riemannian.volumeMeasure g).real univ := by
    rw [← measureReal_union hdisj hopen.measurableSet]
    exact measureReal_mono (subset_univ _)
  linarith

/-- **A cusped limit loses volume.** -/
theorem exists_metric_of_cusped_limit (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))
    (x : ℕ → M) (V : ℝ) (hscal : ∀ n y, -6 ≤ Riemannian.Global.scal (g n) y)
    (hvol : ∀ n, (Riemannian.volumeMeasure (g n)).real univ ≤ V + 2 / (n + 1))
    (H : Type) [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ConnectedSpace H]
    [ChartedSpace E3 H] [IsManifold (𝓡 3) ∞ H] [MeasurableSpace H] [BorelSpace H]
    (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : H => TangentSpace (𝓡 3) x)) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) (hcomp : Riemannian.IsComplete gH)
    (hK : Riemannian.HasConstantCurvature gH (-1)) (hnc : ¬ CompactSpace H)
    (hV : Riemannian.volumeMeasure gH univ ≤ ENNReal.ofReal V)
    (hemb : HasAlmostIsometricEmbeddings gH (fun i => g (σ i)) (fun i => x (σ i))) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun p : M => TangentSpace (𝓡 3) p),
      (∀ y, -6 ≤ Riemannian.Global.scal g' y) ∧
        (Riemannian.volumeMeasure g').real univ < V := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  obtain ⟨S, hS, hΓ, hSv, hfin⟩ := exists_completeStructure_of_limit hor hcomp hK hV hemb
  obtain ⟨hp, hg⟩ := hS.proj_horo
  have htop : ∀ O : Set H, Riemannian.volumeMeasure gH O ≠ ⊤ := fun O =>
    ((measure_mono (subset_univ O)).trans_lt (volumeMeasure_univ.trans_lt hfin)).ne
  set v := (Riemannian.volumeMeasure gH).real univ
  have hv : 0 < v := ENNReal.toReal_pos
    (Riemannian.volumeMeasure_pos_of_isOpen gH isOpen_univ univ_nonempty).ne' (htop _)
  have hV0 : 0 < V := by
    by_contra h
    exact (Riemannian.volumeMeasure_pos_of_isOpen gH isOpen_univ univ_nonempty).not_ge
      (hV.trans_eq (ENNReal.ofReal_of_nonpos (not_lt.1 h)))
  have hvV : v ≤ V := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq
    (ENNReal.toReal_ofReal hV0.le)
  obtain ⟨K, hKc, harea⟩ :=
    CompleteStructure.exists_isCompact_forall_area_le hp hg hfin (ε := v / 4) (by positivity)
  obtain ⟨k, D, hC, hKD⟩ :=
    Manifold3.CompressibleTorus.exists_fillingData_core S hΓ hSv hKc
  have := Manifold3.CompressibleTorus.nonempty_cusps_of_not_compactSpace D hC hnc
  have hloss : v - v / 4 ≤ (Riemannian.volumeMeasure gH).real (interior (D.core 2)) := by
    have h1 : (Riemannian.volumeMeasure gH).real (interior (D.core 2))ᶜ ≤ v / 4 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (harea D hKD).2).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have : IsFiniteMeasure (Riemannian.volumeMeasure gH) := ⟨(htop _).lt_top⟩
    have h2 := measureReal_add_measureReal_compl (μ := Riemannian.volumeMeasure gH)
      (isOpen_interior (s := D.core 2)).measurableSet
    linarith
  let L : Set H := D.core 2 ∪ ⋃ i, (D.chart i).E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4}
  have hL : IsCompact L := by
    refine hC.union (isCompact_iUnion fun i => IsCompact.image ?_
      (D.chart i).isClosedEmbedding.continuous)
    have h1 : IsCompact {t : Ici (1 : ℝ) | (t : ℝ) ∈ Icc (2 : ℝ) 4} :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    have e : {q : Circle × Circle × Ici (1 : ℝ) | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4} =
        univ ×ˢ (univ ×ˢ {t : Ici (1 : ℝ) | (t : ℝ) ∈ Icc (2 : ℝ) 4}) := by
      ext q
      simp
    rw [e]
    exact isCompact_univ.prod (isCompact_univ.prod h1)
  obtain ⟨F, U, hU, hLU, hΦ, hbi, hconv, -⟩ := hemb L hL
  obtain ⟨W, hW, hLW, hWU, hgraft⟩ := exists_graft_isometric (gH := gH) (h := fun i => g (σ i))
    (F := F) (l := atTop) hU hΦ hbi hconv hL hLU (c := -6)
    (fun ε hε => Eventually.of_forall fun i y => by linarith [hscal (σ i) y])
    (fun a _ => (Hyperbolic.scal_eq_neg_six hp hg a).ge)
  by_contra hnot
  refine hnot (exists_le_scal_volume_lt_of_almost (M := M) (a := -6) (V₁ := V - v / 2)
    (by norm_num) (by linarith) fun ε hε => ?_)
  obtain ⟨t, ht, htV⟩ : ∃ t : ℝ, 0 < t ∧ (1 + t) ^ 3 * (V + t) < V + ε := by
    have hc : Continuous fun t : ℝ => (1 + t) ^ 3 * (V + t) := by fun_prop
    obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (((hc.tendsto 0).eventually (gt_mem_nhds (show (1 + (0 : ℝ)) ^ 3 * (V + 0) < V + ε by
        simpa using hε))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t, mem_Ioi.1 ht, ht'⟩
  have hsmall : ∀ᶠ i : ℕ in atTop, (2 : ℝ) / ((σ i : ℕ) + 1) < t :=
    hσ.tendsto_atTop.eventually ((tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually (gt_mem_nhds ht))
  obtain ⟨i, ⟨⟨Φ, hΦF, hΦs, hΦsm, -⟩, g₁, hscal₁, hcomp₁, hiso₁⟩, hi⟩ :=
    ((hΦ.and (hgraft ε hε (1 + t) (by linarith))).and hsmall).exists
  have hWΦ : W ⊆ Φ.source := hΦs.symm ▸ hWU
  rcases exists_volume_lt_or_core_lost hor hirr hnt hp hg hfin D hC (a := v / 4)
    (fun D' hD' => (harea D' (hD'.symm ▸ hKD)).1) hΦsm hW hWΦ (subset_union_left.trans hLW)
    (fun l => (subset_iUnion (fun m => (D.chart m).E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4}) l).trans
      (subset_union_right.trans hLW))
    (g := g₁) (fun y hy a b => hΦF ▸ hiso₁ y hy a b) (s := -6 - ε) (by linarith) hscal₁ with
    ⟨g', hs', hv'⟩ | ⟨g', hs', hv'⟩
  · refine absurd ⟨g', hs', lt_of_lt_of_le ?_ hvV⟩ hnot
    have := Riemannian.isFiniteMeasure_volumeMeasure g'
    exact ENNReal.toReal_lt_toReal (measure_ne_top _ _) (htop _) |>.2
      (volumeMeasure_univ.trans_lt (hv'.trans_eq volumeMeasure_univ.symm))
  · refine ⟨g', hs', ?_⟩
    have := Riemannian.isFiniteMeasure_volumeMeasure (g (σ i))
    have h1 : (Riemannian.volumeMeasure g₁).real univ ≤
        (1 + t) ^ 3 * (Riemannian.volumeMeasure (g (σ i))).real univ := by
      have hle := volumeMeasure_le_of_inner_le_sq (g (σ i)) g₁ (C := 1 + t) (by linarith)
        (fun y w => (hcomp₁ y w).1) univ
      rw [Measure.smul_apply, smul_eq_mul] at hle
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at h
    have h2 : (1 + t) ^ 3 * (Riemannian.volumeMeasure (g (σ i))).real univ ≤
        (1 + t) ^ 3 * (V + t) :=
      mul_le_mul_of_nonneg_left ((hvol (σ i)).trans (by linarith)) (by positivity)
    linarith

end Geometrisation
