/-
The lifts of a cut system form a filling system.
-/
import Canon.Lemmas.FareySet.CompatibleFamily
import Canon.Lemmas.FareySet.CornerMap
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Reach
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripLifts
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.WallFilling

/-!
# The filling system of a cut system

Arcs that cut a surface into simply connected pieces lift to walls of the universal cover whose
regions have trivial stabilisers, so the pairs of ends of the walls are a filling system.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.isFilling`.
-/

open Filter Topology Set FareySet Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A point of a surface can be moved inwards. -/
theorem exists_inward_path {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (s : S) :
    ∃ c : C(ℝ, S), c 0 = s ∧ ∀ u, 0 < u → c u ∉ (𝓡∂ 2).boundary S := by
  obtain ⟨φ, hφ, hφ0, -, hφi⟩ := exists_inward_push (I := 𝓡∂ 2) (isCompact_singleton (x := s))
  refine ⟨⟨fun u => φ u s, hφ.continuous.comp (Continuous.prodMk_left s)⟩, hφ0 s, fun u hu hb => ?_⟩
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hφi u hu s rfl)

/-- A connected set in the image of an embedding lies in the image of one component. -/
theorem subset_image_connectedComponentIn {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
    {j : S → W} (hj : IsEmbedding j) {Z : Set W} (hZ : IsPreconnected Z) {U : Set S}
    (hZU : Z ⊆ j '' U) {s : S} (hs : j s ∈ Z) : Z ⊆ j '' connectedComponentIn U s := by
  have h1 : j '' (j ⁻¹' Z) = Z :=
    image_preimage_eq_of_subset (hZU.trans (image_subset_range _ _))
  have h2 : IsPreconnected (j ⁻¹' Z) := hj.isInducing.isPreconnected_image.1 (h1.symm ▸ hZ)
  rw [← h1]
  exact image_mono (h2.subset_connectedComponentIn hs fun x hx =>
    hj.injective.mem_set_image.1 (hZU hx))

open scoped unitInterval

variable {S W E X G C ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C}

/-- The cusps are the lifts of free intervals and free circles. -/
theorem isFreePart {S₀ : Type*} [TopologicalSpace S₀] [CircularOrder C] [MulAction G C]
    [SimplyConnectedSpace E] {p : E → S₀} {ι' : Type*} (T : IdealTriangulation G p cusp ι')
    (x : C) : IsFreePart G x := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4⟩ := T.hasCornerMap
  exact isFreePart_of_isLabelling ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag,
    T.not_crosses, T.finite_crosses, T.exists_crosses, T.exists_three⟩ ⟨h1, h2, h3, h4⟩ x

omit [TopologicalSpace W] in
/-- The deck transformations permute the regions. -/
theorem smul_mem_component [TopologicalSpace {x : W // x ∉ P}] (hp : IsQuotientCoveringMap p G)
    {κ : ι → Strip S} (g : G) {v w : E} (hw : w ∈ connectedComponentIn (offArcs p j κ) v) :
    g • w ∈ connectedComponentIn (offArcs p j κ) (g • v) := by
  have hE := hp.toContinuousConstSMul
  have hvO := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
  refine (isPreconnected_connectedComponentIn.image (fun w => g • w)
    (continuous_const_smul g (T := E)).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hvO)) ?_ (mem_image_of_mem _ hw)
  rintro _ ⟨w', hw', rfl⟩
  have := connectedComponentIn_subset _ _ hw'
  rwa [offArcs, mem_ofPred_eq, hp.map_smul]

namespace IsCuspedCover

variable (h : IsCuspedCover (G := G) p q e j cusp k) {κ : ι → Strip S} {δ : I}

include h

/-- Two paths over a simply connected part of the surface that start at one point and end over one
point end at one point. -/
theorem apply_one_eq_of_simplyConnected {R : Set S} [SimplyConnectedSpace R] {f g : C(I, X)}
    (hf : ∀ t, q (f t) ∈ j '' R) (hg : ∀ t, q (g t) ∈ j '' R) (h0 : f 0 = g 0)
    (h1 : q (f 1) = q (g 1)) : f 1 = g 1 := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  choose s hsR hs using hf
  choose t htR ht using hg
  have hc : ∀ {f : C(I, X)} {s : I → S}, (∀ r, j (s r) = q (f r)) → Continuous s := fun hs => by
    rw [hj.isInducing.continuous_iff]
    exact (hqc.continuous.comp (ContinuousMap.continuous _)).congr fun r => (hs r).symm
  let a : Path (⟨s 0, hsR 0⟩ : R) ⟨s 1, hsR 1⟩ :=
    ⟨⟨fun r => ⟨s r, hsR r⟩, (hc hs).subtype_mk _⟩, rfl, rfl⟩
  let b : Path (⟨s 0, hsR 0⟩ : R) ⟨s 1, hsR 1⟩ :=
    ⟨⟨fun r => ⟨t r, htR r⟩, (hc ht).subtype_mk _⟩,
      Subtype.ext (hj.injective (by rw [ht, hs, h0])),
      Subtype.ext (hj.injective (by rw [ht, hs, h1]))⟩
  let F : C(R, W) := ⟨fun x => j x, hj.continuous.comp continuous_subtype_val⟩
  have ha0 : F.comp a.toContinuousMap 0 = q (f 0) := hs 0
  have hb0 : F.comp b.toContinuousMap 0 = q (f 0) := (ht 0).trans (by rw [h0])
  have h2 := hqc.liftPath_apply_one_eq_of_homotopicRel
    (ContinuousMap.HomotopicRel.comp_continuousMap (SimplyConnectedSpace.paths_homotopic a b) F)
    (f 0) ha0 hb0
  have h3 : f = hqc.liftPath (F.comp a.toContinuousMap) (f 0) ha0 :=
    (hqc.eq_liftPath_iff' ha0).2 ⟨funext fun r => (hs r).symm, rfl⟩
  have h4 : g = hqc.liftPath (F.comp b.toContinuousMap) (f 0) hb0 :=
    (hqc.eq_liftPath_iff' hb0).2 ⟨funext fun r => (ht r).symm, h0.symm⟩
  rwa [← h3, ← h4] at h2

/-- The regions over simply connected pieces have trivial stabilisers. -/
theorem eq_one_of_mem_component [LocallyPathConnectedSpace E] (hκ : IsCutSystem κ)
    (hO : IsOpen (offArcs p j κ)) {v : E} {g : G}
    (hv : g • v ∈ connectedComponentIn (offArcs p j κ) v) : g = 1 := by
  have hpe : ∀ v, q (e v) = (p v).1 := h.proj_eq
  have hvO := connectedComponentIn_nonempty_iff.1 ⟨_, hv⟩
  have hpath : IsPathConnected (connectedComponentIn (offArcs p j κ) v) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hvO)
  obtain ⟨γ, hγ⟩ := hpath.joinedIn v (mem_connectedComponentIn hvO) _ hv
  -- the loop in the surface
  obtain ⟨s, hsκ, hs⟩ := hvO
  set R := connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ s
  have hR : ∀ t, q (e (γ t)) ∈ j '' R := fun t => by
    refine subset_image_connectedComponentIn h.isOpenEmbedding_surface.isEmbedding
      (isPreconnected_range (f := fun t => q (e (γ t)))
        (h.isQuotientCoveringMap.isCoveringMap.continuous.comp
          (h.isOpenEmbedding.continuous.comp γ.continuous))) ?_ ⟨0, ?_⟩ (mem_range_self t)
    · rintro _ ⟨t, rfl⟩
      have h1 : γ t ∈ offArcs p j κ := connectedComponentIn_subset _ _ (hγ t)
      rwa [offArcs, mem_ofPred_eq, ← hpe] at h1
    · simp only [γ.source, hpe, hs]
  have := hκ.simplyConnected s hsκ
  have h4 : g • e v = e v := by
    rw [← h.map_smul]
    have h5 := h.apply_one_eq_of_simplyConnected (R := R)
      (f := ⟨fun t => e (γ t), h.isOpenEmbedding.continuous.comp γ.continuous⟩)
      (g := .const I (e v)) hR (fun t => by simpa using hR 0) (by simp) (by
        show q (e (γ 1)) = q (e v)
        rw [γ.target, h.map_smul]
        exact h.isQuotientCoveringMap.map_smul g)
    exact (congrArg e γ.target).symm.trans h5
  have := h.isQuotientCoveringMap.isCancelSMul
  exact IsCancelSMul.right_cancel g 1 (e v) (by rw [h4, one_smul])

/-- The cusps of translates are the translates of the cusps. -/
theorem cusp_smul [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] {ι' : Type*}
    (T : IdealTriangulation G p cusp ι') (g : G) {y : X} (hy : q y ∈ P) : k (g • y) = g • k y := by
  have := h.isQuotientCoveringMap.toContinuousConstSMul
  rw [← h.comap_le_iff _ (by rwa [h.isQuotientCoveringMap.map_smul])]
  have h1 := (h.comap_le_iff y hy _).2 rfl
  rw [← T.map_smul_cusp]
  refine le_trans ?_ (map_mono h1)
  have h2 : Tendsto (fun v => g⁻¹ • v) (comap e (𝓝 (g • y))) (comap e (𝓝 y)) := by
    refine tendsto_comap_iff.2 ?_
    have h3 : Tendsto (fun z : X => g⁻¹ • z) (𝓝 (g • y)) (𝓝 y) := by
      have := (continuous_const_smul g⁻¹ (T := X)).tendsto (g • y)
      rwa [inv_smul_smul] at this
    refine (h3.comp tendsto_comap).congr fun v => ?_
    exact (h.map_smul g⁻¹ v).symm
  have h4 := map_mono (m := fun v => g • v) h2
  rw [map_map] at h4
  simpa [Function.comp_def] using h4

/-- The translates of the lifts of strips are lifts of strips. -/
theorem exists_smul_stripLift [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E]
    {ι' : Type*} (T : IdealTriangulation G p cusp ι') (g : G) (l : StripLift q j κ δ) :
    ∃ m : StripLift q j κ δ, m.1 = l.1 ∧ k (m.2.1 (0, 0)) = g • k (l.2.1 (0, 0)) ∧
      k (m.2.1 (0, 1)) = g • k (l.2.1 (0, 1)) := by
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  refine ⟨⟨l.1, ⟨fun z => g • l.2.1 z, by fun_prop⟩, fun z => ?_⟩, rfl,
    h.cusp_smul T g (h.strip_mem l 0 (Or.inl rfl)), h.cusp_smul T g (h.strip_mem l 0 (Or.inr rfl))⟩
  rw [← l.2.2]
  exact h.isQuotientCoveringMap.map_smul g

variable (κ) in
/-- The point `v` of the universal cover lies in a region with a point of the free boundary in the
component of the cusp `x`. -/
def Access (p : E → {x : W // x ∉ P}) (q : X → W) (e : E → X) (j : S → W) (k : X → C) (x : C)
    (v : E) : Prop :=
  ∃ y : X, ∃ s ∈ (𝓡∂ 2).boundary S, s ∉ ⋃ i, range (κ i).arc.1 ∧ q y = j s ∧ k y = x ∧
    y ∈ closure (e '' connectedComponentIn (offArcs p j κ) v)

/-- A point of the free boundary off the arcs is in the closure of a region. -/
theorem exists_mem_closure [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [Finite ι] {y : X} {s : S}
    (hsκ : s ∉ ⋃ i, range (κ i).arc.1) (hy : q y = j s) :
    ∃ v, y ∈ closure (e '' connectedComponentIn (offArcs p j κ) v) := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  obtain ⟨c, rfl, hc⟩ := exists_inward_path s
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ := hqc.existsUnique_continuousMap_lifts
    (⟨fun u => j (c u), hj.continuous.comp c.continuous⟩ : C(ℝ, W)) 0 y hy
  have hfq : ∀ u, q (f u) = j (c u) := congrFun hf
  obtain ⟨ε, hε, hεκ⟩ : ∃ ε > 0, ∀ u ∈ Ioc 0 ε, c u ∉ ⋃ i, range (κ i).arc.1 := by
    have h1 : IsOpen (⋃ i, range (κ i).arc.1)ᶜ := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (κ i).arc.1.continuous).isClosed).isOpen_compl
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 (h1.preimage c.continuous) 0 hsκ
    refine ⟨ε / 2, by positivity, fun u hu => h2 ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hu.1.le]
    linarith [hu.2]
  have hg : ∀ u ∈ Ioc 0 ε, ∃ v, e v = f u := fun u hu => by
    have h1 : f u ∈ range e := by
      rw [h.range_eq, mem_preimage, hfq, mem_compl_iff, h.mem_iff]
      exact hc u hu.1
    exact h1
  have : Nonempty E := ⟨(hg ε (right_mem_Ioc.2 hε)).choose⟩
  choose! g hg using hg
  have hgc : ContinuousOn g (Ioc 0 ε) := by
    rw [h.isOpenEmbedding.isInducing.continuousOn_iff]
    exact f.continuous.continuousOn.congr hg
  have hgO : g '' Ioc 0 ε ⊆ offArcs p j κ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨c u, hεκ u hu, ?_⟩
    rw [← hfq, ← hg u hu, h.proj_eq]
  refine ⟨g ε, ?_⟩
  have h1 := (isPreconnected_Ioc.image g hgc).subset_connectedComponentIn
    (mem_image_of_mem g (right_mem_Ioc.2 hε)) hgO
  refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] 0) ?_ ?_
  · rw [← hf0]
    exact (f.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT hε] with u hu
    exact ⟨g u, h1 ⟨u, hu, rfl⟩, hg u hu⟩

/-- Every cusp can be reached. -/
theorem exists_access [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [Finite ι] (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i') (x : C) :
    ∃ v, Access κ p q e j k x v := by
  obtain ⟨y₀, s₀, hs₀, hy₀, rfl⟩ := h.exists_eq x
  -- a point off the arcs
  obtain ⟨y, s, hs, hsκ, hy, hk⟩ : ∃ y, ∃ s ∈ (𝓡∂ 2).boundary S, s ∉ ⋃ i, range (κ i).arc.1 ∧
      q y = j s ∧ k y = k y₀ := by
    by_cases hsκ : s₀ ∈ ⋃ i, range (κ i).arc.1
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hsκ
      obtain ⟨l, rfl, hl⟩ := h.exists_stripLift (κ := κ) (δ := δ) i (z := (0, (t : ℝ))) (y := y₀)
        (by rw [hy₀, StripLift.arc_projIcc, projIcc_val])
      have ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
        rw [← stripPoint_mem_boundary_iff δ (z := (0, (t : ℝ))) t.2]
        refine ((κ l.1).isLocalDiffeomorph.preimage_boundary (by simp)).le ?_
        rwa [mem_preimage, StripLift.arc_projIcc, projIcc_val]
      refine ⟨l.2.1 (1, t), _, ?_, ?_, l.2.2 _, by rw [h.cusp_strip l 1 ht, hl]⟩
      · rw [← h.mem_iff, ← l.2.2]
        exact h.strip_mem l 1 ht
      · exact StripLift.notMem_arcs hδ hκ l.1 ⟨⟨by norm_num, le_rfl⟩, t.2⟩ one_ne_zero
    · exact ⟨y₀, s₀, hs₀, hsκ, hy₀, rfl⟩
  obtain ⟨v, hv⟩ := h.exists_mem_closure hsκ hy
  exact ⟨v, y, s, hs, hsκ, hy, hk, hv⟩

/-- Regions with a point of the free boundary come near the cusp of the point. -/
theorem nonempty_of_access {x : C} {v : E} (hv : Access κ p q e j k x v) {N : Set E}
    (hN : N ∈ cusp x) :
    (connectedComponentIn (offArcs p j κ) v ∩ N).Nonempty := by
  obtain ⟨y, s, hs, -, hy, rfl, hcl⟩ := hv
  have hyP : q y ∈ P := by rwa [hy, h.mem_iff]
  obtain ⟨U, hU, hUN⟩ := mem_comap.1 ((h.comap_le_iff y hyP _).2 rfl hN)
  obtain ⟨_, hu, v', hv', rfl⟩ := mem_closure_iff_nhds.1 hcl U hU
  exact ⟨v', hv', hUN hu⟩

/-- Access is preserved by the deck transformations. -/
theorem access_smul [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] {ι' : Type*}
    (T : IdealTriangulation G p cusp ι') (g : G) {x : C} {v : E} (hv : Access κ p q e j k x v) :
    Access κ p q e j k (g • x) (g • v) := by
  have hE := T.isQuotientCoveringMap.toContinuousConstSMul
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨y, s, hs, hsκ, hy, rfl, hcl⟩ := hv
  refine ⟨g • y, s, hs, hsκ, by rw [h.isQuotientCoveringMap.map_smul, hy],
    h.cusp_smul T g (by rwa [hy, h.mem_iff]), ?_⟩
  have h1 := image_closure_subset_closure_image (continuous_const_smul g (T := X))
    (mem_image_of_mem (fun z => g • z) hcl)
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨g • w, smul_mem_component T.isQuotientCoveringMap g hw, h.map_smul g w⟩

/-- The regions next to a wall have points of the free boundary at both ends of the wall. -/
theorem access_nextTo [Nonempty E] [T2Space S] [Finite ι] (hp : Continuous p) (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')
    (l : StripLift q j κ δ) {t : ℝ} (ht : t = 0 ∨ t = 1) (ε : Bool) :
    Access κ p q e j k (k (l.2.1 (0, t))) (nextTo (l.toCover e) ε) := by
  set s₀ : ℝ := bif ε then -1 / 2 else 1 / 2 with hs₀
  have h1 : s₀ ∈ Ioo (-1 : ℝ) 1 := by cases ε <;> constructor <;> norm_num [hs₀]
  have h2 : s₀ ≠ 0 := by cases ε <;> norm_num [hs₀]
  have h3 : decide (s₀ < 0) = ε := by cases ε <;> norm_num [hs₀]
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  have hw := h.isWallFamily hp hδ hκ
  refine ⟨l.2.1 (s₀, t), _, ?_, StripLift.notMem_arcs hδ hκ l.1 ⟨Ioo_subset_Icc_self h1, ht'⟩ h2,
    l.2.2 _, h.cusp_strip l s₀ ht, ?_⟩
  · rw [← h.mem_iff, ← l.2.2]
    exact h.strip_mem l s₀ ht
  · have h4 : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    refine map_mem_closure (f := fun u => l.2.1 (s₀, u)) (by fun_prop) h4 fun u hu => ?_
    have h5 := hw.mem_component l (q := (s₀, u)) ⟨h1, hu⟩ h2
    rw [h.diff_midLine_eq, h3] at h5
    exact ⟨_, h5, h.toCover_eq l ⟨h1, hu⟩⟩

section Walls

variable [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] [T2Space S] [Finite ι]
  {ι' : Type*} (T : IdealTriangulation G p cusp ι')

include T

/-- The complement of the arcs is open in the universal cover. -/
theorem isOpen_offArcs : IsOpen (offArcs p j κ) :=
  (h.isOpenEmbedding_surface.isOpenMap _ (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (κ i).arc.1.continuous).isClosed).isOpen_compl).preimage
      (continuous_subtype_val.comp T.isQuotientCoveringMap.isCoveringMap.continuous)

variable [LocallyPathConnectedSpace E] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The lifts of disjoint arcs form a tree of walls.** -/
theorem exists_isWallTree (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i') :
    ∃ (τ : StripLift q j κ δ → offArcs p j κ → Bool) (c : StripLift q j κ δ → C → Bool)
      (n : StripLift q j κ δ → Bool → offArcs p j κ),
      IsWallTree (fun l => k (l.2.1 (0, 0))) (fun l => k (l.2.1 (0, 1))) τ c n
        (fun x v => Access κ p q e j k x v) ∧ (∀ l ε, (n l ε : E) = nextTo (l.toCover e) ε) ∧
      ∀ v w, (∀ l, τ l v = τ l w) ↔ (w : E) ∈ connectedComponentIn (offArcs p j κ) v := by
  have hp := T.isQuotientCoveringMap.isCoveringMap.continuous
  exact (h.isWallFamily hp hδ hκ).exists_isWallTree T h.diff_midLine_eq
    (A := Access κ p q e j k) (fun x v hv N hN => h.nonempty_of_access hv hN)
    (fun l ε => h.access_nextTo hp hδ hκ l (Or.inl rfl) ε)
    (fun l ε => h.access_nextTo hp hδ hκ l (Or.inr rfl) ε) (h.exists_access hδ hκ)

/-- **The pairs of cusps of a cut system form a filling system.** -/
theorem isFilling (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')
    (hcut : IsCutSystem κ) :
    IsFilling G (wallPairs (fun l : StripLift q j κ δ => k (l.2.1 (0, 0)))
      fun l => k (l.2.1 (0, 1))) := by
  have hfarey := T.isFareyAction
  obtain ⟨τ, c, n, hT, -, hτ⟩ := h.exists_isWallTree T hδ hκ
  refine hT.isFilling (isFreePart T) (fun x => ?_) T.card_le_of_compatible (fun g l => ?_)
    (fun g v => ⟨g • v.1, ?_⟩) (fun g x v hv => h.access_smul T g hv)
    (fun g v w hvw => (hτ _ _).2 (smul_mem_component T.isQuotientCoveringMap g ((hτ v w).1 hvw)))
    fun g v hv => h.eq_one_of_mem_component hcut (h.isOpen_offArcs T)
      ((hτ _ _).1 fun l => (hv l).symm)
  · obtain ⟨a, b, -, hab, -⟩ := T.exists_three
    by_cases ha : a = x
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  · obtain ⟨m, -, h0, h1⟩ := h.exists_smul_stripLift T g l
    exact ⟨m, by rw [h0, h1]⟩
  · exact connectedComponentIn_subset _ _
      (smul_mem_component T.isQuotientCoveringMap g (mem_connectedComponentIn v.2))

end Walls

end IsCuspedCover

end StatementNotions.OpenModuli
