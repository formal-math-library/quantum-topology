import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.BandedRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.DiscPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology

/-!
# Caps of the rim of a banded map

A region of one part of the edge that a circle of the rim of a banded map bounds, together with
some filled sutures, has that circle in a band: off the bands it would be cleared. When it has a
non-negative Euler characteristic that band is about a filled suture, as the sides point away from
parts that cap to a disc or an annulus. So no circle bounds a disc, and circles parallel to filled
sutures run in their bands, coherent with them.

## Main results

* `Canon.Sutured.Piece.IsBanded.not_hasTrivialCircle`
* `Canon.Sutured.Piece.IsBanded.mem_filledBand_of_isParallelToFilled`
* `Canon.Sutured.Piece.IsBanded.hasCoherentRim`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- The cylinder has plane charts. -/
theorem hasPlaneCharts_cylinder : HasPlaneCharts (Circle × ℝ) := fun q => by
  obtain ⟨a, ha⟩ := Circle.exp_surjective q.1
  obtain ⟨c, hc, hce⟩ := isLocalHomeomorph_circleExp a
  refine ⟨(c.symm.prod (OpenPartialHomeomorph.refl ℝ)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  have : q.1 ∈ c.target := by
    rw [← ha, hce]
    exact c.map_source hc
  simp [this]

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P : Piece N} {δ : ℝ} {e : N × ℝ → N} {φ : N → ℂ} {o : N → ℝ} {s : Bool}
  {S Z F : Set N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
private theorem sideSign_mul_self (s : Bool) : sideSign s * sideSign s = 1 := by
  cases s <;> simp [sideSign]

/-- A cap in the part `s`: a compact connected set that is a neighbourhood in the edge of its
points off its border, which is made of the circle `Z` of the rim and the filled points `F`, and
is the closure of these. -/
private structure IsCap (P : Piece N) (φ : N → ℂ) (s : Bool) (S Z F : Set N) : Prop where
  isCompact : IsCompact S
  isPreconnected : IsPreconnected S
  subset_part : S ⊆ P.part s
  eq_component : ∀ y ∈ Z, Z = connectedComponentIn (P.rim φ) y
  nonempty : Z.Nonempty
  subset_filled : F ⊆ P.filled
  isClosed : IsClosed (Z ∪ F)
  inner : ∀ y ∈ S \ (Z ∪ F), S ∈ 𝓝[P.edge] y
  border : ∀ y ∈ Z ∪ F, y ∈ S ∧ S ∉ 𝓝[P.edge] y ∧ y ∈ closure (S \ (Z ∪ F))

omit [SigmaCompactSpace N] in
/-- The image of a set in a space with plane charts is a neighbourhood in the edge exactly at the
images of its inner points. -/
private theorem image_mem_nhdsWithin_iff {X : Type*} [TopologicalSpace X] (hX : HasPlaneCharts X)
    {K : Set X} (hK : IsCompact K) {f : X → N} (hf : ContinuousOn f K) (hi : InjOn f K)
    (hfE : MapsTo f K P.edge) {w : X} (hw : w ∈ K) :
    f '' K ∈ 𝓝[P.edge] f w ↔ w ∈ interior K := by
  classical
  constructor
  · intro hn
    have : Nonempty X := ⟨w⟩
    obtain ⟨O, hO, hwO, hsub⟩ := mem_nhdsWithin.1 hn
    let g : P.edge → X := fun y => invFunOn f K y
    set U : Set P.edge := Subtype.val ⁻¹' O
    have hmem : ∀ y ∈ U, (y : N) ∈ f '' K := fun y hy => hsub ⟨hy, y.2⟩
    have hg : ContinuousOn g U :=
      (continuousOn_invFunOn hK hf hi).comp continuous_subtype_val.continuousOn hmem
    have hgi : InjOn g U := fun y hy z hz he => Subtype.ext <| by
      rw [← invFunOn_eq (hmem y hy), ← invFunOn_eq (hmem z hz)]
      exact congrArg f he
    have hopen := isOpen_image_of_planeCharts P.hasPlaneCharts_edge hX
      (hO.preimage continuous_subtype_val) hg hgi
    refine interior_maximal ?_ hopen ⟨⟨f w, hfE hw⟩, hwO, hi.leftInvOn_invFunOn hw⟩
    rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (hmem y hy)
  · intro hwi
    let g : X → P.edge := fun v => if hv : v ∈ K then ⟨f v, hfE hv⟩ else ⟨f w, hfE hw⟩
    have hgf : ∀ v ∈ interior K, (g v : N) = f v := fun v hv => by
      simp only [g, dif_pos (interior_subset hv)]
    have hg : ContinuousOn g (interior K) := continuousOn_iff_continuous_domRestrict.2
      (IsEmbedding.subtypeVal.isInducing.continuous_iff.2
        ((hf.mono interior_subset).domRestrict.congr fun v => (hgf v v.2).symm))
    have hopen := isOpen_image_of_planeCharts hX P.hasPlaneCharts_edge isOpen_interior hg
      fun v hv v' hv' he => hi (interior_subset hv) (interior_subset hv')
        (by rw [← hgf v hv, ← hgf v' hv', he])
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hopen
    refine mem_nhdsWithin.2 ⟨O, hO, ?_, fun y ⟨hy, hyE⟩ => ?_⟩
    · rw [← hgf w hwi]
      exact hOe.ge ⟨w, hwi, rfl⟩
    · obtain ⟨v, hv, hvy⟩ := hOe.le (show (⟨y, hyE⟩ : P.edge) ∈ Subtype.val ⁻¹' O from hy)
      exact ⟨v, interior_subset hv, (hgf v hv).symm.trans (congrArg Subtype.val hvy)⟩

omit [SigmaCompactSpace N] in
/-- A set with dense inner points, embedded in a part, is a cap. -/
private theorem isCap_image {X : Type*} [TopologicalSpace X] (hX : HasPlaneCharts X)
    {K Z₀ F₀ : Set X}
    (hK : IsCompact K) (hKp : IsPreconnected K) (hd : K ⊆ closure (interior K))
    (hb : K \ interior K = Z₀ ∪ F₀) {f : X → N} (hf : ContinuousOn f K) (hi : InjOn f K)
    (hfA : MapsTo f K (P.part s)) (hZn : Z₀.Nonempty)
    (hZ : ∀ y ∈ f '' Z₀, f '' Z₀ = connectedComponentIn (P.rim φ) y)
    (hF : f '' F₀ ⊆ P.filled) : IsCap P φ s (f '' K) (f '' Z₀) (f '' F₀) := by
  have hfE : MapsTo f K P.edge := fun v hv => part_subset_edge s (hfA hv)
  have hsub : Z₀ ∪ F₀ ⊆ K := hb ▸ sdiff_subset
  have himg : f '' Z₀ ∪ f '' F₀ = f '' (K \ interior K) := by rw [hb, image_union]
  refine ⟨hK.image_of_continuousOn hf, hKp.image f hf, hfA.image_subset, hZ, hZn.image f, hF,
    himg ▸ ((hK.diff isOpen_interior).image_of_continuousOn (hf.mono sdiff_subset)).isClosed,
    ?_, ?_⟩
  · rintro _ ⟨⟨v, hv, rfl⟩, hvn⟩
    refine (image_mem_nhdsWithin_iff hX hK hf hi hfE hv).2 (by_contra fun h => hvn ?_)
    exact himg ▸ mem_image_of_mem f ⟨hv, h⟩
  · intro y hy
    rw [himg] at hy ⊢
    obtain ⟨v, ⟨hv, hvi⟩, rfl⟩ := hy
    refine ⟨mem_image_of_mem f hv, fun h => hvi ((image_mem_nhdsWithin_iff hX hK hf hi hfE hv).1 h),
      ?_⟩
    have hcl := ((hf v hv).mono (show interior K ⊆ K from interior_subset)).mem_closure_image
      (hd hv)
    refine closure_mono ?_ hcl
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_image_of_mem f (interior_subset hu), fun ⟨u', hu', he⟩ => hu'.2 ?_⟩
    rwa [hi hu'.1 (interior_subset hu) he]

variable {x y z : N}

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A connected part of the edge off the border lies in a cap or outside it. -/
private theorem IsCap.subset_or_disjoint (hS : IsCap P φ s S Z F) {H : Set N}
    (hH : IsPreconnected H) (hHE : H ⊆ P.edge) (hd : Disjoint H (Z ∪ F)) :
    H ⊆ S \ (Z ∪ F) ∨ Disjoint H S := by
  have hcov : H ⊆ interior (S ∪ P.edgeᶜ) ∪ Sᶜ := fun y hy => by
    by_cases hyS : y ∈ S
    · refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
      filter_upwards [mem_nhdsWithin_iff_eventually.1 (hS.inner y ⟨hyS, disjoint_left.1 hd hy⟩)]
        with v hv
      by_cases hvE : v ∈ P.edge
      exacts [Or.inl (hv hvE), Or.inr hvE]
    · exact Or.inr hyS
  have hdis : H ∩ (interior (S ∪ P.edgeᶜ) ∩ Sᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨hy, h1, h2⟩ =>
      ((interior_subset h1).resolve_right fun hn => hn (hHE hy)) |> h2
  rcases isPreconnected_iff_subset_of_disjoint.1 hH _ _ isOpen_interior
    hS.isCompact.isClosed.isOpen_compl hcov hdis with h | h
  · refine Or.inl fun y hy => ⟨?_, disjoint_left.1 hd hy⟩
    exact (interior_subset (h hy)).resolve_right fun hn => hn (hHE hy)
  · exact Or.inr (subset_compl_iff_disjoint_right.1 h)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The inner points of a cap are off the sutures. -/
private theorem IsCap.sign_ne_zero (hS : IsCap P φ s S Z F) (h : P.IsBanded δ o e φ)
    (hy : y ∈ S \ (Z ∪ F)) : P.sign y ≠ 0 := fun h0 => by
  have hyS : y ∈ P.sutures := ⟨part_subset_edge s (hS.subset_part hy.1), h0⟩
  have hδ := h.pos
  obtain ⟨w, hw, hyw⟩ := h.chart.exists_eq hyS.1 (by rw [h0, abs_zero]; exact hδ.le)
  rw [h0] at hyw
  subst hyw
  have hc : ContinuousOn (fun u => e (w, u)) (Icc (-δ) δ) :=
    h.chart.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hw, hu⟩
  have h0I : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have ht : Tendsto (fun u => e (w, u)) (𝓝[Icc (-δ) δ] 0) (𝓝[P.edge] e (w, 0)) :=
    tendsto_nhdsWithin_iff.2
      ⟨hc 0 h0I, eventually_nhdsWithin_of_forall fun u hu => h.chart.mem_edge hw hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (ht (hS.inner _ hy))
  set u := -(sideSign s) * (min ε δ / 2)
  have hm : 0 < min ε δ := lt_min hε hδ
  have habs : |u| = min ε δ / 2 := by
    cases s <;> simp [u, sideSign] <;> linarith
  have huI : u ∈ Icc (-δ) δ := abs_le.1 (by rw [habs]; linarith [min_le_right ε δ])
  have hmem := hS.subset_part (hball ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, habs]; linarith [min_le_left ε δ], huI⟩)
  have h1 := (mem_part_iff.1 hmem).2
  rw [h.chart.sign w hw u huI] at h1
  simp only [u] at h1
  rw [← mul_assoc, mul_neg, sideSign_mul_self] at h1
  linarith

omit [SigmaCompactSpace N] in
/-- The circle of a cap is not off the band: there it would be cleared. -/
private theorem IsCap.false_of_off_band (hS : IsCap P φ s S Z F) (h : P.IsBanded δ o e φ)
    (hφ : P.IsSheet φ) (hoff : ∀ y ∈ Z, δ < |P.sign y|) : False := by
  classical
  have hδ := h.pos
  set X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
  set B := S \ (Z ∪ F)
  set W := B ∩ X
  have hZR : Z ⊆ P.rim φ := fun v hv => by
    rw [hS.eq_component v hv] at hv
    exact connectedComponentIn_subset _ _ hv
  have hXc : IsClosed X := P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const P.continuous_sign.abs)
  have hW : ∀ v ∈ W, W ∈ 𝓝[X] v := fun v hv => by
    refine inter_mem (inter_mem (nhdsWithin_mono _ (fun u hu => hu.1) (hS.inner v hv.1)) ?_)
      self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds hv.1.2)
  have hfr : ∀ v ∈ closure W \ W, v ∈ Z := fun v hv => by
    have hvX : v ∈ X := hXc.closure_subset_iff.2 inter_subset_right hv.1
    have hvS : v ∈ S := hS.isCompact.isClosed.closure_subset_iff.2
      (fun u hu => hu.1.1) hv.1
    by_contra hvZ
    refine hv.2 ⟨⟨hvS, ?_⟩, hvX⟩
    rintro (h' | h')
    · exact hvZ h'
    · have := hvX.2
      rw [(P.filled_subset (hS.subset_filled h')).2, abs_zero] at this
      linarith
  have hZcl : ∀ v ∈ Z, v ∈ closure W := fun v hv => by
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨u, huO, huB⟩ := mem_closure_iff_nhds.1 (hS.border v (Or.inl hv)).2.2 _
      (inter_mem hO ((isOpen_lt continuous_const P.continuous_sign.abs).mem_nhds
        (show δ / 4 < |P.sign v| by linarith [hoff v hv])))
    exact ⟨u, huO.1, huB, part_subset_edge s (hS.subset_part huB.1), le_of_lt huO.2⟩
  have := hφ.hasArcs_rim.locallyConnectedSpace
  let Pe : N → ℝ → Prop := fun v a => ∀ᶠ u in 𝓝[X] v, u ∈ W ↔ 0 < a * (φ u).im
  -- at each point of the circle one side is in the cap
  have hside : ∀ v ∈ Z, Pe v 1 ∨ Pe v (-1) := fun v hv => by
    have hvR := hZR hv
    have hcomp : connectedComponentIn (P.rim φ) v ∈ 𝓝[P.rim φ] v :=
      connectedComponentIn_mem_nhdsWithin (mem_connectedComponentIn hvR)
    rw [← hS.eq_component v hv] at hcomp
    obtain ⟨O₀, hO₀, hvO₀, hO₀Z⟩ := mem_nhdsWithin.1 hcomp
    have hO : O₀ ∩ {u | δ / 4 < |P.sign u|} ∈ 𝓝 v := (hO₀.inter
      (isOpen_lt continuous_const P.continuous_sign.abs)).mem_nhds
        ⟨hvO₀, show δ / 4 < |P.sign v| by linarith [hoff v hv]⟩
    obtain ⟨W₀, hW₀, hvW, hWO, hreal, hhalf⟩ := hφ.exists_halves hvR hO
    have him0 : ∀ u ∈ W₀, u ∈ P.edge → (φ u).im = 0 → u ∈ Z := fun u hu huE hu0 =>
      hO₀Z ⟨(hWO hu).1, huE, hreal u hu huE hu0⟩
    have hdis : ∀ a : ℝ, Disjoint {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < a * (φ u).im} (Z ∪ F) :=
      fun a => disjoint_left.2 fun u hu hu' => by
        rcases hu' with hu' | hu'
        · have h1 := hu.2.2
          rw [(hZR hu').2, Complex.one_im, mul_zero] at h1
          exact h1.false
        · have h1 : δ / 4 < |P.sign u| := (hWO hu.1).2
          rw [(P.filled_subset (hS.subset_filled hu')).2, abs_zero] at h1
          linarith
    have hdich : ∀ a : ℝ, a ≠ 0 → {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < a * (φ u).im} ⊆ B ∨
        Disjoint {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < a * (φ u).im} S := fun a ha =>
      hS.subset_or_disjoint (hhalf a ha).1 (fun u hu => hu.2.1) (hdis a)
    obtain ⟨u₀, hu₀W, hu₀B⟩ := mem_closure_iff.1 (hS.border v (Or.inl hv)).2.2 W₀ hW₀ hvW
    have hu₀E := part_subset_edge s (hS.subset_part hu₀B.1)
    have hu₀i : (φ u₀).im ≠ 0 := fun h0 => hu₀B.2 (Or.inl (him0 u₀ hu₀W hu₀E h0))
    have key : ∀ a : ℝ, a = 1 ∨ a = -1 → 0 < a * (φ u₀).im → Pe v a := fun a ha hpos => by
      have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
      have hA : {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < a * (φ u).im} ⊆ B := (hdich a ha0).resolve_right
        fun hd => disjoint_left.1 hd ⟨hu₀W, hu₀E, hpos⟩ hu₀B.1
      have hA' : Disjoint {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < -a * (φ u).im} S := by
        refine (hdich (-a) (neg_ne_zero.2 ha0)).resolve_left fun hB' =>
          (hS.border v (Or.inl hv)).2.1 ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW₀.mem_nhds hvW)]
          with u huE huW
        rcases lt_trichotomy (a * (φ u).im) 0 with hlt | heq | hgt
        · exact (hB' ⟨huW, huE, by rw [neg_mul]; linarith⟩).1
        · exact (hS.border u (Or.inl (him0 u huW huE
            ((mul_eq_zero.1 heq).resolve_left ha0)))).1
        · exact (hA ⟨huW, huE, hgt⟩).1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW₀.mem_nhds hvW)]
        with u huX huW
      refine ⟨fun huB => ?_, fun hu => ⟨hA ⟨huW, huX.1, hu⟩, huX⟩⟩
      rcases lt_trichotomy (a * (φ u).im) 0 with hlt | heq | hgt
      · exact absurd huB.1.1 (disjoint_left.1 hA' ⟨huW, huX.1, by rw [neg_mul]; linarith⟩)
      · exact absurd (Or.inl (him0 u huW huX.1 ((mul_eq_zero.1 heq).resolve_left ha0))) huB.1.2
      · exact hgt
    rcases hu₀i.lt_or_gt with hlt | hgt
    · exact Or.inr (key (-1) (Or.inr rfl) (by linarith))
    · exact Or.inl (key 1 (Or.inl rfl) (by linarith))
  have hexc : ∀ v ∈ Z, Pe v 1 → ¬ Pe v (-1) := fun v hv h1 h2 => by
    have : (𝓝[W] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hZcl v hv)
    obtain ⟨u, ⟨hu1, hu2⟩, huW⟩ := (((h1.and h2).filter_mono
      (nhdsWithin_mono _ (show W ⊆ X from inter_subset_right))).and self_mem_nhdsWithin).exists
    linarith [hu1.1 huW, hu2.1 huW]
  obtain ⟨z, hz⟩ := hS.nonempty
  have : PreconnectedSpace Z := Subtype.preconnectedSpace
    (hS.eq_component z hz ▸ isPreconnected_connectedComponentIn)
  have hlc : IsLocallyConstant fun v : Z => decide (Pe v.1 1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have htend : Tendsto (Subtype.val : Z → N) (𝓝 v) (𝓝[X] v.1) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto v, Eventually.of_forall fun u =>
        ⟨(hZR u.2).1, by linarith [hoff u.1 u.2]⟩⟩
    rcases hside v.1 v.2 with h1 | h1
    · filter_upwards [htend.eventually (eventually_eventually_nhdsWithin.2 h1)] with u hu
      simp [show Pe u.1 1 from hu, h1]
    · have hn : ¬ Pe v.1 1 := fun h2 => hexc v.1 v.2 h2 h1
      filter_upwards [htend.eventually (eventually_eventually_nhdsWithin.2 h1)] with u hu
      simp [show ¬ Pe u.1 1 from fun h2 => hexc u.1 u.2 h2 hu, hn]
  have hne : (closure W \ W).Nonempty := ⟨z, hZcl z hz, fun hw => hw.1.2 (Or.inl hz)⟩
  have hbd : ∀ v ∈ closure W \ W, δ / 2 < |P.sign v| := fun v hv => by
    linarith [hoff v (hfr v hv)]
  by_cases h1 : Pe z 1
  · refine h.cleared W inter_subset_right 1 hW hne hbd fun v hv => ⟨(hZR (hfr v hv)).2, ?_⟩
    have := hlc.apply_eq_of_preconnectedSpace ⟨v, hfr v hv⟩ ⟨z, hz⟩
    simpa [h1, Pe] using this
  · refine h.cleared W inter_subset_right (-1) hW hne hbd fun v hv => ⟨(hZR (hfr v hv)).2, ?_⟩
    have := hlc.apply_eq_of_preconnectedSpace ⟨v, hfr v hv⟩ ⟨z, hz⟩
    exact (hside v (hfr v hv)).resolve_left fun h2 => h1 (by simpa [h2] using this)

/-- The sides point away from each part with a suture that is not filled that caps to a disc or an
annulus. -/
def SidesAway (P : Piece N) (o : N → ℝ) : Prop :=
  ∀ s, ∀ x ∈ P.part s, let K := connectedComponentIn (P.part s) x
    (K ∩ (P.sutures \ P.filled)).Nonempty →
      0 ≤ eulerCharacteristic K + (connectedComponentIn P.filled '' (P.filled ∩ K)).ncard →
    ∃ y ∈ K ∩ (P.sutures \ P.filled), o y = if s then 1 else 0

/-- When the circle of a cap of non-negative Euler characteristic runs in a band, its suture is
filled and is either in the border or the only suture of the part besides those. -/
private theorem IsCap.band_circle (hN : IsOrientableManifold 3 N) (hS : IsCap P φ s S Z F)
    (h : P.IsBanded δ o e φ) (ho : P.IsSideChoice δ o) (hoa : P.SidesAway o) {χ : ℤ}
    (hχ : HasEulerChar S χ) (hχ0 : 0 ≤ χ) (hx : x ∈ P.sutures) {t : ℝ}
    (ht : 0 < sideSign s * t) (htδ : |t| < δ / 4) (hox : o x = (1 - sideSign s) / 2)
    (hZ : Z = e '' connectedComponentIn P.sutures x ×ˢ {t}) :
    x ∈ P.filled ∧ (x ∈ F ∨
      (∀ y ∈ connectedComponentIn (P.part s) x, y ∈ P.sutures →
        y ∈ connectedComponentIn P.sutures x ∨ y ∈ F) ∧
      eulerCharacteristic (connectedComponentIn (P.part s) x) = χ) := by
  have hδ := h.pos
  have hδ1 := h.le_one
  set σ := sideSign s
  have hσσ : σ * σ = 1 := sideSign_mul_self s
  have hσabs : |σ| = 1 := by cases s <;> simp [σ, sideSign]
  set r := σ * t
  have hr : r = |t| := by rw [← abs_of_pos ht, abs_mul, hσabs, one_mul]
  have hrδ : r < δ / 4 := hr ▸ htδ
  have htr : t = σ * r := by rw [← mul_assoc, hσσ, one_mul]
  set C := connectedComponentIn P.sutures x
  have hCs : C ⊆ P.sutures := connectedComponentIn_subset _ _
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hscale : ∀ u, |u| ≤ δ → σ * u ∈ Icc (-δ) δ := fun u hu =>
    abs_le.1 (by rwa [abs_mul, hσabs, one_mul])
  have hsign : ∀ w ∈ P.sutures, ∀ u, |u| ≤ δ → P.sign (e (w, σ * u)) = σ * u :=
    fun w hw u hu => h.chart.sign w hw _ (hscale u hu)
  have hpart : ∀ v ∈ P.sutures, ∀ u, |u| ≤ δ → (e (v, σ * u) ∈ P.part s ↔ 0 ≤ u) :=
    fun v hv u hu => by
      rw [mem_part_iff, and_iff_right (h.chart.mem_edge hv (hscale u hu)), hsign v hv u hu,
        ← mul_assoc, hσσ, one_mul]
  have hstrip : ∀ w ∈ P.sutures, ∀ a b : ℝ, 0 ≤ a → b ≤ δ → (w ∈ C → r ≤ a ∨ b ≤ r) →
      let H := (fun p : N × ℝ => e (p.1, σ * p.2)) '' connectedComponentIn P.sutures w ×ˢ Ioo a b
      H ⊆ S \ (Z ∪ F) ∨ Disjoint H S := by
    intro w hw a b ha hb hwC H
    have hsub : ∀ p ∈ connectedComponentIn P.sutures w ×ˢ Ioo a b,
        p.1 ∈ P.sutures ∧ |p.2| ≤ δ := fun p hp =>
      ⟨connectedComponentIn_subset _ _ hp.1,
        abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    refine hS.subset_or_disjoint ?_ ?_ (disjoint_left.2 ?_)
    · refine (isPreconnected_connectedComponentIn.prod isPreconnected_Ioo).image _ ?_
      exact h.chart.continuousOn.comp (by fun_prop)
        fun p hp => ⟨(hsub p hp).1, hscale _ (hsub p hp).2⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact h.chart.mem_edge (hsub p hp).1 (hscale _ (hsub p hp).2)
    · rintro _ ⟨⟨v, u⟩, hp, rfl⟩ hv
      obtain ⟨hvs, hu⟩ := hsub _ hp
      have hsv := hsign v hvs u hu
      rcases hv with hv | hv
      · rw [hZ] at hv
        obtain ⟨⟨q, τ⟩, ⟨hq, hτt : τ = t⟩, hqe⟩ := hv
        obtain rfl : t = τ := hτt.symm
        have heq := h.chart.bijOn.injOn (mk_mem_prod (hCs hq) (abs_le.1 (by linarith)))
          (mk_mem_prod hvs (hscale u hu)) hqe
        obtain ⟨rfl, hτ⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
        have hur : u = r := by rw [show r = σ * t from rfl, hτ, ← mul_assoc, hσσ, one_mul]
        have hwC' : w ∈ C := by
          show w ∈ connectedComponentIn P.sutures x
          rw [connectedComponentIn_eq hq, ← connectedComponentIn_eq hp.1]
          exact mem_connectedComponentIn hw
        rcases hwC hwC' with h' | h' <;> linarith [hp.2.1, hp.2.2]
      · rw [(P.filled_subset (hS.subset_filled hv)).2] at hsv
        have : u = 0 := by
          rcases mul_eq_zero.1 hsv.symm with h' | h'
          · rw [h', zero_mul] at hσσ; exact absurd hσσ zero_ne_one
          · exact h'
        linarith [hp.2.1]
  -- near a suture only its strip and the suture are in the part
  have hnear : ∀ w ∈ P.sutures, ∀ b : ℝ, 0 < b → b ≤ δ → ∀ᶠ v in 𝓝[P.edge] w, v ∈ P.part s →
      v ∈ connectedComponentIn P.sutures w ∨
        v ∈ (fun p : N × ℝ => e (p.1, σ * p.2)) '' connectedComponentIn P.sutures w ×ˢ Ioo 0 b := by
    intro w hw b hb hbδ
    have hmem := h.chart.image_mem_nhdsWithin_edge hw (t := 0) (by rwa [abs_zero])
      (Ioo_mem_nhds (neg_lt_zero.2 hb) hb)
    rw [h.chart.zero w hw] at hmem
    filter_upwards [hmem] with v hv hvA
    obtain ⟨⟨q, τ⟩, ⟨hq, ⟨hτ, hτI⟩⟩, rfl⟩ := hv
    have hqs : q ∈ P.sutures := connectedComponentIn_subset _ _ hq
    have hττ : σ * (σ * τ) = τ := by rw [← mul_assoc, hσσ, one_mul]
    have habs : |σ * τ| < b := by
      rw [abs_mul, hσabs, one_mul]
      exact abs_lt.2 hτ
    have hpos := (hpart q hqs (σ * τ) (habs.le.trans hbδ)).1 (by rwa [hττ])
    rcases hpos.eq_or_lt with h0 | hlt
    · left
      rw [show τ = 0 by rw [← hττ, ← h0, mul_zero], h.chart.zero q hqs]
      exact hq
    · exact Or.inr ⟨(q, σ * τ), ⟨hq, hlt, (abs_lt.1 habs).2⟩, by simp only [hττ]⟩
  have hinner0 : ∀ v ∈ S \ (Z ∪ F), v ∉ P.sutures := fun v hv hvs => hS.sign_ne_zero h hv hvs.2
  set lo := (fun p : N × ℝ => e (p.1, σ * p.2)) '' C ×ˢ Ioo 0 r
  set hi := (fun p : N × ℝ => e (p.1, σ * p.2)) '' C ×ˢ Ioo r δ
  rcases hstrip x hx 0 r le_rfl (by linarith) (fun _ => Or.inr le_rfl) with hlo | hlo
  · -- the side of the suture
    have hxS : x ∈ S := by
      have hcl : x ∈ closure lo := by
        have hc : ContinuousWithinAt (fun u => e (x, σ * u)) (Icc 0 r) 0 :=
          (h.chart.continuousOn.comp (by fun_prop) fun u hu =>
            ⟨hx, hscale u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩)
            0 (left_mem_Icc.2 ht.le)
        have h1 := (hc.mono Ioo_subset_Icc_self).mem_closure_image
          (by rw [closure_Ioo ht.ne]; exact left_mem_Icc.2 ht.le)
        simp only [mul_zero, h.chart.zero x hx] at h1
        refine closure_mono ?_ h1
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(x, u), ⟨hxC, hu⟩, rfl⟩
      exact hS.isCompact.isClosed.closure_subset_iff.2 (hlo.trans sdiff_subset) hcl
    have hxE : x ∈ Z ∪ F := by_contra fun hn => hinner0 x ⟨hxS, hn⟩ hx
    rcases hxE with hxZ | hxF
    · rw [hZ] at hxZ
      obtain ⟨⟨q, τ⟩, ⟨hq, hτt : τ = t⟩, hqe⟩ := hxZ
      obtain rfl : t = τ := hτt.symm
      have h1 := congrArg P.sign hqe
      rw [h.chart.sign q (hCs hq) t (abs_le.1 (by linarith)), hx.2] at h1
      exact absurd (show r = 0 from (congrArg (σ * ·) h1).trans (mul_zero σ)) ht.ne'
    · exact ⟨hS.subset_filled hxF, Or.inl hxF⟩
  -- the side away from the suture: the cap and the collar make up the part
  have hcircle : ∀ v ∈ Z, ∀ᶠ u in 𝓝[P.edge] v, u ∈ lo ∨ u ∈ Z ∨ u ∈ hi := by
    intro v hv
    rw [hZ] at hv
    obtain ⟨⟨q, τ⟩, ⟨hq, hτt : τ = t⟩, rfl⟩ := hv
    obtain rfl : t = τ := hτt.symm
    have hmem := h.chart.image_mem_nhdsWithin_edge (hCs hq) (t := t) (by linarith)
      ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
        (show (0 : ℝ) < σ * t from ht))
    filter_upwards [hmem, mem_nhdsWithin_of_mem_nhds ((isOpen_lt P.continuous_sign.abs
      continuous_const).mem_nhds (show |P.sign (e (q, t))| < δ by
        rw [h.chart.sign q (hCs hq) t (abs_le.1 (by linarith))]; linarith))] with u hu hub
    obtain ⟨⟨q', τ'⟩, ⟨hq', ⟨hτ' : 0 < σ * τ', hτI⟩⟩, rfl⟩ := hu
    have hqC : q' ∈ C := by
      show q' ∈ connectedComponentIn P.sutures x
      rw [connectedComponentIn_eq hq]
      exact hq'
    have hττ : σ * (σ * τ') = τ' := by rw [← mul_assoc, hσσ, one_mul]
    have hlt : σ * τ' < δ := by
      have h1 : |P.sign (e (q', τ'))| < δ := hub
      rw [h.chart.sign q' (hCs hqC) τ' hτI] at h1
      calc σ * τ' ≤ |σ * τ'| := le_abs_self _
        _ = |τ'| := by rw [abs_mul, hσabs, one_mul]
        _ < δ := h1
    rcases lt_trichotomy (σ * τ') r with h' | h' | h'
    · exact Or.inl ⟨(q', σ * τ'), ⟨hqC, hτ', h'⟩, by simp only [hττ]⟩
    · exact Or.inr (Or.inl (hZ ▸ ⟨(q', τ'), ⟨hqC, show τ' = t by rw [htr, ← h', hττ]⟩, rfl⟩))
    · exact Or.inr (Or.inr ⟨(q', σ * τ'), ⟨hqC, h', hlt⟩, by simp only [hττ]⟩)
  have hxZ : e (x, t) ∈ Z := hZ ▸ ⟨(x, t), ⟨hxC, rfl⟩, rfl⟩
  have hhi : hi ⊆ S \ (Z ∪ F) := by
    refine (hstrip x hx r δ ht.le le_rfl fun _ => Or.inl le_rfl).resolve_right fun hd => ?_
    obtain ⟨u, ⟨hu, huE⟩, huB⟩ := mem_closure_iff_nhds.1 (hS.border _ (Or.inl hxZ)).2.2 _
      (inter_mem (mem_nhdsWithin_iff_eventually.1 (hcircle _ hxZ)) univ_mem)
    rcases hu (part_subset_edge s (hS.subset_part huB.1)) with h' | h' | h'
    · exact disjoint_left.1 hlo h' huB.1
    · exact huB.2 (Or.inl h')
    · exact disjoint_left.1 hd h' huB.1
  have hCS : Disjoint C S := disjoint_left.2 fun w hw hwS => by
    have hwE : w ∈ Z ∪ F := by_contra fun hn => hinner0 w ⟨hwS, hn⟩ (hCs hw)
    obtain ⟨u, hu, huB⟩ := mem_closure_iff_nhds.1 (hS.border w hwE).2.2 _
      (mem_nhdsWithin_iff_eventually.1 (hnear w (hCs hw) r ht (by linarith)))
    have hCw : connectedComponentIn P.sutures w = C := (connectedComponentIn_eq hw).symm
    rw [hCw] at hu
    rcases hu (part_subset_edge s (hS.subset_part huB.1)) (hS.subset_part huB.1) with h' | h'
    · exact hinner0 u huB (hCs h')
    · exact disjoint_left.1 hlo h' huB.1
  set col := (fun p : N × ℝ => e (p.1, σ * p.2)) '' C ×ˢ Icc 0 r
  have hcol : ∀ p ∈ C ×ˢ Icc 0 r, p.1 ∈ P.sutures ∧ |p.2| ≤ δ := fun p hp =>
    ⟨hCs hp.1, abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hcolc : ContinuousOn (fun p : N × ℝ => e (p.1, σ * p.2)) (C ×ˢ Icc 0 r) :=
    h.chart.continuousOn.comp (by fun_prop) fun p hp => ⟨(hcol p hp).1, hscale _ (hcol p hp).2⟩
  set T := S ∪ col
  set K := connectedComponentIn (P.part s) x
  have hTA : T ⊆ P.part s := by
    rintro v (hv | ⟨p, hp, rfl⟩)
    · exact hS.subset_part hv
    · exact (hpart _ (hcol p hp).1 _ (hcol p hp).2).2 hp.2.1
  have hxT : x ∈ T := Or.inr ⟨(x, 0), ⟨hxC, le_rfl, ht.le⟩, by
    simp only [mul_zero]; exact h.chart.zero x hx⟩
  have hTK : T ⊆ K :=
    (IsPreconnected.union (e (x, t)) (hS.border _ (Or.inl hxZ)).1
      (show e (x, t) ∈ col from ⟨(x, r), ⟨hxC, ht.le, le_rfl⟩, by simp only [← htr]⟩)
      hS.isPreconnected
      ((isPreconnected_connectedComponentIn.prod isPreconnected_Icc).image _ hcolc)
      ).subset_connectedComponentIn hxT hTA
  have hCc : IsCompact C :=
    P.isCompact_sutures.of_isClosed_subset (isClosed_of_closure_subset
      ((isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hxC) (P.isCompact_sutures.isClosed.closure_subset_iff.2 hCs))) hCs
  have hTn : ∀ v ∈ T, ∀ᶠ u in 𝓝[P.edge] v, u ∈ P.part s → u ∈ T := by
    intro v hv
    by_cases hvB : v ∈ S \ (Z ∪ F)
    · filter_upwards [hS.inner v hvB] with u hu _ using Or.inl hu
    by_cases hvZ : v ∈ Z
    · filter_upwards [hcircle v hvZ] with u hu _
      rcases hu with ⟨p, hp, rfl⟩ | hu | hu
      · exact Or.inr ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, rfl⟩
      · exact Or.inl (hS.border u (Or.inl hu)).1
      · exact Or.inl (hhi hu).1
    rcases hv with hvS | ⟨⟨q, τ⟩, ⟨hq, hτ⟩, rfl⟩
    · -- a filled point of the border
      have hvE : v ∈ Z ∪ F := by_contra fun hn => hvB ⟨hvS, hn⟩
      have hvs : v ∈ P.sutures := P.filled_subset (hS.subset_filled (hvE.resolve_left hvZ))
      have hwC : v ∉ C := fun hvC => disjoint_left.1 hCS hvC hvS
      have hsub : (fun p : N × ℝ => e (p.1, σ * p.2)) ''
          connectedComponentIn P.sutures v ×ˢ Ioo 0 δ ⊆ S \ (Z ∪ F) := by
        refine (hstrip v hvs 0 δ le_rfl le_rfl fun h' => absurd h' hwC).resolve_right fun hd => ?_
        obtain ⟨u, hu, huB⟩ := mem_closure_iff_nhds.1 (hS.border v hvE).2.2 _
          (mem_nhdsWithin_iff_eventually.1 (hnear v hvs δ hδ le_rfl))
        rcases hu (part_subset_edge s (hS.subset_part huB.1)) (hS.subset_part huB.1) with h' | h'
        · exact hinner0 u huB (connectedComponentIn_subset _ _ h')
        · exact disjoint_left.1 hd h' huB.1
      filter_upwards [hnear v hvs δ hδ le_rfl] with u hu huA
      refine Or.inl ?_
      rcases hu huA with h' | h'
      · -- the suture lies in the closure of its strip
        have hus := connectedComponentIn_subset _ _ h'
        have hc : ContinuousWithinAt (fun τ => e (u, σ * τ)) (Icc 0 δ) 0 :=
          (h.chart.continuousOn.comp (by fun_prop) fun τ hτ =>
            ⟨hus, hscale τ (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩)⟩) 0 (left_mem_Icc.2 hδ.le)
        have h1 := (hc.mono Ioo_subset_Icc_self).mem_closure_image
          (by rw [closure_Ioo hδ.ne]; exact left_mem_Icc.2 hδ.le)
        simp only [mul_zero, h.chart.zero u hus] at h1
        refine hS.isCompact.isClosed.closure_subset_iff.2 ?_ h1
        rintro _ ⟨τ, hτ, rfl⟩
        exact (hsub ⟨(u, τ), ⟨h', hτ⟩, rfl⟩).1
      · exact (hsub h').1
    · -- a point of the collar below the circle
      have hτr : τ < r := hτ.2.lt_of_ne fun he => hvZ (hZ ▸ ⟨(q, t), ⟨hq, rfl⟩, by
        show e (q, t) = e (q, σ * τ)
        rw [show τ = r from he, ← htr]⟩)
      have hmem := h.chart.image_mem_nhdsWithin_edge (hCs hq) (t := σ * τ)
        (by rw [abs_mul, hσabs, one_mul, abs_of_nonneg hτ.1]; linarith)
        ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds
          (show σ * (σ * τ) < r by rwa [← mul_assoc, hσσ, one_mul]))
      filter_upwards [hmem] with u hu huA
      obtain ⟨⟨q', τ'⟩, ⟨hq', ⟨hτ' : σ * τ' < r, hτI⟩⟩, rfl⟩ := hu
      have hqC : q' ∈ C := by
        show q' ∈ connectedComponentIn P.sutures x
        rw [connectedComponentIn_eq hq]
        exact hq'
      have hττ : σ * (σ * τ') = τ' := by rw [← mul_assoc, hσσ, one_mul]
      have hpos := (hpart q' (hCs hqC) (σ * τ') (by
        rw [abs_mul, hσabs, one_mul]; exact abs_le.2 hτI)).1 (by rwa [hττ])
      exact Or.inr ⟨(q', σ * τ'), ⟨hqC, hpos, hτ'.le⟩, by simp only [hττ]⟩
  have hKT : K ⊆ T := by
    intro v hv
    have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hTcl : IsClosed T := hS.isCompact.isClosed.union
      ((hCc.prod isCompact_Icc).image_of_continuousOn hcolc).isClosed
    have hop : IsOpen (Subtype.val ⁻¹' T : Set K) := isOpen_iff_mem_nhds.2 fun w hw => by
      have htend : Tendsto (Subtype.val : K → N) (𝓝 w) (𝓝[P.edge] w.1) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto w,
          Eventually.of_forall fun u => part_subset_edge s (connectedComponentIn_subset _ _ u.2)⟩
      filter_upwards [htend.eventually (hTn w.1 hw)] with u hu
      exact hu (connectedComponentIn_subset _ _ u.2)
    exact (IsClopen.eq_univ ⟨hTcl.preimage continuous_subtype_val, hop⟩
      ⟨⟨x, hTK hxT⟩, hxT⟩).ge (mem_univ (⟨v, hv⟩ : K))
  have hsut : ∀ v ∈ K, v ∈ P.sutures → v ∈ C ∨ v ∈ F := by
    intro v hv hvs
    rcases hKT hv with hvS | ⟨⟨q, τ⟩, hp, rfl⟩
    · have hvE : v ∈ Z ∪ F := by_contra fun hn => hinner0 v ⟨hvS, hn⟩ hvs
      rcases hvE with hvZ | hvF
      · rw [hZ] at hvZ
        obtain ⟨⟨q, τ⟩, ⟨hq, hτt : τ = t⟩, rfl⟩ := hvZ
        obtain rfl : t = τ := hτt.symm
        have h1 := hvs.2
        rw [h.chart.sign q (hCs hq) t (abs_le.1 (by linarith))] at h1
        exact absurd (show r = 0 from (congrArg (σ * ·) h1).trans (mul_zero σ)) ht.ne'
      · exact Or.inr hvF
    · obtain ⟨hqs, hτ⟩ := hcol _ hp
      have h1 := hvs.2
      rw [hsign q hqs τ hτ] at h1
      refine Or.inl ?_
      show e (q, σ * τ) ∈ C
      rw [show e (q, σ * τ) = q by rw [h1]; exact h.chart.zero q hqs]
      exact hp.1
  -- the Euler characteristic of the part
  have hχK : eulerCharacteristic K = χ := by
    obtain ⟨o₁, ho₁, ho₁C⟩ := exists_isSideChoice_eq (P := P) (δ := 1) le_rfl {C}
    have hconst : ∀ w ∈ P.sutures, ∀ u, |u| ≤ δ → o₁ (e (w, σ * u)) = o₁ w := fun w hw u hu => by
      have hcount : (o₁ '' (e '' {w} ×ˢ Icc (-δ) δ)).Countable :=
        ((Set.toFinite ({0, 1} : Set ℝ)).countable).mono (by
          rintro _ ⟨_, ⟨⟨q, τ⟩, ⟨rfl : q = w, hτ⟩, rfl⟩, rfl⟩
          exact ho₁.eq_zero_or_one (h.chart.mem_edge hw hτ)
            (by rw [h.chart.sign q hw τ hτ]; exact (abs_le.2 hτ).trans hδ1))
      refine hcount.isTotallyDisconnected _ subset_rfl ((h.chart.isPreconnected_image
        (singleton_subset_iff.2 hw) subset_rfl isPreconnected_singleton
        isPreconnected_Icc).image _ ho₁.contMDiff.continuous.continuousOn)
        ⟨_, ⟨(w, σ * u), ⟨rfl, hscale u hu⟩, rfl⟩, rfl⟩
        ⟨_, ⟨(w, 0), ⟨rfl, by simp [hδ.le]⟩, h.chart.zero w hw⟩, rfl⟩
    have hoC : ∀ w ∈ P.sutures, (w ∈ C → o₁ w = 1) ∧ (w ∉ C → o₁ w = 0) := fun w hw =>
      ⟨fun hwC => (ho₁C w hw).1 (show connectedComponentIn P.sutures w = C from
        (connectedComponentIn_eq hwC).symm),
      fun hwC => (ho₁C w hw).2 fun he => hwC ((show connectedComponentIn P.sutures w = C from he) ▸
        mem_connectedComponentIn hw)⟩
    have hset : {v | v ∈ K ∧ r * o₁ v ≤ |P.sign v|} = S := by
      ext v
      constructor
      · rintro ⟨hv, hle⟩
        rcases hKT hv with hvS | ⟨⟨q, τ⟩, hp, rfl⟩
        · exact hvS
        · obtain ⟨hqs, hτ⟩ := hcol _ hp
          rw [hconst q hqs τ hτ, (hoC q hqs).1 hp.1, mul_one, hsign q hqs τ hτ, abs_mul, hσabs,
            one_mul, abs_of_nonneg hp.2.1] at hle
          have hτr : τ = r := le_antisymm hp.2.2 hle
          refine (hS.border _ (Or.inl (hZ ▸ ⟨(q, t), ⟨hp.1, rfl⟩, ?_⟩))).1
          simp only [hτr, ← htr]
      · intro hvS
        refine ⟨hTK (Or.inl hvS), not_lt.1 fun hlt => ?_⟩
        have hbd : |P.sign v| < r := hlt.trans_le
          (mul_le_of_le_one_right ht.le (ho₁.mem_Icc v).2)
        obtain ⟨w, hw, hvw⟩ := h.chart.exists_eq (part_subset_edge s (hS.subset_part hvS))
          (by linarith)
        set u := σ * P.sign v
        have huu : σ * u = P.sign v := by rw [← mul_assoc, hσσ, one_mul]
        have hu : |u| < r := by rwa [abs_mul, hσabs, one_mul]
        rw [← huu] at hvw
        have hu0 : 0 ≤ u := (mem_part_iff.1 (hS.subset_part hvS)).2
        rw [hvw, hconst w hw u (by linarith)] at hlt
        by_cases hwC : w ∈ C
        · rcases hu0.eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero, h.chart.zero w hw] at hvw
            exact disjoint_left.1 hCS hwC (hvw ▸ hvS)
          · exact disjoint_left.1 hlo ⟨(w, u), ⟨hwC, hpos, (abs_lt.1 hu).2⟩, hvw.symm⟩ hvS
        · rw [(hoC w hw).2 hwC, mul_zero] at hlt
          exact absurd hlt (abs_nonneg _).not_gt
    have hraise := hasEulerChar_raised hN (part_eq s) (sutures_subset_part s hx)
      (τ := fun v => r * o₁ v) (fun v => ⟨mul_nonneg ht.le (ho₁.mem_Icc v).1,
        (mul_le_of_le_one_right ht.le (ho₁.mem_Icc v).2).trans (by linarith)⟩)
      (fun v hv hv1 => by
        rcases ho₁.eventually_eq v hv hv1 with hev | hev <;>
        · have h0 := hev.self_of_nhds
          filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with u hu
          show r * o₁ u = r * o₁ v
          rw [h0]
          exact congrArg (r * ·) hu)
    exact hraise.eulerCharacteristic_eq.symm.trans
      ((hχ.of_homeomorph (Homeomorph.setCongr hset.symm)).eulerCharacteristic_eq)
  refine ⟨by_contra fun hxf => ?_, Or.inr ⟨hsut, hχK⟩⟩
  obtain ⟨w, ⟨hwK, hws, hwf⟩, how⟩ := hoa s x (sutures_subset_part s hx)
    ⟨x, hTK hxT, hx, hxf⟩ (by rw [hχK]; positivity)
  rcases hsut w hwK hws with hwC | hwF
  · rw [(ho.eq_of_component hδ.le hx hwC).1, hox] at how
    cases s <;> simp [σ, sideSign] at how
  · exact hwf (hS.subset_filled hwF)

/-- The circle of a cap of non-negative Euler characteristic is parallel in its band to a filled
suture. -/
private theorem IsCap.exists_filled (hN : IsOrientableManifold 3 N) (hS : IsCap P φ s S Z F)
    (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ) (ho : P.IsSideChoice δ o) (hoa : P.SidesAway o)
    {χ : ℤ} (hχ : HasEulerChar S χ) (hχ0 : 0 ≤ χ) :
    ∃ x ∈ P.filled, ∃ t, (∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) ∧ t ≠ 0 ∧
      |t| < δ / 4 ∧ Z = e '' connectedComponentIn P.sutures x ×ˢ {t} ∧
      (x ∈ F ∨ (∀ y ∈ connectedComponentIn (P.part s) x, y ∈ P.sutures →
          y ∈ connectedComponentIn P.sutures x ∨ y ∈ F) ∧
        eulerCharacteristic (connectedComponentIn (P.part s) x) = χ) := by
  obtain ⟨z, hz⟩ := hS.nonempty
  have hcomp := hS.eq_component z hz
  have hsub : ∀ y ∈ connectedComponentIn (P.rim φ) z, 0 ≤ sideSign s * P.sign y := fun y hy =>
    (mem_part_iff.1 (hS.subset_part (hS.border y (Or.inl (hcomp ▸ hy))).1)).2
  rcases h.circle_cases hφ ho (show sideSign s = 1 ∨ sideSign s = -1 by cases s <;> simp [sideSign])
    hsub with hoff | ⟨x, hx, t, hm, ht, htδ, hox, heq⟩
  · exact (hS.false_of_off_band h hφ fun y hy => hoff y (hcomp ▸ hy)).elim
  · have hZ := hcomp.trans heq
    obtain ⟨hxf, hcase⟩ := hS.band_circle hN h ho hoa hχ hχ0 hx ht htδ hox hZ
    exact ⟨x, hxf, t, hm, fun h0 => by simp [h0] at ht, htδ, hZ, hcase⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A connected part of the edge off the sutures has one sign. -/
private theorem exists_mapsTo_part {X : Type*} [TopologicalSpace X] {f : X → N} {A : Set X}
    (hA : IsPreconnected A) (hf : ContinuousOn f (closure A)) (hfE : MapsTo f (closure A) P.edge)
    (h0 : ∀ v ∈ A, P.sign (f v) ≠ 0) : ∃ s, MapsTo f (closure A) (P.part s) := by
  have hg : ContinuousOn (fun v => P.sign (f v)) (closure A) :=
    P.continuous_sign.comp_continuousOn hf
  by_cases hpos : ∀ v ∈ A, 0 ≤ P.sign (f v)
  · refine ⟨true, fun v hv => ⟨hfE hv, ?_⟩⟩
    have hsub : (fun v => P.sign (f v)) '' A ⊆ Ici 0 := Set.image_subset_iff.2 hpos
    exact isClosed_Ici.closure_subset_iff.2 hsub
      ((hg v hv).mono subset_closure |>.mem_closure_image hv)
  · push Not at hpos
    obtain ⟨a, ha, hneg⟩ := hpos
    have hall : ∀ v ∈ A, P.sign (f v) ≤ 0 := fun v hv => le_of_not_gt fun hlt => by
      obtain ⟨u, hu, hu0⟩ := hA.intermediate_value ha hv (hg.mono subset_closure)
        (show (0 : ℝ) ∈ Icc (P.sign (f a)) (P.sign (f v)) from ⟨hneg.le, hlt.le⟩)
      exact h0 u hu hu0
    refine ⟨false, fun v hv => ⟨hfE hv, ?_⟩⟩
    have hsub : (fun v => P.sign (f v)) '' A ⊆ Iic 0 := Set.image_subset_iff.2 hall
    exact isClosed_Iic.closure_subset_iff.2 hsub
      ((hg v hv).mono subset_closure |>.mem_closure_image hv)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A compact set and its injective continuous image. -/
theorem exists_homeomorph_image {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → N} (hf : ContinuousOn f K) (hi : InjOn f K) :
    Nonempty (K ≃ₜ ↥(f '' K)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact ⟨(hf.domRestrict.isClosedEmbedding hi.injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict f K))⟩

/-- No circle of the rim bounds a disc in `R₊` or `R₋`. -/
theorem IsBanded.not_hasTrivialCircle (h : P.IsBanded δ o e φ)
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) (ho : P.IsSideChoice δ o)
    (hoa : P.SidesAway o) (hns : ¬ P.HasFilledSphere) : ¬ P.HasTrivialCircle (P.rim φ) := by
  rintro ⟨f, hf, hi, hA, hrim⟩
  obtain ⟨s, hfA⟩ : ∃ s, MapsTo f (closedBall 0 1) (P.part s) :=
    hA.elim (fun h' => ⟨true, h'⟩) fun h' => ⟨false, h'⟩
  have hγi : Injective fun v : Circle => f v := fun v w he =>
    Subtype.ext (hi (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le) he)
  have hγc : Continuous fun v : Circle => f v := hf.comp_continuous continuous_subtype_val
    fun v => mem_closedBall_zero_iff.2 (Circle.norm_coe v).le
  have hr : f '' sphere 0 1 = range fun v : Circle => f v := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, v.2, rfl⟩
  have hcomp := hφ.range_eq_component hγc hγi (hr ▸ hrim)
  have hS : IsCap P φ s (f '' closedBall 0 1) (f '' sphere 0 1) (f '' ∅) := by
    refine isCap_image hasPlaneCharts_plane (isCompact_closedBall _ _)
      (convex_closedBall _ _).isPreconnected ?_ ?_ hf hi hfA
      (NormedSpace.sphere_nonempty.2 zero_le_one) ?_ (by simp)
    · rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
    · rw [interior_closedBall _ one_ne_zero, union_empty]
      ext v
      simp
    · intro y hy
      rw [hr, hcomp] at hy ⊢
      exact connectedComponentIn_eq hy
  have hχ : HasEulerChar ↥(f '' closedBall (0 : ℂ) 1) 1 := by
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨k⟩ := exists_homeomorph_image (isCompact_closedBall (0 : ℂ) 1) hf hi
    exact hasEulerChar_of_contractible.of_homeomorph k
  obtain ⟨x, hx, t, -, -, -, -, hcase⟩ := hS.exists_filled hN h hφ ho hoa hχ zero_le_one
  obtain ⟨hK, hχK⟩ := hcase.resolve_left (by simp)
  refine hns (hasFilledSphere_of_disc_part hN hx (fun y hy hys => ?_) hχK)
  rcases hK y hy hys with hyC | hyF
  · rwa [connectedComponentIn_filled hx]
  · simp at hyF

/-- A circle parallel to a filled suture is a circle in the band of one. -/
private theorem IsBanded.exists_of_isParallelToFilled (h : P.IsBanded δ o e φ)
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) (ho : P.IsSideChoice δ o)
    (hoa : P.SidesAway o) {z : N} (hz : P.IsParallelToFilled φ z) :
    ∃ x ∈ P.filled, ∃ t, (∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) ∧ t ≠ 0 ∧
      |t| < δ / 4 ∧
      connectedComponentIn (P.rim φ) z = e '' connectedComponentIn P.sutures x ×ˢ {t} := by
  obtain ⟨hzR, c, hc, hi, hcE, hc0, hc1, hne⟩ := hz
  have : PreconnectedSpace Circle := inferInstance
  have hcl : closure ((univ : Set Circle) ×ˢ Ico (0 : ℝ) 1) = univ ×ˢ Icc 0 1 := by
    rw [closure_prod_eq, closure_univ, closure_Ico zero_ne_one]
  obtain ⟨s, hfA⟩ := exists_mapsTo_part (A := (univ : Set Circle) ×ˢ Ico (0 : ℝ) 1)
    (isPreconnected_univ.prod isPreconnected_Ico) (hcl.symm ▸ hc) (hcl.symm ▸ hcE)
    fun v hv => hne v.1 v.2 hv.2
  rw [hcl] at hfA
  have hZ : ∀ y ∈ c '' (univ ×ˢ {0}), c '' (univ ×ˢ {0}) = connectedComponentIn (P.rim φ) y :=
    fun y hy => by
      rw [hc0] at hy ⊢
      exact connectedComponentIn_eq hy
  have hint : interior ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_univ, interior_Icc]
  have hS : IsCap P φ s (c '' (univ ×ˢ Icc 0 1)) (c '' (univ ×ˢ {0})) (c '' (univ ×ˢ {1})) := by
    refine isCap_image hasPlaneCharts_cylinder (isCompact_univ.prod isCompact_Icc)
      (isPreconnected_univ.prod isPreconnected_Icc) ?_ ?_ hc hi hfA
      ⟨(1, 0), trivial, rfl⟩ hZ ?_
    · rw [hint, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    · rw [hint]
      ext ⟨v, u⟩
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Icc, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_contra! h4
        exact h3 ⟨lt_of_le_of_ne h1 (Ne.symm h4.1), lt_of_le_of_ne h2 h4.2⟩
      · rintro (rfl | rfl) <;> norm_num
    · rintro _ ⟨⟨v, u⟩, ⟨-, rfl : u = 1⟩, rfl⟩
      exact hc1 v
  have hχ : HasEulerChar ↥(c '' (univ ×ˢ Icc 0 1)) 0 := by
    have := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    obtain ⟨k⟩ := exists_homeomorph_image (isCompact_univ.prod isCompact_Icc) hc hi
    exact (hasEulerChar_circle.prod_contractible.of_homeomorph
      ((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl _)
        |>.trans (Homeomorph.Set.prod _ _).symm)).of_homeomorph k
  obtain ⟨x, hx, t, hm, ht, htδ, heq, -⟩ := hS.exists_filled hN h hφ ho hoa hχ le_rfl
  exact ⟨x, hx, t, hm, ht, htδ, hc0.symm.trans heq⟩

/-- Circles parallel to filled sutures are in the band about these. -/
theorem IsBanded.mem_filledBand_of_isParallelToFilled (h : P.IsBanded δ o e φ)
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) (ho : P.IsSideChoice δ o)
    (hoa : P.SidesAway o) {z : N} (hz : P.IsParallelToFilled φ z) : z ∈ P.filledBand δ := by
  obtain ⟨x, hx, t, -, -, htδ, heq⟩ := h.exists_of_isParallelToFilled hN hφ ho hoa hz
  have hxs := P.filled_subset hx
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [h.pos], h.pos.le⟩
  obtain ⟨⟨w, τ⟩, ⟨hw, hτ⟩, hwz⟩ := heq.subset (mem_connectedComponentIn hz.1)
  refine ⟨x, hx, (h.chart.isPreconnected_image (connectedComponentIn_subset _ _) subset_rfl
    isPreconnected_connectedComponentIn isPreconnected_Icc).subset_connectedComponentIn
    ⟨(x, 0), ⟨mem_connectedComponentIn hxs, h0⟩, h.chart.zero x hxs⟩ ?_
    ⟨(w, τ), ⟨hw, mem_singleton_iff.1 hτ ▸ abs_le.1 (by linarith [h.pos])⟩, hwz⟩⟩
  rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
  have hvs := connectedComponentIn_subset _ _ hv
  refine ⟨h.chart.mem_edge hvs hu, ?_⟩
  rw [h.chart.sign v hvs u hu]
  exact abs_le.2 hu

/-- Circles parallel to filled sutures are coherent with them. -/
theorem IsBanded.hasCoherentRim (h : P.IsBanded δ o e φ)
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) (ho : P.IsSideChoice δ o)
    (hoa : P.SidesAway o) : P.HasCoherentRim φ := by
  intro z hz
  obtain ⟨x, hx, t, hm, ht, htδ, heq⟩ := h.exists_of_isParallelToFilled hN hφ ho hoa hz
  have hδ := h.pos
  have hxs := P.filled_subset hx
  set C := connectedComponentIn P.sutures x
  have hxC : x ∈ C := mem_connectedComponentIn hxs
  obtain ⟨U, hU, hUm, -, -, -, -, hUe⟩ := h.band x hxs
  obtain ⟨k⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hxs
  have hks : ∀ v, (k.symm v : N) ∈ P.sutures := fun v =>
    connectedComponentIn_subset _ _ (k.symm v).2
  have hval : ∀ w ∈ C, ∀ u ∈ Icc (-δ) δ, φ (e (w, u)) = (Circle.exp (π + 2 * π * U u) : ℂ) :=
    fun w hw u hu => h.apply_of_missed hxs hm hUe hw hu
  have htI : t ∈ Icc (-δ) δ := abs_le.1 (by linarith)
  have hsI : ∀ u ∈ Icc (0 : ℝ) 1, t * (1 - u) ∈ Icc (-δ) δ := fun u hu => abs_le.1 <| by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t)
      (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)).trans (by linarith)
  set c : Circle × ℝ → N := fun p => e ((k.symm p.1 : N), t * (1 - p.2))
  have hcirc : c '' (univ ×ˢ {0}) = e '' C ×ˢ {t} := by
    ext y
    constructor
    · rintro ⟨⟨v, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩
      exact ⟨((k.symm v : N), t), ⟨(k.symm v).2, rfl⟩, by simp [c]⟩
    · rintro ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
      obtain rfl : u = t := hu
      exact ⟨(k ⟨w, hw⟩, 0), ⟨trivial, rfl⟩, by simp [c]⟩
  have hone : φ (e (x, t)) = 1 :=
    (connectedComponentIn_subset _ _ (heq.superset ⟨(x, t), ⟨hxC, rfl⟩, rfl⟩)).2
  rw [hval x hxC t htI] at hone
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Subtype.ext hone : Circle.exp (π + 2 * π * U t) = 1)
  -- off the circle the angle is strictly on one side
  have hne : ∀ u ∈ Ioc (0 : ℝ) 1, U (t * (1 - u)) ≠ U t := fun u hu he => by
    set J := uIcc (t * (1 - u)) t
    have hJ : J ⊆ Icc (-δ) δ := uIcc_subset_Icc (hsI u (Ioc_subset_Icc_self hu)) htI
    have hconst : ∀ v ∈ J, U v = U t := fun v hv => by
      have hvI := hJ hv
      rcases le_total (t * (1 - u)) t with h' | h'
      · rw [show J = Icc _ _ from uIcc_of_le h'] at hv
        refine le_antisymm (hUm (hvI) htI hv.2) ?_
        rw [← he]
        exact hUm (hsI u (Ioc_subset_Icc_self hu)) (hvI) hv.1
      · rw [show J = Icc _ _ from uIcc_of_ge h'] at hv
        refine le_antisymm ?_ (hUm htI (hvI) hv.1)
        rw [← he]
        exact hUm (hvI) (hsI u (Ioc_subset_Icc_self hu)) hv.2
    have hsub : e '' C ×ˢ J ⊆ connectedComponentIn (P.rim φ) (e (x, t)) := by
      refine (h.chart.isPreconnected_image (connectedComponentIn_subset _ _) hJ
        isPreconnected_connectedComponentIn isPreconnected_uIcc).subset_connectedComponentIn
        ⟨(x, t), ⟨hxC, right_mem_uIcc⟩, rfl⟩ ?_
      rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
      refine ⟨h.chart.mem_edge (connectedComponentIn_subset _ _ hw) (hJ hv), ?_⟩
      rw [hval w hw v (hJ hv), hconst v hv, Circle.exp_eq_one.2 ⟨n, hn⟩, Circle.coe_one]
    rw [← connectedComponentIn_eq (heq.superset ⟨(x, t), ⟨hxC, rfl⟩, rfl⟩), heq] at hsub
    obtain ⟨⟨w, v⟩, ⟨hw, hvt : v = t⟩, hwv⟩ :=
      hsub ⟨(x, t * (1 - u)), ⟨hxC, left_mem_uIcc⟩, rfl⟩
    subst hvt
    have h1 := congrArg Prod.snd (h.chart.bijOn.injOn (mk_mem_prod
      (connectedComponentIn_subset _ _ hw) htI)
      (mk_mem_prod hxs (hsI u (Ioc_subset_Icc_self hu))) hwv)
    exact mul_ne_zero ht hu.1.ne' (by linarith [show v = v * (1 - u) from h1])
  refine ⟨c, ?_, ?_, ?_, hcirc.trans heq.symm, fun v => ?_, fun v u hu => ?_, fun v => ?_⟩
  · exact h.chart.continuousOn.comp
      (((continuous_subtype_val.comp k.symm.continuous).comp continuous_fst).prodMk
        (by fun_prop)).continuousOn fun p hp => ⟨hks p.1, hsI p.2 hp.2⟩
  · intro p hp q hq he
    have h1 := h.chart.bijOn.injOn (mk_mem_prod (hks p.1) (hsI p.2 hp.2))
      (mk_mem_prod (hks q.1) (hsI q.2 hq.2)) he
    simp only [Prod.mk.injEq] at h1
    refine Prod.ext (k.symm.injective (Subtype.ext h1.1)) ?_
    have := mul_left_cancel₀ ht h1.2
    linarith
  · exact fun p hp => h.chart.mem_edge (hks p.1) (hsI p.2 hp.2)
  · show e ((k.symm v : N), t * (1 - 1)) ∈ P.filled
    rw [sub_self, mul_zero, h.chart.zero _ (hks v)]
    refine connectedComponentIn_subset P.filled x ?_
    rw [connectedComponentIn_filled hx]
    exact (k.symm v).2
  · show P.sign (e ((k.symm v : N), t * (1 - u))) ≠ 0
    rw [h.chart.sign _ (hks v) _ (hsI u (Ico_subset_Icc_self hu))]
    exact mul_ne_zero ht (by linarith [hu.2])
  · have hcU : Tendsto (fun u => U (t * (1 - u))) (𝓝[>] (0 : ℝ)) (𝓝 (U t)) := by
      refine (hU t htI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun u : ℝ => t * (1 - u)) (𝓝 0) (𝓝 (t * (1 - 0))) :=
          (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
        exact hsI u (Ioc_subset_Icc_self hu)
    have hnear : ∀ᶠ u in 𝓝[>] (0 : ℝ), |U (t * (1 - u)) - U t| < 1 / 2 :=
      (hcU.eventually (Metric.ball_mem_nhds (U t) one_half_pos)).mono fun u hu => hu
    filter_upwards [hnear, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu hu01'
    have hu01 : u ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hu01'
    have huI := hsI u (Ioc_subset_Icc_self hu01)
    show P.sign (e ((k.symm v : N), _)) * (φ (e ((k.symm v : N), _))).im < 0
    rw [h.chart.sign _ (hks v) _ huI, hval _ (k.symm v).2 _ huI, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
    set d := U (t * (1 - u)) - U t
    rw [show π + 2 * π * U (t * (1 - u)) = 2 * π * d + n * (2 * π) by
      simp only [d]; linarith, Real.sin_add_int_mul_two_pi]
    obtain ⟨hd1, hd2⟩ := abs_lt.1 hu
    have hπ := Real.pi_pos
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hd : 0 < d := sub_pos.2 ((hUm htI huI (by nlinarith [hu01.1])).lt_of_ne
        (Ne.symm (hne u hu01)))
      have hsin : 0 < Real.sin (2 * π * d) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by linarith [hu01'.2])) hsin
    · have hd : d < 0 := sub_neg.2 ((hUm huI htI (by nlinarith [hu01.1])).lt_of_ne
        (hne u hu01))
      have hsin : Real.sin (2 * π * d) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
      exact mul_neg_of_pos_of_neg (mul_pos hpos (by linarith [hu01'.2])) hsin

end Sutured.Piece

end Canon

end
