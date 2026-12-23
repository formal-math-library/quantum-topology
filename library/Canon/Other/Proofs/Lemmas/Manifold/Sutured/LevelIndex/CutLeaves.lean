import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Crosscuts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Leaves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutSeamDisc
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening

/-!
# The leaves of a trivial curve

The seams cut the disc of a trivial curve by crosscuts. Two leaves are cut off; a leaf in the old
edge would be a bigon, so each is a disc of the sheets that makes its side on the level a free
chord of the curve.

## Main results

* `Canon.Sutured.IsCutLevel.two_le_freeChords`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured

/-- The upper half of the unit circle is connected. -/
theorem isPreconnected_upper_semicircle : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} := by
  convert isPreconnected_lower_semicircle.image (starRingEnd ℂ) Complex.continuous_conj.continuousOn
  ext z
  constructor
  · exact fun hz => ⟨starRingEnd ℂ z, ⟨by simpa using hz.1, by simpa using hz.2⟩, by simp⟩
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa using h1, by simpa using h2⟩

/-- A connected part of an arc with both of its ends is all of it. -/
theorem image_Icc_subset_of_ends {X : Type*} [TopologicalSpace X] [T2Space X] {η : ℝ → X}
    (hc : ContinuousOn η (Icc 0 1)) (hi : InjOn η (Icc 0 1)) {A : Set X} (hA : IsPreconnected A)
    (hsub : A ⊆ η '' Icc 0 1) (h0 : η 0 ∈ A) (h1 : η 1 ∈ A) : η '' Icc 0 1 ⊆ A := by
  rintro _ ⟨t, ht, rfl⟩
  by_contra hn
  have hl : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hr : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  have hcov : A ⊆ η '' Icc 0 t ∪ η '' Icc t 1 := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := hsub hx
    rcases le_total s t with h | h
    exacts [Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩, Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩]
  have hdis : A ∩ (η '' Icc 0 t ∩ η '' Icc t 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨hx, ⟨s, hs, rfl⟩, r, hr', e⟩
    obtain rfl := hi (hr hr') (hl hs) e
    exact hn (le_antisymm hs.2 hr'.1 ▸ hx)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hA) _ _
    (isCompact_Icc.image_of_continuousOn (hc.mono hl)).isClosed
    (isCompact_Icc.image_of_continuousOn (hc.mono hr)).isClosed hcov hdis with h | h
  · obtain ⟨s, hs, e⟩ := h h1
    have := hi (hl hs) (right_mem_Icc.2 zero_le_one) e
    subst this
    exact hn (le_antisymm ht.2 hs.2 ▸ h1)
  · obtain ⟨s, hs, e⟩ := h h0
    have := hi (hr hs) (left_mem_Icc.2 zero_le_one) e
    subst this
    exact hn (le_antisymm hs.1 ht.1 ▸ h0)

namespace IsCutLevel

variable {N : Type} [TopologicalSpace N] [T2Space N] {p : Pattern N} {q : Bool → Pattern N}
  {L : Set N} {b : Bool} {c : Set N} {f : ℂ → N}

/-- A trivial curve whose disc the seams miss is clean or a link circle. -/
theorem isClean_or_mem_linkCircles (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L)
    (hf : IsDiscMap f) (hfm : MapsTo f (closedBall 0 1) ((q b).edge \ (q b).filled))
    (hfc : f '' Metric.sphere 0 1 = c)
    (hfree : Disjoint (f '' closedBall 0 1) (seam p q)) :
    p.IsClean L c ∨ c ∈ linkCircles p q L := by
  have hcsub := Pattern.subset_of_mem_curves L hc
  have hcD : c ⊆ f '' closedBall 0 1 := hfc ▸ image_mono sphere_subset_closedBall
  obtain ⟨u, hu, rfl⟩ := hc
  have huc := mem_connectedComponentIn hu
  set c := connectedComponentIn ((q b).edge ∩ L) u
  rcases h.disc_subset_or_subset hf (hfm.mono_right sdiff_subset)
    (hfree.mono_left (image_mono ball_subset_closedBall)) with he | hs
  · left
    have hdisc : MapsTo f (closedBall 0 1) (p.edge \ p.filled) := h.mapsTo_diff_filled fun z hz =>
      ⟨he (mem_image_of_mem f hz), (hfm hz).2⟩
    have hcp : c ⊆ p.edge ∩ L := fun x hx => ⟨(he (hcD hx)).1, (hcsub hx).2⟩
    have heq : connectedComponentIn (p.edge ∩ L) u = c := by
      refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        huc hcp)
      have hclosed : ∀ d ∈ (q b).curves L, IsClosed d := by
        rintro _ ⟨z, hz, rfl⟩
        exact closure_subset_iff_isClosed.1
          (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
            (subset_closure (mem_connectedComponentIn hz))
            (closure_minimal (connectedComponentIn_subset _ _)
              (h.bordered_side b).isClosed_border))
      set v := (p.edge ∩ L ∩ (q !b).side) ∪ ⋃ d ∈ (q b).curves L \ {c}, d
      have hv : IsClosed v := (h.bordered.isClosed_border.inter (h.isClosed_side _)).union
        (((h.finite_curves b).1.subset sdiff_subset).isClosed_biUnion fun d hd => hclosed d hd.1)
      have hcov : p.edge ∩ L ⊆ c ∪ v := fun z hz => by
        by_cases ho : z ∈ (q !b).side
        · exact Or.inr (Or.inl ⟨hz, ho⟩)
        · have hzb : z ∈ (q b).edge ∩ L := by
            rw [h.edge_eq]
            refine ⟨Or.inl ⟨hz.1, ?_⟩, hz.2⟩
            have hzs := h.union_side.symm ▸ h.edge_subset hz.1
            cases b
            exacts [hzs.resolve_right ho, hzs.resolve_left ho]
          by_cases hzc : connectedComponentIn ((q b).edge ∩ L) z = c
          · exact Or.inl (hzc ▸ mem_connectedComponentIn hzb)
          · exact Or.inr (Or.inr (mem_biUnion ⟨⟨z, hzb, rfl⟩, hzc⟩
              (mem_connectedComponentIn hzb)))
      have hdis : c ∩ v = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨hzc, hz | hz⟩
        · exact disjoint_left.1 hfree (hcD hzc)
            ⟨hz.1.1, mem_sheet (he (hcD hzc)).2 hz.2⟩
        · obtain ⟨d, ⟨⟨w, -, rfl⟩, hne⟩, hzd⟩ := mem_iUnion₂.1 hz
          exact hne ((connectedComponentIn_eq hzd).trans (connectedComponentIn_eq hzc).symm)
      rcases (isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_connectedComponentIn (F := p.edge ∩ L) (x := u))) _ _
          (hclosed c ⟨u, hu, rfl⟩) hv ((connectedComponentIn_subset _ _).trans hcov)
          (by rw [hdis, inter_empty]) with h' | h'
      · exact h'
      · exact absurd (h' (mem_connectedComponentIn (hcp huc)))
          fun hxv => eq_empty_iff_forall_notMem.1 hdis u ⟨huc, hxv⟩
    exact ⟨⟨u, hcp huc, heq⟩, f, hf, hdisc, hfc⟩
  · right
    have hcs : c ⊆ sheet q ∩ L := fun x hx => ⟨hs (hcD hx), (hcsub hx).2⟩
    have hoff : ∀ x ∈ f '' closedBall 0 1, x ∉ p.edge := fun x hx hxe =>
      disjoint_left.1 hfree hx ⟨hxe, hs hx⟩
    refine ⟨⟨u, hcs huc, ?_⟩, disjoint_left.2 fun x hx => hoff x (hcD hx), fun b' => ?_⟩
    · exact Subset.antisymm (connectedComponentIn_mono u
        (inter_subset_inter_left _ (h.sheet_subset_edge b)))
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn huc hcs)
    · refine ⟨f, hf, fun z hz => ⟨h.sheet_subset_edge b' (hs (mem_image_of_mem f hz)),
        fun hF => ?_⟩,
        hfc⟩
      exact hoff _ (mem_image_of_mem f hz) (h.sutures_subset b' (h.filled_subset b' hF)).1

/-- A leaf of the disc is a disc of the sheets that makes its side on the level a free chord. -/
theorem leaf_mem_freeChords (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L)
    (hfm : MapsTo f (closedBall 0 1) ((q b).edge \ (q b).filled))
    (hfc : f '' Metric.sphere 0 1 = c)
    (hav : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ p.edge → f z ∉ p.sutures) {G : ℂ → N}
    (hG : IsDiscMap G) (hGf : G '' closedBall 0 1 ⊆ f '' closedBall 0 1)
    (hup : MapsTo G {z | ‖z‖ = 1 ∧ 0 ≤ z.im} (seam p q))
    (hlo : MapsTo G {z | ‖z‖ = 1 ∧ z.im ≤ 0} c)
    (hfree : Disjoint (G '' ball 0 1) (seam p q)) :
    G '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∈ freeChords p q L ∧
      G '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∩ p.edge = {G 1, G (-1)} := by
  have hGm : MapsTo G (closedBall 0 1) ((q b).edge \ (q b).filled) := fun z hz => by
    obtain ⟨w, hw, e⟩ := hGf (mem_image_of_mem G hz)
    exact e ▸ hfm hw
  have hcsub := Pattern.subset_of_mem_curves L hc
  have hconj : MapsTo (starRingEnd ℂ) (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 hz)
  have hG' : IsDiscMap (G ∘ starRingEnd ℂ) :=
    hG.comp ⟨Complex.continuous_conj.continuousOn, (starRingEnd ℂ).injective.injOn⟩ hconj
  rcases h.disc_subset_or_subset hG (hGm.mono_right sdiff_subset) hfree with he | hs
  · refine absurd ⟨G ∘ starRingEnd ℂ, ⟨hG', fun z hz => ?_, fun z hz => ?_⟩, ?_⟩ (h.no_bigon b)
    · have hw : starRingEnd ℂ z ∈ {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} :=
        ⟨by simpa using hz.1, by simpa using hz.2⟩
      exact ⟨(he (mem_image_of_mem G (mem_closedBall_zero_iff.2 hw.1.le))).1, (hcsub (hlo hw)).2⟩
    · exact hup ⟨by simpa using hz.1, by simpa using hz.2⟩
    · exact fun z hz => ⟨he (mem_image_of_mem G (hconj hz)), (hGm (hconj hz)).2⟩
  set A := G '' {z | ‖z‖ = 1 ∧ z.im ≤ 0}
  have hAc : IsPreconnected A := isPreconnected_lower_semicircle.image G
    (hG.continuousOn.mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le)
  have hAs : A ⊆ sheet q ∩ L := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hs (mem_image_of_mem G (mem_closedBall_zero_iff.2 hz.1.le)), (hcsub (hlo hz)).2⟩
  have h1A : G 1 ∈ A := mem_image_of_mem G ⟨by simp, by simp⟩
  have hmA : G (-1) ∈ A := mem_image_of_mem G ⟨by simp, by simp⟩
  have h1e : G 1 ∈ seam p q := hup ⟨by simp, by simp⟩
  have hme : G (-1) ∈ seam p q := hup ⟨by simp, by simp⟩
  have hne : G 1 ≠ G (-1) := fun e => by
    have := hG.injOn (by simp) (by simp) e
    norm_num at this
  set γ := connectedComponentIn (sheet q ∩ L) (G 1)
  have hAγ : A ⊆ γ := hAc.subset_connectedComponentIn h1A hAs
  have hAeq : A = γ := by
    refine hAγ.antisymm ?_
    rcases h.sheet_arc_or_circle _ (hAs h1A) with ⟨δ, -, hδ, hδe⟩ | ⟨η, hηc, hηi, hη, hηe⟩
    · obtain ⟨t, ht⟩ := hδ.symm.subset (hAγ h1A)
      exact absurd (ht ▸ h1e.1) (hδe t)
    · have key : ∀ x ∈ γ, x ∈ p.edge → x = η 0 ∨ x = η 1 := by
        intro x hx hxe
        obtain ⟨t, ht, rfl⟩ := hη.symm.subset hx
        rcases (hηe t ht).1 hxe with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      refine hη.symm.subset.trans (image_Icc_subset_of_ends hηc hηi hAc
        (hAγ.trans hη.symm.subset) ?_ ?_)
      all_goals rcases key _ (hAγ h1A) h1e.1 with e1 | e1 <;>
        rcases key _ (hAγ hmA) hme.1 with e2 | e2
      all_goals first
        | exact absurd (e1.trans e2.symm) hne
        | exact e1 ▸ h1A
        | exact e2 ▸ hmA
  have hupc : IsPreconnected (G '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}) :=
    isPreconnected_upper_semicircle.image G
    (hG.continuousOn.mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le)
  have hups : G '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ⊆ seam p q \ p.sutures := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hGf (mem_image_of_mem G (mem_closedBall_zero_iff.2 hz.1.le))
    exact ⟨hup hz, e ▸ hav w hw (e ▸ (hup hz).1)⟩
  have hconjimg : (G ∘ starRingEnd ℂ) '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = A := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨starRingEnd ℂ z, ⟨by simpa using hz.1, by simpa using hz.2⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨starRingEnd ℂ z, ⟨by simpa using hz.1, by simpa using hz.2⟩, by simp⟩
  have hGc : MapsTo (G ∘ starRingEnd ℂ) {z | ‖z‖ = 1 ∧ z.im ≤ 0} (seam p q) := fun z hz =>
    hup ⟨by simpa using hz.1, by simpa using hz.2⟩
  refine ⟨⟨⟨G 1, hAs h1A, hAeq.symm⟩, G ∘ starRingEnd ℂ, hG',
    fun z hz => hs (mem_image_of_mem G (hconj hz)), hconjimg, fun z hz => ⟨hGc hz, ?_⟩⟩, ?_⟩
  · have hz' : starRingEnd ℂ z ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} :=
      ⟨by simpa using hz.1, by simpa using hz.2⟩
    have hns : (G ∘ starRingEnd ℂ) z ∉ p.sutures := (hups (mem_image_of_mem G hz')).2
    have hnb : ∀ w ∈ closedBall (0 : ℂ) 1, G w ∉ (q b).filled := fun w hw => (hGm hw).2
    have hnot : (G ∘ starRingEnd ℂ) z ∉ (q !b).filled := fun hF => by
      have h1F := h.filled_preconnected (!b) _ hups hupc ⟨_, mem_image_of_mem G hz', hF⟩
        (mem_image_of_mem G (show (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} from ⟨by simp, by simp⟩))
      obtain ⟨x, hx, hxF⟩ := h.band b (!b) (G 1) ⟨h1e, (hAs h1A).2⟩ h1F
      obtain ⟨u, hu, rfl⟩ := hc
      rw [← connectedComponentIn_eq (hlo (show (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} from
        ⟨by simp, by simp⟩))] at hx
      obtain ⟨w, hw, e⟩ := hfc.symm.subset hx
      exact (hfm (sphere_subset_closedBall hw)).2 (e ▸ hxF)
    have hb' := hnb _ (mem_closedBall_zero_iff.2 hz'.1.le)
    cases b
    exacts [fun hh => hh.elim (fun hh' => hh'.elim hns hb') hnot,
      fun hh => hh.elim (fun hh' => hh'.elim hns hnot) hb']
  · have := h.inter_edge_eq_pair ⟨G 1, hAs h1A, hAeq.symm⟩ hG' hconjimg hGc
    simpa using this

/-- A trivial curve that is neither clean nor a link circle and whose crossings are those of its
carried chords has two free chords. -/
theorem two_le_freeChords (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L)
    (ht : (q b).IsTrivial c) (hclean : ¬ p.IsClean L c) (hlink : c ∉ linkCircles p q L)
    (hx : (c ∩ (q b).sutures).ncard = 2 * (carriedChords p q L b c).ncard) :
    2 ≤ {γ ∈ freeChords p q L | γ ⊆ c}.ncard := by
  classical
  have hfin : {γ ∈ freeChords p q L | γ ⊆ c}.Finite :=
    h.sheet_components.subset fun γ hγ => hγ.1.1
  rcases le_or_gt 2 (carriedChords p q L b c).ncard with hk | hk
  · exact hk.trans (ncard_le_ncard (fun γ hγ => ⟨hγ.1, hγ.2.1⟩) hfin)
  obtain ⟨f, hf, hfm, hfc, hav⟩ := h.exists_disc_avoiding hc ht (by omega) hx
  have hfX := hfm.mono_right (sdiff_subset (s := (q b).edge) (t := (q b).filled))
  obtain ⟨g, hg, hgf⟩ := hf.exists_codRestrict hfX
  set A : Set (q b).edge := Subtype.val ⁻¹' seam p q
  have hcL : c ⊆ L := fun x hx => (Pattern.subset_of_mem_curves L hc hx).2
  have hsphc : ∀ w ∈ Metric.sphere (0 : ℂ) 1, f w ∈ c := fun w hw => hfc ▸ mem_image_of_mem f hw
  have hAc : IsCompact A := IsInducing.subtypeVal.isCompact_preimage' h.isCompact_seam
    fun x hx => ⟨⟨x, h.seam_subset_edge b hx⟩, rfl⟩
  have hAa : HasArcs A := h.hasArcs_seam.of_homeomorph
    { toFun := fun y => ⟨⟨y.1, h.seam_subset_edge b y.2⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgA : ∀ z ∈ closedBall (0 : ℂ) 1, (g z ∈ A ↔ f z ∈ seam p q) := fun z hz => by
    show (g z : N) ∈ seam p q ↔ _
    rw [hgf z hz]
  have hwfin : {w ∈ Metric.sphere (0 : ℂ) 1 | g w ∈ A}.Finite :=
    Finite.of_finite_image (h.finite_seam.subset (by
      rintro _ ⟨w, ⟨hw, hwA⟩, rfl⟩
      exact ⟨(hgA w (sphere_subset_closedBall hw)).1 hwA, hcL (hsphc w hw)⟩))
      (hf.injOn.mono fun w hw => sphere_subset_closedBall hw.1)
  have haxes : ∀ w ∈ Metric.sphere (0 : ℂ) 1, g w ∈ A →
      ∃ e : OpenPartialHomeomorph (q b).edge (EuclideanSpace ℝ (Fin 2)), g w ∈ e.source ∧
        e (g w) = 0 ∧ (∀ u ∈ e.source, u ∈ A ↔ e u 1 = 0) ∧
        ∀ v ∈ Metric.sphere (0 : ℂ) 1, g v ∈ e.source → e (g v) 0 = 0 := fun w hw hwA => by
    obtain ⟨e, hes, he0, he⟩ := h.exists_chart_axes b (u := g w)
      ⟨hwA, (hgf w (sphere_subset_closedBall hw)).symm ▸ hcL (hsphc w hw)⟩
    exact ⟨e, hes, he0, fun u hu => (he u hu).1, fun v hv hve =>
      (he _ hve).2.1 ((hgf v (sphere_subset_closedBall hv)).symm ▸ hcL (hsphc v hv))⟩
  obtain ⟨ι, hι, e, he, hed, heA, hcov, hin⟩ :=
    exists_crosscuts (h.hasPlaneCharts_edge b) hg hAc hAa hwfin haxes
  -- every seam point inside is on a crosscut
  have hseam : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ seam p q → ∃ i, z ∈ e i '' Icc 0 1 := fun z hz hzs => by
    have hz' := ball_subset_closedBall hz
    refine (hin z hz ((hgA z hz').2 hzs)).resolve_right fun hsub =>
      h.not_seam_component_subset_ball hf hfm hav hzs fun x hx => ?_
    have himg : (⟨x, h.seam_subset_edge b (connectedComponentIn_subset _ _ hx)⟩ : (q b).edge) ∈
        connectedComponentIn A (g z) := by
      have hpc : IsPreconnected ((Subtype.val : (q b).edge → N) ⁻¹'
          connectedComponentIn (seam p q) (f z)) := by
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2
          ((connectedComponentIn_subset _ _).trans (h.seam_subset_edge b))]
        exact isPreconnected_connectedComponentIn
      refine hpc.subset_connectedComponentIn ?_
        (fun y hy => (connectedComponentIn_subset _ _ hy : (y : N) ∈ seam p q)) hx
      show (g z : N) ∈ connectedComponentIn (seam p q) (f z)
      rw [hgf z hz']
      exact mem_connectedComponentIn hzs
    obtain ⟨v, hv, hve⟩ := hsub himg
    exact ⟨v, hv, by rw [← hgf v (ball_subset_closedBall hv), hve]⟩
  have : Nonempty ι := by
    by_contra hι'
    rw [not_nonempty_iff] at hι'
    have hfree : Disjoint (f '' closedBall 0 1) (seam p q) := by
      refine disjoint_left.2 fun x ⟨z, hz, hzx⟩ hxs => ?_
      subst hzx
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1
      · exact isEmptyElim (hseam z (mem_ball_zero_iff.2 hz1) hxs).choose
      · exact isEmptyElim (hcov z (mem_sphere_zero_iff_norm.2 hz1) ((hgA z hz).2 hxs)).choose
    exact (h.isClean_or_mem_linkCircles hc hf hfm hfc hfree).elim hclean hlink
  obtain ⟨i, j, P, Q, hP, hQ, hPm, hQm, hPQ, hdisj⟩ := exists_two_leaves
    (fun i => (⟨(he i).continuousOn, (he i).injOn, (he i).norm_zero, (he i).norm_one,
      fun t ht => mem_ball_zero_iff.1 ((he i).mapsTo ht)⟩ : IsCrosscut (e i))) hed
  -- the free chord of a leaf
  have hleaf : ∀ (i : ι) (P : ℂ → ℂ), IsBigon (e i '' Icc 0 1) (Metric.sphere 0 1) P →
      MapsTo P (closedBall 0 1) (closedBall 0 1) →
      (∀ k, Disjoint (P '' ball 0 1) (e k '' Icc 0 1)) →
      (f ∘ P) '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∈ {γ ∈ freeChords p q L | γ ⊆ c} ∧
        (f ∘ P) '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∩ p.edge = {f (P 1), f (P (-1))} := by
    intro i P hP hPm hPd
    have hlo : MapsTo (f ∘ P) {z | ‖z‖ = 1 ∧ z.im ≤ 0} c := fun z hz => hsphc _ (hP.lower hz)
    have hup : MapsTo (f ∘ P) {z | ‖z‖ = 1 ∧ 0 ≤ z.im} (seam p q) := fun z hz => by
      obtain ⟨t, ht, htz⟩ := hP.upper hz
      show f (P z) ∈ seam p q
      rw [← htz]
      exact (hgA _ ((he i).mapsTo_Icc ht)).1 (heA i ht)
    have hball : P '' ball 0 1 ⊆ ball 0 1 := by
      have := (hP.isDiscMap.isOpen_image_ball hasPlaneCharts_plane).subset_interior_iff.2
        ((image_mono ball_subset_closedBall).trans hPm.image_subset)
      rwa [interior_closedBall (0 : ℂ) one_ne_zero] at this
    have hfree : Disjoint ((f ∘ P) '' ball 0 1) (seam p q) := by
      refine disjoint_left.2 fun x ⟨z, hz, hzx⟩ hxs => ?_
      subst hzx
      obtain ⟨k, hk⟩ := hseam _ (hball (mem_image_of_mem P hz)) hxs
      exact disjoint_left.1 (hPd k) (mem_image_of_mem P hz) hk
    obtain ⟨hmem, hends⟩ := h.leaf_mem_freeChords hc hfm hfc hav (hf.comp hP.isDiscMap hPm)
      (by rw [image_comp]; exact image_mono hPm.image_subset) hup hlo hfree
    exact ⟨⟨hmem, hlo.image_subset⟩, hends⟩
  obtain ⟨hγP, hendP⟩ := hleaf i P hP hPm fun k => (hPQ k).1
  obtain ⟨hγQ, hendQ⟩ := hleaf j Q hQ hQm fun k => (hPQ k).2
  suffices hne : (f ∘ P) '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ≠ (f ∘ Q) '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} by
    rw [← ncard_pair hne]
    exact ncard_le_ncard (fun γ hγ => by rcases hγ with rfl | rfl <;> assumption) hfin
  intro heq
  -- equal chords would give equal leaves
  have hend : ∀ (k : ι) (R : ℂ → ℂ), IsBigon (e k '' Icc 0 1) (Metric.sphere 0 1) R →
      ({R 1, R (-1)} : Set ℂ) = {e k 0, e k 1} ∧
        R '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = e k '' Icc 0 1 := by
    intro k R hR
    have hmem : ∀ z : ℂ, z = 1 ∨ z = -1 → R z = e k 0 ∨ R z = e k 1 := by
      intro z hz
      have hz1 : ‖z‖ = 1 ∧ 0 ≤ z.im ∧ z.im ≤ 0 := by rcases hz with rfl | rfl <;> simp
      obtain ⟨t, ht, htz⟩ := hR.upper ⟨hz1.1, hz1.2.1⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · exact Or.inl htz.symm
      · exact Or.inr htz.symm
      · have h1 := mem_ball_zero_iff.1 ((he k).mapsTo ht')
        rw [htz, mem_sphere_zero_iff_norm.1 (hR.lower ⟨hz1.1, hz1.2.2⟩)] at h1
        exact absurd h1 (lt_irrefl _)
    have hne : R 1 ≠ R (-1) := fun e' => by
      have := hR.isDiscMap.injOn (by simp) (by simp) e'
      norm_num at this
    have hpair : ({R 1, R (-1)} : Set ℂ) = {e k 0, e k 1} := by
      rcases hmem 1 (Or.inl rfl) with a | a <;> rcases hmem (-1) (Or.inr rfl) with a' | a'
      · exact absurd (a.trans a'.symm) hne
      · rw [a, a']
      · rw [a, a', pair_comm]
      · exact absurd (a.trans a'.symm) hne
    refine ⟨hpair, Subset.antisymm hR.upper.image_subset ?_⟩
    refine image_Icc_subset_of_ends (he k).continuousOn (he k).injOn
      (isPreconnected_upper_semicircle.image R
        (hR.isDiscMap.continuousOn.mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le))
      hR.upper.image_subset ?_ ?_
    all_goals
      have hboth : ∀ x ∈ ({R 1, R (-1)} : Set ℂ), x ∈ R '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} := by
        rintro x (rfl | rfl) <;> exact mem_image_of_mem R ⟨by simp, by simp⟩
    exacts [hboth _ (hpair.symm.subset (Or.inl rfl)), hboth _ (hpair.symm.subset (Or.inr rfl))]
  obtain ⟨hpP, hupP⟩ := hend i P hP
  obtain ⟨hpQ, hupQ⟩ := hend j Q hQ
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hm1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hij : i = j := by
    by_contra hij
    have h' : f (P 1) ∈ ({f (Q 1), f (Q (-1))} : Set N) := by
      rw [← hendQ, ← heq, hendP]
      exact Or.inl rfl
    have hPe : P 1 ∈ e i '' Icc 0 1 := hupP ▸ mem_image_of_mem P ⟨by simp, by simp⟩
    rcases h' with h' | h'
    · exact disjoint_left.1 (hed hij) hPe
        (hf.injOn (hPm h1) (hQm h1) h' ▸ hupQ ▸ mem_image_of_mem Q ⟨by simp, by simp⟩)
    · exact disjoint_left.1 (hed hij) hPe
        (hf.injOn (hPm h1) (hQm hm1) h' ▸ hupQ ▸ mem_image_of_mem Q ⟨by simp, by simp⟩)
  have hlow : P '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = Q '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
    rw [image_comp, image_comp] at heq
    have hsub : ∀ R : ℂ → ℂ, MapsTo R (closedBall 0 1) (closedBall 0 1) →
        R '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ closedBall 0 1 := fun R hR =>
      (image_mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le).trans hR.image_subset
    exact (hf.injOn.image_eq_image_iff (hsub P hPm) (hsub Q hQm)).1 heq
  have hsph : ∀ R : ℂ → ℂ, R '' Metric.sphere 0 1 =
      R '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ∪ R '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := fun R => by
    rw [← image_union]
    congr 1
    ext z
    exact ⟨fun hz => (le_total 0 z.im).imp (⟨mem_sphere_zero_iff_norm.1 hz, ·⟩)
        (⟨mem_sphere_zero_iff_norm.1 hz, ·⟩),
      fun hz => mem_sphere_zero_iff_norm.2 (hz.elim And.left And.left)⟩
  have hrim : P '' Metric.sphere 0 1 = Q '' Metric.sphere 0 1 := by
    rw [hsph P, hsph Q, hlow, hupP, hupQ, hij]
  have hb := image_ball_eq_of_image_sphere hP.isDiscMap.continuousOn hP.isDiscMap.injOn
    hQ.isDiscMap.continuousOn hQ.isDiscMap.injOn hrim
  rw [hb, disjoint_self] at hdisj
  exact (image_nonempty.2 ⟨0, mem_ball_self zero_lt_one⟩).ne_empty hdisj

end IsCutLevel

end Canon.Sutured

end
