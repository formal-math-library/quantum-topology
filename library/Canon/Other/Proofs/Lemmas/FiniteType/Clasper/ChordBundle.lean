import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChordBundle.Tracks
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport

/-!
# A tree of degree one realises a clasp of two slots

Surgery on the placed basic clasper carries the line through its right disc, pushed next to the
left oval, to a finger round that oval. Lifted, the finger is the track of one turn of the slot
at `3` round the slot at `2`, in which any bundle of lines through the left disc stands still.

## Main results

* `Canon.Clasper.ChordBundle.realises_tree`
* `Canon.Clasper.ChordBundle.slotPoint_one_mem_leafAxis`,
  `Canon.Clasper.ChordBundle.planRect_subset`
-/

noncomputable section

open Set Real Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.Clasper.ChordBundle

open UnknotTube (V)
open PlaneMotion (point shadow slotPoint MeetsInLines IsTracks)

variable {s : ℝ}

theorem slotPoint_two_notMem_rect :
    slotPoint 2 ∉ planRect leafMaps (-3) 6 (-2) 2 ∪ freeColumn leafMaps := by
  rw [slotPoint_two]
  rintro (⟨⟨a, b⟩, ⟨⟨-, ha⟩, -⟩, h⟩ | ⟨⟨a, b⟩, ⟨⟨-, ha⟩, -⟩, h⟩) <;>
  · simp [leafMaps, placeX_eq.1 (a - 10) (by linarith)] at h
    linarith [h.1]

/-- The surgery on the placed clasper: a taming map takes a knot through the discs and beside
the left leaf to one isotopic near the slab to the knot with the tracks of the turn. -/
theorem exists_surgery {n : ℤ} (hn : n = 1 ∨ n = -1) (hs : s = -(n : ℝ)) :
    ∃ ψ, (tree s).IsTamingMap ψ ∧ ∀ R ⊆ leafAxis leafMaps, ∀ Q ⊆ leafSide leafMaps,
      ∀ (K : Knot) (h : MeetsInLines K plan ({slotPoint 2} ∪ R ∪ Q))
        (hγ : IsTracks plan ({slotPoint 2} ∪ R ∪ Q) (eastClasp n).tracks),
        ∃ K' : Knot, K'.curve = ψ ∘ K.curve ∧
          K'.IsotopicNear (PlaneMotion.slab plan) (h.insert hγ) := by
  have hs' : s = 1 ∨ s = -1 := by rcases hn with rfl | rfl <;> simp [hs]
  obtain ⟨ψ, G₀, G₁, hψ, hG₀, hG₁, hout, hb₀, hb₁, h₁, havoid, hfix, hid, himg⟩ :=
    exists_fingerMap s
  refine ⟨ψ, hψ, fun R hR Q hQ K h hγ => ?_⟩
  set S : Set ℂ := {slotPoint 2} ∪ R ∪ Q
  have hS : S ⊆ {slotPoint 2} ∪ leafAxis leafMaps ∪ leafSide leafMaps :=
    union_subset_union (union_subset_union le_rfl hR) hQ
  have hSC : S ⊆ plan := h.subset.trans interior_subset
  obtain ⟨hfor, -⟩ := isFor_tree hs' hR hQ h
  obtain ⟨K', hK'⟩ := (tree s).exists_knot_curve_eq_comp hψ K hfor
  refine ⟨K', hK', ?_⟩
  obtain ⟨τ, σ, ⟨-, hτ⟩, hg, -⟩ := hψ
  set U : Set V := (⋃ i, coreCircle (τ i))ᶜ
  have hcore : ∀ y : V, (∀ b, y ∉ (tree s).halfEdgeImage ((0 : Fin 1), b) hairpin) → y ∈ U :=
    fun y hy hm => by
      obtain ⟨⟨e, b⟩, hb⟩ := mem_iUnion.1 hm
      obtain rfl : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hy b ((hτ _).2.1 ▸ hb)
  have hKU : ∀ y ∈ range K.curve, y ∈ U := fun y hy =>
    hcore y fun b hb => GraphClasper.notMem_halfEdgeImage_hairpin hfor _ hb hy
  -- the families of arcs
  have hA₀ : ∀ t ∈ Icc (0 : ℝ) 1, PlaneMotion.IsArcs plan S
      (slotArc s (fun u => (1 - t) * 9 + t * G₀ u) fun _ => 0) := fun t ht =>
    isArcs_slotArc hs' hS hSC (contDiff_const.add (contDiff_const.mul hG₀)) contDiff_const
      (fun u hu => by simp [(hout u hu).1]; ring)
      (fun u => by
        obtain ⟨a, b⟩ := hb₀ u
        rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2])
      (fun u => by simp) fun hm => by
        obtain ⟨a, -⟩ := hb₀ 0
        nlinarith [hm.2, ht.1, ht.2]
  set lift : ℝ → ℝ := fun u => s * (liftFactor (G₁ u) * u)
  have hA₁ : ∀ t ∈ Icc (0 : ℝ) 1, PlaneMotion.IsArcs plan S
      (slotArc s G₁ fun u => t * lift u) := fun t ht =>
    isArcs_slotArc hs' hS hSC hG₁
      (contDiff_const.mul (contDiff_const.mul ((contDiff_liftFactor.comp hG₁).mul contDiff_id)))
      (fun u hu => ⟨(hout u hu).2, by
        simp [lift, (hout u hu).2, liftFactor_of_ge (show (6 : ℝ) ≤ 9 by norm_num)]⟩)
      hb₁ (fun u => by
        obtain ⟨a, b⟩ := liftFactor_mem (G₁ u)
        have : |s| = 1 := by rcases hs' with rfl | rfl <;> simp
        simp only [lift, abs_mul, this, one_mul, abs_of_nonneg ht.1, abs_of_nonneg a]
        calc t * (liftFactor (G₁ u) * |u|) ≤ 1 * (1 * |u|) := by gcongr; exact ht.2
          _ = |u| := by ring)
      fun hm => by linarith [hm.1]
  -- push the line next to the oval
  have hzero : (h.replace (hA₀ 0 (by simp))).curve = K.curve := by
    refine (h.replace_congr (hA₀ 0 (by simp)) (PlaneMotion.isArcs_point hSC)
      fun q _ z _ => ?_).trans h.replace_point
    by_cases hq : q = slotPoint 2
    · subst hq; simp [slotArc_slot, place_line hs']
    · exact slotArc_other s _ _ hq z
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1,
      slotArc s (fun u => (1 - t) * 9 + t * G₀ u) (fun _ => 0) q z ∈ U := by
    intro t ht q hq z hz
    by_cases hq' : q = slotPoint 2
    · subst hq'
      rw [slotArc_slot]
      refine hcore _ (havoid (lineParam s z) _ ⟨?_, ?_⟩) <;>
        nlinarith [(hb₀ (lineParam s z)).2, ht.1, ht.2]
    · rw [slotArc_other s _ _ hq']
      exact hKU _ (h.inter_slab.symm.subset ⟨by simpa using hq, by simpa using hz⟩).1
  have hU : IsOpen U := hg.isOpen_compl_core
  have hψs : ContDiffOn ℝ ∞ ψ U := fun y hy =>
    (contMDiffAt_iff_contDiffAt.1
      (hg.contMDiffOn.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hd : ∀ y ∈ U, Injective (fderiv ℝ ψ y) := fun y hy => by
    have := bijective_differential (hg.isLocalDiffeomorphAt hy) (by simp)
    rw [differential, mfderiv_eq_fderiv] at this
    exact this.1
  have hrange : range (h.replace (hA₀ 1 (by simp))).curve ⊆ U := by
    rw [h.range_replace]
    exact union_subset (fun y hy => hKU y hy.1)
      (iUnion₂_subset fun q hq => image_subset_iff.2 (hin 1 (by simp) q hq))
  obtain ⟨K₁, hK₁⟩ := Knot.exists_curve_eq_comp hU hψs hg.injOn hd _ hrange
  have houtside : ∀ y ∉ PlaneMotion.slab plan, ψ y = y := fun y hy =>
    hid y fun hm => hy (interior_subset ((isUpright_tree s).region_subset hm))
  have hkeep : MapsTo ψ (PlaneMotion.slab plan ∩ U) (PlaneMotion.slab plan) := fun y ⟨hy, hyU⟩ => by
    by_contra hn
    have hm : ψ y ∈ U := hcore _ fun b hb => hn <| interior_subset <|
      (isUpright_tree s).region_subset (GraphClasper.halfEdgeImage_subset subset_union_left _ hb)
    exact hn ((hg.injOn hm hyU (houtside _ hn)).symm ▸ hy)
  have e₁ : K'.IsotopicNear (PlaneMotion.slab plan) K₁ :=
    h.isotopicNear_comp_replace_family
      (A := fun t => slotArc s (fun u => (1 - t) * 9 + t * G₀ u) fun _ => 0)
      (fun q _ => by
        by_cases hq : q = slotPoint 2
        · subst hq
          simp only [slotArc_slot]
          have hu := (contDiff_lineParam s).comp (contDiff_snd (E := ℝ) (F := ℝ))
          refine (contDiff_place s).comp (contDiff_euclidean.2 fun i => ?_)
          fin_cases i
          exacts [((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul (hG₀.comp hu)), hu, contDiff_const]
        · simp only [slotArc_other s _ _ hq]
          exact (PlaneMotion.contDiff_point_left q).comp contDiff_snd)
      hA₀ hU hψs hg.injOn hd (fun y hy => hKU y hy.1) hin hkeep (by rw [hzero, hK']) hK₁
  -- the image of the pushed line is the finger
  have hother : ∀ q ∈ S, q ≠ slotPoint 2 → ∀ z, ψ (point q z) = point q z := by
    intro q hq hne z
    by_cases hm : point q z ∈ (tree s).region
    swap
    · exact hid _ hm
    obtain ⟨p, -, -, -, hp, -⟩ := mem_region_tree hm
    have hsh : shadow (place s p) = q := by rw [hp]; simp
    rw [← hp]
    rcases lines_cases hs' (hsh.symm ▸ hS hq) with ⟨e0, e2⟩ | ⟨e0, e1, -⟩ | ⟨-, e1⟩
    · exfalso
      obtain ⟨hc, -⟩ := cos_turn_of_ge hs' (show (6 : ℝ) ≤ 9 by norm_num)
      refine hne ?_
      rw [← hsh, slotPoint_two]
      apply Complex.ext <;>
        simp [shadow, place_apply, placeMaps, axisTurn, e0, e2, hc, placeX_nine,
          placeY_eq.1 0 (by norm_num)]
    · exact hfix p (.inl ⟨e1, e0.1.le, e0.2.le⟩)
    · exact hfix p (.inr (le_abs.2 (.inr (by linarith [e1.2]))))
  have hfinger :
      (fun z => ψ (slotArc s (fun u => (1 - 1) * 9 + 1 * G₀ u) (fun _ => 0) (slotPoint 2) z))
      '' Icc 0 1 = slotArc s G₁ (fun u => 0 * lift u) (slotPoint 2) '' Icc 0 1 := by
    have hpar : ∀ {f : ℝ → V}, (fun z => f (lineParam s z)) '' Icc 0 1 = f '' Icc (-50) 50 := by
      intro f
      have : lineParam s '' Icc 0 1 = Icc (-50) 50 := by
        ext u
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨a, b⟩ := hz
          rw [mem_Icc, ← abs_le, abs_lineParam hs']
          have : |z - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        · rintro ⟨a, b⟩
          refine ⟨1 / 2 + s * u / 100, ?_, ?_⟩
          · rcases hs' with rfl | rfl <;> constructor <;> linarith
          · rcases hs' with rfl | rfl <;> simp [lineParam] <;> ring
      rw [← this, image_image]
    have key : ∀ u : ℝ, 2 ≤ |u| → ψ (place s !₂[G₀ u, u, 0]) = place s !₂[G₁ u, u, 0] := by
      intro u hu
      rw [hfix _ (.inr (by simpa using hu)), (hout u hu).1, (hout u hu).2]
    have e : (fun u => ψ (place s !₂[G₀ u, u, 0])) '' Icc (-50) 50 =
        (fun u => place s !₂[G₁ u, u, 0]) '' Icc (-50) 50 := by
      have hmid : (fun u => ψ (place s !₂[G₀ u, u, 0])) '' Icc (-2) 2 =
          (fun u => place s !₂[G₁ u, u, 0]) '' Icc (-2) 2 := by
        simpa [planeGraph, image_image, planePoint] using himg
      refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨u, hu, rfl⟩ <;> rcases le_or_gt 2 |u| with h2 | h2
      · exact ⟨u, hu, (key u h2).symm⟩
      · obtain ⟨v, hv, e⟩ := hmid.subset ⟨u, abs_le.1 h2.le, rfl⟩
        exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, e⟩
      · exact ⟨u, hu, key u h2⟩
      · obtain ⟨v, hv, e⟩ := hmid.symm.subset ⟨u, abs_le.1 h2.le, rfl⟩
        exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, e⟩
    simp only [slotArc_slot, sub_self, zero_mul, zero_add, one_mul]
    exact (hpar (f := fun u => ψ (place s !₂[G₀ u, u, 0]))).trans
      (e.trans (hpar (f := fun u => place s !₂[G₁ u, u, 0])).symm)
  have e₂ : K₁.IsotopicNear (PlaneMotion.slab plan) (h.replace (hA₁ 0 (by simp))) := by
    obtain ⟨t₀, ht₀⟩ := h.exists_notMem
    have hev : ψ ∘ (h.replace (hA₀ 1 (by simp))).curve =ᶠ[𝓝 t₀] K.curve := by
      filter_upwards [h.replaceCurve_eventuallyEq _ ht₀,
        K.contDiff_curve.continuous.continuousAt.eventually
          ((PlaneMotion.isClosed_slab h.isClosed).isOpen_compl.mem_nhds ht₀)] with t ht ht'
      rw [comp_apply, MeetsInLines.replace_curve, ht, houtside _ ht']
    have hev' := h.replaceCurve_eventuallyEq (slotArc s G₁ fun u => 0 * lift u) ht₀
    refine .of_range_eq ?_ (s₀ := t₀) (t₀ := t₀) ?_ ?_
    · rw [hK₁, range_comp, h.range_replace, h.range_replace, image_union, image_iUnion₂]
      congr 1
      · exact (image_congr fun y hy => houtside y hy.2).trans (image_id' _)
      · refine iUnion₂_congr fun q hq => ?_
        rw [image_image]
        by_cases hq' : q = slotPoint 2
        · subst hq'; exact hfinger
        · exact image_congr fun z _ => by
            rw [slotArc_other s _ _ hq', slotArc_other s _ _ hq', hother q hq hq']
    · rw [hK₁, hev.eq_of_nhds, MeetsInLines.replace_curve, hev'.eq_of_nhds]
    · rw [hK₁, hev.deriv_eq, MeetsInLines.replace_curve, hev'.deriv_eq]
  -- lift the finger
  have e₃ : (h.replace (hA₁ 0 (by simp))).IsotopicNear (PlaneMotion.slab plan)
      (h.replace (hA₁ 1 (by simp))) :=
    h.isotopicNear_replace_family (A := fun t => slotArc s G₁ fun u => t * lift u) (fun q _ => by
      by_cases hq : q = slotPoint 2
      · subst hq
        simp only [slotArc_slot]
        have hu := (contDiff_lineParam s).comp (contDiff_snd (E := ℝ) (F := ℝ))
        refine (contDiff_place s).comp (contDiff_euclidean.2 fun i => ?_)
        fin_cases i
        exacts [hG₁.comp hu, hu, contDiff_fst.mul (contDiff_const.mul
          ((contDiff_liftFactor.comp (hG₁.comp hu)).mul hu))]
      · simp only [slotArc_other s _ _ hq]
        exact (PlaneMotion.contDiff_point_left q).comp contDiff_snd) hA₁
  have hom := homotopic_fingerTrack hn hs hS hSC hG₁ (fun u hu => (hout u hu).2) hb₁ h₁
  have e₄ : (h.replace (hA₁ 1 (by simp))).IsotopicNear (PlaneMotion.slab plan)
      (h.insert hom.left) :=
    .of_curve_eq (h.replace_congr _ hom.left.isArcs fun q _ z _ => by
      simp only [one_mul, lift]
      exact slotArc_lift hs' G₁ q z)
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (hom.isotopicNear_insert h))))

/-- The placed clasper realises the turn of the slot at `3` round the slot at `2`. -/
theorem realises_tree {n : ℤ} (hn : n = 1 ∨ n = -1) :
    Realises (tree (-(n : ℝ))) (leaf _) leafMaps plan {slotPoint 2} (eastClasp n) where
  isTree := isTree_tree _
  isStrict := isStrict_tree _
  upright := isUpright_tree _
  supportedIn := supportedIn_eastClasp n
  side_back w hw := eastClasp_fixed n (.inr hw) 1
  others_back w hw := mem_singleton_iff.1 hw ▸ eastClasp_slot_one n
  others_outside := disjoint_singleton_left.2 slotPoint_two_notMem_rect
  others_cover u hu := by
    obtain rfl := mem_singleton_iff.1 hu
    refine ⟨(1 : Fin 2), fun e => absurd e (show (1 : Fin 2) ≠ 0 by decide), rfl, !₂[1, 0, 0],
      by simp [slab]; norm_num,
      ?_⟩
    change shadow (place (-(n : ℝ)) (ClasperCharts.endChart 1 !₂[1, 0, 0])) = _
    rw [slotPoint_two]
    apply Complex.ext <;>
      simp [shadow, place_apply, placeMaps, axisTurn, ClasperCharts.endChart_one,
        show (10 : ℝ) - 1 = 9 by norm_num, placeX_nine, placeY_eq.1 0 (by norm_num)]
  isFor R hR Q hQ K hK := isFor_tree (by rcases hn with rfl | rfl <;> simp) hR hQ hK
  surgery := exists_surgery hn rfl

/-- The slot at `2` is on the axis of the leaf. -/
theorem slotPoint_one_mem_leafAxis : slotPoint 1 ∈ leafAxis leafMaps :=
  ⟨1, by norm_num, by
    apply Complex.ext <;>
      simp [slotPoint, leafMaps, placeX_eq.1 ((1 : ℝ) - 10) (by norm_num),
        placeY_eq.1 0 (by norm_num)]
    norm_num⟩

/-- The rectangle round the leaf, up to the jump, lies in a small disc about the slot at `2`. -/
theorem planRect_subset :
    planRect leafMaps (-5) 7 (-(9 / 4)) 4 ⊆ Metric.closedBall (slotPoint 1) (1 / 12) := by
  rintro _ ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine abs_le_of_sq_le_sq ?_ (by norm_num) |>.trans' (le_abs_self _)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [slotPoint, leafMaps, placeX_eq.1 (a - 10) (by linarith), placeY_eq.1 b hb]
  nlinarith

end Canon.Clasper.ChordBundle
