import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingSegment
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerCoordinates
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SidePush

/-!
# Strips between two stretches beside one region

When one region of the complement of the projection lies beside two stretches of it, a strip
joins a short piece of the one to a short piece of the other, as near the given parameters as we
wish. A chart beside the first stretch is dragged through the region until it
meets the second; the lowest meeting point gives a segment that the second stretch crosses.

## Main results

* `Canon.SurfaceLink.IsGeneric.exists_fingerStrip`.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

namespace IsSideChart

variable {i j : Fin L.numComponents} {t tA tB : ℝ} {left leftA leftB : Bool} {r : ℝ}
  {ψ φ : ℝ × ℝ → S.carrier}

/-- A smaller square keeps a side chart. -/
theorem mono {s : ℝ} (hψ : L.IsSideChart i t left r ψ) (hs : s ≤ r) :
    L.IsSideChart i t left s ψ :=
  ⟨hψ.contMDiffOn.mono (ball_subset_ball hs), hψ.injOn.mono (ball_subset_ball hs),
    fun z hz => hψ.positive z (ball_subset_ball hs hz), fun y hy => hψ.axis y (hy.trans_le hs),
    fun k u z hz => hψ.only k u z (ball_subset_ball hs hz)⟩

/-- The axis of a side chart is in the projection. -/
theorem mem_shadowImage (hψ : L.IsSideChart i t left r ψ) {y : ℝ} (hy : |y| < r) :
    ψ (0, y) ∈ L.shadowImage :=
  mem_iUnion.2 ⟨i, _, hψ.axis y hy⟩

/-- A point of the square on the projection is on the axis. -/
theorem fst_eq_zero (hψ : L.IsSideChart i t left r ψ) {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) r)
    (h : ψ z ∈ L.shadowImage) : z.1 = 0 := by
  obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
  exact (hψ.only k u z hz hu).1

/-- A chart beside one stretch is dragged inside the common region onto the second stretch: the
axis stays, one point lands on the second axis, what meets the projection is on one of the axes,
and a horizontal segment that meets the projection at its end alone arrives there from the
positive side. -/
theorem exists_dragged (hL : L.IsGeneric) (hA : ¬ L.IsDoublePoint (i, tA))
    (hψ : L.IsSideChart i tA leftA (2 * r) ψ) (hφ : L.IsSideChart j tB leftB (2 * r) φ)
    (hr : 0 < r) (hdisj : Disjoint (ψ '' closedBall 0 r) (φ '' closedBall 0 r))
    (hside : L.sideRegion i tA leftA = L.sideRegion j tB leftB) :
    ∃ h : ℝ × ℝ → S.carrier, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ h (ball 0 r) ∧
      InjOn h (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) r, IsPositiveFrame (S.orientation.orient (h z))
        (planeFrame (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h z (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h z (0, 1)))) ∧
      (∀ y, |y| < r → h (0, y) = ψ (0, y)) ∧
      (∃ x₀, 0 < x₀ ∧ x₀ < r ∧ h (x₀, 0) = φ 0) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) r, h z ∈ L.shadowImage →
        z.1 = 0 ∨ ∃ ζ, |ζ| < r ∧ h z = φ (0, ζ)) ∧
      ∀ x₁ y, 0 < x₁ → x₁ < r → |y| < r → (∀ x ∈ Ioo 0 x₁, h (x, y) ∉ L.shadowImage) →
        h (x₁, y) ∈ L.shadowImage →
        ∀ᶠ x in 𝓝[<] x₁, h (x, y) ∈ φ '' (ball 0 r ∩ {z | 0 < z.1}) := by
  set R := L.sideRegion i tA leftA
  obtain ⟨δ, hδ, y₀, -, -, hy₀⟩ := exists_sideRegion_near hL hA leftA
  have hR : R = connectedComponentIn L.shadowImageᶜ y₀ := by
    simpa using hy₀ 0 (by simpa using hδ)
  have hRopen : IsOpen R := by
    have : LocallyConnectedSpace S.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
    rw [hR]
    exact L.isCompact_shadowImage.isClosed.isOpen_compl.connectedComponentIn
  have hRconn : IsPreconnected R := hR ▸ isPreconnected_connectedComponentIn
  have hRfree : ∀ x ∈ R, x ∉ L.shadowImage := fun x hx => hx.1
  have h2r : r ≤ 2 * r := by linarith
  have hin : ∀ {x y : ℝ}, |x| < r → |y| < r → ((x, y) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r :=
    fun hx hy => by simp [Prod.norm_def, hx, hy]
  obtain ⟨g₂, q, hg₂, hq, hq₁, hg₂q, hside'⟩ := hφ.exists_push hr h2r
  set U := φ '' ball 0 r
  have hUdisj : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, ψ z ∉ U := fun z hz hu =>
    Set.disjoint_left.1 hdisj ⟨z, hz, rfl⟩ (image_mono ball_subset_closedBall hu)
  have hqR : φ q ∈ R := by
    rw [hside]
    exact hφ.mem_sideRegion (ball_subset_ball h2r hq) hq₁
  have hψR : ∀ z ∈ ball (0 : ℝ × ℝ) r, 0 < z.1 → ψ z ∈ R := fun z hz h₁ =>
    hψ.mem_sideRegion (ball_subset_ball h2r hz) h₁
  have hx₀ : ((r / 2, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r :=
    hin (by rw [abs_of_pos (half_pos hr)]; linarith) (by simpa using hr)
  obtain ⟨g₁, hg₁, hg₁x⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hRopen hRconn
    (hψR _ hx₀ (half_pos hr)) hqR
  set g := g₂ ∘ g₁
  have hg : IsIsotopicToIdIn (𝓡 2) univ g :=
    (hg₂.mono (subset_univ _)).comp (hg₁.mono (subset_univ _))
  set h := g ∘ ψ with hh
  have hsub : ball (0 : ℝ × ℝ) r ⊆ ball 0 (2 * r) := ball_subset_ball h2r
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ h (ball 0 r) :=
    hg.contMDiff.comp_contMDiffOn (hψ.contMDiffOn.mono hsub)
  -- a point goes to the projection only from the axis or onto the second square
  have hmeet : ∀ z ∈ ball (0 : ℝ × ℝ) r, h z ∈ L.shadowImage → z.1 ≠ 0 →
      g₁ (ψ z) ∈ U ∧ h z ∈ U := by
    intro z hz hs hne
    have hw : g₁ (ψ z) ∈ U := by
      by_contra hw
      have hgz : h z = g₁ (ψ z) := hg₂.apply_of_notMem hw
      have hnR : h z ∉ R := fun hR' => hRfree _ hR' hs
      have hfix : g₁ (ψ z) = ψ z := hg₁.apply_of_notMem fun hmem =>
        hnR (hgz ▸ hg₁.mapsTo hmem)
      exact hne (hψ.fst_eq_zero (hsub hz) (by rw [← hfix, ← hgz]; exact hs))
    exact ⟨hw, hg₂.mapsTo hw⟩
  have haxis : ∀ y, |y| < r → h (0, y) = ψ (0, y) := fun y hy => by
    have h₁ : g₁ (ψ (0, y)) = ψ (0, y) := hg₁.apply_of_notMem fun hmem =>
      hRfree _ hmem (hψ.mem_shadowImage (hy.trans_le h2r))
    show g₂ (g₁ (ψ (0, y))) = _
    rw [h₁]
    exact hg₂.apply_of_notMem (hUdisj _ (ball_subset_closedBall (hin (by simpa using hr) hy)))
  refine ⟨h, hsmooth, fun z hz w hw he => hψ.injOn (hsub hz) (hsub hw) (hg.bijective.1 he),
    fun z hz => ?_, haxis, ⟨r / 2, half_pos hr, by linarith, ?_⟩, fun z hz hs => ?_,
    fun x₁ y hx₁ hx₁r hy hfree hend => ?_⟩
  · have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) g (ψ z) := (hg.contMDiff _).mdifferentiableAt (by simp)
    have hψd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z :=
      (hψ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hsub hz))).mdifferentiableAt (by simp)
    rw [hh, mfderiv_comp z hgd hψd]
    exact isPositiveFrame_planeFrame_map
      (hg.isCompactlyIsotopicToId.isOrientationPreserving (o := S.orientation) (ψ z))
      (hψ.positive z (hsub hz))
  · show g₂ (g₁ _) = _
    rw [hg₁x, hg₂q]
  · rcases eq_or_ne z.1 0 with h0 | h0
    · exact .inl h0
    obtain ⟨w, hw, hwz⟩ := (hmeet z hz hs h0).2
    have hw₀ := hφ.fst_eq_zero (hsub hw) (hwz ▸ hs)
    refine .inr ⟨w.2, ?_, hwz.symm.trans (congrArg φ (Prod.ext hw₀ rfl))⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    exact hw.2
  · -- the two halves of the second square
    set P := φ '' (ball 0 r ∩ {z | 0 < z.1})
    set N := φ '' (ball 0 r ∩ {z | z.1 < 0})
    have hopen : ∀ {s : Set (ℝ × ℝ)}, IsOpen s → IsOpen (φ '' (ball 0 r ∩ s)) := fun hs =>
      hφ.isOpen_image (isOpen_ball.inter hs) (inter_subset_left.trans hsub)
    have hP : IsOpen P := hopen (isOpen_lt continuous_const continuous_fst)
    have hN : IsOpen N := hopen (isOpen_lt continuous_fst continuous_const)
    have hPN : ∀ {x}, x ∈ P → x ∉ N := by
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      obtain rfl := hφ.injOn (hsub hb.1) (hsub ha.1) hab
      exact lt_asymm (show 0 < b.1 from ha.2) hb.2
    have hsplit : ∀ {x}, x ∈ U → x ∉ L.shadowImage → x ∈ P ∨ x ∈ N := by
      rintro _ ⟨a, ha, rfl⟩ hx
      rcases lt_trichotomy a.1 0 with h₁ | h₁ | h₁
      · exact .inr ⟨a, ⟨ha, h₁⟩, rfl⟩
      · refine absurd ?_ hx
        rw [show a = (0, a.2) from Prod.ext h₁ rfl]
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at ha
        exact hφ.mem_shadowImage (lt_of_lt_of_le ha.2 h2r)
      · exact .inl ⟨a, ⟨ha, h₁⟩, rfl⟩
    have hmem : ∀ x, 0 ≤ x → x ≤ x₁ → ((x, y) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := fun x h₀ h₁ =>
      hin (by rw [abs_of_nonneg h₀]; linarith) hy
    set w : ℝ → S.carrier := fun x => g₁ (ψ (x, y))
    set u : ℝ → S.carrier := fun x => h (x, y)
    have hu : ∀ x, 0 ≤ x → x ≤ x₁ → ContinuousAt u x := fun x h₀ h₁ =>
      (hsmooth.continuousOn.continuousAt (isOpen_ball.mem_nhds (hmem x h₀ h₁))).comp
        (f := fun s : ℝ => (s, y)) (continuous_id.prodMk continuous_const).continuousAt
    have hw : ∀ x, 0 ≤ x → x ≤ x₁ → ContinuousAt w x := fun x h₀ h₁ =>
      hg₁.contMDiff.continuous.continuousAt.comp
        ((hψ.contMDiffOn.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (hsub (hmem x h₀ h₁)))).comp
          (f := fun s : ℝ => (s, y)) (continuous_id.prodMk continuous_const).continuousAt)
    have hwR : ∀ x, 0 < x → x ≤ x₁ → w x ∈ R := fun x h₀ h₁ =>
      hg₁.mapsTo (hψR _ (hmem x h₀.le h₁) h₀)
    set Bad := {x : ℝ | w x ∈ P ∧ u x ∈ N}
    have hgood : ∀ x ∈ Ioo 0 x₁, x ∉ Bad → ∀ᶠ x' in 𝓝 x, x' ∉ Bad := by
      intro x hx hbad
      by_cases hxU : w x ∈ U
      · have hun : u x ∈ P ∨ u x ∈ N := hsplit (hg₂.mapsTo hxU) (hfree x hx)
        rcases hsplit hxU (hRfree _ (hwR x hx.1 hx.2.le)) with hwP | hwN
        · rcases hun with huP | huN
          · exact mem_of_superset ((hu x hx.1.le hx.2.le).preimage_mem_nhds (hP.mem_nhds huP))
              fun x' hx' hb => hPN hx' hb.2
          · exact absurd ⟨hwP, huN⟩ hbad
        · exact mem_of_superset ((hw x hx.1.le hx.2.le).preimage_mem_nhds (hN.mem_nhds hwN))
            fun x' hx' hb => hPN hb.1 hx'
      · refine ((hw x hx.1.le hx.2.le).eventually (hg₂.eventually_eq_self hxU)).mono
          fun x' hx' hb => hPN hb.1 ?_
        have h₂ : g₂ (w x') ∈ N := hb.2
        rwa [hx'] at h₂
    have hne : ∀ x ∈ Ioo 0 x₁, x ∉ Bad := by
      have hopenBad : IsOpen (Ioo 0 x₁ ∩ Bad) := by
        refine isOpen_iff_mem_nhds.2 fun x hx => inter_mem (isOpen_Ioo.mem_nhds hx.1) ?_
        exact inter_mem ((hw x hx.1.1.le hx.1.2.le).preimage_mem_nhds (hP.mem_nhds hx.2.1))
          ((hu x hx.1.1.le hx.1.2.le).preimage_mem_nhds (hN.mem_nhds hx.2.2))
      have hopenGood : IsOpen (Ioo 0 x₁ ∩ Badᶜ) := isOpen_iff_mem_nhds.2 fun x hx =>
        inter_mem (isOpen_Ioo.mem_nhds hx.1) (hgood x hx.1 hx.2)
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Ioo 0 x₁, x ∉ Bad := by
        have h0 : u 0 ∈ (φ '' closedBall 0 r)ᶜ := by
          show h (0, y) ∈ _
          rw [haxis y hy]
          exact Set.disjoint_left.1 hdisj
            ⟨_, ball_subset_closedBall (hin (by simpa using hr) hy), rfl⟩
        have hK : IsCompact (φ '' closedBall 0 r) :=
          (isCompact_closedBall _ _).image_of_continuousOn
            (hφ.contMDiffOn.continuousOn.mono (closedBall_subset_ball (by linarith)))
        obtain ⟨x, hx, hxu⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT hx₁)
          (nhdsWithin_le_nhds ((hu 0 le_rfl hx₁.le).preimage_mem_nhds
            (hK.isClosed.isOpen_compl.mem_nhds h0))))
        exact ⟨x, hx, fun hb => hxu (image_mono (inter_subset_left.trans ball_subset_closedBall)
          hb.2)⟩
      intro z hz hbad
      have := isPreconnected_Ioo.subset_left_of_subset_union hopenGood hopenBad
        (Set.disjoint_left.2 fun a ha ha' => ha.2 ha'.2)
        (fun a ha => (em (a ∈ Bad)).elim (fun h' => .inr ⟨ha, h'⟩) fun h' => .inl ⟨ha, h'⟩)
        ⟨x, hx, hx, hx'⟩ hz
      exact this.2 hbad
    -- at the end the undragged point is on the positive side
    have hwP : w x₁ ∈ P := by
      obtain ⟨hw', hu'⟩ := hmeet (x₁, y) (hmem x₁ hx₁.le le_rfl) hend hx₁.ne'
      refine (hsplit hw' (hRfree _ (hwR x₁ hx₁ le_rfl))).resolve_right ?_
      rintro ⟨a, ha, hae⟩
      obtain ⟨b, hb, hbe⟩ := hu'
      have hb₁ := hside' a ha.1 ha.2 b hb (by rw [hae]; exact hbe.symm)
      exact hb₁.ne (hφ.fst_eq_zero (hsub hb) (hbe ▸ hend))
    filter_upwards [Ioo_mem_nhdsLT hx₁, nhdsWithin_le_nhds
      ((hw x₁ hx₁.le le_rfl).preimage_mem_nhds (hP.mem_nhds hwP))] with x hx hxP
    exact (hsplit (hg₂.mapsTo (image_mono inter_subset_left hxP)) (hfree x hx)).resolve_right
      fun hN' => hne x hx ⟨hxP, hN'⟩

end IsSideChart

/-- When one region lies beside two stretches of a regular projection there is a strip between
them, as near the given parameters as we wish. It runs along the first stretch forwards
when the region is on its right and along the second one forwards when it is on its left. -/
theorem IsGeneric.exists_fingerStrip (hL : L.IsGeneric) {i j : Fin L.numComponents} {tA tB : ℝ}
    (hA : ¬ L.IsDoublePoint (i, tA)) (hB : ¬ L.IsDoublePoint (j, tB))
    (hAB : ¬ SameParam (i, tA) (j, tB)) {leftA leftB : Bool}
    (hside : L.sideRegion i tA leftA = L.sideRegion j tB leftB) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : L.FingerStrip, F.compA = i ∧ F.compB = j ∧ (0 < F.rateA ↔ leftA = false) ∧
      (0 < F.rateB ↔ leftB = true) ∧ |F.paramA - tA| + |F.rateA| < ε ∧
      |F.paramB - tB| + |F.rateB| < ε := by
  obtain ⟨rA, ψ, hrA, hψ⟩ := hL.exists_isSideChart hA leftA
  obtain ⟨rB, φ, hrB, hφ⟩ := hL.exists_isSideChart hB leftB
  have hψ0 : ψ 0 = L.shadow i tA := by
    simpa [Prod.zero_eq_mk] using (hψ.axis 0 (by simpa using hrA)).symm
  have hφ0 : φ 0 = L.shadow j tB := by
    simpa [Prod.zero_eq_mk] using (hφ.axis 0 (by simpa using hrB)).symm
  obtain ⟨U, V, hU, hV, hψU, hφV, hUV⟩ := t2_separation (x := ψ 0) (y := φ 0) fun e =>
    hA (L.isDoublePoint_of_shadow_eq (p := (i, tA)) (q := (j, tB))
      (by rw [hψ0, hφ0] at e; exact e.symm) fun h => hAB h.symm)
  obtain ⟨r₁, hr₁, hnear⟩ := Metric.eventually_nhds_iff_ball.1
    (((hψ.contMDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 hrA)).eventually_mem
      (hU.mem_nhds hψU)).and ((hφ.contMDiffOn.continuousOn.continuousAt
        (ball_mem_nhds 0 hrB)).eventually_mem (hV.mem_nhds hφV)))
  obtain ⟨r, hr, hrA', hrB', hr₁', hrε⟩ :
      ∃ r > 0, 2 * r ≤ rA ∧ 2 * r ≤ rB ∧ r < r₁ ∧ r ≤ ε / 4 := by
    have hpos : 0 < min (min (rA / 2) (rB / 2)) (min (r₁ / 2) (ε / 4)) := by positivity
    refine ⟨_, hpos, ?_, ?_, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    · linarith [(min_le_left _ _).trans (min_le_left _ _) (a := min (min (rA / 2) (rB / 2))
        (min (r₁ / 2) (ε / 4))) (c := rA / 2)]
    · linarith [(min_le_left _ _).trans (min_le_right _ _) (a := min (min (rA / 2) (rB / 2))
        (min (r₁ / 2) (ε / 4))) (c := rB / 2)]
    · linarith [(min_le_right _ _).trans (min_le_left _ _) (a := min (min (rA / 2) (rB / 2))
        (min (r₁ / 2) (ε / 4))) (c := r₁ / 2)]
  have hψ' := hψ.mono hrA'
  have hφ' := hφ.mono hrB'
  have hdisj : Disjoint (ψ '' closedBall 0 r) (φ '' closedBall 0 r) :=
    hUV.mono (image_subset_iff.2 fun z hz => (hnear z (closedBall_subset_ball hr₁' hz)).1)
      (image_subset_iff.2 fun z hz => (hnear z (closedBall_subset_ball hr₁' hz)).2)
  obtain ⟨h, hh, hinj, hpos, haxis, ⟨x₀, hx₀, hx₀r, hx₀φ⟩, hmeet, happr⟩ :=
    hψ'.exists_dragged hL hA hφ' hr hdisj hside
  have hball : ∀ {w : ℝ × ℝ}, w ∈ ball (0 : ℝ × ℝ) r ↔ |w.1| < r ∧ |w.2| < r := fun {w} => by
    simp [Prod.norm_def]
  have hr2 : r ≤ 2 * r := by linarith
  -- the lowest meeting point
  set K : Set S.carrier := φ '' ({0} ×ˢ Icc (-r) r)
  have hK : IsCompact K := (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
    (hφ'.contMDiffOn.continuousOn.mono fun w hw => by
      obtain ⟨h₁, h₂⟩ := hw
      simp only [mem_ball_zero_iff, Prod.norm_def, show w.1 = 0 from h₁, norm_zero]
      exact max_lt (by linarith) ((abs_le.2 h₂).trans_lt (by linarith)))
  have hKφ : ∀ ζ, |ζ| ≤ r → φ (0, ζ) ∈ K := fun ζ hζ =>
    ⟨(0, ζ), ⟨mem_singleton _, abs_le.1 hζ⟩, rfl⟩
  have hKshadow : K ⊆ L.shadowImage := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    obtain rfl : a = 0 := ha
    exact hφ'.mem_shadowImage ((abs_le.2 hb).trans_lt (by linarith))
  have haxisK : ∀ y, |y| < r → h (0, y) ∉ K := fun y hy => by
    rw [haxis y hy]
    refine fun hK' => Set.disjoint_left.1 hdisj ⟨_, ?_, rfl⟩ (image_mono (fun w hw => ?_) hK')
    · exact ball_subset_closedBall (hball.2 ⟨by simpa using hr, hy⟩)
    · obtain ⟨h₁, h₂⟩ := hw
      simp only [mem_closedBall_zero_iff, Prod.norm_def, show w.1 = 0 from h₁, norm_zero]
      exact max_le hr.le (abs_le.2 h₂)
  set η := r / 2 with hη
  set C := (x₀ + 1) / η ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hCη : C * η ^ 2 = x₀ + 1 := div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))
  set B : Set (ℝ × ℝ) := Icc 0 x₀ ×ˢ Icc (-η) η
  have hBball : B ⊆ ball 0 r := fun w hw => hball.2
    ⟨by rw [abs_of_nonneg hw.1.1]; linarith [hw.1.2], (abs_le.2 hw.2).trans_lt (half_lt_self hr)⟩
  have hE : IsCompact (B ∩ h ⁻¹' K) := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((hh.continuousOn.mono hBball).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) hK.isClosed) inter_subset_left
  have hη0 : 0 < η := half_pos hr
  have hx₀E : ((x₀, 0) : ℝ × ℝ) ∈ B ∩ h ⁻¹' K :=
    ⟨⟨⟨hx₀.le, le_rfl⟩, by linarith, hη0.le⟩,
      by rw [mem_preimage, hx₀φ, Prod.zero_eq_mk]; exact hKφ 0 (by simpa using hr.le)⟩
  obtain ⟨z, ⟨hzB, hzK⟩, hzmin⟩ := hE.exists_isMinOn ⟨_, hx₀E⟩
    (f := fun w : ℝ × ℝ => w.1 + C * w.2 ^ 2) (by fun_prop)
  have hmin : ∀ w ∈ B, h w ∈ K → z.1 + C * z.2 ^ 2 ≤ w.1 + C * w.2 ^ 2 := fun w hw hwK =>
    hzmin ⟨hw, hwK⟩
  have hle : z.1 + C * z.2 ^ 2 ≤ x₀ := by simpa using hzmin hx₀E
  have hzball := hBball hzB
  have hzy : |z.2| < η := by
    by_contra! hge
    nlinarith [pow_le_pow_left₀ hη0.le hge 2, sq_abs z.2, hzB.1.1]
  have hz2r : |z.2| < r := hzy.trans (half_lt_self hr)
  have hz1 : 0 < z.1 := hzB.1.1.lt_of_ne fun e => haxisK z.2 hz2r
    (by rw [e]; exact hzK)
  have hz1x : z.1 ≤ x₀ := hzB.1.2
  have hz1r : z.1 < r := hz1x.trans_lt hx₀r
  have hfree : ∀ x ∈ Ioo 0 z.1, h (x, z.2) ∉ L.shadowImage := fun x hx hs => by
    have hxB : ((x, z.2) : ℝ × ℝ) ∈ B := ⟨⟨hx.1.le, hx.2.le.trans hz1x⟩, hzB.2⟩
    obtain h0 | ⟨ζ, hζ, he⟩ := hmeet _ (hBball hxB) hs
    · exact hx.1.ne' h0
    · have := hmin _ hxB (by rw [he]; exact hKφ ζ hζ.le)
      exact absurd hx.2 (not_lt.2 (by simpa using this))
  have hzs : h z ∈ L.shadowImage := hKshadow hzK
  obtain ⟨ζ, hζ, hzζ⟩ := (hmeet z hzball hzs).resolve_left hz1.ne'
  -- the crossing in the coordinates of the second chart
  have hsub : ball (0 : ℝ × ℝ) r ⊆ ball 0 (2 * r) := ball_subset_ball hr2
  set U' := φ '' ball 0 r
  set W := ball (0 : ℝ × ℝ) r ∩ h ⁻¹' U'
  have hU' : IsOpen U' := hφ'.isOpen_image isOpen_ball hsub
  have hW : IsOpen W := hh.continuousOn.isOpen_inter_preimage isOpen_ball hU'
  have h0ζ : ((0 : ℝ), ζ) ∈ ball (0 : ℝ × ℝ) r := hball.2 ⟨by simpa using hr, hζ⟩
  have hzW : z ∈ W := ⟨hzball, by rw [mem_preimage, hzζ]; exact ⟨_, h0ζ, rfl⟩⟩
  set k : ℝ × ℝ → ℝ × ℝ := invFunOn φ (ball 0 (2 * r)) ∘ h
  have hkW : ∀ w ∈ W, k w ∈ ball (0 : ℝ × ℝ) r ∧ φ (k w) = h w := fun w hw => by
    obtain ⟨a, ha, hae⟩ := hw.2
    have hka : k w = a := by
      show invFunOn φ _ (h w) = a
      rw [← hae]
      exact hφ'.injOn.leftInvOn_invFunOn (hsub ha)
    exact hka ▸ ⟨ha, hae⟩
  have hksmooth : ContDiffOn ℝ ∞ k W := fun w hw => by
    obtain ⟨a, ha, hae⟩ := hw.2
    have hinv := (map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2) isOpen_ball
      hφ'.contMDiffOn hφ'.injOn (hsub ha) (hφ'.bijective_mfderiv (hsub ha))).2
    rw [hae] at hinv
    exact (contMDiffAt_iff_contDiffAt.1 (hinv.comp w
      (hh.contMDiffAt (isOpen_ball.mem_nhds hw.1)))).contDiffWithinAt
  have hkd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) k z :=
    (hksmooth.contDiffAt (hW.mem_nhds hzW)).contMDiffAt.mdifferentiableAt (by simp)
  have hkz : k z = (0, ζ) := by
    show invFunOn φ _ (h z) = _
    rw [hzζ]
    exact hφ'.injOn.leftInvOn_invFunOn (hsub h0ζ)
  have hdet : 0 < pairDet (fderiv ℝ k z) := by
    have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) φ (k z) :=
      (hφ'.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hsub (hkW z hzW).1))
        ).mdifferentiableAt (by simp)
    have hev : φ ∘ k =ᶠ[𝓝 z] h :=
      eventually_of_mem (hW.mem_nhds hzW) fun w hw => (hkW w hw).2
    have hp := hpos z hzball
    rw [← hev.mfderiv_eq, mfderiv_comp z hφd hkd, mfderiv_eq_fderiv, ← (hkW z hzW).2] at hp
    exact (isPositiveFrame_map_iff (A := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) φ (k z))
      (hφ'.positive (k z) (hsub (hkW z hzW).1)) _ _).1 hp
  have hleft : ∀ᶠ x in 𝓝[<] z.1, 0 < (k (x, z.2)).1 := by
    filter_upwards [happr z.1 z.2 hz1 hz1r hz2r hfree hzs] with x ⟨a, ha, hae⟩
    show 0 < (invFunOn φ _ (h (x, z.2))).1
    rw [← hae, hφ'.injOn.leftInvOn_invFunOn (hsub ha.1)]
    exact ha.2
  have hmin' : ∀ᶠ w in 𝓝 z, (k w).1 = 0 → z.1 + C * z.2 ^ 2 ≤ w.1 + C * w.2 ^ 2 := by
    filter_upwards [hW.mem_nhds hzW, (continuous_fst.tendsto z).eventually_const_lt hz1,
      (continuous_abs.comp continuous_snd).tendsto z |>.eventually_lt_const hzy] with w hw hw₁ hw₂
    intro h0
    rcases le_or_gt w.1 x₀ with hwx | hwx
    · refine hmin w ⟨⟨hw₁.le, hwx⟩, abs_le.1 hw₂.le⟩ ?_
      rw [← (hkW w hw).2, show k w = (0, (k w).2) from Prod.ext h0 rfl]
      exact hKφ _ (hball.1 (hkW w hw).1).2.le
    · nlinarith [mul_nonneg hC0 (sq_nonneg w.2)]
  obtain ⟨τ₀, hτ₀, c, hc, hc0, hc', hcW, hcnear⟩ :=
    exists_crossingCurve hW hzW hksmooth hdet hkz hleft hmin'
  obtain ⟨τ, hτ, hcoord⟩ := exists_fingerCoordinates hτ₀ hc (by rw [hc0]; exact hz1) hc'
  -- a neighbourhood of the segment that meets the projection on the two curves alone
  set O := interior {w : ℝ × ℝ | w ∈ ball (0 : ℝ × ℝ) r ∧
    (h w ∈ L.shadowImage → w.1 = 0 ∨ ∃ t, |t| < min τ τ₀ ∧ c t = w)}
  have hseg : ∀ x ∈ Icc 0 (c 0).1, (x, (c 0).2) ∈ O := by
    rw [hc0]
    intro x hx
    have hxr : ((x, z.2) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r :=
      hball.2 ⟨by rw [abs_of_nonneg hx.1]; linarith [hx.2], hz2r⟩
    have hcont := hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hxr)
    refine mem_interior_iff_mem_nhds.2 (inter_mem (isOpen_ball.mem_nhds hxr) ?_)
    rcases hx.1.eq_or_lt with rfl | hx0
    · filter_upwards [hcont.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds (haxisK _ hz2r)), isOpen_ball.mem_nhds hxr]
        with w hwK hwb hs
      obtain h0 | ⟨ζ', hζ', he⟩ := hmeet w hwb hs
      · exact .inl h0
      · exact absurd (show h w ∈ K by rw [he]; exact hKφ ζ' hζ'.le) hwK
    rcases hx.2.eq_or_lt with rfl | hx1
    · filter_upwards [hcnear _ (lt_min hτ hτ₀), hW.mem_nhds hzW] with w hw hwW hs
      refine .inr (hw ?_)
      rw [← (hkW w hwW).2] at hs
      exact hφ'.fst_eq_zero (hsub (hkW w hwW).1) hs
    · filter_upwards [hcont.preimage_mem_nhds
        (L.isCompact_shadowImage.isClosed.isOpen_compl.mem_nhds (hfree x ⟨hx0, hx1⟩))]
        with w hw hs
      exact absurd hs hw
  set lam := (deriv c 0).2
  set a := min (1 / 4) (ε / 4)
  have ha : 0 < a := lt_min (by norm_num) (by linarith)
  obtain ⟨ε', Θ, hε', hε'le, -, hΘ, hΘinj, hΘO, hΘdet, hΘax, hΘ0, hΘ1⟩ :=
    hcoord O isOpen_interior hseg (min (τ₀ / 2) (a / (1 + lam)))
      (lt_min (by linarith) (by positivity))
  have hετ : ε' < τ₀ := (hε'le.trans (min_le_left _ _)).trans_lt (half_lt_self hτ₀)
  have hεa : ε' * (1 + lam) ≤ a :=
    (le_div_iff₀ (by positivity)).1 (hε'le.trans (min_le_right _ _))
  have hεl : ε' * lam ≤ a ∧ ε' ≤ a := by constructor <;> nlinarith [mul_pos hε' hc']
  have hΘball : ∀ w ∈ fingerBox, Θ w ∈ ball (0 : ℝ × ℝ) r := fun w hw =>
    (interior_subset (hΘO hw)).1
  have hedge : ∀ {x y : ℝ}, |y| < 1 → x ∈ Icc (0 : ℝ) 2 → ((x, y) : ℝ × ℝ) ∈ fingerBox :=
    fun hy hx => FingerStrip.mem_box hx hy
  have h01 : ∀ y : ℝ, |y| < 1 →
      h (Θ (0, y)) = ψ (0, z.2 + ε' * lam * y) ∧ |z.2 + ε' * lam * y| < 2 * r ∧
      h (Θ (1, y)) = φ (0, ζ - ε' * y) ∧ |ζ - ε' * y| < 2 * r := by
    intro y hy
    obtain ⟨e0, e1⟩ := hΘax y hy
    have hb := hball.1 (hΘball _ (hedge hy ⟨le_rfl, zero_le_two⟩))
    rw [e0, hc0] at hb
    have ht : |ε' * y| < τ₀ := by
      rw [abs_mul, abs_of_pos hε']
      nlinarith [abs_nonneg y]
    obtain ⟨hcw, hck⟩ := hcW _ ht
    have hb' := hball.1 (hkW _ hcw).1
    rw [hck] at hb'
    refine ⟨by rw [e0, hc0, haxis _ hb.2], hb.2.trans_le hr2, ?_, hb'.2.trans_le hr2⟩
    rw [e1, ← (hkW _ hcw).2, hck]
  set σA := sideSign (!leftA)
  set σB := sideSign (!leftB)
  have hlam : 0 < ε' * lam := mul_pos hε' hc'
  refine ⟨{ compA := i, compB := j, paramA := tA + σA * z.2, paramB := tB + σB * ζ,
            rateA := σA * (ε' * lam), rateB := σB * (-ε'), toFun := h ∘ Θ,
            rateA_ne := mul_ne_zero (sideSign_ne_zero _) hlam.ne',
            rateB_ne := mul_ne_zero (sideSign_ne_zero _) (neg_ne_zero.2 hε'.ne'),
            rateA_le := ?_, rateB_le := ?_, contMDiffOn := hh.comp hΘ.contMDiffOn hΘball,
            injOn := hinj.comp hΘinj hΘball, positive := ?_, left := ?_, right := ?_,
            only := ?_ }, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_sideSign, one_mul, abs_of_pos hlam]
    exact hεl.1.trans (min_le_left _ _)
  · rw [abs_mul, abs_sideSign, one_mul, abs_neg, abs_of_pos hε']
    exact hεl.2.trans (min_le_left _ _)
  · intro w hw
    have hΘd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Θ w :=
      (hΘ.contDiffAt (isOpen_fingerBox.mem_nhds hw)).contMDiffAt.mdifferentiableAt (by simp)
    have hhd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h (Θ w) :=
      (hh.contMDiffAt (isOpen_ball.mem_nhds (hΘball w hw))).mdifferentiableAt (by simp)
    rw [mfderiv_comp w hhd hΘd, mfderiv_eq_fderiv]
    exact (isPositiveFrame_map_iff (A := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h (Θ w))
      (hpos _ (hΘball w hw)) _ _).2 (hΘdet w hw)
  · intro y hy
    obtain ⟨e, hb, -⟩ := h01 y hy
    rw [comp_apply, e, ← hψ'.axis _ hb]
    exact congrArg (L.shadow i) (by ring)
  · intro y hy
    obtain ⟨-, -, e, hb⟩ := h01 y hy
    rw [comp_apply, e, ← hφ'.axis _ hb]
    exact congrArg (L.shadow j) (by ring)
  · rintro k' u ⟨wx, wy⟩ hw he
    have hy : |wy| < 1 := abs_lt.2 hw.2
    obtain ⟨e₀, b₀, e₁, b₁⟩ := h01 wy hy
    obtain ⟨-, himp⟩ := interior_subset (hΘO hw)
    rcases himp (mem_iUnion.2 ⟨k', u, he⟩) with h0 | ⟨t, ht, hct⟩
    · obtain rfl : wx = 0 := hΘ0 _ hw h0
      refine .inl ⟨rfl, ?_⟩
      have hmem : ((0 : ℝ), z.2 + ε' * lam * wy) ∈ ball (0 : ℝ × ℝ) (2 * r) := by
        simpa [Prod.norm_def, hr] using b₀
      rw [comp_apply, e₀] at he
      refine ((hψ'.only k' u _ hmem he).2).trans ⟨rfl, 0, ?_⟩
      simp only [Int.cast_zero, add_zero]
      ring
    · obtain rfl : wx = 1 := hΘ1 _ hw t (ht.trans_le (min_le_left _ _)) hct.symm
      refine .inr ⟨rfl, ?_⟩
      have hmem : ((0 : ℝ), ζ - ε' * wy) ∈ ball (0 : ℝ × ℝ) (2 * r) := by
        simpa [Prod.norm_def, hr] using b₁
      rw [comp_apply, e₁] at he
      refine ((hφ'.only k' u _ hmem he).2).trans ⟨rfl, 0, ?_⟩
      simp only [Int.cast_zero, add_zero]
      ring
  · show 0 < σA * (ε' * lam) ↔ _
    rw [mul_pos_iff_of_pos_right hlam]
    cases leftA <;> simp [σA, sideSign]
  · show 0 < σB * (-ε') ↔ _
    cases leftB <;> simp [σB, sideSign, hε', hε'.le]
  · show |tA + σA * z.2 - tA| + |σA * (ε' * lam)| < ε
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_sideSign, one_mul, one_mul, abs_of_pos hlam]
    linarith [hεl.1, min_le_right (1 / 4 : ℝ) (ε / 4)]
  · show |tB + σB * ζ - tB| + |σB * (-ε')| < ε
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_sideSign, one_mul, one_mul, abs_neg,
      abs_of_pos hε']
    linarith [hεl.2, min_le_right (1 / 4 : ℝ) (ε / 4)]

end Canon.SurfaceLink
