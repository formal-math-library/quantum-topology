import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CapBoundary
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CapWeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The capped surface as a collapse of the old one

The disc hung in over a boundary disc is homeomorphic to that disc by the projection. Pushing the
band up and wrapping its lower part round the hanging disc maps the old surface onto the capped
one, collapsing exactly the boundary circle to a point; so the capped surface is smaller.

## Main results

* `CapData.exists_disc`: the hanging disc.
* `CapData.exists_collapse`: the collapse.
* `IsLabelledSurface.exists_lt_of_boundaryDisc`: capping gives a smaller labelled surface.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

namespace CapData

variable {S : Set M} {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
  {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}
  (d : CapData S g c ρ τ)

/-- The capped surface meets the boundary where the old one does, less the rim. -/
theorem capped_inter_boundary :
    d.capped ∩ manifoldBoundary 3 M = (S ∩ manifoldBoundary 3 M) \ discRim g := by
  ext x
  by_cases hx : x ∈ manifoldBoundary 3 M
  swap
  · exact iff_of_false (fun h => hx h.2) fun h => hx h.1.2
  have h := d.mem_capped_iff (⟨x, hx⟩, ⟨0, by simp⟩)
  rw [d.isSurfaceCollar.apply_zero] at h
  have h0 : (0 : ℝ) ≤ d.depth / 2 := by linarith [d.depth_pos]
  simp only [mem_inter_iff, Set.mem_sdiff, hx, and_true, h, d.isBoundaryDisc.rim_eq]
  constructor
  · rintro (⟨hS, hn⟩ | ⟨⟨hE, -⟩, he⟩)
    · exact ⟨hS, fun h' => hn ⟨h'.1, h0⟩⟩
    · exact absurd he (d.level_lt x hE).ne
  · rintro ⟨hS, hn⟩
    exact .inl ⟨hS, fun h' => hn ⟨h'.1, hS⟩⟩

/-- The disc hung in over the disc in the boundary, parametrised through the projection. -/
theorem exists_disc [T2Space M] [CompactSpace M] :
    ∃ D : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsEmbedding D ∧
      range D = d.capped ∩ collarBox g c (d.depth / 2) ∧
      (∀ p, ρ (D p) = g p) ∧
      ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖p.1‖ = 1 → τ (D p) = d.depth / 2 := by
  have h0 : (0 : ℝ) < d.depth / 2 := half_pos d.depth_pos
  have h1 : d.depth / 2 < 1 := by linarith [d.depth_lt, d.depth_pos]
  have hanti : StrictAntiOn d.height (Icc 0 (d.depth / 2)) := strictAntiOn_of_deriv_neg
    (convex_Icc _ _) d.smooth_height.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact d.deriv_height_neg t ht.2
  set cap := d.capped ∩ collarBox g c (d.depth / 2)
  have hcap : ∀ z, z ∈ cap ↔ ∃ p, c p = z ∧ (p.1 : M) ∈ range g ∧ (p.2 : ℝ) ≤ d.depth / 2 ∧
      d.level p.1 = d.height p.2 := fun z => by
    constructor
    · rintro ⟨hz, p, ⟨hpE, hpt⟩, rfl⟩
      rcases (d.mem_capped_iff p).1 hz with ⟨-, hn⟩ | ⟨-, h⟩
      · exact absurd ⟨hpE, hpt⟩ hn
      · exact ⟨p, rfl, hpE, hpt, h⟩
    · rintro ⟨p, rfl, hpE, hpt, h⟩
      exact ⟨(d.mem_capped_iff p).2 (.inr ⟨⟨hpE, hpt⟩, h⟩), (d.mem_box_iff p).2 ⟨hpE, hpt⟩⟩
  have : CompactSpace cap := isCompact_iff_compactSpace.1
    (d.isClosed_capped.inter (d.isClosed_box h1)).isCompact
  let e := d.isBoundaryDisc.isEmbedding.toHomeomorph
  have hρ : ∀ z : cap, ρ z ∈ range g := fun z => by
    obtain ⟨p, hp, hpE, -⟩ := (hcap z).1 z.2
    rw [← hp, d.isSurfaceCollar.proj_apply]
    exact hpE
  let φ : cap → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => e.symm ⟨ρ z, hρ z⟩
  have hφc : Continuous φ := e.symm.continuous.comp (Continuous.subtype_mk
    (d.isSurfaceCollar.smooth_proj.continuousOn.comp_continuous continuous_subtype_val fun z => by
      obtain ⟨p, hp, -⟩ := (hcap z).1 z.2
      exact ⟨p, hp⟩) _)
  have hgφ : ∀ z : cap, g (φ z) = ρ z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨ρ z, hρ z⟩)
  have hinj : Function.Injective φ := fun z w h => by
    obtain ⟨⟨a, t⟩, hp, hpE, hpt, hl⟩ := (hcap z).1 z.2
    obtain ⟨⟨b, s⟩, hq, hqE, hqt, hl'⟩ := (hcap w).1 w.2
    have hab : a = b := Subtype.ext (by
      have h' := congrArg g h
      rwa [hgφ, hgφ, ← hp, ← hq, d.isSurfaceCollar.proj_apply,
        d.isSurfaceCollar.proj_apply] at h')
    subst hab
    have hts : t = s := Subtype.ext (hanti.injOn ⟨t.2.1, hpt⟩ ⟨s.2.1, hqt⟩ (hl.symm.trans hl'))
    subst hts
    exact Subtype.ext (hp.symm.trans hq)
  have hsurj : Function.Surjective φ := fun x => by
    have hx := d.isBoundaryDisc.range_subset (mem_range_self x)
    have hl : d.level (g x) ∈ Icc (d.height (d.depth / 2)) (d.height 0) := by
      refine ⟨?_, (d.level_lt _ (mem_range_self x)).le⟩
      rw [d.height_eq_zero _ le_rfl]
      by_cases hS : g x ∈ S
      · exact (d.level_eq_zero (a := ⟨g x, hx⟩)
          (d.mem_rim_of_mem ⟨g x, hx⟩ (mem_range_self x) hS)).ge
      · exact (d.level_pos _ (mem_range_self x) hS).le
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' h0.le
      d.smooth_height.continuous.continuousOn hl
    let p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 := (⟨g x, hx⟩, ⟨t, ht.1, ht.2.trans_lt h1⟩)
    let z : cap := ⟨c p, (hcap _).2 ⟨p, rfl, mem_range_self x, ht.2, hte.symm⟩⟩
    refine ⟨z, d.isBoundaryDisc.isEmbedding.injective ?_⟩
    rw [hgφ]
    exact d.isSurfaceCollar.proj_apply p
  let H : cap ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  refine ⟨fun x => (H.symm x).1, IsEmbedding.subtypeVal.comp H.symm.isEmbedding, ?_,
    fun x => ?_, fun x hx => ?_⟩
  · rw [show (fun x => (H.symm x).1) = Subtype.val ∘ H.symm from rfl, range_comp,
      H.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  · rw [← hgφ (H.symm x)]
    exact congrArg g (H.apply_symm_apply x)
  · obtain ⟨p, hp, hpE, hpt, hl⟩ := (hcap _).1 (H.symm x).2
    show τ (H.symm x).1 = _
    rw [← hp, d.isSurfaceCollar.height_apply]
    have hpx : (p.1 : M) = g x := by
      have h := hgφ (H.symm x)
      rw [← hp, d.isSurfaceCollar.proj_apply] at h
      exact h.symm.trans (congrArg g (H.apply_symm_apply x))
    have hr : (p.1 : M) ∈ discRim g := hpx ▸ ⟨x, hx, rfl⟩
    rw [d.level_eq_zero hr] at hl
    refine le_antisymm hpt (not_lt.1 fun h => ?_)
    exact (d.height_pos _ h).ne hl

/-- Pushing the band up and wrapping its lower part round the hanging disc maps the surface onto
the capped one, collapsing exactly the rim to a point off the boundary. -/
theorem exists_collapse [T2Space M] [CompactSpace M] :
    ∃ (h : C(S, d.capped)) (q : d.capped), (q : M) ∉ manifoldBoundary 3 M ∧
      h '' {x | (x : M) ∈ discRim g} ⊆ {q} ∧
      (∀ x y, h x = h y → x = y ∨ (x : M) ∈ discRim g ∧ (y : M) ∈ discRim g) ∧
      Function.Surjective h := by
  classical
  obtain ⟨D, hD, hDr, hρD, hτD⟩ := d.exists_disc
  have hsc := d.isSurfaceCollar
  have hδ := d.depth_pos
  have hδ1 := d.depth_lt
  set a₁ : ℝ := d.depth / 4 with ha₁
  set a₂ : ℝ := d.depth / 2 with ha₂
  set a₃ : ℝ := 3 * d.depth / 4 with ha₃
  let e := d.isBoundaryDisc.isEmbedding.toHomeomorph
  let B : Set M := S ∩ collarBox g c a₃
  -- coordinates on the band
  have hB : ∀ z ∈ B, z ∈ range c ∧ ρ z ∈ discRim g ∧ ρ z ∈ manifoldBoundary 3 M ∧ 0 ≤ τ z ∧
      τ z ≤ a₃ := by
    rintro _ ⟨hS, p, ⟨hpE, hpt⟩, rfl⟩
    rw [hsc.proj_apply, hsc.height_apply]
    exact ⟨mem_range_self p, d.mem_rim_of_mem _ hpE ((hsc.mem_iff p).1 hS), p.1.2, p.2.2.1, hpt⟩
  have hBe : ∀ z ∈ B, ρ z ∈ range g := fun z hz =>
    (d.isBoundaryDisc.rim_eq ▸ (hB z hz).2.1 : ρ z ∈ range g ∩ S).1
  let dir : B → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => e.symm ⟨ρ z, hBe z z.2⟩
  have hdirg : ∀ z : B, g (dir z) = ρ z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨ρ z, hBe z z.2⟩)
  have hdir1 : ∀ z : B, ‖(dir z).1‖ = 1 := fun z => by
    rw [← d.isBoundaryDisc.apply_mem_iff, hdirg]
    exact (d.isBoundaryDisc.rim_eq ▸ (hB z z.2).2.1 : ρ z ∈ range g ∩ S).2
  have hval : Continuous fun z : B => (z : M) := continuous_subtype_val
  have hρc : Continuous fun z : B => ρ z :=
    hsc.smooth_proj.continuousOn.comp_continuous hval fun z => (hB z z.2).1
  have hτc : Continuous fun z : B => τ z :=
    hsc.smooth_height.continuousOn.comp_continuous hval fun z => (hB z z.2).1
  have hdirc : Continuous dir := e.symm.continuous.comp (hρc.subtype_mk _)
  -- the radius on the lower part of the band and the new height on the upper part
  let rad : B → ℝ := fun z => min 1 (τ z / a₁)
  have hrad : ∀ z : B, 0 ≤ rad z ∧ rad z ≤ 1 := fun z =>
    ⟨le_min zero_le_one (div_nonneg (hB z z.2).2.2.2.1 (by linarith)), min_le_left _ _⟩
  let up : B → ℝ := fun z => max a₂ (a₂ + (τ z - a₁) / 2)
  have hup : ∀ z : B, up z ∈ Ico (0 : ℝ) 1 := fun z =>
    ⟨le_trans (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith [(hB z z.2).2.2.2.2])⟩
  let pt : B → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => ⟨rad z • (dir z).1,
    mem_closedBall_zero_iff.2 (by
      rw [norm_smul, hdir1, mul_one, Real.norm_eq_abs, abs_of_nonneg (hrad z).1]
      exact (hrad z).2)⟩
  let low : B → M := fun z => D (pt z)
  let high : B → M := fun z => c (⟨ρ z, (hB z z.2).2.2.1⟩, ⟨up z, hup z⟩)
  have hlowc : Continuous low := hD.continuous.comp (Continuous.subtype_mk
    ((continuous_const.min (hτc.div_const _)).smul (continuous_subtype_val.comp hdirc)) _)
  have hhighc : Continuous high := hsc.isOpenEmbedding.continuous.comp
    ((hρc.subtype_mk _).prodMk (Continuous.subtype_mk
      (continuous_const.max (continuous_const.add ((hτc.sub continuous_const).div_const 2))) _))
  have hmatch : ∀ z : B, τ z = a₁ → low z = high z := fun z hz => by
    have hr : rad z = 1 := by simp [rad, hz, ne_of_gt (show (0 : ℝ) < a₁ by linarith)]
    have hp : pt z = dir z := Subtype.ext (by simp [pt, hr])
    have hu : up z = a₂ := by simp [up, hz]
    obtain ⟨q, ⟨-, -⟩, hq⟩ := ((hDr.subset (mem_range_self (pt z))).2 :
      low z ∈ collarBox g c a₂)
    refine hq.symm.trans (congrArg c (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · show (q.1 : M) = ρ z
      rw [← hsc.proj_apply q, hq, hρD, hp, hdirg]
    · show (q.2 : ℝ) = up z
      rw [← hsc.height_apply q, hq, hu, hτD _ (by rw [hp, hdir1])]
  let mid : B → M := fun z => if τ z ≤ a₁ then low z else high z
  have hmidc : Continuous mid := hlowc.if_le hhighc hτc continuous_const fun z hz => hmatch z hz
  have hupv : ∀ z : B, a₁ < τ z → up z = a₂ + (τ z - a₁) / 2 := fun z hz =>
    max_eq_right (by linarith)
  have hlowv : ∀ z : B, τ z ≤ a₁ → rad z = τ z / a₁ := fun z hz =>
    min_eq_right ((div_le_one (by linarith)).2 hz)
  have hhigh_not : ∀ z : B, a₁ < τ z → high z ∉ collarBox g c a₂ := fun z hz hb => by
    have h := ((d.mem_box_iff _).1 hb).2
    rw [show ((⟨up z, hup z⟩ : Ico (0 : ℝ) 1) : ℝ) = up z from rfl, hupv z hz] at h
    linarith
  have hmidS : ∀ z : B, mid z ∈ d.capped := fun z => by
    simp only [mid]
    split_ifs with hz
    · exact (hDr.subset (mem_range_self _)).1
    · refine .inl ⟨(hsc.mem_iff _).2 ?_, hhigh_not z (not_le.1 hz)⟩
      exact (d.isBoundaryDisc.rim_eq ▸ (hB z z.2).2.1 : ρ z ∈ range g ∩ S).2
  have hmid3 : ∀ z : B, mid z ∈ collarBox g c a₃ := fun z => by
    simp only [mid]
    split_ifs with hz
    · obtain ⟨q, hq, hqz⟩ := (hDr.subset (mem_range_self (pt z))).2
      exact ⟨q, ⟨hq.1, by linarith [hq.2]⟩, hqz⟩
    · refine (d.mem_box_iff _).2 ⟨hBe z z.2, ?_⟩
      show up z ≤ a₃
      rw [hupv z (not_le.1 hz)]
      linarith [(hB z z.2).2.2.2.2]
  -- the whole map
  let f : S → M := fun x => if hx : (x : M) ∈ collarBox g c a₃ then mid ⟨x, x.2, hx⟩ else x
  have hfS : ∀ x, f x ∈ d.capped := fun x => by
    simp only [f]
    split_ifs with hx
    · exact hmidS _
    · refine .inl ⟨x.2, fun h => hx ?_⟩
      obtain ⟨p, hp, hpx⟩ := h
      exact ⟨p, ⟨hp.1, by linarith [hp.2]⟩, hpx⟩
  have hbox3 : IsClosed (collarBox g c a₃) := d.isClosed_box (by linarith)
  set O : Set M := c '' {p | (p.1 : M) ∈ d.rimNhd ∧ (p.2 : ℝ) < a₃}
  have hO : IsOpen O := hsc.isOpenEmbedding.isOpenMap _
    ((d.isOpen_rimNhd.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hfc : Continuous f := by
    set P₁ : Set S := Subtype.val ⁻¹' collarBox g c a₃
    set P₂ : Set S := Subtype.val ⁻¹' Oᶜ
    have hcov : P₁ ∪ P₂ = univ := by
      refine eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun hx => ?_
      obtain ⟨p, ⟨hpV, hpt⟩, hpx⟩ := not_not.1 hx
      have haS := (hsc.mem_iff p).1 (hpx ▸ x.2)
      have hr := (d.mem_side _ (d.rimNhd_subset _ hpV)).1 haS
      exact ⟨p, ⟨(d.isBoundaryDisc.rim_eq ▸ hr : (p.1 : M) ∈ range g ∩ S).1, hpt.le⟩, hpx⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hbox3.preimage continuous_subtype_val)
      (hO.isClosed_compl.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hmidc.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
        fun x : P₁ => ⟨x.1.2, x.2⟩)).congr fun x => ?_
      simp [f, Set.domRestrict, show ((x.1 : S) : M) ∈ collarBox g c a₃ from x.2]
    · refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
      by_cases hx1 : (x : M) ∈ collarBox g c a₃
      · simp only [f, dif_pos hx1]
        obtain ⟨p, ⟨hpE, hpt⟩, hpx⟩ := id hx1
        have hr := d.mem_rim_of_mem _ hpE ((hsc.mem_iff p).1 (hpx ▸ x.2))
        have ht : (p.2 : ℝ) = a₃ := le_antisymm hpt
          (not_lt.1 fun h => hx ⟨p, ⟨d.rim_subset hr, h⟩, hpx⟩)
        have hτ : τ x = a₃ := by rw [← hpx, hsc.height_apply, ht]
        simp only [mid, if_neg (show ¬ τ x ≤ a₁ by rw [hτ]; linarith)]
        refine Eq.trans ?_ hpx
        refine congrArg c (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · show ρ x = (p.1 : M)
          rw [← hpx, hsc.proj_apply]
        · show up ⟨x, x.2, hx1⟩ = (p.2 : ℝ)
          rw [hupv _ (show a₁ < τ x by rw [hτ]; linarith), ht]
          show a₂ + (τ x - a₁) / 2 = a₃
          rw [hτ]
          linarith
      · simp only [f, dif_neg hx1]
  have hradC : ∀ z : B, rad z = 0 → (z : M) ∈ discRim g := fun z hz => by
    obtain ⟨hzS, p, ⟨hpE, hpt⟩, hpz⟩ := z.2
    have hτ0 : τ z = 0 := by
      rcases min_choice (1 : ℝ) (τ z / a₁) with h | h
      · exact absurd (h.symm.trans hz) one_ne_zero
      · exact (div_eq_zero_iff.1 (h.symm.trans hz)).resolve_right (by linarith)
    have hp0 : (p.2 : ℝ) = 0 := by rw [← hpz, hsc.height_apply] at hτ0; exact hτ0
    rw [← hpz, show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext hp0), hsc.apply_zero]
    exact d.mem_rim_of_mem _ hpE ((hsc.mem_iff p).1 (hpz ▸ hzS))
  have hBext : ∀ z w : B, ρ z = ρ w → τ z = τ w → z = w := fun z w hρ hτ => by
    obtain ⟨-, p, -, hp⟩ := z.2
    obtain ⟨-, p', -, hp'⟩ := w.2
    refine Subtype.ext (hp.symm.trans ((congrArg c ?_).trans hp'))
    rw [← hp, ← hp', hsc.proj_apply, hsc.proj_apply] at hρ
    rw [← hp, ← hp', hsc.height_apply, hsc.height_apply] at hτ
    exact Prod.ext (Subtype.ext hρ) (Subtype.ext hτ)
  have hmidinj : ∀ z w : B, mid z = mid w → z = w ∨ (z : M) ∈ discRim g ∧ (w : M) ∈ discRim g := by
    intro z w h
    simp only [mid] at h
    split_ifs at h with hz hw hw
    · have hpt := hD.injective h
      have hsc' : rad z • (dir z).1 = rad w • (dir w).1 := congrArg Subtype.val hpt
      have hrr : rad z = rad w := by
        simpa [norm_smul, hdir1, abs_of_nonneg (hrad z).1, abs_of_nonneg (hrad w).1] using
          congrArg norm hsc'
      by_cases h0 : rad z = 0
      · exact .inr ⟨hradC z h0, hradC w (hrr ▸ h0)⟩
      · have hd : dir z = dir w :=
          Subtype.ext (smul_right_injective _ h0 (show rad z • (dir z).1 = rad z • (dir w).1 by
            rw [hsc', hrr]))
        refine .inl (hBext z w ?_ ?_)
        · rw [← hdirg, ← hdirg, hd]
        · rw [hlowv z hz, hlowv w hw] at hrr
          field_simp [show a₁ ≠ 0 by linarith] at hrr
          linarith
    · exact absurd (h ▸ (hDr.subset (mem_range_self (pt z))).2) (hhigh_not w (not_le.1 hw))
    · exact absurd (h.symm ▸ (hDr.subset (mem_range_self (pt w))).2) (hhigh_not z (not_le.1 hz))
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hsc.isOpenEmbedding.injective h)
      refine .inl (hBext z w (congrArg Subtype.val h1) ?_)
      have h3 : up z = up w := congrArg Subtype.val h2
      rw [hupv z (not_le.1 hz), hupv w (not_le.1 hw)] at h3
      linarith
  let h : C(S, d.capped) := ⟨fun x => ⟨f x, hfS x⟩, hfc.subtype_mk _⟩
  have hrimf : ∀ x : S, (x : M) ∈ discRim g → f x = D ⟨0, by simp⟩ := fun x hx => by
    have hb := d.isBoundaryDisc.range_subset
      (d.isBoundaryDisc.rim_eq ▸ hx : (x : M) ∈ range g ∩ S).1
    have hx3 : (x : M) ∈ collarBox g c a₃ := ⟨(⟨x, hb⟩, ⟨0, by simp⟩),
      ⟨(d.isBoundaryDisc.rim_eq ▸ hx : (x : M) ∈ range g ∩ S).1, by linarith⟩, hsc.apply_zero _⟩
    have hτ : τ x = 0 := by
      have := hsc.height_apply (⟨x, hb⟩, ⟨0, by simp⟩)
      rwa [hsc.apply_zero] at this
    simp only [f, dif_pos hx3, mid, if_pos (show τ x ≤ a₁ by rw [hτ]; linarith)]
    refine congrArg D (Subtype.ext ?_)
    show rad _ • _ = (0 : EuclideanSpace ℝ (Fin 2))
    rw [hlowv _ (show τ x ≤ a₁ by rw [hτ]; linarith), show τ ((⟨x, x.2, hx3⟩ : B) : M) = 0 from hτ,
      zero_div, zero_smul]
  refine ⟨h, ⟨_, (hDr.subset (mem_range_self ⟨0, by simp⟩)).1⟩, fun hb => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hS', q, ⟨hqE, hqt⟩, hq⟩ := hDr.subset
      (mem_range_self (⟨0, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    have h0 : (q.2 : ℝ) = 0 := hsc.eq_zero_of_mem_boundary (by rw [hq]; exact hb)
    rcases (d.mem_capped_iff q).1 (hq ▸ hS') with ⟨-, hn⟩ | ⟨-, hl⟩
    · exact hn ⟨hqE, hqt⟩
    · rw [h0] at hl
      exact (d.level_lt _ hqE).ne hl
  · rintro _ ⟨x, hx, rfl⟩
    exact Subtype.ext (hrimf x hx)
  · intro x y hxy
    have hf : f x = f y := congrArg Subtype.val hxy
    by_cases hx : (x : M) ∈ collarBox g c a₃ <;> by_cases hy : (y : M) ∈ collarBox g c a₃
    · simp only [f, dif_pos hx, dif_pos hy] at hf
      exact (hmidinj _ _ hf).imp (fun h => Subtype.ext (congrArg (fun z : B => (z : M)) h)) id
    · simp only [f, dif_pos hx, dif_neg hy] at hf
      exact absurd (hf ▸ hmid3 _) hy
    · simp only [f, dif_neg hx, dif_pos hy] at hf
      exact absurd (hf.symm ▸ hmid3 _) hx
    · simp only [f, dif_neg hx, dif_neg hy] at hf
      exact .inl (Subtype.ext hf)
  · rintro ⟨y, hy⟩
    suffices ∃ x : S, f x = y from this.imp fun x hx => Subtype.ext hx
    by_cases hy2 : y ∈ collarBox g c a₂
    · obtain ⟨x, rfl⟩ : y ∈ range D := hDr.symm.subset ⟨hy, hy2⟩
      obtain ⟨u, hu, hxu⟩ : ∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖u.1‖ = 1 ∧ ‖x.1‖ • u.1 = x.1 := by
        rcases eq_or_ne x.1 0 with h0 | h0
        · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp, by simp [h0]⟩
        · exact ⟨⟨‖x.1‖⁻¹ • x.1, by simp [norm_smul, h0]⟩, by simp [norm_smul, h0],
            by simp [smul_smul, h0]⟩
      have hx1 := mem_closedBall_zero_iff.1 x.2
      have hs : ‖x.1‖ * a₁ ∈ Ico (0 : ℝ) 1 :=
        ⟨mul_nonneg (norm_nonneg _) (by linarith), by nlinarith⟩
      let p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 :=
        (⟨g u, d.isBoundaryDisc.range_subset (mem_range_self u)⟩, ⟨_, hs⟩)
      have hpS : c p ∈ S := (hsc.mem_iff p).2 ((d.isBoundaryDisc.apply_mem_iff u).2 hu)
      have hp3 : c p ∈ collarBox g c a₃ := (d.mem_box_iff p).2
        ⟨mem_range_self u, show ‖x.1‖ * a₁ ≤ a₃ by nlinarith⟩
      refine ⟨⟨c p, hpS⟩, ?_⟩
      have hτ : τ (c p) = ‖x.1‖ * a₁ := hsc.height_apply p
      have hle : τ (c p) ≤ a₁ := by rw [hτ]; nlinarith
      simp only [f, dif_pos hp3, mid, if_pos hle]
      refine congrArg D (Subtype.ext ?_)
      show rad _ • (dir _).1 = x.1
      rw [hlowv ⟨c p, hpS, hp3⟩ hle, show τ ((⟨c p, hpS, hp3⟩ : B) : M) = _ from hτ,
        mul_div_assoc, div_self (by linarith), mul_one]
      have hd : dir ⟨c p, hpS, hp3⟩ = u := d.isBoundaryDisc.isEmbedding.injective
        ((hdirg _).trans (hsc.proj_apply p))
      rw [hd, hxu]
    · have hyS : y ∈ S := hy.elim And.left fun h => absurd h.1 hy2
      by_cases hy3 : y ∈ collarBox g c a₃
      · obtain ⟨p, ⟨hpE, hpt⟩, rfl⟩ := hy3
        have hp2 : a₂ < (p.2 : ℝ) := lt_of_not_ge fun h => hy2 ((d.mem_box_iff p).2 ⟨hpE, h⟩)
        have ht : a₁ + 2 * ((p.2 : ℝ) - a₂) ∈ Ico (0 : ℝ) 1 :=
          ⟨by linarith, by linarith⟩
        let p' : manifoldBoundary 3 M × Ico (0 : ℝ) 1 := (p.1, ⟨_, ht⟩)
        have hpS : c p' ∈ S := (hsc.mem_iff p').2 ((hsc.mem_iff p).1 hyS)
        have hp3 : c p' ∈ collarBox g c a₃ := (d.mem_box_iff p').2
          ⟨hpE, show a₁ + 2 * ((p.2 : ℝ) - a₂) ≤ a₃ by linarith⟩
        refine ⟨⟨c p', hpS⟩, ?_⟩
        have hτ : τ (c p') = a₁ + 2 * ((p.2 : ℝ) - a₂) := hsc.height_apply p'
        have hlt : a₁ < τ (c p') := by rw [hτ]; linarith
        simp only [f, dif_pos hp3, mid, if_neg (not_le.2 hlt)]
        refine congrArg c (Prod.ext (Subtype.ext (hsc.proj_apply p')) (Subtype.ext ?_))
        show up ⟨c p', hpS, hp3⟩ = (p.2 : ℝ)
        rw [hupv _ hlt, show τ ((⟨c p', hpS, hp3⟩ : B) : M) = _ from hτ]
        ring
      · exact ⟨⟨y, hyS⟩, dif_neg hy3⟩

end CapData

/-- A disc in the boundary that meets a labelled surface in its rim gives a smaller labelled
surface, whose trace on the boundary is the old one less the rim. -/
theorem IsLabelledSurface.exists_lt_of_boundaryDisc [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    [CompactSpace M] {S : Set M} {x₀ : M} {V E : Type*} {actV : FundamentalGroup M x₀ → V → V}
    {actE : FundamentalGroup M x₀ → E → E} (hL : IsLabelledSurface actV actE S)
    {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hg : IsBoundaryDisc S g)
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}
    (hc : IsSurfaceCollar S c ρ τ) :
    ∃ S', IsLabelledSurface actV actE S' ∧
      S' ∩ manifoldBoundary 3 M = (S ∩ manifoldBoundary 3 M) \ discRim g ∧
      surfaceMeasure S' < surfaceMeasure S := by
  obtain ⟨hS, ⟨Lc⟩, ⟨Ls⟩⟩ := hL
  obtain ⟨d⟩ := hg.nonempty_capData hS hc
  obtain ⟨h, q, hq, hC, hinj, hsurj⟩ := d.exists_collapse
  refine ⟨d.capped, ⟨d.isSmoothTwoSidedSurface, d.nonempty_labelling_compl Lc,
    d.nonempty_labelling Ls⟩, d.capped_inter_boundary, ?_⟩
  refine surfaceMeasure_lt_of_collapse hS d.isSmoothTwoSidedSurface h
    (IsPathConnected.isConnected ?_)
    (fun x hx => hg.range_subset (hg.rim_eq ▸ hx : (x : M) ∈ range g ∩ S).1) hq hC hinj hsurj
  refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.2 ?_
  show IsPathConnected (Subtype.val '' (Subtype.val ⁻¹' discRim g))
  rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right fun z hz =>
    (hg.rim_eq ▸ hz : z ∈ range g ∩ S).2]
  exact hg.isPathConnected_rim

end Canon

end
