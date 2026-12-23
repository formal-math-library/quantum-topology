import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.FlipCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.NormalChart

/-!
# Pushing across a region with rims on the edge

A pinch with a filling in a side, with circles of the rim on the edge or inside, is removed by an
isotopy relative to the edge. At a circle on the edge the moved set leaves the edge on the other
side of `S`: it is continued outside the side by the reflected germ, and with the bands sheared in
the tube the two sets cross again, the edge being the diagonal.

## Main results

* `Canon.hasPlaneCharts_image_sdiff`
* `Canon.Crossing.Pinch.IsFilling.exists_push_edge`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}

omit [T2Space X] in
/-- A surface less a closed set, moved by a homeomorphism that keeps an open set, has plane charts
in it. -/
theorem hasPlaneCharts_image_sdiff (hT : HasPlaneCharts ↥(T ∩ O)) {Z : Set X} (hZ : IsClosed Z)
    (ψ : X ≃ₜ X) (hψ : ∀ x, ψ x ∈ O ↔ x ∈ O) : HasPlaneCharts ↥(ψ '' (T \ Z) ∩ O) := by
  have hmem : ∀ y : ↥(ψ '' (T \ Z) ∩ O), ψ.symm y ∈ (T ∩ O) \ Z := fun y => by
    obtain ⟨z, hz, e⟩ := y.2.1
    have hzO : z ∈ O := (hψ z).1 (e.symm ▸ y.2.2)
    rw [← e, ψ.symm_apply_apply]
    exact ⟨⟨hz.1, hzO⟩, hz.2⟩
  let i : ↥(ψ '' (T \ Z) ∩ O) → ↥(T ∩ O) := fun y => ⟨ψ.symm y, (hmem y).1⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨(ψ.symm.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩
    rw [show range i = Subtype.val ⁻¹' Zᶜ from subset_antisymm
      (range_subset_iff.2 fun y => (hmem y).2) fun z hz =>
        ⟨⟨ψ z.1, ⟨z.1, ⟨z.2.1, hz⟩, rfl⟩, (hψ z.1).2 z.2.2⟩,
          Subtype.ext (ψ.symm_apply_apply z.1)⟩]
    exact hZ.isOpen_compl.preimage continuous_subtype_val
  exact hT.of_isOpenEmbedding hi

namespace Crossing.Pinch

variable {P : C.Pinch} {f : (S ∩ O : Set X) × ℝ → X}

omit [T2Space X] in
/-- At the circles of the rim on the edge both positive half bands are inside the side. -/
theorem IsFilling.signs_eq_one (hf : P.IsFilling f) {h : X → ℝ}
    (hside : ∀ x ∈ f '' P.region, 0 ≤ h x)
    (hedge : ∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : X) = x) (hC : C.IsEdgeAdapted h) {p}
    (hp : p ∈ P.rim) (hp0 : h p = 0) :
    ∀ a b, (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ (a : ℝ) + b) ∧
      (h (C.tube (p, a, b)) = 0 ↔ (a : ℝ) + b = 0) := by
  have hw := P.width_pos
  obtain ⟨sl, sr, hsl, hsr, hst⟩ := hC.exists_signs p hp0
  set b₀ : Ioo (-1 : ℝ) 1 := halfClamp (P.width / 2)
  have hb₀ : (b₀ : ℝ) = P.width / 2 :=
    halfClamp_of_abs_le (by rw [abs_of_pos (half_pos hw)]; linarith [P.width_le])
  have hy : C.crossLeft (p, b₀) ∈ P.part :=
    (P.mem_part_iff p hp _ (by rw [hb₀, abs_of_pos (half_pos hw)]; linarith)).2 (by
      rw [hb₀]; linarith)
  have hd := (P.depth_nonneg_iff _).2 hy
  have hne : ∀ a b, C.tube (p, a, b) ∈ f '' P.region → ((a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0) →
      0 ≤ sl * a + sr * b ∧ sl * a + sr * b ≠ 0 := fun a b hW hab => by
    refine ⟨(hst a b).1.1 (hside _ hW), fun h0 => ?_⟩
    obtain ⟨p', -, hp'⟩ := hedge _ hW ((hst a b).2.2 h0)
    rw [← C.tube_zero p'] at hp'
    obtain ⟨-, ha, hb⟩ : p' = p ∧ (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = a ∧
        (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = b := by
      simpa [Prod.ext_iff] using C.isOpenEmbedding_tube.injective hp'
    subst ha hb
    simp at hab
  have hl := hne ⟨0, by simp⟩ b₀
    ⟨(C.crossLeft (p, b₀), 0), ⟨le_rfl, hd⟩, hf.apply_zero _ hy⟩ (.inr (by rw [hb₀]; linarith))
  have hr := hne b₀ ⟨0, by simp⟩
    ⟨(C.crossLeft (p, b₀), P.depth (C.crossLeft (p, b₀))), ⟨hd, le_rfl⟩,
      (hf.apply_depth _ hy).trans (congrArg Subtype.val (P.pair_crossLeft p hp b₀ (by
        rw [hb₀, abs_of_pos (half_pos hw)]; linarith)))⟩ (.inl (by rw [hb₀]; linarith))
  simp only [hb₀, mul_zero, zero_add, add_zero] at hl hr
  obtain rfl : sl = 1 := hsl.resolve_right fun hs => by subst hs; linarith [hr.1]
  obtain rfl : sr = 1 := hsr.resolve_right fun hs => by subst hs; linarith [hl.1]
  simpa using hst

/-- The height to which a point is pushed at a rim circle on the edge: the opposite of the depth
near the circle, a fixed negative height inside and the depth far outside. -/
private def flipHeight (δ d : ℝ) : ℝ := max (min d (-δ)) (min (-d) (3 * d + δ))

private theorem flipHeight_of_le {δ d : ℝ} (hδ : 0 < δ) (hd : d ≤ -δ) : flipHeight δ d = d := by
  rw [flipHeight, min_eq_left hd, min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem flipHeight_of_ge {δ d : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) : flipHeight δ d = -δ := by
  rw [flipHeight, min_eq_right (by linarith), min_eq_left (by linarith),
    max_eq_left (by linarith)]

private theorem flipHeight_eq_neg {δ d : ℝ} (hd : d ∈ Icc (-(δ / 4)) δ) :
    flipHeight δ d = -d := by
  obtain ⟨h1, h2⟩ := hd
  rw [flipHeight, min_eq_left (show -d ≤ 3 * d + δ by linarith), max_eq_right]
  exact (min_le_right _ _).trans (by linarith)

private theorem flipHeight_bounds {δ d : ℝ} (hδ : 0 < δ) :
    min d (-δ) ≤ flipHeight δ d ∧ (-δ < d → flipHeight δ d ≤ δ) ∧
      (0 < d → flipHeight δ d < 0) := by
  refine ⟨le_max_left _ _, fun h => ?_, fun h => ?_⟩
  · exact max_le ((min_le_right _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
  · exact max_lt ((min_le_right _ _).trans_lt (by linarith))
      ((min_le_left _ _).trans_lt (by linarith))

/-- A pinch with a filling in the side, meeting the edge only in the rim, is removed by an isotopy
relative to the edge supported near the filled region: inside the side `S` meets the image of `T`
exactly where it met `T` outside the region, and with the image continued past the edge they cross
again, adapted to the edge. -/
theorem IsFilling.exists_push_edge (hf : P.IsFilling f) (hY : HasPlaneCharts (S ∩ O : Set X))
    (hYT : HasPlaneCharts (T ∩ O : Set X)) (hOo : IsOpen O) (hO : HasSpaceChartsOn O) {h : X → ℝ}
    (hh : Continuous h) (hC : C.IsEdgeAdapted h) (hside : ∀ x ∈ f '' P.region, 0 ≤ h x)
    (hedge : ∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : X) = x) {N : Set X} (hN : IsOpen N)
    (hWN : f '' P.region ⊆ N) :
    ∃ (K : Set X) (ψ : X ≃ₜ X), IsCompact K ∧ K ⊆ N ∩ O ∧
      IsIsotopicToIdRel (Kᶜ ∪ {x | h x = 0}) ψ ∧
      S ∩ ψ '' T ∩ O ∩ {x | 0 < h x} = (S ∩ T ∩ O ∩ {x | 0 < h x}) \ f '' P.region ∧
      ∃ (T₁ : Set X) (C' : Crossing S T₁ O), C'.IsEdgeAdapted h ∧
        HasPlaneCharts ↥(T₁ ∩ O) ∧ T₁ ∩ {x | 0 ≤ h x} = ψ '' (T ∩ {x | 0 ≤ h x}) ∧
        S ∩ T₁ ∩ O = {x ∈ S ∩ T ∩ O | x ∈ f '' P.region → h x = 0} := by
  classical
  obtain ⟨U₀, J, η, hη, hηw, hU₀, hreg₀, hj₀, hJO, hJW, hJg, hgood, hbox⟩ :=
    hf.exists_normalChart hY hOo hO
  have hw := P.width_pos
  have hw' := P.width_le
  have hhc : ∀ x : ℝ, |x| ≤ 1 / 2 → (halfClamp x : ℝ) = x := fun x => halfClamp_of_abs_le
  set W := f '' P.region
  have hclE : IsClopen {p : (S ∩ T ∩ O : Set X) | p ∈ P.rim ∧ h p = 0} :=
    P.isClopen_rim.inter hC.isClopen_edge
  let RE : C.Rim := { P.toRim with
    rim := {p | p ∈ P.rim ∧ h p = 0}
    isClopen_rim := hclE }
  have hsign : ∀ p ∈ RE.rim, ∀ a b, (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ (a : ℝ) + b) ∧
      (h (C.tube (p, a, b)) = 0 ↔ (a : ℝ) + b = 0) := fun p hp =>
    hf.signs_eq_one hside hedge hC hp.1 hp.2
  have hdE : ∀ p ∈ RE.rim, ∀ b : ℝ, |b| < P.width / 2 →
      C.crossLeft (p, halfClamp b) ∈ RE.band ∧ P.depth (C.crossLeft (p, halfClamp b)) = b := by
    intro p hp b hb
    have e := hhc b (by linarith)
    refine ⟨⟨(p, halfClamp b), ⟨hp, show |(halfClamp b : ℝ)| < P.width by rw [e]; linarith⟩, rfl⟩, ?_⟩
    rw [P.depth_crossLeft hp.1 (by rw [e]; linarith), e]
    obtain ⟨h1, h2⟩ := abs_lt.1 hb
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hbandE : ∀ y ∈ RE.band, |P.depth y| < P.width / 4 →
      ∃ p ∈ RE.rim, y = C.crossLeft (p, halfClamp (P.depth y)) := by
    rintro _ ⟨⟨p, b⟩, hq, rfl⟩ hd
    obtain ⟨hp, hb⟩ : p ∈ RE.rim ∧ |(b : ℝ)| < P.width := hq
    refine ⟨p, hp, congrArg (fun b => C.crossLeft (p, b)) (Subtype.ext ?_)⟩
    rw [hhc _ (by linarith)]
    rw [P.depth_crossLeft hp.1 hb] at hd ⊢
    obtain ⟨h1, h2⟩ := abs_lt.1 hd
    rcases max_cases (-(P.width / 2)) (min (P.width / 2) (b : ℝ)) with ⟨e, -⟩ | ⟨e, -⟩
    · linarith
    rcases min_cases (P.width / 2) (b : ℝ) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at e h2 ⊢ <;>
      rw [e] at h2 ⊢
    linarith
  -- the chart without edge points off the circles of the rim
  set Box : Set ((S ∩ O : Set X) × ℝ) :=
    {q | q.1 ∈ RE.band ∧ |P.depth q.1| < η ∧ |q.2| < η}
  have hd : Continuous fun q : (S ∩ O : Set X) × ℝ => P.depth q.1 :=
    P.continuous_depth.comp continuous_fst
  have hBox : IsOpen Box := (RE.isOpen_band.preimage continuous_fst).inter
    ((isOpen_lt hd.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))
  have hJbox : ∀ q ∈ Box, ∃ p ∈ RE.rim, q.1 = C.crossLeft (p, halfClamp (P.depth q.1)) ∧ q ∈ U₀ ∧
      J q = C.tube (p, halfClamp q.2, halfClamp (P.depth q.1 - q.2)) := by
    rintro ⟨y, z⟩ ⟨hy, hd, hz⟩
    obtain ⟨p, hp, e⟩ := hbandE y hy (by linarith [hd])
    obtain ⟨h1, h2⟩ := hbox p hp.1 (P.depth y) z hd hz
    rw [← e] at h1 h2
    exact ⟨p, hp, e, h1, h2⟩
  have hJc : ContinuousOn J U₀ := continuousOn_iff_continuous_domRestrict.2 hj₀.continuous
  set U := U₀ ∩ J ⁻¹' N ∩ (J ⁻¹' {x | h x ≠ 0} ∪ Box)
  have hU : IsOpen U := by
    rw [show U = (U₀ ∩ J ⁻¹' N) ∩ (U₀ ∩ J ⁻¹' {x | h x ≠ 0} ∪ U₀ ∩ Box) by
      ext q; simp only [U, mem_inter_iff, mem_union]; tauto]
    exact (hJc.isOpen_inter_preimage hU₀ hN).inter
      ((hJc.isOpen_inter_preimage hU₀ (isOpen_ne_fun hh continuous_const)).union (hU₀.inter hBox))
  have hJreg : ∀ q ∈ P.region, J q ∈ W := fun q hq => hJW.subset ⟨q, hq, rfl⟩
  have hUsub : U ⊆ U₀ := fun q hq => hq.1.1
  have hj : IsOpenEmbedding (U.domRestrict J) :=
    hj₀.comp (IsOpenEmbedding.inclusion hUsub (hU.preimage continuous_subtype_val))
  have hJi : InjOn J U₀ := injOn_iff_injective.2 hj₀.injective
  have hrimJ : ∀ p ∈ P.rim, (C.crossLeft (p, ⟨0, by simp⟩), (0 : ℝ)) ∈ P.region ∧
      J (C.crossLeft (p, ⟨0, by simp⟩), 0) = p := by
    intro p hp
    have hy : C.crossLeft (p, ⟨0, by simp⟩) ∈ P.part :=
      (P.mem_part_iff p hp _ (by simp [hw])).2 le_rfl
    exact ⟨⟨le_rfl, (P.depth_nonneg_iff _).2 hy⟩, (hJg _ hy).1.trans (C.crossLeft_zero p)⟩
  have hreg : P.region ⊆ U := fun q hq => by
    refine ⟨⟨hreg₀ hq, hWN (hJreg q hq)⟩, (em (h (J q) = 0)).symm.imp id fun h0 => ?_⟩
    obtain ⟨p, hp, e⟩ := hedge _ (hJreg q hq) h0
    obtain rfl : q = (C.crossLeft (p, ⟨0, by simp⟩), 0) :=
      hJi (hreg₀ hq) (hreg₀ (hrimJ p hp).1) (e.symm.trans (hrimJ p hp).2.symm)
    have hpE : p ∈ RE.rim := ⟨hp, by rwa [e]⟩
    obtain ⟨hb, hd0⟩ := hdE p hpE 0 (by simp; linarith)
    rw [halfClamp_zero] at hb hd0
    exact ⟨hb, by simpa [hd0] using hη, by simpa using hη⟩
  have hmovedE : ∀ q ∈ U, h (J q) = 0 → q.1 ∈ RE.band ∧ P.depth q.1 = 0 := fun q hq h0 => by
    have hqB : q ∈ Box := hq.2.resolve_left fun h' => h' h0
    obtain ⟨p, hp, -, -, e⟩ := hJbox q hqB
    rw [e, (hsign p hp _ _).2, hhc _ (by linarith [hqB.2.2]),
      hhc _ ((abs_sub _ _).trans (by linarith [hqB.2.1, hqB.2.2]))] at h0
    exact ⟨hqB.1, by linarith⟩
  -- the size of the push
  set B := P.part ∪ P.halfBand
  have hB : ∀ y, -(P.width / 4) ≤ P.depth y → y ∈ B := fun y hy => by
    by_cases hyb : y ∈ P.band
    · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hyb
      rw [P.depth_crossLeft hp hb, le_max_iff, or_iff_right (by linarith), le_min_iff] at hy
      by_cases hb0 : 0 ≤ (b : ℝ)
      · exact .inl ((P.mem_part_iff p hp b hb).2 hb0)
      · refine .inr ⟨(p, b), ⟨hp, show |(b : ℝ)| ≤ _ from ?_⟩, rfl⟩
        rw [abs_of_neg (not_le.1 hb0)]
        linarith [hy.2]
    · refine .inl ?_
      by_contra hyp
      simp only [depth, dif_neg hyb, if_neg hyp] at hy
      linarith
  set K₁ : Set ((S ∩ O : Set X) × ℝ) := B ×ˢ Icc (-P.width) P.width
  have hK₁ : IsCompact K₁ := (P.isCompact_part.union P.isCompact_halfBand).prod isCompact_Icc
  let ρ : (S ∩ O : Set X) × ℝ → ℝ := fun q =>
    max (-P.depth q.1) (max (-(q.2 / 2)) ((q.2 - P.depth q.1) / 3))
  have hρ : Continuous ρ :=
    hd.neg.max ((continuous_snd.div_const 2).neg.max ((continuous_snd.sub hd).div_const 3))
  obtain ⟨δ, hδ, hδη, hδU⟩ : ∃ δ > 0, δ ≤ η / 4 ∧ ∀ q ∈ K₁, ρ q ≤ δ → q ∈ U := by
    rcases (K₁ \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨η / 4, by linarith, le_rfl, fun q hq _ => sdiff_eq_empty.1 he hq⟩
    obtain ⟨q₀, hq₀, hmin⟩ := (hK₁.diff hU).exists_isMinOn hne hρ.continuousOn
    have hpos : 0 < ρ q₀ := by
      by_contra hle
      simp only [ρ, not_lt, max_le_iff] at hle
      exact hq₀.2 (hreg ⟨by linarith [hle.2.1], by linarith [hle.2.2]⟩)
    refine ⟨min (η / 4) (ρ q₀ / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      fun q hq hle => by_contra fun hqU => ?_⟩
    have h1 : ρ q₀ ≤ ρ q := hmin ⟨hq, hqU⟩
    linarith [min_le_right (η / 4) (ρ q₀ / 2)]
  set K : Set ((S ∩ O : Set X) × ℝ) :=
    {q | -δ ≤ P.depth q.1 ∧ -(2 * δ) ≤ q.2 ∧ q.2 ≤ max (P.depth q.1) δ + δ}
  have hKK₁ : K ⊆ K₁ := fun q hq =>
    ⟨hB _ (by linarith [hq.1]), by linarith [hq.2.1],
      by linarith [hq.2.2, max_le (P.depth_mem_Icc q.1).2 (show δ ≤ P.width / 2 by linarith)]⟩
  have hK : IsCompact K := hK₁.of_isClosed_subset
    ((isClosed_le continuous_const hd).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd ((hd.max continuous_const).add continuous_const)))) hKK₁
  have hKU : K ⊆ U := fun q hq => hδU q (hKK₁ hq) <| by
    refine max_le (by linarith [hq.1]) (max_le (by linarith [hq.2.1]) ?_)
    rcases le_total δ (P.depth q.1) with h1 | h1
    · linarith [hq.2.2.trans (add_le_add_left (max_le le_rfl h1) δ)]
    · linarith [hq.2.2.trans (add_le_add_left (max_le h1 le_rfl) δ), hq.1]
  have hKbox : ∀ q ∈ K, q.1 ∈ RE.band → P.depth q.1 ≤ δ → q ∈ Box := fun q hq hb hd => by
    refine ⟨hb, abs_lt.2 ⟨by linarith [hq.1], by linarith⟩, abs_lt.2 ⟨by linarith [hq.2.1], ?_⟩⟩
    linarith [hq.2.2.trans (add_le_add_left (max_le hd le_rfl) δ)]
  -- the target height
  let φ' : (S ∩ O : Set X) → ℝ := fun y =>
    if y ∈ RE.band then flipHeight δ (P.depth y) else min (P.depth y) (-δ)
  have hφ'c : Continuous φ' := by
    have hmin : Continuous fun y => min (P.depth y) (-δ) :=
      P.continuous_depth.min continuous_const
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ RE.band
    · refine ContinuousAt.congr (f := fun y => flipHeight δ (P.depth y)) ?_
        (eventuallyEq_of_mem (RE.isOpen_band.mem_nhds hy) fun z hz => (if_pos hz).symm)
      exact ((show Continuous (flipHeight δ) by unfold flipHeight; fun_prop).comp
        P.continuous_depth).continuousAt
    · refine hmin.continuousAt.congr (eventuallyEq_of_mem
        (RE.isCompact_halfBand.isClosed.isOpen_compl.mem_nhds fun h' => hy (RE.halfBand_subset h'))
        fun z hz => ?_)
      show _ = φ' z
      simp only [φ']
      split_ifs with hzb
      · obtain ⟨⟨p, b⟩, hq, rfl⟩ := hzb
        obtain ⟨hp, hb⟩ : p ∈ RE.rim ∧ |(b : ℝ)| < P.width := hq
        have hb2 : P.width / 2 < |(b : ℝ)| := not_le.1 fun h' => hz ⟨(p, b), ⟨hp, h'⟩, rfl⟩
        rw [P.depth_crossLeft hp.1 hb]
        rcases abs_cases (b : ℝ) with ⟨e, -⟩ | ⟨e, -⟩
        · rw [min_eq_left (show P.width / 2 ≤ (b : ℝ) by linarith),
            max_eq_right (show -(P.width / 2) ≤ P.width / 2 by linarith),
            min_eq_right (show -δ ≤ P.width / 2 by linarith), flipHeight_of_ge hδ (by linarith)]
        · rw [min_eq_right (show (b : ℝ) ≤ P.width / 2 by linarith),
            max_eq_left (show (b : ℝ) ≤ -(P.width / 2) by linarith),
            min_eq_left (show -(P.width / 2) ≤ -δ by linarith),
            flipHeight_of_le hδ (by linarith)]
      · rfl
  have hφ'low : ∀ y, P.depth y ≤ -δ → φ' y = P.depth y := fun y hy => by
    simp only [φ']
    split_ifs
    exacts [flipHeight_of_le hδ hy, min_eq_left hy]
  have hφ'mem : ∀ y, φ' y ≠ P.depth y → -δ < P.depth y ∧ -δ ≤ φ' y ∧ φ' y ≤ δ := fun y hne => by
    have hlt : -δ < P.depth y := not_le.1 fun hle => hne (hφ'low y hle)
    simp only [φ']
    split_ifs
    · refine ⟨hlt, ?_, (flipHeight_bounds hδ).2.1 hlt⟩
      have := (flipHeight_bounds hδ (d := P.depth y)).1
      rwa [min_eq_right hlt.le] at this
    · exact ⟨hlt, (min_eq_right hlt.le).ge, by linarith [min_le_right (P.depth y) (-δ)]⟩
  choose ec hec using hY
  let _ : ChartedSpace ℂ (S ∩ O : Set X) :=
    { atlas := range ec
      chartAt := ec
      mem_chart_source := hec
      chart_mem_atlas := mem_range_self }
  have : LocallyCompactSpace (S ∩ O : Set X) := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨ψ, hψ, hψj⟩ := exists_isotopy_pushGraph hj P.continuous_depth hφ'c hδ hK hKU
    fun y z hne hz => by
      obtain ⟨h1, h2, h3⟩ := hφ'mem y hne
      refine ⟨h1.le, ?_, hz.2.trans (add_le_add_left ?_ _)⟩
      · linarith [hz.1, le_min h2 h1.le]
      · exact max_le (h3.trans (le_max_right _ _)) (le_max_left _ _)
  set M := U.domRestrict J '' {q : U | φ' q.1.1 ≠ P.depth q.1.1}
  have hMo : IsOpen M := hj.isOpenMap _ (isOpen_ne_fun
    ((hφ'c.comp continuous_fst).comp continuous_subtype_val) (hd.comp continuous_subtype_val))
  set K₀ := U.domRestrict J '' (Subtype.val ⁻¹' K)
  have hK₀ : IsCompact K₀ := by
    refine (Subtype.isCompact_iff.2 ?_).image hj.continuous
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKU]
  have hK₀NO : K₀ ⊆ N ∩ O := by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨q.2.1.2, hJO q.2.1.1⟩
  have hfix : ∀ x, x ∉ K₀ ∨ x ∉ M → ψ x = x := by
    obtain ⟨F, -, -, hF1, hFA⟩ := hψ
    intro x hx
    refine congrArg Prod.snd ((hF1 x).symm.trans (hFA 1 x ?_))
    rintro ⟨q, ⟨hqK, hq⟩, rfl⟩
    exact hx.elim (fun h' => h' ⟨q, hqK, rfl⟩) fun h' => h' ⟨q, hq, rfl⟩
  have hψrel : IsIsotopicToIdRel (K₀ᶜ ∪ {x | h x = 0}) ψ := by
    refine hψ.mono ?_
    rintro x hx ⟨q, ⟨hqK, hq⟩, rfl⟩
    rcases hx with hx | hx
    · exact hx ⟨q, hqK, rfl⟩
    · obtain ⟨hb, hd0⟩ := hmovedE _ q.2 hx
      refine hq ?_
      simp only [φ', if_pos hb, hd0]
      rw [flipHeight_eq_neg ⟨by linarith, hδ.le⟩, neg_zero]
  have hψO : ∀ x, ψ x ∈ O ↔ x ∈ O := fun x => by
    by_cases hx : x ∈ K₀
    · refine iff_of_true ((hK₀NO ?_).2) (hK₀NO hx).2
      by_contra h'
      exact h' ((ψ.injective (hfix _ (.inl h'))).symm ▸ hx)
    · rw [hfix x (.inl hx)]
  have hψh := hψrel.nonneg_iff hh (subset_union_right : {x | h x = 0} ⊆ K₀ᶜ ∪ {x | h x = 0})
  -- the set continued past the edge
  have hRE : IsCompact (C.crossRight '' (RE.rim ×ˢ
      {a : Ioo (-1 : ℝ) 1 | -δ ≤ (a : ℝ) ∧ (a : ℝ) ≤ -(δ / 4)})) := by
    refine (RE.isCompact_rim.prod (Subtype.isCompact_iff.2 ?_)).image C.continuous_crossRight
    convert isCompact_Icc (a := -δ) (b := -(δ / 4)) using 1
    ext x
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha,
      fun hx => ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, hx, rfl⟩⟩
  set cut : Set X := Subtype.val '' (C.crossRight '' (RE.rim ×ˢ
    {a : Ioo (-1 : ℝ) 1 | -δ ≤ (a : ℝ) ∧ (a : ℝ) ≤ -(δ / 4)}))
  have hcut : IsClosed cut := (hRE.image continuous_subtype_val).isClosed
  have hcutS : ∀ x ∈ cut, x ∉ S ∧ h x < 0 := by
    rintro _ ⟨_, ⟨⟨p, a⟩, ⟨hp, ha⟩, rfl⟩, rfl⟩
    refine ⟨fun hS => ?_, not_le.1 fun h0 => ?_⟩
    · linarith [(C.tube_mem_left p a _).1 hS, ha.2]
    · have := (hsign p hp a ⟨0, by simp⟩).1.1 h0
      linarith [ha.2]
  set T₀ := T \ cut
  have hmeet₀ : S ∩ T₀ ∩ O = S ∩ T ∩ O := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩,
      fun hx => ⟨⟨hx.1.1, hx.1.2, fun hc => (hcutS x hc).1 hx.1.1⟩, hx.2⟩⟩
  -- `S` meets the moved set only off the lines that move
  have hnomeet : ∀ x ∈ M, x ∈ S → x ∉ ψ '' T₀ := by
    rintro _ ⟨q, hq, rfl⟩ hqS ⟨y, hyT, hy⟩
    obtain ⟨hlt, -, -⟩ := hφ'mem _ hq
    obtain ⟨p, rfl⟩ : y ∈ range (U.domRestrict J) := by
      by_contra hyr
      rw [hfix y (.inl fun h' => hyr (image_subset_range _ _ h'))] at hy
      exact hyr (hy ▸ mem_range_self q)
    obtain ⟨w, hw, hwy, hweq, hwle, -⟩ := hψj p
    obtain rfl : w = q := hj.injective (hw.symm.trans hy)
    rw [← hwy] at hweq hwle
    have hq0 : 0 ≤ w.1.2 := (hgood _ w.2.1.1).2 hqS
    have hp : p.1.2 ≤ P.depth w.1.1 := hwy ▸ (hgood _ p.2.1.1).1 hyT.1
    have hφ0 : 0 ≤ φ' w.1.1 := hq0.trans (hwle.2 hp)
    have hband : w.1.1 ∈ RE.band := by
      by_contra hb
      simp only [φ', if_neg hb] at hφ0
      linarith [min_le_right (P.depth w.1.1) (-δ)]
    have hdneg : P.depth w.1.1 < 0 := by
      replace hq : φ' w.1.1 ≠ P.depth w.1.1 := hq
      simp only [φ', if_pos hband] at hφ0 hq
      rcases lt_trichotomy (P.depth w.1.1) 0 with h1 | h1 | h1
      · exact h1
      · rw [h1, flipHeight_eq_neg ⟨by linarith, hδ.le⟩, neg_zero] at hq
        exact absurd rfl hq
      · linarith [(flipHeight_bounds hδ).2.2 h1]
    -- the line is in the box, where `T` is the diagonal
    have hpK : (p : (S ∩ O : Set X) × ℝ) ∈ K := by
      by_contra hpK
      have hpK₀ : U.domRestrict J p ∉ K₀ := fun ⟨p', hp', e⟩ => hpK (hj.injective e ▸ hp')
      obtain rfl : p = w := hj.injective ((hfix _ (.inl hpK₀)).symm.trans hy)
      refine hpK ⟨hlt.le, by linarith, ?_⟩
      linarith [le_max_right (P.depth p.1.1) δ]
    have hbp := hKbox _ hpK (hwy ▸ hband) (by rw [← hwy]; linarith)
    obtain ⟨p', hp', -, -, e⟩ := hJbox _ hbp
    have hTp : J p.1 ∈ T := hyT.1
    rw [e, C.tube_mem_right, hhc _ ((abs_sub _ _).trans (by linarith [hbp.2.1, hbp.2.2])),
      sub_eq_zero, ← hwy] at hTp
    have hw2 : w.1.2 = φ' w.1.1 := hweq.2 hTp.symm
    -- the line is not cut off
    have hδ4 : -(δ / 4) < P.depth w.1.1 := by
      by_contra hle
      refine hyT.2 ⟨_, ⟨(p', halfClamp (P.depth w.1.1)), ⟨hp', ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [hhc _ (by rw [abs_of_neg hdneg]; linarith)]
        exact hlt.le
      · rw [hhc _ (by rw [abs_of_neg hdneg]; linarith)]
        exact not_lt.1 hle
      · show C.tube (p', _, ⟨0, _⟩) = J p.1
        rw [e, ← hwy, ← hTp, sub_self, halfClamp_zero]
    have hwbox : (w : (S ∩ O : Set X) × ℝ) ∈ Box := by
      have hv : w.1.2 = -P.depth w.1.1 := hw2.trans (by
        simp only [φ', if_pos hband]
        exact flipHeight_eq_neg ⟨hδ4.le, by linarith⟩)
      exact ⟨hband, abs_lt.2 ⟨by linarith, by linarith⟩,
        abs_lt.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨p'', -, -, -, e'⟩ := hJbox _ hwbox
    have hwS : J w.1 ∈ S := hqS
    rw [e', C.tube_mem_left, hhc _ (by linarith [hwbox.2.2]), hw2] at hwS
    simp only [φ', if_pos hband] at hwS
    rw [flipHeight_eq_neg ⟨hδ4.le, by linarith⟩] at hwS
    linarith
  have hiff : ∀ x ∈ S ∩ T ∩ O, (x ∈ M ↔ x ∈ W ∧ h x ≠ 0) := by
    intro x hx
    refine ⟨fun ⟨q, hq, e⟩ => ?_, fun ⟨hxW, hx0⟩ => ?_⟩
    · have hJq : J q.1 = x := e
      have hqr : (q : (S ∩ O : Set X) × ℝ) ∈ P.region :=
        ⟨(hgood _ q.2.1.1).2 (hJq ▸ hx.1.1), (hgood _ q.2.1.1).1 (hJq ▸ hx.1.2)⟩
      refine ⟨hJq ▸ hJreg _ hqr, fun h0 => hq ?_⟩
      obtain ⟨hb, hd0⟩ := hmovedE _ q.2 (hJq.symm ▸ h0)
      simp only [φ', if_pos hb, hd0]
      rw [flipHeight_eq_neg ⟨by linarith, hδ.le⟩, neg_zero]
    · obtain ⟨q, hq, e⟩ := hJW.superset hxW
      refine ⟨⟨q, hreg hq⟩, fun he => ?_, e⟩
      have hd0 : 0 ≤ P.depth q.1 := hq.1.trans hq.2
      simp only [φ'] at he
      split_ifs at he with hb
      · rcases hd0.lt_or_eq with h1 | h1
        · linarith [(flipHeight_bounds hδ).2.2 h1, hd0]
        · obtain ⟨p, hp, e'⟩ := hbandE q.1 hb (by rw [← h1]; simp; linarith)
          rw [← h1, halfClamp_zero] at e'
          have hz : q.2 = 0 := le_antisymm (h1 ▸ hq.2) hq.1
          refine hx0 ?_
          rw [← e, show q = (C.crossLeft (p, ⟨0, by simp⟩), (0 : ℝ)) from Prod.ext e' hz,
            (hrimJ p hp.1).2]
          exact hp.2
      · linarith [min_le_right (P.depth q.1) (-δ)]
  have hmeet : S ∩ ψ '' T₀ ∩ O = (S ∩ T ∩ O) \ M := by
    rw [← hmeet₀]
    ext x
    refine ⟨fun ⟨⟨hS, hxT⟩, hxO⟩ => ?_, fun ⟨⟨⟨hS, hT⟩, hxO⟩, hxM⟩ => ?_⟩
    · have hxM : x ∉ M := fun hM => hnomeet x hM hS hxT
      obtain ⟨y, hy, e⟩ := hxT
      obtain rfl : y = x := ψ.injective (e.trans (hfix x (.inr hxM)).symm)
      exact ⟨⟨⟨hS, hy⟩, hxO⟩, hxM⟩
    · exact ⟨⟨hS, x, hT, hfix x (.inr hxM)⟩, hxO⟩
  have hkeep : (S ∩ T ∩ O) \ M = {x ∈ S ∩ T ∩ O | x ∈ W → h x = 0} :=
    Set.ext fun x => and_congr_right fun hx => by
      rw [hiff x hx, not_and, not_not]
  refine ⟨K₀, ψ, hK₀, hK₀NO, hψrel, ?_, ψ '' T₀, ?_⟩
  · -- inside the side the cut part plays no role
    have hTT : ψ '' T₀ ∩ {x | 0 < h x} = ψ '' T ∩ {x | 0 < h x} := by
      ext x
      refine and_congr_left fun hx => ⟨fun ⟨y, hy, e⟩ => ⟨y, hy.1, e⟩, fun ⟨y, hy, e⟩ => ?_⟩
      refine ⟨y, ⟨hy, fun hc => ?_⟩, e⟩
      exact ((hcutS y hc).2.not_ge) ((hψh y).1 (e.symm ▸ (le_of_lt hx : (0 : ℝ) ≤ h x)))
    rw [inter_assoc, inter_assoc, inter_comm O, ← inter_assoc (ψ '' T), ← hTT]
    ext x
    constructor
    · rintro ⟨hS, ⟨hT, hpos⟩, hxO⟩
      obtain ⟨h1, h2⟩ := (hkeep ▸ hmeet ▸ (⟨⟨hS, hT⟩, hxO⟩ : x ∈ S ∩ ψ '' T₀ ∩ O) :
        x ∈ {x ∈ S ∩ T ∩ O | x ∈ W → h x = 0})
      exact ⟨⟨h1, hpos⟩, fun hW => (hpos : 0 < h x).ne' (h2 hW)⟩
    · rintro ⟨⟨h1, hpos⟩, hW⟩
      obtain ⟨⟨hS, hT⟩, hxO⟩ := hmeet.superset (hkeep.superset
        ⟨h1, fun hw => absurd hw hW⟩)
      exact ⟨hS, ⟨hT, hpos⟩, hxO⟩
  -- near the circles on the edge the push is linear in the tube
  have hrE : ∀ p ∈ RE.rim, (p : X) ∉ M := fun p hp hM =>
    ((hiff _ p.2).1 hM).2 hp.2
  have hM₀ : ∀ x ∈ S ∩ T ∩ O, x ∈ K₀ → x ∈ W := fun x hx ⟨q, _, e⟩ => by
    have hJq : J q.1 = x := e
    exact hJq ▸ hJreg _ ⟨(hgood _ q.2.1.1).2 (hJq ▸ hx.1.1), (hgood _ q.2.1.1).1 (hJq ▸ hx.1.2)⟩
  have hW₀ : ∀ x ∈ S ∩ T ∩ O, x ∈ W → x ∈ K₀ := fun x _ hxW => by
    obtain ⟨q, hq, e⟩ := hJW.superset hxW
    refine ⟨⟨q, hreg hq⟩, ⟨by linarith [hq.1.trans hq.2], by linarith [hq.1], ?_⟩, e⟩
    linarith [hq.2, le_max_left (P.depth q.1) δ]
  have hopen : IsOpen {p : (S ∩ T ∩ O : Set X) | (p : X) ∈ K₀ ∧ p ∉ RE.rim} := by
    convert hMo.preimage (continuous_subtype_val (p := (· ∈ S ∩ T ∩ O))) using 1
    ext p
    refine ⟨fun ⟨hpK, hp⟩ => (hiff _ p.2).2 ⟨hM₀ _ p.2 hpK, fun h0 => hp ?_⟩, fun hM => ?_⟩
    · obtain ⟨p', hp', e'⟩ := hedge _ (hM₀ _ p.2 hpK) h0
      exact ⟨(Subtype.ext e' : p' = p) ▸ hp', h0⟩
    · exact ⟨hW₀ _ p.2 ((hiff _ p.2).1 hM).1, fun hp => hrE p hp hM⟩
  have hmeet' : S ∩ ψ '' T₀ ∩ O = {x ∈ S ∩ T ∩ O | x ∈ K₀ → ∃ p ∈ RE.rim, (p : X) = x} := by
    rw [hmeet, hkeep]
    ext x
    refine and_congr_right fun hx => ⟨fun hW' hK' => ?_, fun hK' hxW => ?_⟩
    · obtain ⟨p, hp, e⟩ := hedge _ (hM₀ _ hx hK') (hW' (hM₀ _ hx hK'))
      exact ⟨p, ⟨hp, e ▸ hW' (hM₀ _ hx hK')⟩, e⟩
    · obtain ⟨p, hp, rfl⟩ := hK' (hW₀ _ hx hxW)
      exact hp.2
  have hcut' : ∀ (p : (S ∩ T ∩ O : Set X)) (a : ℝ), |a| ≤ δ / 24 →
      C.tube (p, halfClamp a, ⟨0, by simp⟩) ∉ cut := by
    rintro p a ha ⟨_, ⟨⟨p', a'⟩, ⟨-, ha'⟩, rfl⟩, he'⟩
    have e' := congrArg Subtype.val
      (Prod.ext_iff.1 (Prod.ext_iff.1 (C.isOpenEmbedding_tube.injective he')).2).1
    rw [hhc _ (ha.trans (by linarith))] at e'
    linarith [(abs_le.1 ha).1, ha'.2]
  have hmove : ∀ p ∈ RE.rim, ∀ u v : ℝ, |u| ≤ δ / 24 → |v| ≤ δ / 24 →
      ψ (C.tube (p, halfClamp u, halfClamp v)) =
        C.tube (p, halfClamp (-u - 2 * v), halfClamp (2 * u + 3 * v)) := by
    intro p hp u v hu hv
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    obtain ⟨hv1, hv2⟩ := abs_le.1 hv
    obtain ⟨hb, hdep⟩ := hdE _ hp (u + v) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hqU : (C.crossLeft (p, halfClamp (u + v)), u) ∈ U :=
      hKU ⟨by rw [hdep]; linarith, by simp only; linarith,
        by rw [hdep]; simp only; linarith [le_max_right (u + v) δ]⟩
    obtain ⟨w, hw, hwy, -, -, htr⟩ := hψj ⟨_, hqU⟩
    have hw2 := htr (by simp only [hdep]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [φ', if_pos hb, hdep] at hw2
    rw [flipHeight_eq_neg ⟨by linarith, by linarith⟩] at hw2
    simp only at hwy
    have hwv : (w : (S ∩ O : Set X) × ℝ) = (C.crossLeft (p, halfClamp (u + v)), -u - 2 * v) :=
      Prod.ext hwy (hw2.trans (by ring))
    have h1 := hbox _ hp.1 (u + v) u (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h2 := hbox _ hp.1 (u + v) (-u - 2 * v) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [show u + v - u = v by ring] at h1
    rw [show u + v - (-u - 2 * v) = 2 * u + 3 * v by ring] at h2
    rw [← h1.2, ← h2.2, ← hwv]
    exact hw
  obtain ⟨C', hC'⟩ := RE.exists_flipped (fun y => ⟨ec y, hec y⟩) hYT hC hsign hK₀.isClosed
    (fun x hx => hfix x (.inl hx)) hψO hcut (by linarith) hcut' hmove hopen hmeet'
  refine ⟨C', hC', hasPlaneCharts_image_sdiff hYT hcut ψ hψO, ?_, hmeet.trans hkeep⟩
  · ext x
    refine ⟨fun ⟨⟨y, hy, e⟩, hx⟩ => ⟨y, ⟨hy.1, (hψh y).1 (e.symm ▸ hx)⟩, e⟩,
      fun ⟨y, ⟨hy, hy0⟩, e⟩ => ⟨⟨y, ⟨hy, fun hc => (hcutS y hc).2.not_ge hy0⟩, e⟩,
        e ▸ (hψh y).2 hy0⟩⟩

end Crossing.Pinch

end Canon

end
