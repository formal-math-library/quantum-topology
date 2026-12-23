import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushEdge

/-!
# Pushing a piece with its rim on the edge onto a part of the first surface

A pinch with a filling in a side, whose rim is on the edge, is closed by an isotopy relative to the
edge that carries the piece of `T` onto the part of `S`: what is left of the two sets after this
piece and part are removed crosses as before, off the filled region.

## Main results

* `Canon.Crossing.Pinch.IsFilling.exists_push_component`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}

namespace Crossing.Pinch

variable {P : C.Pinch} {f : (S ∩ O : Set X) × ℝ → X}

/-- A piece of `T` with rim on the edge is carried onto the part of `S` it is paired with by an
isotopy relative to the edge supported near the filled region, and the rest of `S` and of the
moved set cross as before, where `S` met `T` outside the region. -/
theorem IsFilling.exists_push_component (hf : P.IsFilling f)
    (hY : HasPlaneCharts (S ∩ O : Set X)) (hYT : HasPlaneCharts (T ∩ O : Set X)) (hOo : IsOpen O)
    (hO : HasSpaceChartsOn O) {h : X → ℝ}
    (hh : Continuous h) (hC : C.IsEdgeAdapted h) (hside : ∀ x ∈ f '' P.region, 0 ≤ h x)
    (hedge : ∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : X) = x)
    (hrim : ∀ p ∈ P.rim, h p = 0) {N : Set X} (hN : IsOpen N) (hWN : f '' P.region ⊆ N) :
    ∃ (K : Set X) (ψ : X ≃ₜ X), IsCompact K ∧ K ⊆ N ∩ O ∧
      IsIsotopicToIdRel (Kᶜ ∪ {x | h x = 0}) ψ ∧
      (∀ y ∈ P.part, ψ (P.pair y) = y) ∧
      ∃ (S₁ T₁ : Set X) (C' : Crossing S₁ T₁ O), C'.IsEdgeAdapted h ∧
        HasPlaneCharts ↥(S₁ ∩ O) ∧ HasPlaneCharts ↥(T₁ ∩ O) ∧
        S₁ ∩ {x | 0 ≤ h x} = (S ∩ {x | 0 ≤ h x}) \ Subtype.val '' P.part ∧
        T₁ ∩ {x | 0 ≤ h x} = ψ '' (T ∩ {x | 0 ≤ h x}) \ Subtype.val '' P.part ∧
        S₁ ∩ T₁ ∩ O = (S ∩ T ∩ O) \ f '' P.region := by
  classical
  obtain ⟨U₀, J, hU₀, hreg₀, hj₀, hJO, hJh, hgood, hout⟩ := hf.exists_chart hY hOo hO
  have hw := P.width_pos
  have hw' := P.width_le
  have hd : Continuous fun q : (S ∩ O : Set X) × ℝ => P.depth q.1 :=
    P.continuous_depth.comp continuous_fst
  have hsign : ∀ p ∈ P.rim, ∀ a b, (0 ≤ h (C.tube (p, a, b)) ↔ 0 ≤ (a : ℝ) + b) ∧
      (h (C.tube (p, a, b)) = 0 ↔ (a : ℝ) + b = 0) := fun p hp =>
    hf.signs_eq_one hside hedge hC hp (hrim p hp)
  -- the chart with no edge point on the lines that move
  set Box : Set ((S ∩ O : Set X) × ℝ) :=
    {q | |P.depth q.1| < P.width / 64 ∧ |q.2| < P.width / 64}
  have hBox : IsOpen Box := (isOpen_lt hd.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have hJc : ContinuousOn J U₀ := continuousOn_iff_continuous_domRestrict.2 hj₀.continuous
  set U := U₀ ∩ J ⁻¹' N ∩ (J ⁻¹' {x | h x ≠ 0} ∪ Box)
  have hU : IsOpen U := by
    rw [show U = (U₀ ∩ J ⁻¹' N) ∩ (U₀ ∩ J ⁻¹' {x | h x ≠ 0} ∪ U₀ ∩ Box) by
      ext q; simp only [U, mem_inter_iff, mem_union]; tauto]
    exact (hJc.isOpen_inter_preimage hU₀ hN).inter
      ((hJc.isOpen_inter_preimage hU₀ (isOpen_ne_fun hh continuous_const)).union (hU₀.inter hBox))
  have hj : IsOpenEmbedding (U.domRestrict J) :=
    hj₀.comp (IsOpenEmbedding.inclusion (fun q hq => hq.1.1) (hU.preimage continuous_subtype_val))
  have hJi : InjOn J U₀ := injOn_iff_injective.2 hj₀.injective
  have hedge' : ∀ q ∈ P.region, h (J q) = 0 → P.depth q.1 = 0 ∧ q.2 = 0 := fun q hq h0 => by
    obtain ⟨p, hp, e⟩ := hedge _ ⟨q, hq, (hJh hq).symm⟩ h0
    have hy : C.crossLeft (p, ⟨0, by simp⟩) ∈ P.part :=
      (P.mem_part_iff p hp _ (by simp [hw])).2 le_rfl
    have hq₀ : (C.crossLeft (p, ⟨0, by simp⟩), (0 : ℝ)) ∈ P.region :=
      ⟨le_rfl, (P.depth_nonneg_iff _).2 hy⟩
    obtain rfl : q = (C.crossLeft (p, ⟨0, by simp⟩), 0) := hJi (hreg₀ hq) (hreg₀ hq₀) (by
      rw [← e, hJh hq₀, hf.apply_zero _ hy]
      exact (C.crossLeft_zero p).symm)
    refine ⟨?_, rfl⟩
    rw [P.depth_crossLeft hp (by simp [hw]), min_eq_right (by simp; linarith),
      max_eq_right (by simp; linarith)]
  have hreg : P.region ⊆ U := fun q hq => by
    refine ⟨⟨hreg₀ hq, show J q ∈ N from hJh hq ▸ hWN ⟨q, hq, rfl⟩⟩,
      (em (h (J q) = 0)).symm.imp id fun h0 => ?_⟩
    obtain ⟨h1, h2⟩ := hedge' q hq h0
    exact ⟨by simp [h1]; positivity, by simp [h2]; positivity⟩
  have hedgeU : ∀ q ∈ U, 0 < P.depth q.1 → h (J q) ≠ 0 := fun q hq hpos h0 => by
    by_cases hqr : q ∈ P.region
    · linarith [(hedge' q hqr h0).1]
    have hqB : q ∈ Box := hq.2.resolve_left fun h' => h' h0
    obtain ⟨p, hp, -, e⟩ := P.model_of_abs_depth_le (q := q) (by linarith [hqB.1])
      (.inl (by linarith [hqB.2])) (.inl (by
        linarith [abs_sub (P.depth q.1) q.2, hqB.1, hqB.2]))
    rw [(hout q hq.1.1 hqr).1, e, (hsign p hp _ _).2,
      halfClamp_of_abs_le (by linarith [hqB.2]), halfClamp_of_abs_le
        (by linarith [abs_sub (P.depth q.1) q.2, hqB.1, hqB.2])] at h0
    linarith
  -- the size of the push
  set K₁ : Set ((S ∩ O : Set X) × ℝ) := P.part ×ˢ Icc (-P.width) P.width
  have hK₁ : IsCompact K₁ := P.isCompact_part.prod isCompact_Icc
  let ρ : (S ∩ O : Set X) × ℝ → ℝ := fun q => max (-q.2) (q.2 - P.depth q.1)
  have hρ : Continuous ρ := continuous_snd.neg.max (continuous_snd.sub hd)
  obtain ⟨δ, hδ, hδw, hδU⟩ : ∃ δ > 0, δ ≤ P.width / 4 ∧ ∀ q ∈ K₁, ρ q ≤ δ → q ∈ U := by
    rcases (K₁ \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨P.width / 4, by linarith, le_rfl, fun q hq _ => sdiff_eq_empty.1 he hq⟩
    obtain ⟨q₀, hq₀, hmin⟩ := (hK₁.diff hU).exists_isMinOn hne hρ.continuousOn
    have hpos : 0 < ρ q₀ := by
      by_contra hle
      simp only [ρ, not_lt, max_le_iff] at hle
      exact hq₀.2 (hreg ⟨by linarith [hle.1], by linarith [hle.2]⟩)
    refine ⟨min (P.width / 4) (ρ q₀ / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      fun q hq hle => by_contra fun hqU => ?_⟩
    have h1 : ρ q₀ ≤ ρ q := hmin ⟨hq, hqU⟩
    linarith [min_le_right (P.width / 4) (ρ q₀ / 2)]
  set K : Set ((S ∩ O : Set X) × ℝ) :=
    {q | 0 ≤ P.depth q.1 ∧ -δ ≤ q.2 ∧ q.2 ≤ P.depth q.1 + δ}
  have hKK₁ : K ⊆ K₁ := fun q hq => ⟨(P.depth_nonneg_iff _).1 hq.1, by linarith [hq.2.1],
    by linarith [hq.2.2, (P.depth_mem_Icc q.1).2]⟩
  have hK : IsCompact K := hK₁.of_isClosed_subset
    ((isClosed_le continuous_const hd).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hd.add continuous_const)))) hKK₁
  have hKU : K ⊆ U := fun q hq =>
    hδU q (hKK₁ hq) (max_le (by linarith [hq.2.1]) (by linarith [hq.2.2]))
  choose ec hec using hY
  let _ : ChartedSpace ℂ (S ∩ O : Set X) :=
    { atlas := range ec
      chartAt := ec
      mem_chart_source := hec
      chart_mem_atlas := mem_range_self }
  have : LocallyCompactSpace (S ∩ O : Set X) := ChartedSpace.locallyCompactSpace ℂ _
  have hpos : ∀ y, min (P.depth y) 0 ≠ P.depth y ↔ 0 < P.depth y := fun y => by
    rw [Ne, min_eq_left_iff, not_le]
  obtain ⟨ψ, hψ, hψj⟩ := exists_isotopy_pushGraph hj P.continuous_depth
    (φ' := fun y => min (P.depth y) 0) (P.continuous_depth.min continuous_const) hδ hK hKU
    fun y z hne hz => by
      have hy := (hpos y).1 hne
      rw [min_eq_right hy.le, min_eq_left hy.le, max_eq_right hy.le] at hz
      exact ⟨hy.le, by linarith [hz.1], hz.2⟩
  set M := U.domRestrict J '' {q : U | 0 < P.depth q.1.1}
  have hMo : IsOpen M :=
    hj.isOpenMap _ (isOpen_lt continuous_const (hd.comp continuous_subtype_val))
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
    exact hx.elim (fun h' => h' ⟨q, hqK, rfl⟩) fun h' => h' ⟨q, (hpos _).1 hq, rfl⟩
  have hψrel : IsIsotopicToIdRel (K₀ᶜ ∪ {x | h x = 0}) ψ := by
    refine hψ.mono ?_
    rintro x hx ⟨q, ⟨hqK, hq⟩, rfl⟩
    exact hx.elim (fun h' => h' ⟨q, hqK, rfl⟩) (hedgeU _ q.2 ((hpos _).1 hq))
  have hψh := hψrel.nonneg_iff hh (subset_union_right : {x | h x = 0} ⊆ K₀ᶜ ∪ {x | h x = 0})
  -- the piece goes onto the part
  have hJpair : ∀ y ∈ P.part, J (y, P.depth y) = P.pair y ∧ J (y, 0) = y := fun y hy => by
    have hy' := (P.depth_nonneg_iff y).2 hy
    exact ⟨(hJh ⟨hy', le_rfl⟩).trans (hf.apply_depth y hy),
      (hJh ⟨le_rfl, hy'⟩).trans (hf.apply_zero y hy)⟩
  have hpair : ∀ y ∈ P.part, ψ (P.pair y) = y := fun y hy => by
    have hy' := (P.depth_nonneg_iff y).2 hy
    obtain ⟨w, hw', hwy, hweq, -, -⟩ := hψj ⟨_, hreg (show (y, P.depth y) ∈ P.region from ⟨hy', le_rfl⟩)⟩
    have hwv : (w : (S ∩ O : Set X) × ℝ) = (y, 0) :=
      Prod.ext hwy ((hweq.2 rfl).trans (min_eq_right hy'))
    rw [← (hJpair y hy).1]
    refine hw'.trans ?_
    show J w.1 = y
    rw [hwv, (hJpair y hy).2]
  -- what is removed from the two sets
  set Q : Set X := Subtype.val '' (P.part ∪ P.halfBand)
  set Q' : Set X := Subtype.val '' (P.pair '' (P.part ∪ P.halfBand))
  have hQ : IsClosed Q := ((P.isCompact_part.union P.isCompact_halfBand).image
    continuous_subtype_val).isClosed
  have hQ' : IsClosed Q' := (((P.isCompact_part.union P.isCompact_halfBand).image_of_continuousOn
    (P.continuousOn_pair.mono (union_subset_union_right _ P.halfBand_subset))).image
      continuous_subtype_val).isClosed
  have hband : ∀ y ∈ P.halfBand, y ∉ P.part → h y < 0 ∧ h (P.pair y) < 0 ∧
      (y : X) ∉ T ∧ (P.pair y : X) ∉ S := by
    rintro _ ⟨⟨p, b⟩, hq, rfl⟩ hnp
    obtain ⟨hp, hb⟩ : p ∈ P.rim ∧ |(b : ℝ)| ≤ P.width / 2 := hq
    have hb' : |(b : ℝ)| < P.width := by linarith
    have hb0 : (b : ℝ) < 0 := not_le.1 fun h' => hnp ((P.mem_part_iff p hp b hb').2 h')
    rw [P.pair_crossLeft p hp b hb']
    refine ⟨not_le.1 fun h' => ?_, not_le.1 fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · linarith [show (0 : ℝ) ≤ 0 + b from (hsign p hp ⟨0, by simp⟩ b).1.1 h']
    · linarith [show (0 : ℝ) ≤ b + 0 from (hsign p hp b ⟨0, by simp⟩).1.1 h']
    · exact hb0.ne ((C.tube_mem_right p _ b).1 h')
    · exact hb0.ne ((C.tube_mem_left p b _).1 h')
  have hK₀W : ∀ x ∈ S ∩ T ∩ O, x ∈ K₀ → x ∈ f '' P.region := fun x hx ⟨q, _, e⟩ => by
    have hJq : J q.1 = x := e
    have hqr : (q : (S ∩ O : Set X) × ℝ) ∈ P.region :=
      ⟨(hgood _ q.2.1.1).2 (hJq.symm ▸ hx.1.1), (hgood _ q.2.1.1).1 (hJq.symm ▸ hx.1.2)⟩
    exact ⟨q, hqr, (hJh hqr).symm.trans hJq⟩
  have hWK₀ : ∀ x ∈ f '' P.region, x ∈ K₀ := fun x ⟨q, hq, e⟩ =>
    ⟨⟨q, hreg hq⟩, ⟨hq.1.trans hq.2, by linarith [hq.1], by linarith [hq.2]⟩, (hJh hq).trans e⟩
  -- a moved point of `S` does not come from what is left of `T`
  have hnomeet : ∀ x ∈ M, x ∈ S → x ∉ ψ '' (T \ Q') := by
    rintro _ ⟨q, hq, rfl⟩ hqS ⟨y, hyT, hy⟩
    obtain ⟨p, rfl⟩ : y ∈ range (U.domRestrict J) := by
      by_contra hyr
      rw [hfix y (.inl fun h' => hyr (image_subset_range _ _ h'))] at hy
      exact hyr (hy ▸ mem_range_self q)
    obtain ⟨w, hw', hwy, hweq, hwle, -⟩ := hψj p
    obtain rfl : w = q := hj.injective (hw'.symm.trans hy)
    rw [← hwy] at hweq hwle
    rw [min_eq_right (le_of_lt hq)] at hweq hwle
    have hq0 : 0 ≤ w.1.2 := (hgood _ w.2.1.1).2 hqS
    have hp : p.1.2 ≤ P.depth w.1.1 := hwy ▸ (hgood _ p.2.1.1).1 hyT.1
    have hp' : p.1.2 = P.depth w.1.1 := hweq.1 (le_antisymm (hwle.2 hp) hq0)
    have hy' : w.1.1 ∈ P.part := (P.depth_nonneg_iff _).1 (le_of_lt hq)
    refine hyT.2 ⟨P.pair w.1.1, ⟨w.1.1, .inl hy', rfl⟩, ?_⟩
    show _ = J p.1
    rw [← (hJpair _ hy').1, show p.1 = (w.1.1, P.depth w.1.1) from Prod.ext hwy.symm hp']
  -- the common part away from the piece
  have hQW : ∀ x ∈ S ∩ T ∩ O, x ∈ Q ∪ Q' → x ∈ f '' P.region := by
    rintro x hx (⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩) <;> by_cases hyp : y ∈ P.part
    · exact ⟨(y, 0), ⟨le_rfl, (P.depth_nonneg_iff y).2 hyp⟩, hf.apply_zero y hyp⟩
    · exact absurd hx.1.2 (hband y (hy.resolve_left hyp) hyp).2.2.1
    · exact ⟨(y, P.depth y), ⟨(P.depth_nonneg_iff y).2 hyp, le_rfl⟩, hf.apply_depth y hyp⟩
    · exact absurd hx.1.1 (hband y (hy.resolve_left hyp) hyp).2.2.2
  have hdiff : (S ∩ T ∩ O) \ (K₀ ∪ (Q ∪ Q')) = (S ∩ T ∩ O) \ f '' P.region :=
    Set.ext fun x => and_congr_right fun hx =>
      ⟨fun h' hW => h' (.inl (hWK₀ x hW)), fun h' hZ => h' (hZ.elim (hK₀W x hx) (hQW x hx))⟩
  have hcW : IsCompact ((S ∩ T ∩ O) \ f '' P.region) := by
    have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
    have e : (S ∩ T ∩ O) \ f '' P.region =
        Subtype.val '' ((Subtype.val ⁻¹' M)ᶜ \ P.rim : Set (S ∩ T ∩ O : Set X)) := by
      ext x
      refine ⟨fun ⟨hx, hxW⟩ => ⟨⟨x, hx⟩, ⟨fun hM => hxW ?_, fun hr => hxW ?_⟩, rfl⟩, ?_⟩
      · obtain ⟨q, hq, e⟩ := hM
        have hJq : J q.1 = x := e
        have hqr : (q : (S ∩ O : Set X) × ℝ) ∈ P.region :=
          ⟨(hgood _ q.2.1.1).2 (hJq.symm ▸ hx.1.1), (hgood _ q.2.1.1).1 (hJq.symm ▸ hx.1.2)⟩
        exact ⟨q, hqr, (hJh hqr).symm.trans hJq⟩
      · have hy : C.crossLeft (⟨x, hx⟩, ⟨0, by simp⟩) ∈ P.part :=
          (P.mem_part_iff _ hr _ (by simp [hw])).2 le_rfl
        exact ⟨(_, 0), ⟨le_rfl, (P.depth_nonneg_iff _).2 hy⟩,
          (hf.apply_zero _ hy).trans (C.crossLeft_zero _)⟩
      · rintro ⟨p, ⟨hM, hr⟩, rfl⟩
        refine ⟨p.2, fun ⟨q, hq, e⟩ => ?_⟩
        have hJq : J q = p := (hJh hq).trans e
        by_cases hd0 : 0 < P.depth q.1
        · exact hM ⟨⟨q, hreg hq⟩, hd0, hJq⟩
        · obtain ⟨p', hp', hqy⟩ := P.eq_of_depth_eq_zero (le_antisymm (not_lt.1 hd0) (hq.1.trans hq.2))
          have hy : q.1 ∈ P.part := P.mem_part_of_mem_region hq
          have hz : q.2 = 0 := le_antisymm (hq.2.trans (not_lt.1 hd0)) hq.1
          rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl hz, hf.apply_zero _ hy, hqy,
            C.crossLeft_zero] at e
          exact hr (Subtype.ext e ▸ hp')
    rw [e]
    exact ((hMo.preimage continuous_subtype_val).isClosed_compl.sdiff
      P.isClopen_rim.isOpen).isCompact.image continuous_subtype_val
  have hmeet : (S \ Q) ∩ ψ '' (T \ Q') ∩ O = (S ∩ T ∩ O) \ (K₀ ∪ (Q ∪ Q')) := by
    ext x
    refine ⟨fun ⟨⟨hS, hxT⟩, hxO⟩ => ?_, fun ⟨⟨⟨hS, hT⟩, hxO⟩, hx⟩ => ?_⟩
    · have hxM : x ∉ M := fun hM => hnomeet x hM hS.1 hxT
      obtain ⟨y, hy, e⟩ := hxT
      obtain rfl : y = x := ψ.injective (e.trans (hfix x (.inr hxM)).symm)
      refine ⟨⟨⟨hS.1, hy.1⟩, hxO⟩, ?_⟩
      rintro (hK' | hQ'' | hQ'')
      · obtain ⟨q, hq, e'⟩ := hK₀W y ⟨⟨hS.1, hy.1⟩, hxO⟩ hK'
        have hy0 := P.mem_part_of_mem_region hq
        by_cases hd0 : 0 < P.depth q.1
        · exact hxM ⟨⟨q, hreg hq⟩, hd0, (hJh hq).trans e'⟩
        · have hz : q.2 = 0 := le_antisymm (hq.2.trans (not_lt.1 hd0)) hq.1
          rw [show q = (q.1, (0 : ℝ)) from Prod.ext rfl hz, hf.apply_zero _ hy0] at e'
          exact hS.2 ⟨q.1, .inl hy0, e'⟩
      exacts [hS.2 hQ'', hy.2 hQ'']
    · refine ⟨⟨⟨hS, fun h' => hx (.inr (.inl h'))⟩, x, ⟨hT, fun h' => hx (.inr (.inr h'))⟩,
        hfix x (.inl fun h' => hx (.inl h'))⟩, hxO⟩
  obtain ⟨C', hC'⟩ := C.exists_moved_sdiff hK₀ (hK₀NO.trans inter_subset_right)
    (fun x hx => hfix x (.inl hx)) hQ hQ' hmeet (hdiff.symm ▸ hcW)
  have hψO : ∀ x, ψ x ∈ O ↔ x ∈ O := fun x => by
    by_cases hx : x ∈ K₀
    · refine iff_of_true ((hK₀NO ?_).2) (hK₀NO hx).2
      by_contra h'
      exact h' ((ψ.injective (hfix _ (.inl h'))).symm ▸ hx)
    · rw [hfix x (.inl hx)]
  have hS₁ : HasPlaneCharts ↥((S \ Q) ∩ O) := by
    have := hasPlaneCharts_image_sdiff (T := S) (fun y => ⟨ec y, hec y⟩) hQ
      (Homeomorph.refl X) fun _ => Iff.rfl
    rwa [show ⇑(Homeomorph.refl X) = id from rfl, image_id] at this
  refine ⟨K₀, ψ, hK₀, hK₀NO, hψrel, hpair, S \ Q, ψ '' (T \ Q'), C', hC'.isEdgeAdapted hC,
    hS₁, hasPlaneCharts_image_sdiff hYT hQ' ψ hψO, ?_, ?_, hmeet.trans hdiff⟩
  · ext x
    refine ⟨fun ⟨⟨hS, hQx⟩, hx⟩ => ⟨⟨hS, hx⟩, fun ⟨y, hy, e⟩ => hQx ⟨y, .inl hy, e⟩⟩,
      fun ⟨⟨hS, hx⟩, hQx⟩ => ⟨⟨hS, ?_⟩, hx⟩⟩
    rintro ⟨y, hy, rfl⟩
    by_cases hyp : y ∈ P.part
    · exact hQx ⟨y, hyp, rfl⟩
    · exact (hband y (hy.resolve_left hyp) hyp).1.not_ge hx
  · ext x
    constructor
    · rintro ⟨⟨y, ⟨hy, hyQ⟩, rfl⟩, hx⟩
      refine ⟨⟨y, ⟨hy, (hψh y).1 hx⟩, rfl⟩, fun ⟨y', hy', e⟩ => hyQ ?_⟩
      exact ⟨P.pair y', ⟨y', .inl hy', rfl⟩, ψ.injective ((hpair y' hy').trans e)⟩
    · rintro ⟨⟨y, ⟨hy, hy0⟩, rfl⟩, hxQ⟩
      refine ⟨⟨y, ⟨hy, ?_⟩, rfl⟩, (hψh y).2 hy0⟩
      rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      by_cases hyp : y' ∈ P.part
      · exact hxQ ⟨y', hyp, (hpair y' hyp).symm⟩
      · exact (hband y' (hy'.resolve_left hyp) hyp).2.1.not_ge hy0

end Crossing.Pinch

end Canon

end
