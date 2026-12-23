/-
A cusp end of a hyperbolic manifold of finite volume contains a horoball.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds

/-!
# Horoballs in lifted ends

An open set `V` of hyperbolic space whose translates under the group that meet it come from
translations, whose boundary is cocompact modulo these translations and which is not cocompact
itself, contains a horoball at infinity, cocompactly, and the translations have rank two, when
the quotient has finite volume: the region below the boundary has infinite volume, so it is
outside `V`, and the complement of the boundary is then connected unless the rank is two.

## Main results

* `SpineCalculus.Peripheral.exists_pos_le_norm_of_translation_mem`
* `SpineCalculus.Peripheral.exists_horoball_subset`
-/

noncomputable section

open Set MeasureTheory Metric Hyperbolic Hyperbolic.UpperHalfSpace
open scoped ENNReal

namespace SpineCalculus.Peripheral

/-- A convex set of coordinates gives a preconnected set of hyperbolic space. -/
theorem isPreconnected_preimage_coords {s : Set (ℂ × ℝ)} (hs : Convex ℝ s)
    (h : s ⊆ {q | 0 < q.2}) : IsPreconnected (coords ⁻¹' s) := by
  rw [← isOpenEmbedding_coords.isInducing.isPreconnected_image,
    image_preimage_eq_of_subset (range_coords ▸ h)]
  exact hs.isPreconnected

/-- The points above a height form a preconnected set. -/
theorem isPreconnected_setOf_lt_t (h : ℝ) : IsPreconnected {p : UpperHalfSpace | h < p.t} := by
  have e : {p : UpperHalfSpace | h < p.t} = coords ⁻¹' ({q | 0 < q.2} ∩ {q | h < q.2}) := by
    ext p
    exact ⟨fun hp => ⟨p.t_pos, hp⟩, fun hp => hp.2⟩
  rw [e]
  exact isPreconnected_preimage_coords
    ((convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear h)) inter_subset_left

/-- The points below a height form a preconnected set. -/
theorem isPreconnected_setOf_t_lt (h : ℝ) : IsPreconnected {p : UpperHalfSpace | p.t < h} := by
  have e : {p : UpperHalfSpace | p.t < h} = coords ⁻¹' ({q | 0 < q.2} ∩ {q | q.2 < h}) := by
    ext p
    exact ⟨fun hp => ⟨p.t_pos, hp⟩, fun hp => hp.2⟩
  rw [e]
  exact isPreconnected_preimage_coords
    ((convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0).inter
      (convex_halfSpace_lt (LinearMap.snd ℝ ℂ ℝ).isLinear h)) inter_subset_left

/-- The points over a half-plane form a preconnected set. -/
theorem isPreconnected_setOf_lt_apply_z (f : ℂ →ₗ[ℝ] ℝ) (r : ℝ) :
    IsPreconnected {p : UpperHalfSpace | r < f p.z} := by
  have e : {p : UpperHalfSpace | r < f p.z} =
      coords ⁻¹' ({q | 0 < q.2} ∩ {q | r < (f.comp (LinearMap.fst ℝ ℂ ℝ)) q}) := by
    ext p
    exact ⟨fun hp => ⟨p.t_pos, hp⟩, fun hp => hp.2⟩
  rw [e]
  exact isPreconnected_preimage_coords
    ((convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0).inter
      (convex_halfSpace_gt (f.comp (LinearMap.fst ℝ ℂ ℝ)).isLinear r)) inter_subset_left

/-- Non-trivial translations of the group are bounded away from zero. -/
theorem exists_pos_le_norm_of_translation_mem {Y : Type*} [TopologicalSpace Y]
    (S : CompleteStructure Y) :
    ∃ δ > 0, ∀ l : ℂ, translation l ∈ S.Γ → l ≠ 0 → δ ≤ ‖l‖ := by
  let c : UpperHalfSpace := mk 0 1 one_pos
  have hcont : Continuous fun l : ℂ => mk l 1 one_pos := by
    rw [isOpenEmbedding_coords.isInducing.continuous_iff]
    exact continuous_id.prodMk continuous_const
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 1).image hcont).isBounded.subset_closedBall c
  have happ : ∀ l : ℂ, translation l c = mk l 1 one_pos := fun l =>
    UpperHalfSpace.ext (by simp [c, translation_apply_z]) (by simp [c, translation_apply_t])
  have hR0 : 0 ≤ R := by
    have := hR ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    rw [mem_closedBall] at this
    exact dist_nonneg.trans this
  have hfin : {l : ℂ | translation l ∈ S.Γ ∧ ‖l‖ ≤ 1 ∧ l ≠ 0}.Finite := by
    have hinj : Function.Injective fun l : ℂ => translation l := fun l l' h => by
      have := congrArg UpperHalfSpace.z
        (congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g c) h)
      simpa [translation_apply_z] using this
    refine ((S.properlyDiscontinuous c R).preimage hinj.injOn).subset ?_
    rintro l ⟨hl, hn, -⟩
    exact ⟨hl, translation l c, ⟨c, mem_closedBall_self hR0, rfl⟩,
      by rw [happ]; exact hR ⟨l, mem_closedBall_zero_iff.2 hn, rfl⟩⟩
  obtain ⟨δ, hδ, hδ1, hle⟩ := hfin.exists_pos_forall_le_of_pos (f := fun l : ℂ => ‖l‖)
    fun l hl => norm_pos_iff.2 hl.2.2
  refine ⟨δ, hδ, fun l hl hne => ?_⟩
  rcases le_or_gt ‖l‖ 1 with h | h
  · exact hle l ⟨hl, h, hne⟩
  · exact hδ1.trans h.le

variable {Y : Type*} [TopologicalSpace Y] (S : CompleteStructure Y)

/-- A set whose translates under the group that meet it come from translations of the group does
not contain all points below a positive height, when the quotient has finite volume. -/
theorem exists_notMem_setOf_t_lt (hvol : S.volume < ⊤) {V : Set UpperHalfSpace}
    (hinj : ∀ g ∈ S.Γ, ∀ p ∈ V, g p ∈ V → ∃ l : ℂ, translation l ∈ S.Γ ∧ g = translation l)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : ¬{p : UpperHalfSpace | p.t < t₀} ⊆ V := by
  intro hsub
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_norm_of_translation_mem S
  set D : Set ℂ := ball 0 (δ / 2)
  have key : ∀ a : ℝ, 0 < a → volume D * ENNReal.ofReal (1 / (2 * a ^ 2)) ≤
      S.volume + volume D * ENNReal.ofReal (1 / (2 * (t₀ / 2) ^ 2)) := by
    intro a ha
    rw [← volume_setOf_z_mem_and_lt_t measurableSet_ball ha,
      ← volume_setOf_z_mem_and_lt_t measurableSet_ball (half_pos ht₀)]
    set B : Set UpperHalfSpace :=
      {p | p.z ∈ D ∧ a < p.t} \ {p | p.z ∈ D ∧ t₀ / 2 < p.t} with hB
    have hmeas : MeasurableSet B :=
      (measurableSet_setOf_z_mem_and_lt_t measurableSet_ball a).diff
        (measurableSet_setOf_z_mem_and_lt_t measurableSet_ball _)
    have hBV : B ⊆ V := by
      rintro p ⟨⟨hz, -⟩, hp⟩
      refine hsub (lt_of_le_of_lt (not_lt.1 fun h => hp ⟨hz, h⟩) ?_)
      linarith
    have hBvol : volume B ≤ S.volume := by
      refine le_iSup₂_of_le B ⟨hmeas, fun g hg hg1 => ?_⟩ le_rfl
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hgp
      obtain ⟨l, hl, rfl⟩ := hinj g hg p (hBV hp) (hBV hgp)
      apply hg1
      have h1 : ‖p.z‖ < δ / 2 := mem_ball_zero_iff.1 hp.1.1
      have h2 : ‖p.z + l‖ < δ / 2 := by
        simpa [translation_apply_z] using mem_ball_zero_iff.1 hgp.1.1
      have hl0 : l = 0 := by
        by_contra hne
        have h3 : ‖l‖ ≤ ‖p.z + l‖ + ‖p.z‖ := by simpa using norm_sub_le (p.z + l) p.z
        linarith [hle l hl hne]
      subst hl0
      exact IsometryEquiv.ext fun q => UpperHalfSpace.ext (by simp) (by simp)
    calc volume {p : UpperHalfSpace | p.z ∈ D ∧ a < p.t}
        ≤ volume (B ∪ {p : UpperHalfSpace | p.z ∈ D ∧ t₀ / 2 < p.t}) :=
          measure_mono fun p hp => (em _).elim Or.inr fun h => Or.inl ⟨hp, h⟩
      _ ≤ volume B + volume {p : UpperHalfSpace | p.z ∈ D ∧ t₀ / 2 < p.t} :=
          measure_union_le _ _
      _ ≤ _ := add_le_add_left hBvol _
  have hD0 : volume D ≠ 0 := (measure_ball_pos volume (0 : ℂ) (half_pos hδ)).ne'
  have hDtop : volume D ≠ ⊤ := measure_ball_lt_top.ne
  set b : ℝ≥0∞ := (S.volume + volume D * ENNReal.ofReal (1 / (2 * (t₀ / 2) ^ 2))) / volume D
  have hb : b ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.add_ne_top.2 ⟨hvol.ne, ENNReal.mul_ne_top hDtop ENNReal.ofReal_ne_top⟩) hD0
  set a : ℝ := 1 / (2 * (b.toReal + 1))
  have hbpos : 0 < b.toReal + 1 := by positivity
  have ha : 0 < a := by positivity
  have h := (ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDtop)).2
    ((mul_comm _ _).trans_le (key a ha))
  have h' : 1 / (2 * a ^ 2) ≤ b.toReal := (ENNReal.ofReal_le_iff_le_toReal hb).1 h
  have e : 1 / (2 * a ^ 2) = 2 * (b.toReal + 1) ^ 2 := by
    simp only [a]
    field_simp
  nlinarith [ENNReal.toReal_nonneg (a := b)]

/-- **The lifted end contains a horoball**, cocompactly, and the translations have rank two. -/
theorem exists_horoball_subset (hvol : S.volume < ⊤) (Λ : AddSubgroup ℂ)
    (hΛ : ∀ l ∈ Λ, translation l ∈ S.Γ) (V Sig C : Set UpperHalfSpace) (hV : IsOpen V)
    (hfront : closure V ⊆ V ∪ Sig) (hC : IsCompact C)
    (hSig : ∀ p ∈ Sig, ∃ l ∈ Λ, translation l p ∈ C)
    (hinj : ∀ g ∈ S.Γ, ∀ p ∈ V, g p ∈ V → ∃ l ∈ Λ, g = translation l)
    (hend : ∀ C' : Set UpperHalfSpace, IsCompact C' → ∃ p ∈ V, ∀ l ∈ Λ, translation l p ∉ C') :
    ∃ a ∈ Λ, ∃ b ∈ Λ, LinearIndependent ℝ ![a, b] ∧ ∃ h : ℝ, 0 < h ∧ {p | h < p.t} ⊆ V ∧
      ∃ C' : Set UpperHalfSpace, IsCompact C' ∧
        ∀ p ∈ V, p.t ≤ h → ∃ l ∈ Λ, translation l p ∈ C' := by
  -- bounds of `C`
  obtain ⟨R, t₀, t₁, ht₀, ht₁, hbound⟩ : ∃ R t₀ t₁ : ℝ, 0 < t₀ ∧ 0 < t₁ ∧
      ∀ p ∈ C, ‖p.z‖ ≤ R ∧ t₀ ≤ p.t ∧ p.t ≤ t₁ := by
    have hne : (insert (mk 0 1 one_pos) C).Nonempty := insert_nonempty _ _
    have hC' := hC.insert (mk 0 1 one_pos)
    have hz : Continuous fun p : UpperHalfSpace => ‖p.z‖ :=
      continuous_norm.comp (continuous_fst.comp continuous_coords)
    have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
    obtain ⟨p₁, -, hp₁⟩ := hC'.exists_isMaxOn hne hz.continuousOn
    obtain ⟨p₂, -, hp₂⟩ := hC'.exists_isMinOn hne ht.continuousOn
    obtain ⟨p₃, -, hp₃⟩ := hC'.exists_isMaxOn hne ht.continuousOn
    exact ⟨‖p₁.z‖, p₂.t, p₃.t, p₂.t_pos, p₃.t_pos, fun p hp =>
      ⟨hp₁ (mem_insert_of_mem _ hp), hp₂ (mem_insert_of_mem _ hp), hp₃ (mem_insert_of_mem _ hp)⟩⟩
  have hSigt : ∀ p ∈ Sig, t₀ ≤ p.t ∧ p.t ≤ t₁ := fun p hp => by
    obtain ⟨l, -, hl⟩ := hSig p hp
    simpa [translation_apply_t] using (hbound _ hl).2
  have hside : ∀ W : Set UpperHalfSpace, IsPreconnected W → Disjoint W Sig →
      W ⊆ V ∨ Disjoint W V := by
    intro W hW hd
    have hcover : W ⊆ V ∪ (closure V)ᶜ := fun p hp => by
      by_cases h : p ∈ closure V
      · exact Or.inl ((hfront h).resolve_right (Set.disjoint_left.1 hd hp))
      · exact Or.inr h
    rcases hW.subset_or_subset hV isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover with h | h
    · exact Or.inl h
    · exact Or.inr (Set.disjoint_left.2 fun p hp hpV => h hp (subset_closure hpV))
  have hbelowV := exists_notMem_setOf_t_lt S hvol
    (fun g hg p hp hgp => (hinj g hg p hp hgp).imp fun l hl => ⟨hΛ l hl.1, hl.2⟩) ht₀
  have hbelow : Disjoint {p : UpperHalfSpace | p.t < t₀} V :=
    (hside _ (isPreconnected_setOf_t_lt t₀) (Set.disjoint_left.2 fun p hp hs =>
      absurd (hSigt p hs).1 (not_le.2 hp))).resolve_left hbelowV
  by_cases hrank : ∃ a ∈ Λ, ∃ b ∈ Λ, LinearIndependent ℝ ![a, b]
  · obtain ⟨a, ha, b, hb, hab⟩ := hrank
    have hC'' := isCompact_setOf_norm_z_le_and_t_mem_Icc (‖a‖ + ‖b‖) ht₀ t₁
    have hcocompact : ∀ p : UpperHalfSpace, t₀ ≤ p.t → p.t ≤ t₁ →
        ∃ l ∈ Λ, translation l p ∈
          {p : UpperHalfSpace | ‖p.z‖ ≤ ‖a‖ + ‖b‖ ∧ p.t ∈ Icc t₀ t₁} := by
      intro p h0 h1
      obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le hab p.z
      refine ⟨-(x • a + y • b), neg_mem (add_mem (zsmul_mem ha x) (zsmul_mem hb y)), ?_, ?_⟩
      · simpa [translation_apply_z, sub_eq_add_neg] using hxy
      · simpa [translation_apply_t] using And.intro h0 h1
    have habove : {p : UpperHalfSpace | t₁ < p.t} ⊆ V := by
      refine (hside _ (isPreconnected_setOf_lt_t t₁) (Set.disjoint_left.2 fun p hp hs =>
        absurd (hSigt p hs).2 (not_le.2 hp))).resolve_right fun hd => ?_
      obtain ⟨p, hp, hno⟩ := hend _ hC''
      obtain ⟨l, hl, hmem⟩ := hcocompact p (not_lt.1 fun h => Set.disjoint_left.1 hbelow h hp)
        (not_lt.1 fun h => Set.disjoint_left.1 hd h hp)
      exact hno l hl hmem
    exact ⟨a, ha, b, hb, hab, t₁, ht₁, habove, _, hC'', fun p hp hpt =>
      hcocompact p (not_lt.1 fun h => Set.disjoint_left.1 hbelow h hp) hpt⟩
  · exfalso
    -- a direction of all the translations, and a period when there is one
    obtain ⟨v, hv, hline, hper⟩ : ∃ v : ℂ, v ≠ 0 ∧ (∀ l ∈ Λ, (l / v).im = 0) ∧
        ((∀ l ∈ Λ, l = 0) ∨ v ∈ Λ) := by
      by_cases h : ∀ l ∈ Λ, l = 0
      · exact ⟨1, one_ne_zero, fun l hl => by simp [h l hl], Or.inl h⟩
      push Not at h
      obtain ⟨v, hv, hv0⟩ := h
      refine ⟨v, hv0, fun l hl => ?_, Or.inr hv⟩
      by_contra him
      refine hrank ⟨v, hv, l, hl, (LinearIndependent.pair_iff' hv0).2 fun r hr => him ?_⟩
      rw [← hr, Complex.real_smul, mul_div_assoc, div_self hv0, mul_one]
      exact Complex.ofReal_im r
    set R' : ℝ := R / ‖v‖ + 1 with hR'
    have hzbound : ∀ p ∈ Sig, |(p.z / v).im| ≤ R / ‖v‖ ∧
        ((∀ l ∈ Λ, l = 0) → |(p.z / v).re| ≤ R / ‖v‖) := by
      intro p hp
      obtain ⟨l, hl, hlC⟩ := hSig p hp
      have hq : ‖(p.z + l) / v‖ ≤ R / ‖v‖ := by
        rw [norm_div]
        have h := (hbound _ hlC).1
        rw [translation_apply_z] at h
        gcongr
      refine ⟨?_, fun h0 => ?_⟩
      · have := (Complex.abs_im_le_norm _).trans hq
        rwa [add_div, Complex.add_im, hline l hl, add_zero] at this
      · rw [h0 l hl, add_zero] at hq
        exact (Complex.abs_re_le_norm _).trans hq
    let im' : ℂ →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.mulRight ℝ v⁻¹)
    let re' : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulRight ℝ v⁻¹)
    have him : ∀ z, im' z = (z / v).im := fun z => rfl
    have hre : ∀ z, re' z = (z / v).re := fun z => rfl
    -- each half-space off the boundary meets the points below it
    have hout : ∀ f : ℂ →ₗ[ℝ] ℝ, (∃ z, R' < f z) → (∀ p ∈ Sig, |f p.z| ≤ R / ‖v‖) →
        Disjoint {p : UpperHalfSpace | R' < f p.z} V := by
      intro f hf hb
      obtain ⟨z, hz⟩ := hf
      refine (hside _ (isPreconnected_setOf_lt_apply_z f R') (Set.disjoint_left.2
        fun p hp hs => ?_)).resolve_left fun hsub => ?_
      · have h1 := (abs_le.1 (hb p hs)).2
        have h2 : R' < f p.z := hp
        linarith
      · exact Set.disjoint_left.1 hbelow (show (mk z (t₀ / 2) (half_pos ht₀)).t < t₀ from
          half_lt_self ht₀) (hsub hz)
    have habs : ∀ f : ℂ →ₗ[ℝ] ℝ, (∃ z, f z = 1) → (∀ p ∈ Sig, |f p.z| ≤ R / ‖v‖) →
        ∀ p ∈ V, |f p.z| ≤ R' := by
      intro f ⟨z, hz⟩ hb p hp
      refine abs_le.2 ⟨neg_le.1 (not_lt.1 fun h => ?_), not_lt.1 fun h => ?_⟩
      · exact Set.disjoint_left.1 (hout (-f) ⟨(-(R' + 1)) • z, by
          rw [LinearMap.neg_apply, map_smul, hz, smul_eq_mul]; linarith⟩
          (by simpa using hb)) h hp
      · exact Set.disjoint_left.1 (hout f ⟨(R' + 1) • z, by
          rw [map_smul, hz, smul_eq_mul]; linarith⟩ hb) h hp
    have him1 : ∃ z, im' z = 1 := ⟨Complex.I * v, by simp [him, hv]⟩
    have hVim := habs im' him1 fun p hp => (hzbound p hp).1
    have habove : Disjoint {p : UpperHalfSpace | t₁ < p.t} V := by
      refine (hside _ (isPreconnected_setOf_lt_t t₁) (Set.disjoint_left.2 fun p hp hs =>
        absurd (hSigt p hs).2 (not_le.2 hp))).resolve_left fun hsub => ?_
      have h := hVim (mk ((((R' + 1 : ℝ) : ℂ) * Complex.I) * v) (t₁ + 1) (by linarith))
        (hsub (lt_add_one t₁))
      simp only [him, mk_z, mul_div_assoc, div_self hv, mul_one, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero] at h
      linarith [le_abs_self (R' + 1)]
    obtain ⟨p, hp, hno⟩ :=
      hend _ (isCompact_setOf_norm_z_le_and_t_mem_Icc ((R' + R' + 1) * ‖v‖) ht₀ t₁)
    have h0 : t₀ ≤ p.t := not_lt.1 fun h => Set.disjoint_left.1 hbelow h hp
    have h1 : p.t ≤ t₁ := not_lt.1 fun h => Set.disjoint_left.1 habove h hp
    have hi := hVim p hp
    rw [him] at hi
    have hR'0 : 0 ≤ R' := (abs_nonneg _).trans hi
    obtain ⟨l, hl, hlre⟩ : ∃ l ∈ Λ, |((p.z + l) / v).re| ≤ R' + 1 := by
      rcases hper with h | h
      · have hb := habs re' ⟨v, by simp [hre, hv]⟩ (fun q hq => (hzbound q hq).2 h) p hp
        rw [hre] at hb
        exact ⟨0, zero_mem _, by rw [add_zero]; linarith⟩
      · refine ⟨-(⌊(p.z / v).re⌋ • v), neg_mem (zsmul_mem h _), ?_⟩
        rw [zsmul_eq_mul, ← sub_eq_add_neg, sub_div, mul_div_assoc, div_self hv, mul_one,
          Complex.sub_re, Complex.intCast_re, abs_of_nonneg (Int.fract_nonneg _)]
        linarith [Int.fract_lt_one (p.z / v).re, Int.self_sub_floor (p.z / v).re]
    refine hno l hl ⟨?_, by simpa [translation_apply_t] using And.intro h0 h1⟩
    have hlim : ((p.z + l) / v).im = (p.z / v).im := by
      rw [add_div, Complex.add_im, hline l hl, add_zero]
    rw [translation_apply_z]
    calc ‖p.z + l‖ = ‖(p.z + l) / v‖ * ‖v‖ := by
            rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
      _ ≤ (|((p.z + l) / v).re| + |((p.z + l) / v).im|) * ‖v‖ := by
            gcongr
            exact Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (R' + R' + 1) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by rw [hlim]; linarith) (norm_nonneg v)

end SpineCalculus.Peripheral

end
