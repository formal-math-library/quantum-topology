/-
Reducing itineraries by pushing returning pieces across the sides they return to.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Returns

/-!
# Reducing itineraries

A straight itinerary with a returning piece is ambient isotopic to a shorter one, to a loop inside
one face, or is a monogon.  So every itinerary is ambient isotopic to one without returning
pieces, or without crossings, or to one of the two loops.

## Main results

* `MarkedSurface.Itinerary.exists_lt_or_isFaceLoop_of_middle`,
  `MarkedSurface.Itinerary.exists_lt_or_isMonogon_of_first`: the two moves.
* `MarkedSurface.Itinerary.exists_reduced`: the reduction.
-/

open Set Metric Topology Surface Surface.TriangleDisc

/-- Finitely many numbers leave free intervals at both ends of an interval. -/
theorem Set.Finite.exists_mem_Ioo_forall_lt {E : Set ℝ} (hE : E.Finite) {a b : ℝ} (hab : a < b) :
    (∃ x ∈ Ioo a b, ∀ e ∈ E, e < b → e < x) ∧ ∃ x ∈ Ioo a b, ∀ e ∈ E, a < e → x < e := by
  constructor
  · have h : ∀ᶠ x in 𝓝[<] b, ∀ e ∈ E, e < b → e < x := by
      rw [Filter.eventually_all_finite hE]
      intro e _
      by_cases he : e < b
      · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds he)).mono
          fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h he
    exact ((Filter.Eventually.and (Ioo_mem_nhdsLT hab) h)).exists
  · have h : ∀ᶠ x in 𝓝[>] a, ∀ e ∈ E, a < e → x < e := by
      rw [Filter.eventually_all_finite hE]
      intro e _
      by_cases he : a < e
      · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds he)).mono
          fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h he
    exact ((Filter.Eventually.and (Ioo_mem_nhdsGT hab) h)).exists

/-- A point of the circle on a segment from the circle into the disc is its first end. -/
theorem Surface.TriangleDisc.eq_left_of_mem_segment {p q x : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ < 1)
    (hx : x ∈ segment ℝ p q) (hx1 : ‖x‖ = 1) : x = p := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [show a = 1 by linarith]
    simp
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [show b = 1 by linarith] at hx1
    simp only [zero_smul, one_smul, zero_add] at hx1
    exact absurd hx1 hq.ne
  exact absurd hx1 (norm_combo_lt_of_ne hp.le hq.le (fun e => hq.ne (e ▸ hp))
    (lt_of_le_of_ne ha ha0.symm) (lt_of_le_of_ne hb hb0.symm) hab).ne

/-- The form is nonpositive on a segment whose ends have nonpositive form. -/
theorem Surface.TriangleDisc.CapData.form_nonpos_of_mem_segment (D : CapData) {p q x : ℂ}
    (hp : D.form p ≤ 0) (hq : D.form q ≤ 0) (hx : x ∈ segment ℝ p q) : D.form x ≤ 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [D.form_combo _ _ hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {M : Set S} {F E : Type*}
  {T : Surface.IdealTriangulation {x : S // x ∉ M} F E}

/-- A part of a closed face on which the forms are nonpositive stays off the open cell. -/
theorem DoubleCell.disjoint_openCell_image (W : DoubleCell T) (hM : M.Finite) {h : F} {A : Set ℂ}
    (hA : A ⊆ closedBall (0 : ℂ) 1) (hf : h = W.f → ∀ x ∈ A, W.D.form x ≤ 0)
    (hg : h = W.g → ∀ x ∈ A, W.D'.form x ≤ 0) : Disjoint (discMap T h '' A) W.openCell := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hc
  rcases (W.discMap_mem_openCell_iff hM (hA hx)).1 hc with ⟨e, hp⟩ | ⟨e, hp⟩
  · exact not_le.2 hp (hf e x hx)
  · exact not_le.2 hp (hg e x hx)

namespace DoubleCell.CellMap

variable {W : DoubleCell T} (Φ : W.CellMap)

omit [CompactSpace S] [T2Space S] in
/-- A real point of the closed disc lies in both halves. -/
theorem ofReal_mem_half {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (ε : ℝ) :
    (x : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ ε * z.im} :=
  ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx, by simp⟩

omit [CompactSpace S] [T2Space S] in
/-- **The part of a crosscut in the lower half**: it runs from the diameter to the half circle. -/
theorem exists_lower {t x : ℝ} (ht : t ∈ Ioo W.D.a W.D.b) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hNx : Φ.N x = sideArc W.D'.k (1 - t)) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : W.D'.form q = 0)
    (hreg : segment ℝ (sideArc W.D'.k (1 - t)) q ⊆ W.D'.region)
    (hzero : ∀ y ∈ segment ℝ (sideArc W.D'.k (1 - t)) q, W.D'.form y = 0 → y = q) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w.im ≤ 0 ∧ Φ.N w = q ∧
      Jordan.IsArc ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩
        Φ.N ⁻¹' segment ℝ (sideArc W.D'.k (1 - t)) q) x w ∧
      {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩
        Φ.N ⁻¹' segment ℝ (sideArc W.D'.k (1 - t)) q ⊆ ball (0 : ℂ) 1 ∪ {w} ∧
      ∀ z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩
        Φ.N ⁻¹' segment ℝ (sideArc W.D'.k (1 - t)) q, z.im = 0 → z = x := by
  obtain ⟨w, hw, hwq⟩ : q ∈ Φ.N '' {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} :=
    Φ.image_N ▸ hreg (right_mem_segment ℝ _ q)
  have hs01 : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2, W.D.le_one], by linarith [ht.1, W.D.nonneg]⟩
  have hy1 := mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere W.D'.k hs01)
  have hne : sideArc W.D'.k (1 - t) ≠ q := fun e => hq.ne (e ▸ hy1)
  have hw1 : ‖w‖ = 1 := le_antisymm hw.1 (not_lt.1 fun h =>
    ((Φ.form_N_pos_iff hw).2 h).ne' (by rw [hwq, hq0]))
  refine ⟨w, hw1, by linarith [hw.2], hwq, (Jordan.isArc_segment hne).inter_preimage
    (isCompact_half _) Φ.continuousOn_N Φ.injOn_N (Φ.image_N.symm ▸ hreg) (ofReal_mem_half hx _)
    hw hNx hwq, fun z hz => ?_, fun z hz hzi => ?_⟩
  · rcases eq_or_lt_of_le hz.1.1 with h | h
    · refine Or.inr (Φ.injOn_N hz.1 hw ((hzero _ hz.2 ?_).trans hwq.symm))
      exact le_antisymm (not_lt.1 fun h' => ((Φ.form_N_pos_iff hz.1).1 h').ne h) (hreg hz.2).2
    · exact Or.inl (mem_ball_zero_iff.2 h)
  · refine Φ.injOn_N hz.1 (ofReal_mem_half hx _) (Eq.trans ?_ hNx.symm)
    obtain ⟨s, hs, -, hNs⟩ := Φ.exists_eq_diameter hz.1.1 hzi
    refine eq_left_of_mem_segment hy1 hq hz.2 ?_
    rw [hNs]
    exact mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere W.D'.k
      ⟨by linarith [hs.2, W.D.le_one], by linarith [hs.1, W.D.nonneg]⟩)

omit [CompactSpace S] [T2Space S] in
/-- **The part of a crosscut in the upper half**: it runs between two points of the diameter. -/
theorem isArc_upper {t₁ t₂ x₁ x₂ : ℝ} (h₁ : t₁ ∈ Icc W.D.a W.D.b) (h₂ : t₂ ∈ Ioo W.D.a W.D.b)
    (hne : t₁ ≠ t₂) (hx₁ : x₁ ∈ Icc (-1 : ℝ) 1) (hx₂ : x₂ ∈ Icc (-1 : ℝ) 1)
    (hP₁ : Φ.P x₁ = sideArc W.D.k t₁) (hP₂ : Φ.P x₂ = sideArc W.D.k t₂) :
    segment ℝ (sideArc W.D.k t₁) (sideArc W.D.k t₂) ⊆ W.D.region ∧
      Jordan.IsArc ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩
        Φ.P ⁻¹' segment ℝ (sideArc W.D.k t₁) (sideArc W.D.k t₂)) x₁ x₂ ∧
      {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩
        Φ.P ⁻¹' segment ℝ (sideArc W.D.k t₁) (sideArc W.D.k t₂) ⊆ ball (0 : ℂ) 1 ∪ {(x₁ : ℂ)} := by
  have hmem : ∀ t ∈ Icc W.D.a W.D.b, sideArc W.D.k t ∈ W.D.region := fun t ht =>
    ⟨(W.D.norm_of_mem_arc ⟨t, ht, rfl⟩).le, W.D.form_nonneg_of_mem_arc ⟨t, ht, rfl⟩⟩
  have hsub := W.D.convex_region.segment_subset (hmem _ h₁) (hmem _ (Ioo_subset_Icc_self h₂))
  refine ⟨hsub, (Jordan.isArc_segment fun e => hne (sideArc_injective _ e)).inter_preimage
    (isCompact_half _) Φ.continuousOn_P Φ.injOn_P (Φ.image_P.symm ▸ hsub) (ofReal_mem_half hx₁ _)
    (ofReal_mem_half hx₂ _) hP₁ hP₂, fun z hz => ?_⟩
  rcases eq_or_lt_of_le hz.1.1 with h | h
  · refine Or.inr (Φ.injOn_P hz.1 (ofReal_mem_half hx₁ _) ?_)
    have h0 : W.D.form (Φ.P z) ≤ 0 := not_lt.1 fun h' => ((Φ.form_P_pos_iff hz.1).1 h').ne h
    obtain ⟨a, b, ha, hb, hab, e⟩ := hz.2
    rw [← e, W.D.form_combo _ _ hab] at h0
    have hb0 : b = 0 := le_antisymm (nonpos_of_mul_nonpos_left
      (by linarith [mul_nonneg ha (hmem _ h₁).2]) (W.D.form_pos h₂)) hb
    rw [← e, hP₁, hb0, show a = 1 by linarith]
    simp
  · exact Or.inl (mem_ball_zero_iff.2 h)

end DoubleCell.CellMap

namespace Itinerary

variable (P : Itinerary T)

/-- The pieces outside a range stay off a cell when their ends do. -/
theorem disjoint_outside_openCell (hM : M.Finite) (hst : P.IsStraight) (W : DoubleCell T)
    {i₀ i₁ : ℕ}
    (hf : ∀ j ≤ P.n, (j < i₀ ∨ i₁ < j) → P.face j = W.f →
      W.D.form (P.start j) ≤ 0 ∧ W.D.form (P.finish j) ≤ 0)
    (hg : ∀ j ≤ P.n, (j < i₀ ∨ i₁ < j) → P.face j = W.g →
      W.D'.form (P.start j) ≤ 0 ∧ W.D'.form (P.finish j) ≤ 0) :
    Disjoint (P.outside i₀ i₁) W.openCell := by
  refine disjoint_iUnion₂_left.2 fun j ⟨hj, hjo⟩ =>
    W.disjoint_openCell_image hM (P.arc_subset_closedBall hj) (fun e x hx => ?_) fun e x hx => ?_
  · exact W.D.form_nonpos_of_mem_segment (hf j hj hjo e).1 (hf j hj hjo e).2 (hst j hj ▸ hx)
  · exact W.D'.form_nonpos_of_mem_segment (hg j hj hjo e).1 (hg j hj hjo e).2 (hst j hj ▸ hx)

omit [CompactSpace S] [T2Space S] in
/-- The parameters of the ends of pieces on a side are finitely many. -/
theorem finite_setOf_sideArc_mem_ends (k : Fin 3) :
    {t : ℝ | ∃ j ≤ P.n, sideArc k t ∈ ({P.start j, P.finish j} : Set ℂ)}.Finite := by
  refine (((finite_Iic P.n).biUnion fun j _ =>
    Set.toFinite ({P.start j, P.finish j} : Set ℂ)).preimage
      (sideArc_injective k).injOn).subset ?_
  rintro t ⟨j, hj, h⟩
  exact mem_biUnion (mem_Iic.2 hj) h

/-- **Pushing a returning middle piece across its side** gives a shorter itinerary or a loop in
one face. -/
theorem exists_lt_or_isFaceLoop_of_middle (hM : M.Finite) (hst : P.IsStraight) {i : ℕ}
    (hi : i + 2 ≤ P.n) (hret : P.Returns (i + 1))
    (hmin : ∀ j ≤ P.n, P.Returns j → P.width (i + 1) ≤ P.width j) :
    (∃ Q : Itinerary T, Q.n < P.n ∧ AmbientIsotopic M P.carrier Q.carrier) ∨
      ∃ C, IsFaceLoop T C ∧ AmbientIsotopic M P.carrier C := by
  obtain ⟨k, ⟨u, hu, hus⟩, v, hv, hve⟩ := hret
  have hcu := (P.start_mem_sphere_diff (Nat.succ_ne_zero i) (by omega : i + 1 ≤ P.n)).2
  have hcv := (P.finish_mem_sphere_diff (by omega : i + 1 < P.n)).2
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, sideArc k t ∉ range corner → t ∈ Ioo (0 : ℝ) 1 := fun t ht h =>
    ⟨lt_of_le_of_ne ht.1 fun e => h ⟨k, by rw [← e, sideArc_zero]⟩,
      lt_of_le_of_ne ht.2 fun e => h ⟨k + 1, by rw [e, sideArc_one]⟩⟩
  have hu' := hopen u hu (hus ▸ hcu)
  have hv' := hopen v hv (hve ▸ hcv)
  have huv : u ≠ v := fun e => (P.isArc (i + 1) (by omega)).ne (by rw [← hus, ← hve, e])
  -- the partner side
  obtain ⟨k₁, l, t, ht0, ht1, hne, hside, hk₁, hl⟩ := P.exists_link (i + 1) (by omega)
  obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc hv'.1 hv'.2 (hve.trans hk₁)
  obtain ⟨i', hi', hgi, hfi⟩ := P.exists_pred_of_start_eq (by omega : i + 1 ≤ P.n) hu'.1 hu'.2
    hus.symm hne.symm hside.symm
  obtain rfl : i' = i := by omega
  -- free intervals
  have hE := P.finite_setOf_sideArc_mem_ends k
  obtain ⟨a, ha, haE⟩ := (hE.exists_mem_Ioo_forall_lt (lt_min hu'.1 hv'.1)).1
  obtain ⟨b, hb, hbE⟩ := (hE.exists_mem_Ioo_forall_lt (max_lt hu'.2 hv'.2)).2
  have hfree : ∀ j ≤ P.n, P.face j = P.face (i' + 1) → ∀ s ∈ Icc a b,
      sideArc k s ∈ ({P.start j, P.finish j} : Set ℂ) → j = i' + 1 := by
    intro j hj hf s hs hmem
    have hsuv : s = u ∨ s = v := by
      by_contra hne'
      push Not at hne'
      rcases lt_trichotomy s (min u v) with h | h | h
      · exact not_le.2 (haE s ⟨j, hj, hmem⟩ h) hs.1
      · rcases min_choice u v with e | e <;> rw [e] at h
        exacts [hne'.1 h, hne'.2 h]
      rcases lt_trichotomy s (max u v) with h' | h' | h'
      · exact P.notMem_ends_of_minimal hst (by omega) hu hv hus.symm hve.symm hmin hj hf h h' hmem
      · rcases max_choice u v with e | e <;> rw [e] at h'
        exacts [hne'.1 h', hne'.2 h']
      · exact not_le.2 (hbE s ⟨j, hj, hmem⟩ h') hs.2
    rcases hsuv with rfl | rfl
    · exact P.eq_of_mem_ends hj (by omega) hf hmem (Or.inl hus) (hus ▸ hcu)
    · exact P.eq_of_mem_ends hj (by omega) hf hmem (Or.inr hve) (hve ▸ hcv)
  have huI : u ∈ Ioo a b :=
    ⟨ha.2.trans_le (min_le_left u v), (le_max_left u v).trans_lt hb.1⟩
  have hvI : v ∈ Ioo a b :=
    ⟨ha.2.trans_le (min_le_right u v), (le_max_right u v).trans_lt hb.1⟩
  obtain ⟨D, rfl, rfl, rfl⟩ := exists_capData k ha.1.le (huI.1.trans huI.2) hb.2.le
  obtain ⟨D', rfl, hD'a, hD'b⟩ := exists_capData l (sub_nonneg.2 D.le_one)
    (sub_lt_sub_left D.lt 1) (sub_le_self 1 D.nonneg)
  let W : DoubleCell T := ⟨P.face (i' + 1), P.face (i' + 1 + 1), D, D', hne, hside, hD'a, hD'b⟩
  obtain ⟨Φ⟩ := W.exists_cellMap hM
  have hs01 : ∀ s ∈ Icc D'.a D'.b, s ∈ Ioo (0 : ℝ) 1 ∧ 1 - s ∈ Icc D.a D.b := fun s hs =>
    ⟨⟨by linarith [hs.1, hb.2], by linarith [hs.2, ha.1]⟩, by linarith [hs.2], by linarith [hs.1]⟩
  -- the ends on the partner arc
  have hfree' : ∀ j ≤ P.n, P.face j = W.g →
      (P.start j ∈ D'.arc → j = i' + 1 + 1) ∧ (P.finish j ∈ D'.arc → j = i') := by
    intro j hj hf
    constructor
    · rintro ⟨s, hs, e⟩
      obtain ⟨⟨hs0, hs1⟩, hs'⟩ := hs01 s hs
      obtain ⟨m, rfl, hm, hme⟩ := P.exists_pred_of_start_eq hj hs0 hs1 e.symm
        (show (W.f, D.k) ≠ (P.face j, D'.k) by rw [hf]; exact hne) (by rw [hf]; exact hside)
      rw [hfree m (by omega) hm _ hs' (Or.inr hme.symm)]
    · rintro ⟨s, hs, e⟩
      obtain ⟨⟨hs0, hs1⟩, hs'⟩ := hs01 s hs
      obtain ⟨hjn, hm, hme⟩ := P.exists_succ_of_finish_eq hj hs0 hs1 e.symm
        (show (W.f, D.k) ≠ (P.face j, D'.k) by rw [hf]; exact hne) (by rw [hf]; exact hside)
      have := hfree (j + 1) (by omega) hm _ hs' (Or.inl hme.symm)
      omega
  have hformf : ∀ j ≤ P.n, P.face j = W.f → j ≠ i' + 1 →
      D.form (P.start j) < 0 ∧ D.form (P.finish j) < 0 := by
    intro j hj hf hji
    constructor
    · refine D.form_neg (P.norm_start hj) ?_
      rintro ⟨s, hs, e⟩
      exact hji (hfree j hj hf s hs (Or.inl e))
    · refine D.form_neg (P.norm_finish hj) ?_
      rintro ⟨s, hs, e⟩
      exact hji (hfree j hj hf s hs (Or.inr e))
  have hformg : ∀ j ≤ P.n, P.face j = W.g →
      (j ≠ i' + 1 + 1 → D'.form (P.start j) < 0) ∧ (j ≠ i' → D'.form (P.finish j) < 0) :=
    fun j hj hf => ⟨fun hji => D'.form_neg (P.norm_start hj) fun h => hji ((hfree' j hj hf).1 h),
      fun hji => D'.form_neg (P.norm_finish hj) fun h => hji ((hfree' j hj hf).2 h)⟩
  -- the two crossings of the partner chord
  have hout : D'.form (P.start i') < 0 := (hformg i' (by omega) hgi).1 (by omega)
  have hout' : D'.form (P.finish (i' + 1 + 1)) < 0 := (hformg (i' + 1 + 1) hi rfl).2 (by omega)
  have hin : ∀ s ∈ Ioo D.a D.b, 0 < D'.form (sideArc D'.k (1 - s)) := fun s hs =>
    D'.form_pos ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨qa, hqa, hqa0, hqac, hqas, hspa, hrega, hzeroa, hnega⟩ := D'.exists_mem_chord
    (P.norm_finish (by omega : i' ≤ P.n)).le (P.norm_start (by omega : i' ≤ P.n)).le
    (hfi ▸ hin u huI) hout
  obtain ⟨qb, hqb, hqb0, hqbc, hqbs, hspb, hregb, hzerob, hnegb⟩ := D'.exists_mem_chord
    (P.norm_start hi).le (P.norm_finish hi).le (hl ▸ hin v hvI) hout'
  rw [segment_symm] at hqas
  have hboth : ∀ x ∈ P.arc i', x ∈ P.arc (i' + 1 + 1) → ‖x‖ = 1 := fun x hx hx' =>
    mem_sphere_zero_iff_norm.1
      (P.inter_subset i' (by omega) (i' + 1 + 1) hi (by omega) hgi ⟨hx, hx'⟩)
  have hqaA : qa ∈ P.arc i' := by rwa [hst i' (by omega)]
  have hqbA : qb ∈ P.arc (i' + 1 + 1) := by rwa [hst _ hi]
  have hqab : qa ≠ qb := fun e => hqa.ne (hboth qa hqaA (e ▸ hqbA))
  have hRa : segment ℝ qa (P.start i') ⊆ P.arc i' := by
    rw [hst i' (by omega), segment_symm ℝ (P.start i'), hspa]
    exact subset_union_right
  have hBa : segment ℝ (P.finish i') qa ⊆ P.arc i' := by
    rw [hst i' (by omega), segment_symm ℝ (P.start i'), hspa]
    exact subset_union_left
  have hRb : segment ℝ qb (P.finish (i' + 1 + 1)) ⊆ P.arc (i' + 1 + 1) := by
    rw [hst _ hi, hspb]
    exact subset_union_right
  have hBb : segment ℝ (P.start (i' + 1 + 1)) qb ⊆ P.arc (i' + 1 + 1) := by
    rw [hst _ hi, hspb]
    exact subset_union_left
  -- the crosscut
  obtain ⟨xa, hxa, hPa, hNa, hxa'⟩ := Φ.exists_diameter (Ioo_subset_Icc_self huI)
  obtain ⟨xb, hxb, hPb, hNb, -⟩ := Φ.exists_diameter (Ioo_subset_Icc_self hvI)
  obtain ⟨hA₁, hL₂, hL₂b⟩ :=
    Φ.isArc_upper (Ioo_subset_Icc_self huI) hvI huv hxa hxb hPa hPb
  obtain ⟨wa, hwa, hwai, hNwa, hL₁, hL₁b, hL₁d⟩ := Φ.exists_lower huI hxa hNa hqa hqa0
    (hfi ▸ hrega) (hfi ▸ hzeroa)
  obtain ⟨wb, hwb, hwbi, hNwb, hL₃, hL₃b, hL₃d⟩ := Φ.exists_lower hvI hxb hNb hqb hqb0
    (hl ▸ hregb) (hl ▸ hzerob)
  change Φ.P xa = sideArc D.k u at hPa
  change Φ.P xb = sideArc D.k v at hPb
  change Φ.N xa = sideArc D'.k (1 - u) at hNa
  change Φ.N xb = sideArc D'.k (1 - v) at hNb
  rw [← hfi] at hL₁ hL₁b hL₁d
  rw [← hl] at hL₃ hL₃b hL₃d
  rw [hus, hve, ← hst (i' + 1) (by omega)] at hA₁ hL₂ hL₂b
  set H : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im}
  set H' : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im}
  set L₁ := H' ∩ Φ.N ⁻¹' segment ℝ (P.finish i') qa with hL₁e
  set L₂ := H ∩ Φ.P ⁻¹' P.arc (i' + 1) with hL₂e
  set L₃ := H' ∩ Φ.N ⁻¹' segment ℝ (P.start (i' + 1 + 1)) qb with hL₃e
  have him : ∀ z ∈ H, z ∈ H' → z.im = 0 := fun z hz hz' => by linarith [hz.2, hz'.2]
  have hL₁₂ : L₁ ∩ L₂ = {(xa : ℂ)} :=
    Subset.antisymm (fun z hz => hL₁d z hz.1 (him z hz.2.1 hz.1.1))
      (singleton_subset_iff.2 ⟨hL₁.left_mem, hL₂.left_mem⟩)
  have h₁₃ : ∀ z ∈ L₁, z ∉ L₃ := by
    intro z hz hz'
    have hn := hboth _ (hBa hz.2) (hBb hz'.2)
    refine P.finish_ne_start (by omega : i' < P.n) hi hgi ?_
    rw [← eq_left_of_mem_segment (P.norm_finish (by omega)) hqa hz.2 hn,
      eq_left_of_mem_segment (P.norm_start hi) hqb hz'.2 hn]
  have hL₁₂₃ : (L₁ ∪ L₂) ∩ L₃ = {(xb : ℂ)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr hL₂.right_mem, hL₃.left_mem⟩)
    rintro z ⟨hz | hz, hz'⟩
    · exact absurd hz' (h₁₃ z hz)
    · exact hL₃d z hz' (him z hz.1 hz'.1)
  have hLeq : H ∩ Φ.P ⁻¹' P.arc (i' + 1) ∪ H' ∩ Φ.N ⁻¹'
      (segment ℝ (P.finish i') qa ∪ segment ℝ (P.start (i' + 1 + 1)) qb) = L₁ ∪ L₂ ∪ L₃ := by
    rw [preimage_union, inter_union_distrib_left, ← hL₁e, ← hL₂e, ← hL₃e, ← union_assoc,
      union_comm L₂]
  have hL : Jordan.IsArc (L₁ ∪ L₂ ∪ L₃) wa wb := (hL₁.symm.union hL₂ hL₁₂).union hL₃ hL₁₂₃
  have hxab : (xa : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 (hxa'.1 huI)
  have hLb : L₁ ∪ L₂ ∪ L₃ ⊆ ball (0 : ℂ) 1 ∪ {wa, wb} := by
    rintro z ((hz | hz) | hz)
    · exact (hL₁b hz).imp_right fun h => Or.inl h
    · exact Or.inl ((hL₂b hz).elim id fun h => h ▸ hxab)
    · exact (hL₃b hz).imp_right fun h => Or.inr h
  -- the other points
  obtain ⟨m, hm⟩ := D'.interior_region_nonempty
  obtain ⟨hA, hAr, hAi⟩ := D'.isArc_bent hqac hqbc hm hqab
  set A := segment ℝ qa m ∪ segment ℝ m qb
  set R := segment ℝ qa (P.start i') ∪ segment ℝ qb (P.finish (i' + 1 + 1))
  have hRg : ∀ x ∈ R, D'.form x ≤ 0 := fun x hx => hx.elim (hnega x) (hnegb x)
  have hRcb : R ⊆ closedBall (0 : ℂ) 1 := union_subset
    (hRa.trans (P.arc_subset_closedBall (by omega))) (hRb.trans (P.arc_subset_closedBall hi))
  have hO : Disjoint (P.outside i' (i' + 1 + 1) ∪ discMap T W.g '' R) W.openCell := by
    refine Disjoint.union_left (P.disjoint_outside_openCell hM hst W (fun j hj hjo hf => ?_)
      fun j hj hjo hf => ?_) (W.disjoint_openCell_image hM hRcb (fun e x hx => ?_) fun _ => hRg)
    · exact (hformf j hj hf (by omega)).imp le_of_lt le_of_lt
    · exact ⟨((hformg j hj hf).1 (by omega)).le, ((hformg j hj hf).2 (by omega)).le⟩
    · rcases hx with hx | hx
      · have h := hformf i' (by omega) (hgi.trans e) (by omega)
        exact D.form_nonpos_of_mem_segment h.1.le h.2.le (hst i' (by omega) ▸ hRa hx)
      · have h := hformf (i' + 1 + 1) hi e (by omega)
        exact D.form_nonpos_of_mem_segment h.1.le h.2.le (hst _ hi ▸ hRb hx)
  have hiso := Φ.ambientIsotopic_push hM hO hA₁ (union_subset hrega hregb)
    (hLeq.symm ▸ hL) (hLeq.symm ▸ hLb) hwa hwb hwai hwbi
    (by rw [hNwa, hNwb]; exact hA) hAr (by rw [hNwa, hNwb]; exact hAi)
  have hcar : P.carrier = P.outside i' (i' + 1 + 1) ∪ discMap T W.g '' R ∪
      (discMap T W.f '' P.arc (i' + 1) ∪ discMap T W.g ''
        (segment ℝ (P.finish i') qa ∪ segment ℝ (P.start (i' + 1 + 1)) qb)) := by
    have hi0 : P.arc i' = segment ℝ (P.finish i') qa ∪ segment ℝ qa (P.start i') := by
      rw [hst i' (by omega), segment_symm ℝ (P.start i'), hspa]
    have hi2 : P.arc (i' + 1 + 1) =
        segment ℝ (P.start (i' + 1 + 1)) qb ∪ segment ℝ qb (P.finish (i' + 1 + 1)) := by
      rw [hst _ hi, hspb]
    have h0 : P.carrier = P.outside i' (i' + 1 + 1) ∪ discMap T (P.face i') '' P.arc i' ∪
        discMap T W.f '' P.arc (i' + 1) ∪ discMap T W.g '' P.arc (i' + 1 + 1) := by
      ext x
      simp only [carrier, outside, mem_iUnion, exists_prop, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hx⟩
        rcases eq_or_ne j i' with rfl | h1
        · exact Or.inl (Or.inl (Or.inr hx))
        rcases eq_or_ne j (i' + 1) with rfl | h2
        · exact Or.inl (Or.inr hx)
        rcases eq_or_ne j (i' + 1 + 1) with rfl | h3
        · exact Or.inr hx
        exact Or.inl (Or.inl (Or.inl ⟨j, ⟨hj, by omega⟩, hx⟩))
      · rintro (((⟨j, ⟨hj, -⟩, hx⟩ | hx) | hx) | hx)
        exacts [⟨j, hj, hx⟩, ⟨i', by omega, hx⟩, ⟨i' + 1, by omega, hx⟩, ⟨i' + 1 + 1, hi, hx⟩]
    rw [h0, show P.face i' = W.g from hgi, hi0, hi2]
    simp only [R, image_union]
    ac_rfl
  rw [← hcar] at hiso
  have hnew : P.outside i' (i' + 1 + 1) ∪ discMap T W.g '' R ∪ discMap T W.g '' A =
      P.outside i' (i' + 1 + 1) ∪ discMap T W.g '' (segment ℝ qa (P.start i') ∪
        (A ∪ segment ℝ qb (P.finish (i' + 1 + 1)))) := by
    simp only [R, image_union]
    ac_rfl
  rw [hnew] at hiso
  -- the merged piece
  have hArn : ∀ x ∈ A, x ≠ qa → x ≠ qb → ‖x‖ < 1 ∧ 0 < D'.form x := fun x hx h1 h2 => by
    have h := hAi ⟨hx, by simp [h1, h2]⟩
    rwa [D'.interior_region] at h
  have hAb : ∀ x ∈ A, ‖x‖ < 1 := fun x hx => by
    rcases eq_or_ne x qa with rfl | h1
    · exact hqa
    rcases eq_or_ne x qb with rfl | h2
    · exact hqb
    exact (hArn x hx h1 h2).1
  have hArb : ∀ x ∈ A, x ∈ segment ℝ qb (P.finish (i' + 1 + 1)) → x = qb := by
    intro x hx hx'
    rcases eq_or_ne x qa with rfl | h1
    · exact absurd (hboth x hqaA (hRb hx')) hqa.ne
    by_contra h2
    exact not_le.2 (hArn x hx h1 h2).2 (hnegb x hx')
  have hA' : Jordan.IsArc (A ∪ segment ℝ qb (P.finish (i' + 1 + 1))) qa
      (P.finish (i' + 1 + 1)) := by
    refine hA.union (Jordan.isArc_segment fun e => hqb.ne (e ▸ P.norm_finish hi))
      (Subset.antisymm (fun x hx => hArb x hx.1 hx.2)
        (singleton_subset_iff.2 ⟨hA.right_mem, left_mem_segment ℝ _ _⟩))
  have hne0 : P.start i' ≠ qa := fun e => hqa.ne (e ▸ P.norm_start (by omega))
  have hmeet : segment ℝ qa (P.start i') ∩ (A ∪ segment ℝ qb (P.finish (i' + 1 + 1))) ⊆
      {qa} ∪ {x | x = P.start i' ∧ x = P.finish (i' + 1 + 1)} := by
    rintro x ⟨hx, hx' | hx'⟩
    · refine Or.inl (by_contra fun h1 => ?_)
      rcases eq_or_ne x qb with rfl | h2
      · exact hqb.ne (hboth x (hRa hx) hqbA)
      · exact not_le.2 (hArn x hx' h1 h2).2 (hnega x hx)
    · have hn := hboth x (hRa hx) (hRb hx')
      exact Or.inr ⟨eq_left_of_mem_segment (P.norm_start (by omega)) hqa
        (segment_symm ℝ qa _ ▸ hx) hn, eq_left_of_mem_segment (P.norm_finish hi) hqb
          (segment_symm ℝ qb _ ▸ hx') hn⟩
  have hball : segment ℝ qa (P.start i') ∪ (A ∪ segment ℝ qb (P.finish (i' + 1 + 1))) ⊆
      ball (0 : ℂ) 1 ∪ {P.start i', P.finish (i' + 1 + 1)} := by
    rintro x hx
    have hn : ‖x‖ ≤ 1 := by
      rcases hx with hx | hx | hx
      exacts [mem_closedBall_zero_iff.1 (hRcb (Or.inl hx)), (hAb x hx).le,
        mem_closedBall_zero_iff.1 (hRcb (Or.inr hx))]
    rcases eq_or_lt_of_le hn with h | h
    · rcases hx with hx | hx | hx
      · exact Or.inr (Or.inl (eq_left_of_mem_segment (P.norm_start (by omega)) hqa
          (segment_symm ℝ qa _ ▸ hx) h))
      · exact absurd h (hAb x hx).ne
      · exact Or.inr (Or.inr (eq_left_of_mem_segment (P.norm_finish hi) hqb
          (segment_symm ℝ qb _ ▸ hx) h))
    · exact Or.inl (mem_ball_zero_iff.2 h)
  have hqaR : qa ∈ segment ℝ qa (P.start i') ∩ (A ∪ segment ℝ qb (P.finish (i' + 1 + 1))) :=
    ⟨left_mem_segment ℝ _ _, Or.inl hA.left_mem⟩
  by_cases hloop : P.start i' = P.finish (i' + 1 + 1)
  · -- a loop in one face
    have hc : P.start i' ∈ range corner := by
      by_contra hc
      exact absurd (P.eq_of_mem_ends (by omega : i' ≤ P.n) hi hgi (Or.inl rfl) (Or.inr hloop) hc)
        (by omega)
    have hi0 : i' = 0 := by
      by_contra h
      exact (P.start_mem_sphere_diff h (by omega)).2 hc
    have hin : i' + 1 + 1 = P.n := le_antisymm hi (not_lt.1 fun h =>
      (P.finish_mem_sphere_diff h).2 (hloop ▸ hc))
    have hemp : P.outside i' (i' + 1 + 1) = ∅ := by
      ext x
      simp only [outside, mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨j, ⟨hj, hjo⟩, -⟩
      omega
    obtain ⟨c, hc⟩ := hc
    have hA'' : Jordan.IsArc (A ∪ segment ℝ qb (P.finish (i' + 1 + 1))) (P.start i') qa := by
      rw [hloop]
      exact hA'.symm
    refine Or.inr ⟨_, ⟨W.g, _, c, (Jordan.isArc_segment hne0.symm).isJordanCurve_union
      hA'' ?_, ?_, ?_, rfl⟩, ?_⟩
    · refine Subset.antisymm (fun x hx => ?_) (insert_subset_iff.2 ⟨?_, singleton_subset_iff.2
        ⟨right_mem_segment ℝ _ _, Or.inr (hloop ▸ right_mem_segment ℝ _ _)⟩⟩)
      · exact (hmeet hx).imp id And.left
      · exact hqaR
    · rw [hc]
      exact hball.trans (union_subset_union_right _
        (insert_subset_iff.2 ⟨rfl, singleton_subset_iff.2 (mem_singleton_iff.2 hloop.symm)⟩))
    · rw [hc]
      exact Or.inl (right_mem_segment ℝ _ _)
    · rwa [hemp, empty_union] at hiso
  · have harc : Jordan.IsArc (segment ℝ qa (P.start i') ∪
        (A ∪ segment ℝ qb (P.finish (i' + 1 + 1)))) (P.start i') (P.finish (i' + 1 + 1)) := by
      refine (Jordan.isArc_segment hne0.symm).symm.union hA' (Subset.antisymm (fun x hx => ?_)
        (singleton_subset_iff.2 hqaR))
      rcases hmeet hx with h | ⟨h1, h2⟩
      · exact h
      · exact absurd (h1.symm.trans h2) hloop
    suffices hd : ∀ j ≤ P.n, (j < i' ∨ i' + 1 + 1 < j) → P.face j = P.face (i' + 1 + 1) →
        (segment ℝ qa (P.start i') ∪ (A ∪ segment ℝ qb (P.finish (i' + 1 + 1)))) ∩ P.arc j ⊆
          sphere (0 : ℂ) 1 by
      obtain ⟨Q, hQn, hQc⟩ := P.exists_splice (by omega : i' < i' + 1 + 1) hi (Or.inr ⟨rfl, hgi⟩)
        harc hball hd
      exact Or.inl ⟨Q, hQn, hQc ▸ hiso⟩
    rintro j hj hjo hf x ⟨hx, hxj⟩
    rcases hx with hx | hx | hx
    · exact P.inter_subset i' (by omega) j hj (by omega) (hgi.trans hf.symm) ⟨hRa hx, hxj⟩
    · rcases eq_or_ne x qa with rfl | h1
      · exact P.inter_subset i' (by omega) j hj (by omega) (hgi.trans hf.symm) ⟨hqaA, hxj⟩
      rcases eq_or_ne x qb with rfl | h2
      · exact P.inter_subset _ hi j hj (by omega) hf.symm ⟨hqbA, hxj⟩
      have h := hformg j hj hf
      exact absurd (D'.form_nonpos_of_mem_segment (h.1 (by omega)).le (h.2 (by omega)).le
        (hst j hj ▸ hxj)) (not_le.2 (hArn x hx h1 h2).2)
    · exact P.inter_subset _ hi j hj (by omega) hf.symm ⟨hRb hx, hxj⟩

/-- **Pushing a returning first piece across its side** gives a shorter itinerary, unless the
itinerary is a monogon. -/
theorem exists_lt_or_isMonogon_of_first (hM : M.Finite) (hst : P.IsStraight) (hn : 1 ≤ P.n)
    (hret : P.Returns 0) (hmin : ∀ j ≤ P.n, P.Returns j → P.width 0 ≤ P.width j) :
    (∃ Q : Itinerary T, Q.n < P.n ∧ AmbientIsotopic M P.carrier Q.carrier) ∨ P.IsMonogon := by
  obtain ⟨k, ⟨e₀, he₀, hes⟩, v, hv, hve⟩ := hret
  have he01 : e₀ = 0 ∨ e₀ = 1 := eq_zero_or_one_of_mem_range_corner he₀ (hes ▸ P.start_mem)
  have hcv := (P.finish_mem_sphere_diff (by omega : 0 < P.n)).2
  have hv' : v ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hv.1 fun e => hcv (hve ▸ ⟨k, by rw [← e, sideArc_zero]⟩),
      lt_of_le_of_ne hv.2 fun e => hcv (hve ▸ ⟨k + 1, by rw [e, sideArc_one]⟩)⟩
  -- the partner side
  obtain ⟨k₁, l, t, ht0, ht1, hne, hside, hk₁, hl⟩ := P.exists_link 0 (by omega)
  obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc hv'.1 hv'.2 (hve.trans hk₁)
  by_cases hmono : P.finish 1 = sideArc l (1 - e₀)
  · have hn1 : P.n = 1 := le_antisymm (not_lt.1 fun h => (P.finish_mem_sphere_diff h).2 (by
      rw [hmono]
      rcases he01 with rfl | rfl
      · exact ⟨l + 1, by rw [sub_zero, sideArc_one]⟩
      · exact ⟨l, by rw [sub_self, sideArc_zero]⟩)) hn
    refine Or.inr ⟨hn1, k, l, v, ht0, ht1, hne, hside, hve.symm, hl, ?_⟩
    rcases he01 with rfl | rfl
    · exact Or.inl ⟨by rw [← hes, sideArc_zero], by rw [hmono, sub_zero, sideArc_one]⟩
    · exact Or.inr ⟨by rw [← hes, sideArc_one], by rw [hmono, sub_self, sideArc_zero]⟩
  left
  -- a free interval from the corner past the crossing
  have hE := P.finite_setOf_sideArc_mem_ends k
  obtain ⟨a, b, ha0, hb1, hvI, hab, hcor, hfree₀⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ v ∈ Ioo a b ∧
      (e₀ = a ∨ e₀ = b) ∧ (∀ s ∈ Icc a b, s = 0 ∨ s = 1 → s = e₀) ∧
      ∀ j ≤ P.n, P.face j = P.face 0 → ∀ s ∈ Icc a b,
        sideArc k s ∈ ({P.start j, P.finish j} : Set ℂ) → s = e₀ ∨ s = v := by
    rcases he01 with rfl | rfl
    · obtain ⟨b, hb, hbE⟩ := (hE.exists_mem_Ioo_forall_lt hv'.2).2
      refine ⟨0, b, le_rfl, hb.2.le, ⟨hv'.1, hb.1⟩, Or.inl rfl,
        fun s hs h => h.elim id fun h => absurd (h ▸ hs.2) (not_le.2 hb.2),
        fun j hj hf s hs hmem => ?_⟩
      by_contra hne'
      push Not at hne'
      rcases lt_or_gt_of_ne hne'.2 with h | h
      · exact P.notMem_ends_of_minimal hst (by omega) he₀ hv hes.symm hve.symm hmin hj hf
          ((min_le_left _ _).trans_lt (lt_of_le_of_ne hs.1 hne'.1.symm))
          (h.trans_le (le_max_right _ _)) hmem
      · exact not_le.2 (hbE s ⟨j, hj, hmem⟩ h) hs.2
    · obtain ⟨a, ha, haE⟩ := (hE.exists_mem_Ioo_forall_lt hv'.1).1
      refine ⟨a, 1, ha.1.le, le_rfl, ⟨ha.2, hv'.2⟩, Or.inr rfl,
        fun s hs h => h.elim (fun h => absurd (h ▸ hs.1) (not_le.2 ha.1)) id,
        fun j hj hf s hs hmem => ?_⟩
      by_contra hne'
      push Not at hne'
      rcases lt_or_gt_of_ne hne'.2 with h | h
      · exact not_le.2 (haE s ⟨j, hj, hmem⟩ h) hs.1
      · exact P.notMem_ends_of_minimal hst (by omega) he₀ hv hes.symm hve.symm hmin hj hf
          ((min_le_right _ _).trans_lt h)
          ((lt_of_le_of_ne hs.2 hne'.1).trans_le (le_max_left _ _)) hmem
  obtain ⟨D, rfl, rfl, rfl⟩ := exists_capData k ha0 (hvI.1.trans hvI.2) hb1
  obtain ⟨D', rfl, hD'a, hD'b⟩ := exists_capData l (sub_nonneg.2 D.le_one)
    (sub_lt_sub_left D.lt 1) (sub_le_self 1 D.nonneg)
  let W : DoubleCell T := ⟨P.face 0, P.face 1, D, D', hne, hside, hD'a, hD'b⟩
  obtain ⟨Φ⟩ := W.exists_cellMap hM
  have heI : e₀ ∈ Icc D.a D.b :=
    hab.elim (fun h => h.symm ▸ left_mem_Icc.2 D.lt.le) fun h => h.symm ▸ right_mem_Icc.2 D.lt.le
  have hev : e₀ ≠ v := fun e => by
    rcases hab with h | h
    · exact hvI.1.ne (h.symm.trans e)
    · exact hvI.2.ne (e.symm.trans h)
  have hs01 : ∀ s ∈ Icc D'.a D'.b, 1 - s ∈ Icc D.a D.b := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hfree : ∀ j ≤ P.n, P.face j = W.f → ∀ s ∈ Icc D.a D.b, s ≠ e₀ →
      sideArc D.k s ∈ ({P.start j, P.finish j} : Set ℂ) → j = 0 := by
    intro j hj hf s hs hne' hmem
    obtain rfl := (hfree₀ j hj hf s hs hmem).resolve_left hne'
    exact P.eq_of_mem_ends hj (by omega) hf hmem (Or.inr hve) (hve ▸ hcv)
  -- the ends on the partner arc
  have hfree' : ∀ j ≤ P.n, P.face j = W.g → ∀ s ∈ Icc D'.a D'.b, s ≠ 1 - e₀ →
      (P.start j = sideArc D'.k s → j = 1) ∧ P.finish j ≠ sideArc D'.k s := by
    intro j hj hf s hs hne'
    have hs' := hs01 s hs
    have h01 : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne (by linarith [hs'.2, D.le_one]) fun e => hne' ?_,
        lt_of_le_of_ne (by linarith [hs'.1, D.nonneg]) fun e => hne' ?_⟩
      · linarith [hcor (1 - s) hs' (Or.inr (by linarith))]
      · linarith [hcor (1 - s) hs' (Or.inl (by linarith))]
    have hne'' : 1 - s ≠ e₀ := fun e => hne' (by linarith)
    constructor
    · intro h
      obtain ⟨m, rfl, hm, hme⟩ := P.exists_pred_of_start_eq hj h01.1 h01.2 h
        (show (W.f, D.k) ≠ (P.face j, D'.k) by rw [hf]; exact hne) (by rw [hf]; exact hside)
      rw [hfree m (by omega) hm _ hs' hne'' (Or.inr hme.symm)]
    · intro h
      obtain ⟨hjn, hm, hme⟩ := P.exists_succ_of_finish_eq hj h01.1 h01.2 h
        (show (W.f, D.k) ≠ (P.face j, D'.k) by rw [hf]; exact hne) (by rw [hf]; exact hside)
      have := hfree (j + 1) (by omega) hm _ hs' hne'' (Or.inl hme.symm)
      omega
  have hformf : ∀ j ≤ P.n, P.face j = W.f → j ≠ 0 →
      D.form (P.start j) ≤ 0 ∧ D.form (P.finish j) ≤ 0 := by
    intro j hj hf hj0
    have hkey : ∀ z ∈ ({P.start j, P.finish j} : Set ℂ),
        z ∉ sideArc D.k '' Ioo D.a D.b := by
      rintro z hz ⟨s, hs, rfl⟩
      refine hj0 (hfree j hj hf s (Ioo_subset_Icc_self hs) (fun e => ?_) hz)
      rcases hab with h | h
      · exact hs.1.ne (h.symm.trans e.symm)
      · exact hs.2.ne (e.trans h)
    exact ⟨D.form_nonpos (P.norm_start hj) (hkey _ (Or.inl rfl)),
      D.form_nonpos (P.norm_finish hj) (hkey _ (Or.inr rfl))⟩
  have hD'ne : ∀ s ∈ Ioo D'.a D'.b, s ≠ 1 - e₀ := fun s hs e => by
    rcases hab with h | h
    · exact hs.2.ne (by linarith)
    · exact hs.1.ne (by linarith)
  have hformg : ∀ j ≤ P.n, P.face j = W.g →
      (j ≠ 1 → D'.form (P.start j) ≤ 0) ∧ D'.form (P.finish j) ≤ 0 := by
    refine fun j hj hf => ⟨fun hj1 => D'.form_nonpos (P.norm_start hj) ?_,
      D'.form_nonpos (P.norm_finish hj) ?_⟩
    · rintro ⟨s, hs, e⟩
      exact hj1 ((hfree' j hj hf s (Ioo_subset_Icc_self hs) (hD'ne s hs)).1 e.symm)
    · rintro ⟨s, hs, e⟩
      exact (hfree' j hj hf s (Ioo_subset_Icc_self hs) (hD'ne s hs)).2 e.symm
  have hout : D'.form (P.finish 1) < 0 := by
    refine D'.form_neg (P.norm_finish hn) ?_
    rintro ⟨s, hs, e⟩
    exact (hfree' 1 hn rfl s hs fun e' => hmono (by rw [← e, e'])).2 e.symm
  -- the crossing of the partner chord
  obtain ⟨qb, hqb, hqb0, hqbc, hqbs, hspb, hregb, hzerob, hnegb⟩ := D'.exists_mem_chord
    (P.norm_start hn).le (P.norm_finish hn).le
    (hl ▸ D'.form_pos ⟨by linarith [hvI.2], by linarith [hvI.1]⟩) hout
  have hqbA : qb ∈ P.arc 1 := by rwa [hst 1 hn]
  have hRb : segment ℝ qb (P.finish 1) ⊆ P.arc 1 := by
    rw [hst 1 hn, hspb]
    exact subset_union_right
  -- the crosscut
  obtain ⟨xc, hxc, hPc, hNc, hxc'⟩ := Φ.exists_diameter heI
  obtain ⟨xb, hxb, hPb, hNb, -⟩ := Φ.exists_diameter (Ioo_subset_Icc_self hvI)
  obtain ⟨hA₁, hL₂, hL₂b⟩ := Φ.isArc_upper heI hvI hev hxc hxb hPc hPb
  obtain ⟨wb, hwb, hwbi, hNwb, hL₃, hL₃b, hL₃d⟩ := Φ.exists_lower hvI hxb hNb hqb hqb0
    (hl ▸ hregb) (hl ▸ hzerob)
  change Φ.P xc = sideArc D.k e₀ at hPc
  change Φ.N xc = sideArc D'.k (1 - e₀) at hNc
  change Φ.N xb = sideArc D'.k (1 - v) at hNb
  rw [← hl] at hL₃ hL₃b hL₃d
  rw [hes, hve, ← hst 0 (by omega)] at hA₁ hL₂ hL₂b
  set H : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im}
  set H' : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im}
  set L₂ := H ∩ Φ.P ⁻¹' P.arc 0 with hL₂e
  set L₃ := H' ∩ Φ.N ⁻¹' segment ℝ (P.start 1) qb with hL₃e
  have hL₂₃ : L₂ ∩ L₃ = {(xb : ℂ)} :=
    Subset.antisymm (fun z hz => hL₃d z hz.2 (by linarith [hz.1.1.2, hz.2.1.2]))
      (singleton_subset_iff.2 ⟨hL₂.right_mem, hL₃.left_mem⟩)
  have hL : Jordan.IsArc (L₂ ∪ L₃) xc wb := hL₂.union hL₃ hL₂₃
  have hLb : L₂ ∪ L₃ ⊆ ball (0 : ℂ) 1 ∪ {(xc : ℂ), wb} := by
    rintro z (hz | hz)
    · exact (hL₂b hz).imp_right fun h => Or.inl h
    · exact (hL₃b hz).imp_right fun h => Or.inr h
  have hxc1 : ‖(xc : ℂ)‖ = 1 := by
    have hni : ¬ e₀ ∈ Ioo D.a D.b := fun h => by
      rcases hab with e | e
      · exact h.1.ne e.symm
      · exact h.2.ne e
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_antisymm (abs_le.2 hxc) (not_lt.1 fun h => hni (hxc'.2 (abs_lt.1 h)))
  -- the other points
  set c := sideArc D'.k (1 - e₀) with hcdef
  have hcc : c ∈ segment ℝ D'.left D'.right := by
    rcases hab with h | h
    · rw [hcdef, show (1 : ℝ) - e₀ = D'.b by linarith]
      exact right_mem_segment ℝ _ _
    · rw [hcdef, show (1 : ℝ) - e₀ = D'.a by linarith]
      exact left_mem_segment ℝ _ _
  have hcn : ‖c‖ = 1 := mem_sphere_zero_iff_norm.1
    (sideArc_mem_sphere _ ⟨by linarith [he₀.2], by linarith [he₀.1]⟩)
  have hcqb : c ≠ qb := fun e => hqb.ne (e ▸ hcn)
  obtain ⟨m, hm⟩ := D'.interior_region_nonempty
  obtain ⟨hA, hAr, hAi⟩ := D'.isArc_bent hcc hqbc hm hcqb
  set A := segment ℝ c m ∪ segment ℝ m qb
  have hO : Disjoint (P.outside 0 1 ∪ discMap T W.g '' segment ℝ qb (P.finish 1)) W.openCell := by
    refine Disjoint.union_left (P.disjoint_outside_openCell hM hst W (fun j hj hjo hf => ?_)
      fun j hj hjo hf => ?_) (W.disjoint_openCell_image hM (hRb.trans (P.arc_subset_closedBall hn))
        (fun e x hx => ?_) fun _ => hnegb)
    · exact hformf j hj hf (by omega)
    · exact ⟨(hformg j hj hf).1 (by omega), (hformg j hj hf).2⟩
    · have h := hformf 1 hn e one_ne_zero
      exact D.form_nonpos_of_mem_segment h.1 h.2 (hst 1 hn ▸ hRb hx)
  have hiso := Φ.ambientIsotopic_push hM hO hA₁ hregb hL hLb hxc1 hwb (by simp) hwbi
    (by rw [hNc, hNwb]; exact hA) hAr (by rw [hNc, hNwb]; exact hAi)
  have hcar : P.carrier = P.outside 0 1 ∪ discMap T W.g '' segment ℝ qb (P.finish 1) ∪
      (discMap T W.f '' P.arc 0 ∪ discMap T W.g '' segment ℝ (P.start 1) qb) := by
    have h1 : P.arc 1 = segment ℝ (P.start 1) qb ∪ segment ℝ qb (P.finish 1) := by
      rw [hst 1 hn, hspb]
    have h0 : P.carrier = P.outside 0 1 ∪ discMap T W.f '' P.arc 0 ∪
        discMap T W.g '' P.arc 1 := by
      ext x
      simp only [carrier, outside, mem_iUnion, exists_prop, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hx⟩
        rcases eq_or_ne j 0 with rfl | h1
        · exact Or.inl (Or.inr hx)
        rcases eq_or_ne j 1 with rfl | h2
        · exact Or.inr hx
        exact Or.inl (Or.inl ⟨j, ⟨hj, by omega⟩, hx⟩)
      · rintro ((⟨j, ⟨hj, -⟩, hx⟩ | hx) | hx)
        exacts [⟨j, hj, hx⟩, ⟨0, by omega, hx⟩, ⟨1, hn, hx⟩]
    rw [h0, h1, image_union]
    ac_rfl
  rw [← hcar] at hiso
  have hnew : P.outside 0 1 ∪ discMap T W.g '' segment ℝ qb (P.finish 1) ∪ discMap T W.g '' A =
      P.outside 0 1 ∪ discMap T W.g '' (A ∪ segment ℝ qb (P.finish 1)) := by
    simp only [image_union, A]
    ac_rfl
  rw [hnew] at hiso
  -- the merged piece
  have hArn : ∀ x ∈ A, x ≠ c → x ≠ qb → ‖x‖ < 1 ∧ 0 < D'.form x := fun x hx h1 h2 => by
    have h := hAi ⟨hx, by simp [h1, h2]⟩
    rwa [D'.interior_region] at h
  have hmeet : A ∩ segment ℝ qb (P.finish 1) = {qb} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hA.right_mem, left_mem_segment ℝ _ _⟩)
    rintro x ⟨hx, hx'⟩
    by_contra h2
    rcases eq_or_ne x c with rfl | h1
    · exact hmono (eq_left_of_mem_segment (P.norm_finish hn) hqb
        (segment_symm ℝ qb _ ▸ hx') hcn).symm
    · exact not_le.2 (hArn x hx h1 h2).2 (hnegb x hx')
  have harc : Jordan.IsArc (A ∪ segment ℝ qb (P.finish 1)) c (P.finish 1) :=
    hA.union (Jordan.isArc_segment fun e => hqb.ne (e ▸ P.norm_finish hn)) hmeet
  have hball : A ∪ segment ℝ qb (P.finish 1) ⊆ ball (0 : ℂ) 1 ∪ {c, P.finish 1} := by
    intro x hx
    rcases hx with hx | hx
    · rcases eq_or_ne x c with rfl | h1
      · exact Or.inr (Or.inl rfl)
      rcases eq_or_ne x qb with rfl | h2
      · exact Or.inl (mem_ball_zero_iff.2 hqb)
      exact Or.inl (mem_ball_zero_iff.2 (hArn x hx h1 h2).1)
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 (P.arc_subset_closedBall hn (hRb hx)))
        with h | h
      · exact Or.inr (Or.inr (eq_left_of_mem_segment (P.norm_finish hn) hqb
          (segment_symm ℝ qb _ ▸ hx) h))
      · exact Or.inl (mem_ball_zero_iff.2 h)
  have hcc' : c ∈ range corner := by
    rw [hcdef]
    rcases he01 with rfl | rfl
    · exact ⟨D'.k + 1, by rw [sub_zero, sideArc_one]⟩
    · exact ⟨D'.k, by rw [sub_self, sideArc_zero]⟩
  have hd : ∀ j ≤ P.n, (j < 0 ∨ 1 < j) → P.face j = P.face 1 →
      (A ∪ segment ℝ qb (P.finish 1)) ∩ P.arc j ⊆ sphere (0 : ℂ) 1 := by
    rintro j hj hjo hf x ⟨hx | hx, hxj⟩
    · rcases eq_or_ne x c with rfl | h1
      · exact mem_sphere_zero_iff_norm.2 hcn
      rcases eq_or_ne x qb with rfl | h2
      · exact P.inter_subset 1 hn j hj (by omega) hf.symm ⟨hqbA, hxj⟩
      have h := hformg j hj hf
      exact absurd (D'.form_nonpos_of_mem_segment (h.1 (by omega)) h.2 (hst j hj ▸ hxj))
        (not_le.2 (hArn x hx h1 h2).2)
    · exact P.inter_subset 1 hn j hj (by omega) hf.symm ⟨hRb hx, hxj⟩
  obtain ⟨Q, hQn, hQc⟩ := P.exists_splice one_pos hn (Or.inl ⟨rfl, hcc'⟩) harc hball hd
  exact ⟨Q, hQn, hQc ▸ hiso⟩

/-- **The reduction.**  Every itinerary is ambient isotopic to a straight one without returning
pieces or without crossings, to a loop inside one face, or to a monogon. -/
theorem exists_reduced (hM : M.Finite) :
    (∃ Q : Itinerary T, Q.IsStraight ∧ (∀ j ≤ Q.n, Q.n ≠ 0 → ¬ Q.Returns j) ∧
      AmbientIsotopic M P.carrier Q.carrier) ∨
    (∃ C, IsFaceLoop T C ∧ AmbientIsotopic M P.carrier C) ∨
    ∃ Q : Itinerary T, Q.IsStraight ∧ Q.IsMonogon ∧ AmbientIsotopic M P.carrier Q.carrier := by
  classical
  induction hn : P.n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    obtain ⟨Q, hQn, -, -, -, hst, hPQ⟩ := P.exists_isStraight hM
    rw [hn] at hQn
    by_cases hred : ∀ j ≤ Q.n, Q.n ≠ 0 → ¬ Q.Returns j
    · exact Or.inl ⟨Q, hst, hred, hPQ⟩
    push Not at hred
    obtain ⟨j₀, hj₀, hn0, hr₀⟩ := hred
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
      ((Finset.range (Q.n + 1)).filter Q.Returns) Q.width
      ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hr₀⟩⟩
    obtain ⟨hi, hr⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_range] at hi
    have hmin' : ∀ j ≤ Q.n, Q.Returns j → Q.width i ≤ Q.width j := fun j hj h =>
      hmin j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
    have hrec : ∀ R : Itinerary T, R.n < n → AmbientIsotopic M Q.carrier R.carrier →
        (∃ Q : Itinerary T, Q.IsStraight ∧ (∀ j ≤ Q.n, Q.n ≠ 0 → ¬ Q.Returns j) ∧
          AmbientIsotopic M P.carrier Q.carrier) ∨
        (∃ C, IsFaceLoop T C ∧ AmbientIsotopic M P.carrier C) ∨
        ∃ Q : Itinerary T, Q.IsStraight ∧ Q.IsMonogon ∧
          AmbientIsotopic M P.carrier Q.carrier := by
      intro R hR hQR
      have hPR := exists_isotopy_trans hPQ hQR
      exact (ih R.n hR R rfl).imp
        (fun ⟨A, h1, h2, h3⟩ => ⟨A, h1, h2, exists_isotopy_trans hPR h3⟩)
        (Or.imp (fun ⟨C, h1, h3⟩ => ⟨C, h1, exists_isotopy_trans hPR h3⟩)
          fun ⟨A, h1, h2, h3⟩ => ⟨A, h1, h2, exists_isotopy_trans hPR h3⟩)
    rcases eq_or_ne i 0 with rfl | hi0
    · rcases Q.exists_lt_or_isMonogon_of_first hM hst (by omega) hr hmin' with ⟨R, hR, hQR⟩ | h
      · exact hrec R (by omega) hQR
      · exact Or.inr (Or.inr ⟨Q, hst, h, hPQ⟩)
    rcases eq_or_ne i Q.n with rfl | hin
    · have hrn : Q.reverse.n = Q.n := rfl
      have h0 : Q.reverse.Returns 0 := (Q.returns_reverse_iff 0).2 (by rwa [Nat.sub_zero])
      have hmr : ∀ j ≤ Q.reverse.n, Q.reverse.Returns j →
          Q.reverse.width 0 ≤ Q.reverse.width j := fun j hj h => by
        rw [width_reverse, width_reverse, Nat.sub_zero]
        exact hmin' _ (Nat.sub_le _ _) ((Q.returns_reverse_iff j).1 h)
      rcases Q.reverse.exists_lt_or_isMonogon_of_first hM (isStraight_reverse hst) (by omega) h0 hmr
        with ⟨R, hR, hQR⟩ | h
      · exact hrec R (by omega) (Q.carrier_reverse ▸ hQR)
      · exact Or.inr (Or.inr ⟨Q.reverse, isStraight_reverse hst, h,
          Q.carrier_reverse.symm ▸ hPQ⟩)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rcases Q.exists_lt_or_isFaceLoop_of_middle hM hst (by omega : m + 2 ≤ Q.n) hr hmin' with
        ⟨R, hR, hQR⟩ | ⟨C, hC, hQC⟩
      · exact hrec R (by omega) hQR
      · exact Or.inr (Or.inl ⟨C, hC, exists_isotopy_trans hPQ hQC⟩)

end Itinerary

end MarkedSurface
