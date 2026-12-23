import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RegionSigns

/-!
# A region seen on the positive sides is a region of the crossing

An open connected set whose closure is compact and meets the crossing sets in two compact connected
parts, on the positive sides of both bands, is a region between these parts.

## Main results

* `Canon.Crossing.SeesRegion.exists_pieceRegion`
-/

noncomputable section

open Set Filter Function Topology

namespace Canon.Crossing

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}
  {W Q K U : Set X}

/-- An open connected set on the positive sides of two parts, the closure adding just these, is a
region of the crossing between them. -/
theorem SeesRegion.exists_pieceRegion (h : C.SeesRegion W Q K 1 1) (hW : IsCompact W)
    (hWO : W ⊆ O) (hU : IsOpen U) (hUc : IsConnected U) (hclU : closure U = W)
    (hUeq : W \ (S ∪ K) = U) (hQeq : W ∩ S = Q) (hKW : K ⊆ W) (hKT : K ⊆ T) (hQc : IsCompact Q)
    (hKc : IsCompact K) (hQconn : IsConnected Q) (hKconn : IsConnected K)
    (hQo : IsOpen (Subtype.val ⁻¹' (Q \ K) : Set (S ∩ O : Set X)))
    (hKo : IsOpen (Subtype.val ⁻¹' (K \ Q) : Set (T ∩ O : Set X)))
    (hS : ∀ y ∈ K, y ∉ Q → ∀ᶠ u in 𝓝 y, u ∉ S) (hne : (Q ∩ K).Nonempty) :
    ∃ R : C.PieceRegion, R.inner = U ∧ Subtype.val '' R.leftPart = Q ∧
      Subtype.val '' R.rightPart = K ∧ Subtype.val '' R.rim = Q ∩ K := by
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  have hQS : Q ⊆ S ∩ O := fun y hy => ⟨(hQeq.ge hy).2, hWO (hQeq.ge hy).1⟩
  have hKTO : K ⊆ T ∩ O := fun y hy => ⟨hKT hy, hWO (hKW hy)⟩
  have hQK : ∀ {y}, y ∈ S → y ∈ K → y ∈ Q := fun {y} hy hyK => hQeq.le ⟨hKW hyK, hy⟩
  have hmem : ∀ p : (S ∩ T ∩ O : Set X), (p : X) ∈ K → (p : X) ∈ Q ∩ K := fun p hp =>
    ⟨hQK p.2.1.1 hp, hp⟩
  set rim : Set (S ∩ T ∩ O : Set X) := Subtype.val ⁻¹' K
  have hrimimg : Subtype.val '' rim = Q ∩ K := by
    rw [Subtype.image_preimage_coe]
    exact Set.ext fun y => ⟨fun hy => ⟨hQK hy.1.1.1 hy.2, hy.2⟩,
      fun hy => ⟨⟨⟨(hQS hy.1).1, hKT hy.2⟩, (hQS hy.1).2⟩, hy.2⟩⟩
  have hclopen : IsClopen rim := by
    refine ⟨hKc.isClosed.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto p).eventually
      (h.tube p (hmem p hp))] with p' hp'
    show (p' : X) ∈ K
    rw [← C.tube_zero p']
    exact hp'.2.2.2 ⟨rfl, by simp⟩
  have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
  -- the width
  obtain ⟨w, hw, hw1, hbox⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ ∀ p ∈ rim, ∀ a b : Ioo (-1 : ℝ) 1,
      |(a : ℝ)| < w → |(b : ℝ)| < w →
        (C.tube (p, a, b) ∈ W ↔ 0 ≤ (a : ℝ) ∧ 0 ≤ (b : ℝ)) ∧
        (C.tube (p, a, b) ∈ Q ↔ (a : ℝ) = 0 ∧ 0 ≤ (b : ℝ)) ∧
        (C.tube (p, a, b) ∈ K ↔ (b : ℝ) = 0 ∧ 0 ≤ (a : ℝ)) := by
    have hev : ∀ᶠ ab in 𝓝 (o, o), ∀ p ∈ rim,
        (C.tube (p, ab) ∈ W ↔ 0 ≤ (ab.1 : ℝ) ∧ 0 ≤ (ab.2 : ℝ)) ∧
        (C.tube (p, ab) ∈ Q ↔ (ab.1 : ℝ) = 0 ∧ 0 ≤ (ab.2 : ℝ)) ∧
        (C.tube (p, ab) ∈ K ↔ (ab.2 : ℝ) = 0 ∧ 0 ≤ (ab.1 : ℝ)) := by
      refine hclopen.isClosed.isCompact.eventually_forall_of_forall_eventually fun p hp => ?_
      have hs : Tendsto Prod.swap (𝓝 ((o, o), p)) (𝓝 (p, o, o)) := continuous_swap.tendsto _
      filter_upwards [hs.eventually (h.tube p (hmem p hp))] with q hq
      simpa [Prod.swap] using hq
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min r 1 / 2, half_pos (lt_min hr one_pos), by linarith [min_le_right r 1],
      fun p hp a b ha hb => hball (y := (a, b)) ?_ p hp⟩
    rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [o, sub_zero]
    have := min_le_left r 1
    constructor <;> linarith
  have hfr : frontier U = Q ∪ K := by
    rw [hU.frontier_eq, hclU, ← hUeq, Set.sdiff_sdiff_right_self, inter_union_distrib_left, hQeq,
      inter_eq_right.2 hKW]
  have hpre : ∀ {B A : Set X}, A ⊆ B → Subtype.val '' (Subtype.val ⁻¹' A : Set B) = A :=
    fun hAB => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hAB]
  refine ⟨{
    rim := rim
    isClopen_rim := hclopen
    width := w
    width_pos := hw
    width_le := hw1
    leftPart := Subtype.val ⁻¹' Q
    rightPart := Subtype.val ⁻¹' K
    inner := U
    rim_nonempty := let ⟨y, hyQ, hyK⟩ := hne
      ⟨⟨y, ⟨(hQS hyQ).1, hKT hyK⟩, (hQS hyQ).2⟩, hyK⟩
    isCompact_leftPart := Subtype.isCompact_iff.2 (by rwa [hpre hQS])
    isCompact_rightPart := Subtype.isCompact_iff.2 (by rwa [hpre hKTO])
    isConnected_leftPart := ⟨let ⟨y, hy⟩ := hQconn.1; ⟨⟨y, hQS hy⟩, hy⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 (by rw [hpre hQS]; exact hQconn.2)⟩
    isConnected_rightPart := ⟨let ⟨y, hy⟩ := hKconn.1; ⟨⟨y, hKTO hy⟩, hy⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 (by rw [hpre hKTO]; exact hKconn.2)⟩
    isOpen_inner := hU
    isConnected_inner := hUc
    isCompact_closure := by rwa [hclU]
    closure_subset := by rwa [hclU]
    frontier_inner := by rw [hfr, hpre hQS, hpre hKTO]
    inter_parts := by rw [hpre hQS, hpre hKTO, hrimimg]
    crossLeft_mem_iff := fun p hp b hb => by
      refine ((hbox p hp o b (by simpa [o] using hw) hb).2.1).trans ?_
      exact and_iff_right rfl
    crossRight_mem_iff := fun p hp a ha => by
      refine ((hbox p hp a o ha (by simpa [o] using hw)).2.2).trans ?_
      exact and_iff_right rfl
    tube_mem_iff := fun p hp a b ha hb => by
      obtain ⟨h1, -, h3⟩ := hbox p hp a b ha hb
      rw [← hUeq, Set.mem_sdiff, mem_union, h1, C.tube_mem_left, h3]
      constructor
      · rintro ⟨⟨ha0, hb0⟩, hn⟩
        exact ⟨ha0.lt_of_ne fun e => hn (.inl e.symm),
          hb0.lt_of_ne fun e => hn (.inr ⟨e.symm, ha0⟩)⟩
      · rintro ⟨ha0, hb0⟩
        exact ⟨⟨ha0.le, hb0.le⟩, fun hn => hn.elim ha0.ne' fun e => hb0.ne' e.1⟩
    left_mem_iff := fun y hy hyr => ?_
    right_mem_iff := fun y hy hyr => ?_ }, rfl, hpre hQS, hpre hKTO, hrimimg⟩
  · rw [hrimimg] at hyr
    have hyK : (y : X) ∉ K := fun hK => hyr ⟨hy, hK⟩
    have hK : ∀ᶠ q in 𝓝 (y, o), C.left q ∉ K :=
      (C.isOpenEmbedding_left.continuous.tendsto' _ _ (C.left_zero y)).eventually
        (hKc.isClosed.isOpen_compl.mem_nhds hyK)
    have hq : ∀ᶠ q in 𝓝 (y, o), (q.1 : X) ∈ Q :=
      ((continuous_fst.tendsto (y, o)).eventually (hQo.mem_nhds ⟨hy, hyK⟩)).mono fun q hq => hq.1
    filter_upwards [h.left y hy, hK, hq] with q hq hqK hqQ
    rw [← hUeq, Set.mem_sdiff, mem_union, hq hqQ, C.left_mem_iff, one_mul]
    exact ⟨fun h' => h'.1.lt_of_ne fun e => h'.2 (.inl e.symm),
      fun h' => ⟨h'.le, fun hn => hn.elim h'.ne' hqK⟩⟩
  · rw [hrimimg] at hyr
    have hyQ : (y : X) ∉ Q := fun hQ => hyr ⟨hQ, hy⟩
    have hS' : ∀ᶠ q in 𝓝 (y, o), C.right q ∉ S :=
      (C.isOpenEmbedding_right.continuous.tendsto' _ _ (C.right_zero y)).eventually (hS _ hy hyQ)
    have hq : ∀ᶠ q in 𝓝 (y, o), (q.1 : X) ∈ K :=
      ((continuous_fst.tendsto (y, o)).eventually (hKo.mem_nhds ⟨hy, hyQ⟩)).mono fun q hq => hq.1
    filter_upwards [h.right y hy, hS', hq] with q hq hqS hqK
    rw [← hUeq, Set.mem_sdiff, mem_union, hq hqK, one_mul]
    refine ⟨fun h' => h'.1.lt_of_ne fun e => h'.2 (.inr ?_),
      fun h' => ⟨h'.le, fun hn => hn.elim hqS fun hK => h'.ne' ((C.right_mem_iff q).1 (hKT hK))⟩⟩
    rw [show q = (q.1, o) from Prod.ext rfl (Subtype.ext e.symm), C.right_zero]
    exact hqK

end Canon.Crossing

end
