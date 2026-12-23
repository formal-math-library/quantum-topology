/-
Sliding gluing rectangles off a set of whole lines.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.TraceMerge
import Canon.Lemmas.SkeinStructure.Guts.Arcs.TraceSplit
import Canon.Lemmas.SkeinStructure.Guts.ChordCells

/-!
# Sliding gluing rectangles off a track

Let an arc of a track run from a marked point to a crossing with a pair.  If the pair joins two
blocks they are glued.  Otherwise the block is cut along a straight chord from beside the marked
point to beside the near end of the pair's arc, enclosing the other arc of the pair, and glued
along the pair.  The chord meets fewer arcs of the track than the pair did, so crossings get
fewer, and in the end there are none.

## Main results

* `SkeinStructure.Guts.Blocks.HasTraces.exists_without_crossings`: blocks without crossings.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Disjoint proper arcs do not separate the ends of each other. -/
theorem IsProperArc.ends_iff_of_disjoint {α β : C(I, closedBall (0 : ℂ) 1)} (hα : IsProperArc α)
    (hβ : IsProperArc β) (hd : Disjoint (range α) (range β)) {a c : ℝ} (hac : a < c)
    (hc : c < a + 2 * π) (h0 : α 0 = anglePoint a) (h1 : α 1 = anglePoint c) :
    β 0 ∈ anglePoint '' Ioo a c ↔ β 1 ∈ anglePoint '' Ioo a c := by
  obtain ⟨Φ, hΦ, hΦα⟩ := exists_homeomorph_chord α hα.isEmbedding hα.norm_eq_one_iff
  have hne : ∀ z ∈ Φ '' range β,
      chordMap (α 0) (α 1) ((z : closedBall (0 : ℂ) 1) : ℂ) ≠ 0 := by
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨v, hv, hvw⟩ := hΦα.symm.subset
      (show Φ w ∈ {z : closedBall (0 : ℂ) 1 | chordMap (α 0) (α 1) z = 0} from h)
    exact disjoint_left.1 hd hv (Φ.injective hvw ▸ hw)
  have hend : ∀ s, s = 0 ∨ s = 1 → β s ∈ Φ '' range β := fun s hs =>
    ⟨β s, mem_range_self s, hΦ _ ((hβ.norm_eq_one_iff s).2 hs)⟩
  have hpos := chordMap_mul_pos
    ((isPreconnected_range β.continuous).image _ Φ.continuous.continuousOn)
    hne (hend 0 (Or.inl rfl)) (hend 1 (Or.inr rfl))
  have hiff : ∀ s, s = 0 ∨ s = 1 →
      (β s ∈ anglePoint '' Ioo a c ↔ chordMap (α 0) (α 1) (β s) < 0) := by
    intro s hs
    obtain ⟨θ, hθ, he⟩ := exists_anglePoint_eq ((hβ.norm_eq_one_iff s).2 hs) a
    have hsign := chordMap_exp_neg_iff hac hc hθ.1 hθ.2
    rw [← he, h0, h1]
    refine Iff.trans ?_ hsign.symm
    exact ⟨fun ⟨θ', hθ', he'⟩ => injOn_anglePoint a ⟨hθ'.1.le, hθ'.2.trans hc⟩ hθ he' ▸ hθ',
      fun h => ⟨θ, h, rfl⟩⟩
  rw [hiff 0 (Or.inl rfl), hiff 1 (Or.inr rfl)]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact iff_of_false h.not_gt h'.not_gt
  · exact iff_of_true h h'

/-- A chord meets a segment between two other points of the rim once at most, and then separates
its ends. -/
theorem chord_meets_segment {φ ψ : ℝ} (h1 : φ < ψ) (h2 : ψ < φ + 2 * π)
    {u v : closedBall (0 : ℂ) 1} (hu : ‖(u : ℂ)‖ = 1) (hv : ‖(v : ℂ)‖ = 1) (huv : u ≠ v)
    (hu' : u ≠ anglePoint φ ∧ u ≠ anglePoint ψ) (hv' : v ≠ anglePoint φ ∧ v ≠ anglePoint ψ)
    {z : closedBall (0 : ℂ) 1} (hz : chordMap u v z = 0)
    (hz' : chordMap (anglePoint φ) (anglePoint ψ) z = 0) :
    (∀ z' : closedBall (0 : ℂ) 1, chordMap u v z' = 0 →
      chordMap (anglePoint φ) (anglePoint ψ) z' = 0 → z' = z) ∧
    (u ∈ anglePoint '' Ioo φ ψ ↔ v ∉ anglePoint '' Ioo φ ψ) := by
  let p : ℂ := anglePoint φ
  let q : ℂ := anglePoint ψ
  have hpq : p ≠ q := fun he => by
    have := injOn_anglePoint φ ⟨le_rfl, by linarith⟩ ⟨h1.le, h2⟩ (Subtype.ext he)
    linarith
  have hne : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 →
      w ≠ anglePoint φ ∧ w ≠ anglePoint ψ → chordMap p q w ≠ 0 := fun w hw hw' =>
    chordMap_ne_zero (norm_anglePoint φ) (norm_anglePoint ψ) hpq hw
      (fun he => hw'.1 (Subtype.ext he)) fun he => hw'.2 (Subtype.ext he)
  have hA := hne u hu hu'
  have hB := hne v hv hv'
  have hline : ∀ z' : closedBall (0 : ℂ) 1, chordMap u v z' = 0 → chordMap p q z' = 0 →
      ∃ t ∈ Icc (0 : ℝ) 1, (z' : ℂ) = AffineMap.lineMap (u : ℂ) (v : ℂ) t ∧
        (1 - t) * chordMap p q u + t * chordMap p q v = 0 := by
    intro z' h h'
    have hs : (z' : ℂ) ∈ segment ℝ (u : ℂ) v :=
      setOf_chordMap_eq_zero hu hv (fun he => huv (Subtype.ext he)) ▸ ⟨z'.2, h⟩
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, he⟩ := hs
    exact ⟨t, ht, he.symm, by rw [← chordMap_lineMap, he]; exact h'⟩
  obtain ⟨t, ht, hzt, hsum⟩ := hline z hz hz'
  refine ⟨fun z' h h' => ?_, ?_⟩
  · obtain ⟨t', -, hzt', hsum'⟩ := hline z' h h'
    refine Subtype.ext ?_
    rw [hzt, hzt']
    congr 1
    by_contra hne'
    have he : chordMap p q v = chordMap p q u :=
      mul_left_cancel₀ (sub_ne_zero.2 hne') (by linarith)
    rw [he] at hsum
    exact hA (by linarith)
  · have hiff : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 →
        (w ∈ anglePoint '' Ioo φ ψ ↔ chordMap p q w < 0) := by
      intro w hw
      obtain ⟨θ, hθ, rfl⟩ := exists_anglePoint_eq hw φ
      refine Iff.trans ?_ (chordMap_exp_neg_iff h1 h2 hθ.1 hθ.2).symm
      exact ⟨fun ⟨θ', hθ', he⟩ => injOn_anglePoint φ ⟨hθ'.1.le, hθ'.2.trans h2⟩ hθ he ▸ hθ',
        fun h => ⟨θ, h, rfl⟩⟩
    rw [hiff u hu, hiff v hv]
    constructor
    · intro hn hn'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hn'.le,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) hn.le, ht.1, ht.2]
    · intro hn
      by_contra hn'
      rw [not_lt] at hn hn'
      nlinarith [mul_nonneg ht.1 hn, mul_nonneg (sub_nonneg.2 ht.2) hn',
        lt_of_le_of_ne hn hB.symm, lt_of_le_of_ne hn' hA.symm]

/-- An angle has angles of its own arbitrarily near on the left whose points miss a closed set
that its point misses. -/
theorem exists_left_nhds {S : Set (closedBall (0 : ℂ) 1)} (hS : IsClosed S) {a : ℝ}
    (ha : anglePoint a ∉ S) : ∃ ε > 0, ∀ θ ∈ Icc (a - ε) (a + ε), anglePoint θ ∉ S := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hS.isOpen_compl.preimage continuous_anglePoint) a ha
  refine ⟨ε / 2, half_pos hε, fun θ hθ => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hθ.1, hθ.2]

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} {K : Set X}

/-- The track has finitely many points on the rim. -/
theorem HasTraces.finite_rim {B : Blocks P W b k} (hK : B.HasTraces K) (r : Fin b) :
    {w ∈ B.track K r | ‖(w : ℂ)‖ = 1}.Finite := by
  obtain ⟨n, γ, hγ, -, -, htr⟩ := hK.exists_arcs r
  refine (finite_iUnion fun i => ((finite_singleton (1 : I)).insert 0).image (γ i)).subset ?_
  rintro w ⟨hw, hn⟩
  rw [htr, mem_iUnion] at hw
  obtain ⟨i, t, rfl⟩ := hw
  exact mem_iUnion.2 ⟨i, t, by simpa using ((hγ i).norm_eq_one_iff t).1 hn, rfl⟩

/-- A proper arc in a track has the points of one of its arcs. -/
theorem exists_range_eq {n : ℕ} {γ : Fin n → C(I, closedBall (0 : ℂ) 1)}
    (hγ : ∀ i, IsProperArc (γ i)) (hd : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    {α : C(I, closedBall (0 : ℂ) 1)} (hα : IsProperArc α) (hsub : range α ⊆ ⋃ i, range (γ i)) :
    ∃ i, range α ⊆ range (γ i) ∧
      ((α 0 = γ i 0 ∧ α 1 = γ i 1) ∨ (α 0 = γ i 1 ∧ α 1 = γ i 0)) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (mem_range_self (0 : I)))
  have hsub' : range α ⊆ range (γ i) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range α.continuous)
      (range (γ i)) (⋃ i' ∈ {i' | i' ≠ i}, range (γ i'))
      (isCompact_range (γ i).continuous).isClosed
      ((toFinite _).isClosed_biUnion fun i' _ => (isCompact_range (γ i').continuous).isClosed)
      (fun w hw => ?_) ?_).resolve_right fun hs => ?_
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 (hsub hw)
      by_cases he : i' = i
      · exact Or.inl (he ▸ hi')
      · exact Or.inr (mem_iUnion₂.2 ⟨i', he, hi'⟩)
    · refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
      obtain ⟨i', hi', hw'⟩ := mem_iUnion₂.1 hw.2.2
      exact disjoint_left.1 (hd hi') hw' hw.2.1
    · obtain ⟨i', hi', hw'⟩ := mem_iUnion₂.1 (hs (mem_range_self 0))
      exact disjoint_left.1 (hd hi') hw' hi
  refine ⟨i, hsub', ?_⟩
  obtain ⟨u, hu⟩ := hsub' (mem_range_self (0 : I))
  obtain ⟨v, hv⟩ := hsub' (mem_range_self (1 : I))
  have hu' := ((hγ i).norm_eq_one_iff u).1 (by rw [hu]; exact (hα.norm_eq_one_iff 0).2 (Or.inl rfl))
  have hv' := ((hγ i).norm_eq_one_iff v).1 (by rw [hv]; exact (hα.norm_eq_one_iff 1).2 (Or.inr rfl))
  have hne : α 0 ≠ α 1 := fun he => zero_ne_one (α := I) (hα.isEmbedding.injective he)
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  exacts [absurd (hu.symm.trans hv) hne, Or.inl ⟨hu.symm, hv.symm⟩, Or.inr ⟨hu.symm, hv.symm⟩,
    absurd (hu.symm.trans hv) hne]

/-- **A cut that exchanges crossings for fewer.**  A straight chord between the angles `φ` and
`ψ` is crossed by arcs of the track one of whose ends is on the arc `j` other than at `u`. -/
theorem HasTraces.exists_split_straight [T2Space X] {B : Blocks P W b k} (hK : B.HasTraces K)
    {r : Fin b} {φ ψ : ℝ} (h1 : φ < ψ) (h2 : ψ < φ + 2 * π)
    (hφ : ∀ j, B.owner j = r → anglePoint φ ∉ range (B.arc j))
    (hψ : ∀ j, B.owner j = r → anglePoint ψ ∉ range (B.arc j))
    (hφK : anglePoint φ ∉ B.track K r) (hψK : anglePoint ψ ∉ B.track K r)
    {j : Fin k × Bool} {u : I} (hj : B.owner j = r) (hju : (j, u) ∈ B.crossings K)
    (hsep : ∀ α : C(I, closedBall (0 : ℂ) 1), IsProperArc α → range α ⊆ B.track K r →
      α 0 ∉ anglePoint '' Ioo φ ψ → α 1 ∈ anglePoint '' Ioo φ ψ →
      ∃ u', u' ≠ u ∧ B.arc j u' = α 0) :
    ∃ F M, IsSplit B r φ ψ F M ∧ F.HasTraces K ∧
      (F.crossings K).ncard + 2 ≤ (B.crossings K).ncard +
        2 * {t : I | (j, t) ∈ B.crossings K}.ncard := by
  classical
  obtain ⟨n, γ, hγ, hd, -, htr⟩ := hK.exists_arcs r
  obtain ⟨Φ, hΦ, hΦγ⟩ := exists_homeomorph_chords γ (fun i => (hγ i).isEmbedding)
    (fun i => (hγ i).norm_eq_one_iff) hd
  let p : ℂ := anglePoint φ
  let q : ℂ := anglePoint ψ
  have hpq : p ≠ q := fun he => by
    have := injOn_anglePoint φ ⟨le_rfl, by linarith⟩ ⟨h1.le, h2⟩ (Subtype.ext he)
    linarith
  have hseg : ∀ t : I, AffineMap.lineMap p q (t : ℝ) ∈ closedBall (0 : ℂ) 1 := fun t =>
    (convex_closedBall 0 1).lineMap_mem (anglePoint φ).2 (anglePoint ψ).2 t.2
  let line : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun t => ⟨AffineMap.lineMap p q (t : ℝ), hseg t⟩,
      (((AffineMap.lineMap p q : ℝ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional).comp
        continuous_subtype_val).subtype_mk _⟩
  let γ₀ : C(I, closedBall (0 : ℂ) 1) := ⟨fun t => Φ.symm (line t),
    Φ.symm.continuous.comp line.continuous⟩
  have hend : line 0 = anglePoint φ ∧ line 1 = anglePoint ψ :=
    ⟨Subtype.ext (by simp [line, p]), Subtype.ext (by simp [line, q])⟩
  have hfix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ.symm z = z := fun z hz => by
    rw [Φ.symm_apply_eq, hΦ z hz]
  have hγ₀ : IsProperArc γ₀ := by
    refine ⟨(γ₀.continuous.isClosedEmbedding fun t t' he => Subtype.ext
      (AffineMap.lineMap_injective ℝ hpq
        (congrArg Subtype.val (Φ.symm.injective he)))).isEmbedding, fun t => ?_⟩
    show ‖(Φ.symm (line t) : ℂ)‖ = 1 ↔ _
    rw [norm_eq_one_iff_of_fix hfix]
    constructor
    · intro hn
      by_contra hne
      rw [not_or] at hne
      have hin : AffineMap.lineMap p q (t : ℝ) ∈ openSegment ℝ p q := by
        rw [openSegment_eq_image_lineMap]
        exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 hne.1, unitInterval.lt_one_iff_ne_one.2 hne.2⟩,
          rfl⟩
      exact (mem_ball_zero_iff.1 ((interior_closedBall (0 : ℂ) one_ne_zero).subset
        ((strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset (anglePoint φ).2
          (anglePoint ψ).2 hpq hin))).ne hn
    · rintro (rfl | rfl)
      · rw [hend.1]; exact norm_anglePoint φ
      · rw [hend.2]; exact norm_anglePoint ψ
  have hline : ∀ z ∈ range γ₀, chordMap p q (Φ z) = 0 := by
    rintro _ ⟨t, rfl⟩
    show chordMap p q (Φ (Φ.symm (line t))) = 0
    rw [Φ.apply_symm_apply]
    have : ((line t : closedBall (0 : ℂ) 1) : ℂ) ∈
        closedBall (0 : ℂ) 1 ∩ {z | chordMap p q z = 0} := by
      rw [setOf_chordMap_eq_zero (norm_anglePoint φ) (norm_anglePoint ψ) hpq,
        segment_eq_image_lineMap]
      exact ⟨t, t.2, rfl⟩
    exact this.2
  have hoff : ∀ w ∈ B.track K r, w ≠ anglePoint φ ∧ w ≠ anglePoint ψ := fun w hw =>
    ⟨fun he => hφK (he ▸ hw), fun he => hψK (he ▸ hw)⟩
  have hmeet : ∀ α : C(I, closedBall (0 : ℂ) 1), IsProperArc α → range α ⊆ B.track K r →
      (∀ t t', α t ∈ range γ₀ → α t' ∈ range γ₀ → t = t') ∧
      ∀ t, α t ∈ range γ₀ →
        (α 0 ∈ anglePoint '' Ioo φ ψ ↔ α 1 ∉ anglePoint '' Ioo φ ψ) := by
    intro α hα hsub
    obtain ⟨i, hi, hends⟩ := exists_range_eq hγ hd hα (hsub.trans htr.subset)
    have hz : ∀ t, chordMap (α 0) (α 1) (Φ (α t)) = 0 := fun t => by
      have h : chordMap (γ i 0) (γ i 1) (Φ (α t)) = 0 :=
        (hΦγ i).subset ⟨α t, hi (mem_range_self t), rfl⟩
      rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
      · exact h
      · rw [chordMap_swap, h, neg_zero]
    have key := fun t (ht : α t ∈ range γ₀) => chord_meets_segment h1 h2
      ((hα.norm_eq_one_iff 0).2 (Or.inl rfl)) ((hα.norm_eq_one_iff 1).2 (Or.inr rfl))
      (fun he => zero_ne_one (α := I) (hα.isEmbedding.injective he))
      (hoff _ (hsub (mem_range_self 0))) (hoff _ (hsub (mem_range_self 1))) (hz t) (hline _ ht)
    exact ⟨fun t t' ht ht' => hα.isEmbedding.injective
      (Φ.injective ((key t' ht').1 _ (hz t) (hline _ ht))), fun t ht => (key t ht).2⟩
  obtain ⟨F, M, h, -, hFK, hcard⟩ := hK.exists_split_across r h1 h2 hφ hψ γ₀ hγ₀
    (by show Φ.symm _ = _; rw [hend.1, hfix _ (norm_anglePoint φ)])
    (by show Φ.symm _ = _; rw [hend.2, hfix _ (norm_anglePoint ψ)]) hφK hψK hmeet
  refine ⟨F, M, h, hFK, ?_⟩
  rw [hcard]
  have hT : {t : I | (j, t) ∈ B.crossings K}.Finite :=
    hK.finite_crossings.preimage fun _ _ _ _ he => congrArg Prod.snd he
  -- each meeting gives a crossing on the arc, other than the given one
  have hout : ∀ w ∈ B.track K r ∩ range γ₀, ∃ u', u' ≠ u ∧ (j, u') ∈ B.crossings K ∧
      ∃ i, w ∈ range (γ i) ∧ B.arc j u' ∈ range (γ i) := by
    rintro w ⟨hw, hw₀⟩
    have hw' := htr.subset hw
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw'
    have hγK : range (γ i) ⊆ B.track K r := htr ▸ subset_iUnion (fun i => range (γ i)) i
    have hiff := (hmeet (γ i) (hγ i) hγK).2 t hw₀
    by_cases h0 : γ i 0 ∈ anglePoint '' Ioo φ ψ
    · let δ : C(I, closedBall (0 : ℂ) 1) := (γ i).comp ⟨σ, unitInterval.continuous_symm⟩
      have hδ : IsProperArc δ := ⟨(hγ i).isEmbedding.comp unitInterval.symmHomeomorph.isEmbedding,
        fun v => ((hγ i).norm_eq_one_iff _).trans (by simp [or_comm])⟩
      obtain ⟨u', hne, hu'⟩ := hsep δ hδ (fun _ ⟨v, hv⟩ => hγK ⟨σ v, hv⟩)
        (by simpa [δ] using hiff.1 h0) (by simpa [δ] using h0)
      refine ⟨u', hne, ?_, i, mem_range_self t, ⟨σ 0, hu'.symm⟩⟩
      show B.arc j u' ∈ B.track K (B.owner j)
      rw [hj, hu']
      exact hγK ⟨σ 0, rfl⟩
    · obtain ⟨u', hne, hu'⟩ := hsep (γ i) (hγ i) hγK h0
        (not_not.1 fun h1' => h0 (hiff.2 h1'))
      refine ⟨u', hne, ?_, i, mem_range_self t, ⟨0, hu'.symm⟩⟩
      show B.arc j u' ∈ B.track K (B.owner j)
      rw [hj, hu']
      exact hγK (mem_range_self 0)
  choose out hne hmem idx hidx hidx' using hout
  have hle : (B.track K r ∩ range γ₀).ncard ≤ ({t : I | (j, t) ∈ B.crossings K} \ {u}).ncard := by
    refine ncard_le_ncard_of_injOn (fun w => if hw : w ∈ B.track K r ∩ range γ₀ then out w hw
      else u) (fun w hw => ?_) (fun w hw w' hw' he => ?_) hT.sdiff
    · rw [dif_pos hw]
      exact ⟨hmem w hw, hne w hw⟩
    · simp only [dif_pos hw, dif_pos hw'] at he
      obtain ⟨t, ht⟩ := hidx w hw
      obtain ⟨t', ht'⟩ := hidx w' hw'
      have hii : idx w hw = idx w' hw' := by
        by_contra hii
        exact disjoint_left.1 (hd hii) (he ▸ hidx' w hw) (hidx' w' hw')
      rw [← ht, ← ht', hii]
      rw [hii] at ht
      rw [(hmeet _ (hγ _) (htr ▸ subset_iUnion (fun i => range (γ i)) _)).1 t t'
        (by rw [ht]; exact hw.2) (by rw [ht']; exact hw'.2)]
  have := ncard_sdiff_singleton_add_one (s := {t : I | (j, t) ∈ B.crossings K}) hju hT
  omega

/-- **A step of sliding**: when there is a crossing, other blocks have fewer. -/
theorem HasTraces.exists_fewer [T2Space X] {B : Blocks P W b k} (hK : B.HasTraces K)
    (hne : (B.crossings K).Nonempty) :
    ∃ (b' k' : ℕ) (B' : Blocks P W b' k'), B'.HasTraces K ∧ (k' : ℤ) - b' = k - b ∧
      (B'.crossings K).ncard < (B.crossings K).ncard := by
  classical
  obtain ⟨r, δ, hδ, hδK, hmark, ⟨i, o⟩, u, hj, hu0, hu1, hu⟩ := hK.exists_marked_crossing hne
  have hju : ((i, o), u) ∈ B.crossings K := by
    show B.arc (i, o) u ∈ B.track K (B.owner (i, o))
    rw [hj, hu]
    exact hδK (mem_range_self 1)
  by_cases hdiff : B.owner (i, false) ≠ B.owner (i, true)
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ r).elim0
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ i).elim0
    obtain ⟨C, M, hC, -⟩ := B.exists_merge i hdiff
    refine ⟨b, k, C, hK.merge hC, by push_cast; ring, ?_⟩
    rw [hC.ncard_crossings (hC.saturated_coarse hK.mem_iff) hK.finite_crossings]
    have : 0 < {p ∈ B.crossings K | p.1.1 = i}.ncard :=
      (ncard_pos (hK.finite_crossings.subset fun p hp => hp.1)).2 ⟨_, hju, rfl⟩
    omega
  rw [not_ne_iff] at hdiff
  have hj' : B.owner (i, !o) = r := by
    cases o
    · exact hdiff.symm.trans hj
    · exact hdiff.trans hj
  -- angles from the marked point
  obtain ⟨μ, -, hμ⟩ := exists_anglePoint_eq ((hδ.norm_eq_one_iff 0).2 (Or.inl rfl)) 0
  have hlift : ∀ o', B.owner (i, o') = r → ∃ A L : ℝ, A ≠ L ∧
      (∀ t, B.arc (i, o') t = rimArc A L t) ∧ uIcc A L ⊆ Ioo μ (μ + 2 * π) := by
    intro o' ho'
    obtain ⟨m, hm⟩ := exists_shift (le_refl μ) (a := B.first (i, o')) (b := B.last (i, o')) (by
      rw [← range_rimArc, Icc_self, image_singleton, disjoint_singleton_right, hμ]
      exact hmark.2 (i, o') ho')
    exact ⟨_, _, fun he => B.first_ne_last (i, o') (by linarith),
      fun t => (congrFun (rimArc_add_int _ _ m) t).symm, hm⟩
  obtain ⟨A, L, hAL, harc, hin⟩ := hlift o hj
  obtain ⟨A', L', -, harc', hin'⟩ := hlift (!o) hj'
  let a := min A L
  let c := max A L
  let a' := min A' L'
  let c' := max A' L'
  let ξ := A + (u : ℝ) * (L - A)
  have hu01 : (0 : ℝ) < u ∧ (u : ℝ) < 1 :=
    ⟨unitInterval.pos_iff_ne_zero.2 hu0, unitInterval.lt_one_iff_ne_one.2 hu1⟩
  have hξ : a < ξ ∧ ξ < c := by
    rcases lt_or_gt_of_ne hAL with h | h <;>
      simp only [a, c, ξ, min_eq_left h.le, max_eq_right h.le, min_eq_right h.le,
        max_eq_left h.le] <;> constructor <;> nlinarith
  have hac : μ < a ∧ c < μ + 2 * π :=
    ⟨lt_min (hin left_mem_uIcc).1 (hin right_mem_uIcc).1,
      max_lt (hin left_mem_uIcc).2 (hin right_mem_uIcc).2⟩
  have hac' : μ < a' ∧ c' < μ + 2 * π :=
    ⟨lt_min (hin' left_mem_uIcc).1 (hin' right_mem_uIcc).1,
      max_lt (hin' left_mem_uIcc).2 (hin' right_mem_uIcc).2⟩
  have hjθ : ∀ θ ∈ Icc a c, ∃ t, B.arc (i, o) t = anglePoint θ := by
    intro θ hθ
    have : anglePoint θ ∈ range (rimArc A L) := range_rimArc A L ▸ mem_image_of_mem _ hθ
    obtain ⟨t, ht⟩ := this
    exact ⟨t, (harc t).trans ht⟩
  have hapart : c' < a ∨ c < a' := by
    by_contra h
    simp only [not_or, not_lt] at h
    have hθ : max a a' ∈ Icc a c ∩ Icc a' c' :=
      ⟨⟨le_max_left _ _, max_le (le_max_of_le_left (min_le_left _ _)) h.2⟩,
        le_max_right _ _, max_le h.1 (le_max_of_le_left (min_le_left _ _))⟩
    have h' : anglePoint (max a a') ∈ range (rimArc A' L') :=
      range_rimArc A' L' ▸ mem_image_of_mem _ hθ.2
    obtain ⟨t, ht⟩ := hjθ _ hθ.1
    obtain ⟨t', ht'⟩ := h'
    have := (B.arc_eq_arc (hj.trans hj'.symm) (ht.trans ((harc' t').trans ht').symm)).1
    simp at this
  have hξpt : anglePoint ξ = δ 1 := by
    rw [← hu, harc]
    rfl
  -- neighbourhoods free of arcs and of the track
  let rim := {w ∈ B.track K r | ‖(w : ℂ)‖ = 1}
  let arcs := fun S : Set (Fin k × Bool) => ⋃ j ∈ {j | B.owner j = r ∧ j ∈ S}, range (B.arc j)
  have hclosed : ∀ S, IsClosed (arcs S) := fun S =>
    (toFinite _).isClosed_biUnion fun j _ => B.isClosed_range_arc j
  obtain ⟨ε₁, hε₁, hfree₁⟩ := exists_left_nhds (S := arcs univ ∪ (rim \ {δ 0})) (a := μ)
    ((hclosed univ).union (hK.finite_rim r).sdiff.isClosed) (by
      rw [hμ]
      rintro (h | h)
      · obtain ⟨j, ⟨hj, -⟩, ht⟩ := mem_iUnion₂.1 h
        exact hmark.2 j hj ht
      · exact h.2 rfl)
  have hnear : ∀ θ, (θ = a ∨ θ = c) →
      anglePoint θ ∉ arcs {(i, o)}ᶜ ∪ rim := by
    intro θ hθ h
    have hend : ∃ t : I, (t = 0 ∨ t = 1) ∧ B.arc (i, o) t = anglePoint θ := by
      have : θ = A ∨ θ = L := by
        rcases hθ with rfl | rfl
        exacts [min_choice A L, max_choice A L]
      rcases this with rfl | rfl
      exacts [⟨0, Or.inl rfl, by rw [harc, rimArc_zero]⟩, ⟨1, Or.inr rfl, by rw [harc, rimArc_one]⟩]
    obtain ⟨t, ht, hte⟩ := hend
    rcases h with h | h
    · obtain ⟨j, ⟨hjo, hjne⟩, t', ht'⟩ := mem_iUnion₂.1 h
      exact hjne (B.arc_eq_arc (hjo.trans hj.symm) (ht'.trans hte.symm)).1
    · have : ((i, o), t) ∈ B.crossings K := by
        show B.arc (i, o) t ∈ B.track K (B.owner (i, o))
        rw [hj, hte]
        exact h.1
      exact ht.elim (hK.crossing_inner this).1 (hK.crossing_inner this).2
  obtain ⟨ε₂, hε₂, hfree₂⟩ := exists_left_nhds
    ((hclosed _).union (hK.finite_rim r).isClosed) (hnear a (Or.inl rfl))
  obtain ⟨ε₃, hε₃, hfree₃⟩ := exists_left_nhds
    ((hclosed _).union (hK.finite_rim r).isClosed) (hnear c (Or.inr rfl))
  have hmulti : ∀ θ, θ ∈ Ioo μ (μ + 2 * π) → anglePoint θ ≠ δ 0 := fun θ hθ he => by
    have := injOn_anglePoint μ ⟨hθ.1.le, hθ.2⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩
      (he.trans hμ.symm)
    linarith [hθ.1]
  have hjout : ∀ θ ∈ Ioo μ (μ + 2 * π), θ ∉ Icc a c → anglePoint θ ∉ range (B.arc (i, o)) := by
    rintro θ hθ hθn ⟨t, ht⟩
    have : anglePoint θ ∈ anglePoint '' uIcc A L :=
      range_rimArc A L ▸ ⟨t, (harc t).symm.trans ht⟩
    obtain ⟨θ', hθ', he⟩ := this
    exact hθn (injOn_anglePoint μ ⟨(hin hθ').1.le, (hin hθ').2⟩ ⟨hθ.1.le, hθ.2⟩ he ▸ hθ')
  have hmark' : ∀ θ ∈ Icc (μ - ε₁) (μ + ε₁), anglePoint θ ≠ δ 0 →
      anglePoint θ ∉ B.track K r ∧ ∀ j, B.owner j = r → anglePoint θ ∉ range (B.arc j) := by
    intro θ hθ hne'
    exact ⟨fun hw => hfree₁ θ hθ (Or.inr ⟨⟨hw, norm_anglePoint θ⟩, hne'⟩),
      fun j hj ht => hfree₁ θ hθ (Or.inl (mem_iUnion₂.2 ⟨j, ⟨hj, mem_univ j⟩, ht⟩))⟩
  have hnear' : ∀ θ ∈ Icc (a - ε₂) (a + ε₂) ∪ Icc (c - ε₃) (c + ε₃),
      anglePoint θ ∉ B.track K r ∧
      (anglePoint θ ∉ range (B.arc (i, o)) →
        ∀ j, B.owner j = r → anglePoint θ ∉ range (B.arc j)) := by
    intro θ hθ
    have : anglePoint θ ∉ arcs {(i, o)}ᶜ ∪ rim := hθ.elim (hfree₂ θ) (hfree₃ θ)
    refine ⟨fun hw => this (Or.inr ⟨hw, norm_anglePoint θ⟩), fun hjo j hj ht => ?_⟩
    by_cases he : j = (i, o)
    · exact hjo (he ▸ ht)
    · exact this (Or.inl (mem_iUnion₂.2 ⟨j, ⟨hj, he⟩, ht⟩))
  -- the two angles of the chord
  obtain ⟨φ, ψ, hφψ, hψφ, hφo, hψo, hφK, hψK, hinside, houtside, hsubI, hξout, hbeside⟩ :
      ∃ φ ψ, φ < ψ ∧ ψ < φ + 2 * π ∧ (∀ j, B.owner j = r → anglePoint φ ∉ range (B.arc j)) ∧
        (∀ j, B.owner j = r → anglePoint ψ ∉ range (B.arc j)) ∧
        anglePoint φ ∉ B.track K r ∧ anglePoint ψ ∉ B.track K r ∧ Icc a' c' ⊆ Icc φ ψ ∧
        (∃ θ ∈ Icc ψ (φ + 2 * π), B.arc (i, o) 0 = anglePoint θ) ∧
        Ioo φ ψ ⊆ Ioo μ (μ + 2 * π) ∧ ξ ∉ Ioo φ ψ ∧
        ∀ θ₀ ∈ Ioo μ (μ + 2 * π), anglePoint θ₀ ∈ B.track K r → θ₀ ∉ Ioo φ ψ →
          ∀ θ₁ ∈ Ioo φ ψ, (θ₁ ∈ Ioo μ ξ ↔ θ₀ ∈ Ioo μ ξ) → θ₀ ∈ Icc a c := by
    have hA : B.arc (i, o) 0 = anglePoint A := by rw [harc, rimArc_zero]
    have hAc : a ≤ A ∧ A ≤ c := ⟨min_le_left _ _, le_max_left _ _⟩
    rcases hapart with h | h
    · let φ := μ + min ε₁ ((a' - μ) / 2)
      let ψ := a - min ε₂ ((a - c') / 2)
      have d1 : 0 < min ε₁ ((a' - μ) / 2) := lt_min hε₁ (by linarith [hac'.1])
      have d2 : 0 < min ε₂ ((a - c') / 2) := lt_min hε₂ (by linarith)
      have e1 := min_le_right ε₁ ((a' - μ) / 2)
      have e2 := min_le_right ε₂ ((a - c') / 2)
      have e1' := min_le_left ε₁ ((a' - μ) / 2)
      have e2' := min_le_left ε₂ ((a - c') / 2)
      have hc'a' : a' ≤ c' := min_le_max
      have hφ' : μ < φ ∧ φ < a' := ⟨by simp only [φ]; linarith,
        by simp only [φ]; linarith [hac'.1]⟩
      have hψ' : c' < ψ ∧ ψ < a := ⟨by simp only [ψ]; linarith, by simp only [ψ]; linarith⟩
      have hφI : φ ∈ Ioo μ (μ + 2 * π) := ⟨hφ'.1, by linarith [hac'.2]⟩
      have hψI : ψ ∈ Ioo μ (μ + 2 * π) := ⟨by linarith [hac'.1], by linarith [hac.2, hξ.1, hξ.2]⟩
      obtain ⟨hφK, hφo⟩ := hmark' φ ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
        (hmulti φ hφI)
      obtain ⟨hψK, hψo⟩ := hnear' ψ (Or.inl ⟨by simp only [ψ]; linarith,
        by simp only [ψ]; linarith⟩)
      refine ⟨φ, ψ, by linarith, by linarith [hψI.2, hφ'.1], hφo,
        hψo (hjout ψ hψI fun h' => by linarith [h'.1, hψ'.2]), hφK, hψK,
        Icc_subset_Icc hφ'.2.le hψ'.1.le,
        ⟨A, ⟨by linarith [hAc.1], by linarith [hAc.2, hac.2, hφ'.1]⟩, hA⟩,
        Ioo_subset_Ioo hφI.1.le hψI.2.le, fun h' => by linarith [h'.2, hξ.1], ?_⟩
      intro θ₀ hθ₀ hK₀ hn θ₁ hθ₁ hside
      refine ⟨?_, ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        rcases le_or_gt θ₀ φ with hle | hgt
        · exact (hmark' θ₀ ⟨by linarith [hθ₀.1], le_trans hle (by simp only [φ]; linarith)⟩
            (hmulti θ₀ hθ₀)).1 hK₀
        rcases lt_or_ge θ₀ ψ with hlt' | hge
        · exact hn ⟨hgt, hlt'⟩
        · exact (hnear' θ₀ (Or.inl ⟨le_trans (by simp only [ψ]; linarith) hge,
            by linarith⟩)).1 hK₀
      · exact ((hside.1 ⟨by linarith [hθ₁.1], by linarith [hθ₁.2, hξ.1]⟩).2.trans hξ.2).le
    · let φ := c + min ε₃ ((a' - c) / 2)
      let ψ := μ + 2 * π - min ε₁ ((μ + 2 * π - c') / 2)
      have d1 : 0 < min ε₃ ((a' - c) / 2) := lt_min hε₃ (by linarith)
      have d2 : 0 < min ε₁ ((μ + 2 * π - c') / 2) := lt_min hε₁ (by linarith [hac'.2])
      have e1 := min_le_right ε₃ ((a' - c) / 2)
      have e2 := min_le_right ε₁ ((μ + 2 * π - c') / 2)
      have e1' := min_le_left ε₃ ((a' - c) / 2)
      have e2' := min_le_left ε₁ ((μ + 2 * π - c') / 2)
      have hc'a' : a' ≤ c' := min_le_max
      have hφ' : c < φ ∧ φ < a' := ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
      have hψ' : c' < ψ ∧ ψ < μ + 2 * π := ⟨by simp only [ψ]; linarith [hac'.2],
        by simp only [ψ]; linarith⟩
      have hφI : φ ∈ Ioo μ (μ + 2 * π) :=
        ⟨by linarith [hac.1, hξ.1, hξ.2], by linarith [hac'.2]⟩
      have hψI : ψ ∈ Ioo μ (μ + 2 * π) := ⟨by linarith [hac'.1], hψ'.2⟩
      have hψm : anglePoint (ψ - 2 * π) = anglePoint ψ := by
        conv_rhs => rw [← sub_add_cancel ψ (2 * π), anglePoint_add_two_pi]
      obtain ⟨hψK, hψo⟩ := hmark' (ψ - 2 * π) ⟨by simp only [ψ]; linarith,
        by simp only [ψ]; linarith⟩ (hψm ▸ hmulti ψ hψI)
      rw [hψm] at hψK hψo
      obtain ⟨hφK, hφo⟩ := hnear' φ (Or.inr ⟨by simp only [φ]; linarith,
        by simp only [φ]; linarith⟩)
      refine ⟨φ, ψ, by linarith, by linarith [hψI.2, hφI.1],
        hφo (hjout φ hφI fun h' => by linarith [h'.2, hφ'.1]), hψo, hφK, hψK,
        Icc_subset_Icc hφ'.2.le hψ'.1.le,
        ⟨A + 2 * π, ⟨by linarith [hAc.1, hac.1, hψ'.2], by linarith [hAc.2, hφ'.1]⟩, by
          rw [hA, anglePoint_add_two_pi]⟩,
        Ioo_subset_Ioo hφI.1.le hψI.2.le, fun h' => by linarith [h'.1, hξ.2], ?_⟩
      intro θ₀ hθ₀ hK₀ hn θ₁ hθ₁ hside
      refine ⟨?_, ?_⟩
      · have : ¬ θ₀ < ξ := fun hlt => by
          have := (hside.2 ⟨hθ₀.1, hlt⟩).2
          linarith [hθ₁.1, hξ.2]
        linarith [not_lt.1 this, hξ.1]
      · by_contra hlt
        rw [not_le] at hlt
        rcases le_or_gt θ₀ φ with hle | hgt
        · exact (hnear' θ₀ (Or.inr ⟨by linarith, le_trans hle (by simp only [φ]; linarith)⟩)).1
            hK₀
        rcases lt_or_ge θ₀ ψ with hlt' | hge
        · exact hn ⟨hgt, hlt'⟩
        · have hm : anglePoint (θ₀ - 2 * π) = anglePoint θ₀ := by
            conv_rhs => rw [← sub_add_cancel θ₀ (2 * π), anglePoint_add_two_pi]
          exact (hmark' (θ₀ - 2 * π) ⟨by simp only [ψ] at hge; linarith, by linarith [hθ₀.2]⟩
            (hm ▸ hmulti θ₀ hθ₀)).1 (hm.symm ▸ hK₀)
  -- an arc across the chord ends on the arc of the pair
  have hsep : ∀ α : C(I, closedBall (0 : ℂ) 1), IsProperArc α → range α ⊆ B.track K r →
      α 0 ∉ anglePoint '' Ioo φ ψ → α 1 ∈ anglePoint '' Ioo φ ψ →
      ∃ u', u' ≠ u ∧ B.arc (i, o) u' = α 0 := by
    intro α hα hαK hout hins
    obtain ⟨n, γ, hγ, hd, -, htr⟩ := hK.exists_arcs r
    obtain ⟨p, hp, hpe⟩ := exists_range_eq hγ hd hα (hαK.trans htr.subset)
    obtain ⟨q, hq, hqe⟩ := exists_range_eq hγ hd hδ (hδK.trans htr.subset)
    obtain ⟨θ₁, hθ₁, hα1⟩ := hins
    have hξI : ξ ∈ Ioo μ (μ + 2 * π) := ⟨by linarith [hac.1, hξ.1], by linarith [hac.2, hξ.2]⟩
    have hinj : ∀ θ ∈ Ioo μ (μ + 2 * π), ∀ θ' ∈ Ioo μ (μ + 2 * π),
        anglePoint θ = anglePoint θ' → θ = θ' := fun θ hθ θ' hθ' he =>
      injOn_anglePoint μ (Ioo_subset_Ico_self hθ) (Ioo_subset_Ico_self hθ') he
    have hmemI : ∀ θ ∈ Ioo μ (μ + 2 * π),
        (anglePoint θ ∈ anglePoint '' Ioo μ ξ ↔ θ ∈ Ioo μ ξ) := fun θ hθ =>
      ⟨fun ⟨θ', hθ', he⟩ => hinj θ' ⟨hθ'.1, hθ'.2.trans hξI.2⟩ θ hθ he ▸ hθ',
        fun h => ⟨θ, h, rfl⟩⟩
    have hpq : p ≠ q := by
      rintro rfl
      have : α 1 = δ 0 ∨ α 1 = δ 1 := by
        rcases hpe with ⟨-, x1⟩ | ⟨-, x1⟩ <;> rcases hqe with ⟨y0, y1⟩ | ⟨y0, y1⟩ <;>
          simp [x1, y0, y1]
      rcases this with he | he
      · exact hmulti θ₁ (hsubI hθ₁) (hα1.trans he)
      · exact hξout (hinj θ₁ (hsubI hθ₁) ξ hξI (hα1.trans (he.trans hξpt.symm)) ▸ hθ₁)
    have hdis : Disjoint (range δ) (range α) := (hd hpq.symm).mono hq hp
    have hne0 : ∀ t, α 0 ≠ δ t := fun t he =>
      disjoint_left.1 hdis (mem_range_self t) (he ▸ mem_range_self 0)
    obtain ⟨θ₀, hθ₀, hα0⟩ := exists_anglePoint_eq ((hα.norm_eq_one_iff 0).2 (Or.inl rfl)) μ
    have hθ₀' : θ₀ ∈ Ioo μ (μ + 2 * π) :=
      ⟨lt_of_le_of_ne hθ₀.1 fun he => hne0 0 (by rw [← hα0, ← he, hμ]), hθ₀.2⟩
    have hiff := hδ.ends_iff_of_disjoint hα hdis hξI.1 hξI.2 hμ.symm hξpt.symm
    rw [← hα0, ← hα1, hmemI θ₀ hθ₀', hmemI θ₁ (hsubI hθ₁)] at hiff
    obtain ⟨t, ht⟩ := hjθ θ₀ (hbeside θ₀ hθ₀' (hα0 ▸ hαK (mem_range_self 0))
      (fun h => hout (hα0 ▸ mem_image_of_mem _ h)) θ₁ hθ₁ hiff.symm)
    exact ⟨t, fun he => hne0 1 (by rw [← hα0, ← ht, he, hu]), ht.trans hα0⟩
  obtain ⟨F, M, hs, hFK, hle⟩ :=
    hK.exists_split_straight hφψ hψφ hφo hψo hφK hψK hj hju hsep
  have hne' : F.owner (i.castSucc, false) ≠ F.owner (i.castSucc, true) := by
    have h0 : B.arc (i, !o) 0 = anglePoint A' := by rw [harc', rimArc_zero]
    have h1 := (hs.arc_first hj' (hinside ⟨min_le_left _ _, le_max_left _ _⟩) h0).1
    obtain ⟨θ, hθ, hθe⟩ := houtside
    have h2 := hs.arc_last hj hθ hθe
    cases o <;> simp only [Bool.not_false, Bool.not_true] at h1
    · rw [h1, h2]; exact (Fin.castSucc_lt_last r).ne'
    · rw [h1, h2]; exact (Fin.castSucc_lt_last r).ne
  obtain ⟨C, M', hC, -⟩ := F.exists_merge i.castSucc hne'
  refine ⟨b, k, C, hFK.merge hC, rfl, ?_⟩
  have hcount := hC.ncard_crossings (hC.saturated_coarse hFK.mem_iff) hFK.finite_crossings
  rw [ncard_crossings_pair F hFK.mem_iff _ hFK.finite_crossings o] at hcount
  have hT : {t : I | ((i.castSucc, o), t) ∈ F.crossings K} =
      {t : I | ((i, o), t) ∈ B.crossings K} := by
    ext t
    have := hs.refines.crossing_iff hK.mem_iff i o t
    rwa [Fin.succAbove_last] at this
  rw [hT] at hcount
  omega

/-- **Blocks without crossings**, with as many pairs more than blocks. -/
theorem HasTraces.exists_without_crossings [T2Space X] {B : Blocks P W b k}
    (hK : B.HasTraces K) :
    ∃ (b' k' : ℕ) (B' : Blocks P W b' k'), B'.HasTraces K ∧ (k' : ℤ) - b' = k - b ∧
      B'.crossings K = ∅ := by
  induction hn : (B.crossings K).ncard using Nat.strong_induction_on generalizing b k with
  | _ n ih =>
    rcases (B.crossings K).eq_empty_or_nonempty with he | hne
    · exact ⟨b, k, B, hK, rfl, he⟩
    · obtain ⟨b₁, k₁, B₁, h₁, hkb, hlt⟩ := hK.exists_fewer hne
      obtain ⟨b', k', B', h', hkb', he⟩ := ih _ (hn ▸ hlt) h₁ rfl
      exact ⟨b', k', B', h', hkb'.trans hkb, he⟩

end Blocks

end SkeinStructure.Guts

end
