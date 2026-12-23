/-
The transverse Markov theorem for polygonal links: a short edge at the start of an edge.
-/
import Canon.Lemmas.PLMarkov.Event
import Canon.Lemmas.PLMarkov.Transverse.InsertedVertex
import Canon.Lemmas.PLMarkov.Transverse.Resolution

/-!
# A short edge at the start of an edge

A new vertex `A + δ • w` just after the vertex `A`, in a rising direction that runs
counterclockwise about the axis, does not change the transverse class when `δ` is small: if the
edge at `A` is negative, the short edge is absorbed by the first tooth over it.

* `PolyLink.IsTransSawtooth.eq_or_contactIncrement_pos`,
  `PolyLink.IsTransSawtooth.contactIncrement_nonpos`: a sawtooth lies between the contact planes
  at the ends of its edge.
* `PolyLink.eventually_insertShort`: the short edge keeps a link embedded and transverse.
* `PolyLink.tSameClass_insertShort`: the short edge keeps the class.
-/

open Set Filter Topology Knot

noncomputable section

namespace PolyLink

variable {n : ℕ}

/-- The increment along a short vector. -/
theorem contactIncrement_add_smul (A w : R3) (δ : ℝ) :
    contactIncrement A (A + δ • w) = δ * (w 2 + cross2 A w) := by
  simp only [contactIncrement, cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The area about the axis along a short vector. -/
theorem cross2_add_smul (A w : R3) (δ : ℝ) : cross2 A (A + δ • w) = δ * cross2 A w := by
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point of a triangle in two parameters. -/
theorem exists_lineMap_lineMap_eq {a b c x : R3} (hx : x ∈ triangle a b c) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (AffineMap.lineMap a b s) c u = x := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hx
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
  · obtain ⟨rfl, rfl, rfl⟩ : α = 0 ∧ β = 0 ∧ γ = 1 := ⟨by linarith, by linarith, by linarith⟩
    exact ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, by simp⟩
  · refine ⟨β / (α + β), ⟨by positivity, (div_le_one h0).2 (by linarith)⟩, γ,
      ⟨hγ, by linarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module]
    obtain rfl : γ = 1 - α - β := by linarith
    match_scalars <;> field_simp <;> ring

/-- The two parameters give points of the triangle. -/
theorem lineMap_lineMap_mem_triangle {a b c : R3} {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (AffineMap.lineMap a b s) c u ∈ triangle a b c := by
  refine ⟨(1 - u) * (1 - s), (1 - u) * s, u,
    mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 hu.2) hs.1, hu.1,
    by ring, ?_⟩
  simp only [AffineMap.lineMap_apply_module]
  module

/-- Disjointness of two triangles is an open condition on their corners. -/
theorem isOpen_setOf_disjoint_triangles :
    IsOpen {z : (R3 × R3 × R3) × (R3 × R3 × R3) |
      Disjoint (triangle z.1.1 z.1.2.1 z.1.2.2) (triangle z.2.1 z.2.2.1 z.2.2.2)} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hev : ∀ᶠ w in 𝓝 z, ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      AffineMap.lineMap (AffineMap.lineMap w.1.1 w.1.2.1 q.1.1) w.1.2.2 q.1.2 ≠
        (AffineMap.lineMap (AffineMap.lineMap w.2.1 w.2.2.1 q.2.1) w.2.2.2 q.2.2 : R3) := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually fun q hq => ?_
    refine IsOpen.mem_nhds (isOpen_ne_fun ?_ ?_) ?_
    · simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · exact fun h => Set.disjoint_left.1 hz (lineMap_lineMap_mem_triangle hq.1.1 hq.1.2)
        (h ▸ lineMap_lineMap_mem_triangle hq.2.1 hq.2.2)
  filter_upwards [hev] with w hw
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨s, hs, u, hu, rfl⟩ := exists_lineMap_lineMap_eq hx
  obtain ⟨s', hs', u', hu', h⟩ := exists_lineMap_lineMap_eq hx'
  exact hw ((s, u), (s', u')) ⟨⟨hs, hu⟩, hs', hu'⟩ h.symm

/-- **A sawtooth is in front of the contact plane at the start of its edge.** -/
theorem IsTransSawtooth.eq_or_contactIncrement_pos {Q : PolyLink n} {A B : R3}
    {ts : List (R3 × ℝ)} {D : R3} (hs : IsTransSawtooth Q A B ts D)
    (hI : 0 < contactIncrement A B) {T : R3 × R3 × R3} (hT : T ∈ sawTeeth A B A ts D) {x : R3}
    (hx : x ∈ triangle T.1 T.2.2 T.2.1) : x = A ∨ 0 < contactIncrement A x := by
  obtain ⟨s, t, hs0, hst, -, e1, e2⟩ := hs.isSawtooth.exists_lineMap hT
  obtain ⟨hT1, hT2⟩ := hs.transverse T hT
  rw [e1] at hT1
  rw [e2] at hT2
  rw [contactIncrement_lineMap_left] at hT1
  rw [contactIncrement_swap (AffineMap.lineMap A B t), contactIncrement_lineMap_left] at hT2
  have hD : 0 < contactIncrement A T.2.1 := by
    by_contra hle
    have hle' := not_lt.1 hle
    have key : (t - s) * contactIncrement A T.2.1 =
        t * ((1 - s) * contactIncrement A T.2.1 + s * contactIncrement B T.2.1) -
          s * ((1 - t) * contactIncrement A T.2.1 + t * contactIncrement B T.2.1) := by ring
    nlinarith [mul_pos (lt_of_le_of_lt hs0 hst) hT1, mul_nonneg hs0 (neg_nonneg.2
      (le_of_lt (neg_pos.1 hT2))), sub_pos.2 hst]
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  rw [e1, e2, contactIncrement_combination _ _ _ _ hsum, contactIncrement_lineMap,
    contactIncrement_lineMap, contactIncrement_self]
  simp only [mul_zero, zero_add]
  have h1 : 0 ≤ s * contactIncrement A B := mul_nonneg hs0 hI.le
  have h2 : 0 < t * contactIncrement A B := mul_pos (lt_of_le_of_lt hs0 hst) hI
  rcases hb.eq_or_lt with rfl | hb0
  · rcases hc.eq_or_lt with rfl | hc0
    · obtain rfl : a = 1 := by linarith
      rcases hs0.eq_or_lt with rfl | hs0'
      · exact Or.inl (by simp)
      · exact Or.inr (by nlinarith [mul_pos hs0' hI])
    · exact Or.inr (by nlinarith [mul_pos hc0 hD, mul_nonneg ha h1])
  · exact Or.inr (by nlinarith [mul_pos hb0 h2, mul_nonneg hc hD.le, mul_nonneg ha h1])

/-- **A sawtooth is behind the contact plane at the end of its edge.** -/
theorem IsTransSawtooth.contactIncrement_nonpos {Q : PolyLink n} {A B : R3}
    {ts : List (R3 × ℝ)} {D : R3} (hs : IsTransSawtooth Q A B ts D)
    (hI : 0 < contactIncrement A B) {T : R3 × R3 × R3} (hT : T ∈ sawTeeth A B A ts D) {x : R3}
    (hx : x ∈ triangle T.1 T.2.2 T.2.1) : contactIncrement B x ≤ 0 := by
  obtain ⟨s, t, hs0, hst, ht1, e1, e2⟩ := hs.isSawtooth.exists_lineMap hT
  obtain ⟨hT1, hT2⟩ := hs.transverse T hT
  rw [e1, contactIncrement_lineMap_left] at hT1
  rw [e2, contactIncrement_swap (AffineMap.lineMap A B t), contactIncrement_lineMap_left] at hT2
  have hD : contactIncrement B T.2.1 ≤ 0 := by
    by_contra hle
    have hle' := not_le.1 hle
    nlinarith [mul_pos (sub_pos.2 hst) hle', mul_nonneg (sub_nonneg.2 ht1) hT1.le,
      mul_nonneg (sub_nonneg.2 (hst.le.trans ht1)) (le_of_lt hT2)]
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  rw [e1, e2, contactIncrement_combination _ _ _ _ hsum, contactIncrement_lineMap,
    contactIncrement_lineMap, contactIncrement_self, contactIncrement_swap A B]
  nlinarith [mul_nonneg ha (mul_nonneg (sub_nonneg.2 (hst.le.trans ht1)) hI.le),
    mul_nonneg hb (mul_nonneg (sub_nonneg.2 ht1) hI.le), mul_nonneg hc (neg_nonneg.2 hD)]

/-- A sawtooth moves into a link whose point set it meets only in the bases. -/
theorem IsTransSawtooth.of_free {Q Q' : PolyLink n} {A B : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth Q A B ts D)
    (h : ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ Q'.carrier →
      x ∈ segment ℝ T.1 T.2.2) : IsTransSawtooth Q' A B ts D :=
  ⟨⟨hs.isSawtooth.sorted, hs.isSawtooth.mem_Ioo, hs.isSawtooth.pos, h, hs.isSawtooth.disjoint⟩,
    hs.transverse⟩

/-- The teeth over a moving edge are continuously moving triangles. -/
theorem exists_sawTeeth_map {X : Type*} [TopologicalSpace X] {A B : X → R3} (hA : Continuous A)
    (hB : Continuous B) (D : R3) : ∀ (ts : List (R3 × ℝ)) {Y : X → R3}, Continuous Y →
      ∃ L : List (X → R3 × R3 × R3), (∀ f ∈ L, Continuous f) ∧
        ∀ p, sawTeeth (A p) (B p) (Y p) ts D = L.map fun f => f p := by
  intro ts
  induction ts with
  | nil =>
    intro Y hY
    refine ⟨[fun p => (Y p, D, B p)], ?_, fun p => by simp [sawTeeth]⟩
    simpa using hY.prodMk (continuous_const.prodMk hB)
  | cons q ts ih =>
    intro Y hY
    have hy : Continuous fun p => AffineMap.lineMap (A p) (B p) q.2 :=
      hA.lineMap hB continuous_const
    obtain ⟨L, hL, hL'⟩ := ih hy
    refine ⟨(fun p => (Y p, q.1, AffineMap.lineMap (A p) (B p) q.2)) :: L, ?_,
      fun p => by simp [sawTeeth, hL']⟩
    simp only [List.forall_mem_cons]
    exact ⟨hY.prodMk (continuous_const.prodMk hy), hL⟩

/-- Changing the end of the last segment of a path keeps the segments not ending there. -/
theorem mem_zip_of_snd_ne {B A A' : R3} {l : List R3} {e : R3 × R3}
    (h : e ∈ (B :: l).zip (l ++ [A])) (hne : e.2 ≠ A) : e ∈ (B :: l).zip (l ++ [A']) := by
  induction l generalizing B with
  | nil => simp_all
  | cons C l ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at h ⊢
    exact h.imp_right ih

/-! ### The short edge -/

section Short

variable {Q : ℝ → PolyLink n} {j : Fin n} {A B : ℝ → R3} {l : ℝ → List R3} {w : R3}

/-- **The short edge is inserted in a free triangle.** -/
theorem eventually_free_short (hQ : ContFamily Q) (hemb : (Q 0).Embedded)
    (hT : (Q 0).Transverse) (hA : Continuous A) (hB : Continuous B)
    (hrot : ∀ δ, (Q δ j).IsRotated (A δ :: B δ :: l δ)) (hw2 : 0 < w 2)
    (hw : 0 < cross2 (A 0) w) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ x ∈ triangle (A δ) (B δ) (A δ + δ • w), x ∈ (Q δ).carrier →
        x ∈ segment ℝ (A δ) (B δ)) ∧
      0 < contactIncrement (A δ) (A δ + δ • w) ∧
      contactIncrement (A δ) (A δ + δ • w) < contactIncrement (A δ) (B δ) ∧
      0 < contactIncrement (A δ + δ • w) (B δ) ∧ 0 < cross2 (A δ) (A δ + δ • w) := by
  have hC : Continuous fun δ : ℝ => A δ + δ • w := by fun_prop
  have hmem : ∀ δ, (A δ, B δ) ∈ (Q δ).edges := fun δ => mem_edges_of_isRotated (hrot δ)
  have hI0 := hT _ (hmem 0)
  set O : Set (ℝ × (R3 × R3)) := {z | Disjoint (triangle (A z.1) (B z.1) (A z.1 + z.1 • w))
    (triangle z.2.1 z.2.2 z.2.2)} with hO
  have hOo : IsOpen O := isOpen_setOf_disjoint_triangles.preimage
    (f := fun z : ℝ × (R3 × R3) =>
      ((A z.1, B z.1, A z.1 + z.1 • w), (z.2.1, z.2.2, z.2.2)))
    (((hA.comp continuous_fst).prodMk ((hB.comp continuous_fst).prodMk
      (hC.comp continuous_fst))).prodMk
      (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_snd.snd)))
  have hne : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ e ∈ (Q δ).edges, e ≠ (A δ, B δ) →
      e.2 = A δ ∨ B δ = e.1 ∨ (δ, e) ∈ O := by
    refine hQ.eventually_forall_ne hemb (U := fun δ => (A δ, B δ)) (hA.prodMk hB) hmem hOo
      fun e he hne => ?_
    rcases hemb.disjoint_or_consecutive (hmem 0) he (Ne.symm hne) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr (Set.disjoint_left.2 fun x hx hx' => h x ?_ ?_))
    · simp only [zero_smul, add_zero] at hx
      exact triangle_subset_segment (left_mem_segment ℝ _ _) hx
    · exact triangle_subset_segment (right_mem_segment ℝ _ _) hx'
  have hcI : ∀ᶠ δ in 𝓝 (0 : ℝ), contactIncrement (A δ) (A δ + δ • w) < contactIncrement (A δ) (B δ) ∧
      0 < contactIncrement (A δ + δ • w) (B δ) ∧ 0 < cross2 (A δ) w := by
    refine IsOpen.mem_nhds (((isOpen_lt (continuous_contactIncrement hA hC)
      (continuous_contactIncrement hA hB)).inter ((isOpen_lt continuous_const
      (continuous_contactIncrement hC hB)).inter (isOpen_lt continuous_const
      (continuous_cross2 hA continuous_const))))) ⟨?_, ?_, hw⟩
    · simpa [contactIncrement_self] using hI0
    · simpa using hI0
  filter_upwards [(hne.and (hcI.and (hQ.eventually_transverse hT))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ ⟨hne, ⟨hlt, hCB, hAw⟩, hTδ⟩ hδ
  have hδ0 : 0 < δ := hδ
  have hAC : 0 < contactIncrement (A δ) (A δ + δ • w) := by
    rw [contactIncrement_add_smul]
    exact mul_pos hδ0 (add_pos hw2 hAw)
  have hAB : 0 < contactIncrement (A δ) (B δ) := hTδ _ (hmem δ)
  refine ⟨?_, hAC, hlt, hCB, by rw [cross2_add_smul]; exact mul_pos hδ0 hAw⟩
  rintro x hx ⟨e, he, hxe⟩
  by_cases heq : e = (A δ, B δ)
  · subst heq
    exact hxe
  rcases hne e he heq with h | h | h
  · have hle : contactIncrement (A δ) x ≤ 0 :=
      h ▸ contactIncrement_nonpos_of_mem_segment (hTδ e he).le hxe
    rw [eq_of_mem_triangle_of_contactIncrement_nonpos hAB hAC hx hle]
    exact left_mem_segment ℝ _ _
  · have hge : 0 ≤ contactIncrement (B δ) x :=
      h ▸ contactIncrement_nonneg_of_mem_segment (hTδ e he).le hxe
    rw [eq_of_mem_triangle_of_contactIncrement_nonneg hAB hCB (mem_triangle_swap₁₂ hx) hge]
    exact right_mem_segment ℝ _ _
  · exact absurd (segment_subset_triangle _ _ _ hxe) (Set.disjoint_left.1 h hx)

/-- **The short edge keeps a link embedded and transverse.** -/
theorem eventually_insertShort (hQ : ContFamily Q) (hemb : (Q 0).Embedded)
    (hT : (Q 0).Transverse) (hA : Continuous A) (hB : Continuous B)
    (hrot : ∀ δ, (Q δ j).IsRotated (A δ :: B δ :: l δ)) (hw2 : 0 < w 2)
    (hw : 0 < cross2 (A 0) w) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Embedded (Function.update (Q δ) j (A δ :: (A δ + δ • w) :: B δ :: l δ)) ∧
        Transverse (Function.update (Q δ) j (A δ :: (A δ + δ • w) :: B δ :: l δ)) := by
  filter_upwards [eventually_free_short hQ hemb hT hA hB hrot hw2 hw,
    (hQ.eventually_embedded hemb).filter_mono nhdsWithin_le_nhds,
    (hQ.eventually_transverse hT).filter_mono nhdsWithin_le_nhds]
    with δ ⟨hfree, hAC, hlt, hCB, _⟩ he hTδ
  refine ⟨he.insert_of_increments (hrot δ) hfree ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one,
    by norm_num, by simp⟩ hAC hlt, fun e he' => ?_⟩
  rcases (mem_edges_insert he (hrot δ) _).1 he' with rfl | rfl | ⟨h, -⟩
  · exact hAC
  · exact hCB
  · exact hTδ e h

/-- No negative edge shades the moved negative edge if none shades the old one. -/
theorem eventually_not_shades_moved (hQ : ContFamily Q) (hadm : (Q 0).Admissible)
    (hA : Continuous A) (hB : Continuous B)
    (hrot : ∀ δ, (Q δ j).IsRotated (A δ :: B δ :: l δ)) (hw2 : 0 < w 2)
    (hneg : cross2 (A 0) (B 0) < 0) (hun : (Q 0).Unshaded (A 0, B 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ (Q δ).negEdges, e ≠ (A δ, B δ) →
      ¬ Shades e (A δ + δ • w, B δ) := by
  obtain ⟨ι, _, f, hf, hedges, hinj, hcons⟩ := hQ.exists_edgeIndex hadm.embedded
  have hC : Continuous fun δ : ℝ => A δ + δ • w := by fun_prop
  have hmem : ∀ δ, (A δ, B δ) ∈ (Q δ).edges := fun δ => mem_edges_of_isRotated (hrot δ)
  have hfm : ∀ δ a, f a δ ∈ (Q δ).edges := fun δ a => hedges δ ▸ mem_range_self a
  have hz : Continuous fun q : R3 => q 2 := PiLp.continuous_apply 2 _ 2
  obtain ⟨a₀, ha₀⟩ : (A 0, B 0) ∈ range fun a => f a 0 := hedges 0 ▸ hmem 0
  replace ha₀ : f a₀ 0 = (A 0, B 0) := ha₀
  have hev := eventually_eq_index hf hinj (hA.prodMk hB)
    (Eventually.of_forall fun δ => hedges δ ▸ hmem δ) ha₀
  have hbase : ∀ᶠ δ in 𝓝 (0 : ℝ), cross2 (A δ + δ • w) (B δ) < 0 ∧
      (A δ + δ • w) 2 < B δ 2 := by
    refine IsOpen.mem_nhds ((isOpen_lt (continuous_cross2 hC hB) continuous_const).inter
      (isOpen_lt (hz.comp hC) (hz.comp hB))) ⟨?_, ?_⟩
    · simpa using hneg
    · simpa using height_lt_of_clockwise (hadm.transverse _ (hmem 0)) hneg.le
  have key : ∀ a, ∀ᶠ δ in 𝓝[>] (0 : ℝ), f a δ ≠ f a₀ δ → cross2 (f a δ).1 (f a δ).2 < 0 →
      f a₀ δ = (A δ, B δ) → ¬ Shades (f a δ) (A δ + δ • w, B δ) := by
    intro a
    by_cases haa : a = a₀
    · exact Eventually.of_forall fun δ h => absurd (haa ▸ rfl) h
    rcases lt_or_gt_of_ne (hadm.axisGeneric _ (hfm 0 a)) with ha | ha
    swap
    · have hpos : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < cross2 (f a δ).1 (f a δ).2 :=
        (continuous_cross2 (hf a).fst (hf a).snd).continuousAt (Ioi_mem_nhds ha)
      exact (hpos.filter_mono nhdsWithin_le_nhds).mono fun δ hp _ h => absurd h hp.le.not_gt
    have hrise : ∀ᶠ δ in 𝓝 (0 : ℝ), (f a δ).1 2 < (f a δ).2 2 :=
      (isOpen_lt (hz.comp (hf a).fst) (hz.comp (hf a).snd)).mem_nhds
        (height_lt_of_clockwise (hadm.transverse _ (hfm 0 a)) ha.le)
    rcases hadm.embedded.disjoint_or_consecutive (hmem 0) (hfm 0 a)
      (fun h => haa (hinj (h.symm.trans ha₀.symm))) with h | h | h
    · filter_upwards [(hbase.and hrise).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with δ ⟨⟨hc, hup⟩, hr⟩ hδ _ _ heq
      refine not_shades_of_above hc.ne hup hr (Or.inr ?_)
      have h' := hcons a a₀ (h.trans (congrArg Prod.fst ha₀).symm) δ
      rw [h', heq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [mul_pos (show (0 : ℝ) < δ from hδ) hw2]
    · filter_upwards [(hbase.and hrise).filter_mono nhdsWithin_le_nhds]
        with δ ⟨⟨hc, hup⟩, hr⟩ _ _ heq
      refine not_shades_of_below hc.ne hup hr (Or.inl ?_)
      have h' := hcons a₀ a ((congrArg Prod.snd ha₀).trans h) δ
      rw [heq] at h'
      exact h'
    · refine ((eventually_not_shades_of_disjoint (hC.prodMk hB) (hf a) ?_ ?_).filter_mono
        nhdsWithin_le_nhds).mono fun δ hδ _ _ _ => hδ
      · simpa using h
      · simpa using hun _ ⟨hfm 0 a, ha⟩
  filter_upwards [eventually_all.2 key, hev.filter_mono nhdsWithin_le_nhds] with δ hk heq e he hne
  obtain ⟨a, rfl⟩ : e ∈ range fun a => f a δ := hedges δ ▸ he.1
  exact hk a (heq ▸ hne) he.2 heq

/-- The moved negative edge does not shade an edge that the old one does not shade. -/
theorem eventually_not_shades_by_moved (hQ : ContFamily Q) (hadm : (Q 0).Admissible)
    (hA : Continuous A) (hB : Continuous B)
    (hrot : ∀ δ, (Q δ j).IsRotated (A δ :: B δ :: l δ)) (hw2 : 0 < w 2)
    {U : ℝ → R3 × R3} (hU : Continuous U) (hUmem : ∀ δ, U δ ∈ (Q δ).edges)
    (hUneg : cross2 (U 0).1 (U 0).2 < 0) (hne : U 0 ≠ (A 0, B 0))
    (hun : (Q 0).Unshaded (U 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), cross2 (A δ + δ • w) (B δ) < 0 →
      ¬ Shades (A δ + δ • w, B δ) (U δ) := by
  have hC : Continuous fun δ : ℝ => A δ + δ • w := by fun_prop
  have hmem : ∀ δ, (A δ, B δ) ∈ (Q δ).edges := fun δ => mem_edges_of_isRotated (hrot δ)
  rcases lt_or_gt_of_ne (hadm.axisGeneric _ (hmem 0)) with hneg | hpos
  swap
  · have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < cross2 (A δ + δ • w) (B δ) :=
      (continuous_cross2 hC hB).continuousAt (Ioi_mem_nhds (by simpa using hpos))
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun δ hp h => absurd h hp.le.not_gt
  obtain ⟨ι, _, f, hf, hedges, hinj, hcons⟩ := hQ.exists_edgeIndex hadm.embedded
  obtain ⟨a₀, ha₀⟩ : (A 0, B 0) ∈ range fun a => f a 0 := hedges 0 ▸ hmem 0
  obtain ⟨a₁, ha₁⟩ : U 0 ∈ range fun a => f a 0 := hedges 0 ▸ hUmem 0
  have hev₀ := eventually_eq_index hf hinj (hA.prodMk hB)
    (Eventually.of_forall fun δ => hedges δ ▸ hmem δ) ha₀
  have hev₁ := eventually_eq_index hf hinj hU
    (Eventually.of_forall fun δ => hedges δ ▸ hUmem δ) ha₁
  have hz : Continuous fun q : R3 => q 2 := PiLp.continuous_apply 2 _ 2
  have hbase : ∀ᶠ δ in 𝓝 (0 : ℝ), (A δ + δ • w) 2 < B δ 2 ∧ (U δ).1 2 < (U δ).2 2 ∧
      cross2 (U δ).1 (U δ).2 ≠ 0 := by
    refine IsOpen.mem_nhds ((isOpen_lt (hz.comp hC) (hz.comp hB)).inter
      ((isOpen_lt (hz.comp hU.fst) (hz.comp hU.snd)).inter
        (isOpen_ne_fun (continuous_cross2 hU.fst hU.snd) continuous_const))) ⟨?_, ?_, hUneg.ne⟩
    · simpa using height_lt_of_clockwise (hadm.transverse _ (hmem 0)) hneg.le
    · exact height_lt_of_clockwise (hadm.transverse _ (hUmem 0)) hUneg.le
  rcases hadm.embedded.disjoint_or_consecutive (hUmem 0) (hmem 0) hne with h | h | h
  · filter_upwards [((hbase.and hev₀).and hev₁).filter_mono nhdsWithin_le_nhds]
      with δ ⟨⟨⟨h1, h2, h3⟩, e0⟩, e1⟩ _
    refine not_shades_of_above h3 h2 h1 (Or.inl ?_)
    have h' := hcons a₀ a₁ ((congrArg Prod.snd ha₀).trans (h.trans (congrArg Prod.fst ha₁).symm)) δ
    rw [e0, e1] at h'
    exact h'
  · filter_upwards [((hbase.and hev₀).and hev₁).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with δ ⟨⟨⟨h1, h2, h3⟩, e0⟩, e1⟩ hδ _
    refine not_shades_of_below h3 h2 h1 (Or.inr ?_)
    have h' := hcons a₁ a₀ ((congrArg Prod.snd ha₁).trans (h.trans (congrArg Prod.fst ha₀).symm)) δ
    rw [e0, e1] at h'
    rw [h']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [mul_pos (show (0 : ℝ) < δ from hδ) hw2]
  · refine ((eventually_not_shades_of_disjoint hU (hC.prodMk hB) ?_ ?_).filter_mono
      nhdsWithin_le_nhds).mono fun δ hδ _ => hδ
    · simpa using h
    · simpa using hun _ ⟨hmem 0, hneg⟩

end Short

/-- A vertex put into a free triangle over an edge of a braided link gives a related link. -/
theorem TMarkovRel.rel_insert {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    {P : PolyLink n} (hP : P.Braided) {i : Fin n} {A B C : R3} {l : List R3}
    (hrot : (P i).IsRotated (A :: B :: l))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    (hAC : 0 < cross2 A C) (hCB : 0 < cross2 C B) (h₀ : 0 < contactIncrement A C)
    (h₁ : contactIncrement A C < contactIncrement A B) (h₂ : 0 < contactIncrement C B) :
    Braided (Function.update P i (A :: C :: B :: l)) ∧
      E P (Function.update P i (A :: C :: B :: l)) := by
  set N : R3 := AffineMap.lineMap A B (1 / 2 : ℝ) with hN
  have hAB : 0 < cross2 A B := hP.positive _ (mem_edges_of_isRotated hrot)
  have hIAB : 0 < contactIncrement A B := hP.transverse _ (mem_edges_of_isRotated hrot)
  have hgood : ∀ τ ∈ Icc (0 : ℝ) 1,
      Braided (Function.update P i (A :: AffineMap.lineMap N C τ :: B :: l)) := by
    intro τ hτ
    have hX : AffineMap.lineMap N C τ ∈ triangle A B C :=
      ⟨(1 - τ) / 2, (1 - τ) / 2, τ, by linarith [hτ.2], by linarith [hτ.2], hτ.1, by ring, by
        simp only [hN, AffineMap.lineMap_apply_module]; module⟩
    have e₁ : cross2 A N = cross2 A B / 2 := by
      rw [hN, cross2_lineMap_snd, cross2_self]; ring
    have e₂ : cross2 N B = cross2 A B / 2 := by
      rw [hN, cross2_lineMap_fst, cross2_self]; ring
    have e₃ : contactIncrement A N = contactIncrement A B / 2 := by
      rw [hN, contactIncrement_lineMap, contactIncrement_self]; ring
    have e₄ : contactIncrement N B = contactIncrement A B / 2 := by
      rw [hN, contactIncrement_lineMap_left, contactIncrement_self]; ring
    have k₁ : 0 < cross2 A (AffineMap.lineMap N C τ) := by
      rw [cross2_lineMap_snd, e₁]; exact convex_pos (half_pos hAB) hAC hτ
    have k₂ : 0 < cross2 (AffineMap.lineMap N C τ) B := by
      rw [cross2_lineMap_fst, e₂]; exact convex_pos (half_pos hAB) hCB hτ
    have k₃ : 0 < contactIncrement A (AffineMap.lineMap N C τ) := by
      rw [contactIncrement_lineMap, e₃]; exact convex_pos (half_pos hIAB) h₀ hτ
    have k₄ : 0 < contactIncrement (AffineMap.lineMap N C τ) B := by
      rw [contactIncrement_lineMap_left, e₄]; exact convex_pos (half_pos hIAB) h₂ hτ
    have k₅ : contactIncrement A (AffineMap.lineMap N C τ) < contactIncrement A B := by
      rw [contactIncrement_lineMap, e₃]
      nlinarith [convex_pos (half_pos hIAB) (sub_pos.2 h₁) hτ]
    refine ⟨hP.embedded.insert_of_increments hrot hfree hX k₃ k₅, fun e he => ?_, fun e he => ?_⟩
    · rcases (mem_edges_insert hP.embedded hrot _).1 he with rfl | rfl | ⟨h, -⟩
      exacts [k₁, k₂, hP.positive e h]
    · rcases (mem_edges_insert hP.embedded hrot _).1 he with rfl | rfl | ⟨h, -⟩
      exacts [k₃, k₄, hP.transverse e h]
  have hN' : Braided (Function.update P i (A :: N :: B :: l)) := by
    simpa using hgood 0 (left_mem_Icc.2 zero_le_one)
  have hC' : Braided (Function.update P i (A :: C :: B :: l)) := by
    simpa using hgood 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hC', hE.trans (hE.subdiv hP ⟨i, A, B, N, l, hrot, lineMap_half_mem_openSegment A B, rfl⟩)
    (hE.slide hN' hC' ⟨i, A, N, C, B, l, by rw [Function.update_self], fun τ hτ => ?_,
      by rw [Function.update_idem]⟩)⟩
  rw [Function.update_idem]
  exact (hgood τ hτ).embedded

section Chain

variable {j : Fin n} {w : R3}

/-- A continuously moving list that is not empty is its head and its tail. -/
theorem cons_getD_drop {L : List R3} (h : L ≠ []) : L.getD 0 0 :: L.drop 1 = L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a L => simp

/-- Two moving edges that are consecutive at an embedded link stay consecutive. -/
theorem ContFamily.eventually_snd_eq_fst {Q : ℝ → PolyLink n} (hQ : ContFamily Q) {p₀ : ℝ}
    (hemb : (Q p₀).Embedded) {U V : ℝ → R3 × R3} (hU : Continuous U) (hV : Continuous V)
    (hmemU : ∀ δ, U δ ∈ (Q δ).edges) (hmemV : ∀ δ, V δ ∈ (Q δ).edges)
    (h : (U p₀).2 = (V p₀).1) : ∀ᶠ δ in 𝓝 p₀, (U δ).2 = (V δ).1 := by
  obtain ⟨ι, _, f, hf, hedges, hinj, hcons⟩ := hQ.exists_edgeIndex hemb
  obtain ⟨a, ha⟩ : U p₀ ∈ range fun a => f a p₀ := hedges p₀ ▸ hmemU p₀
  obtain ⟨b, hb⟩ : V p₀ ∈ range fun a => f a p₀ := hedges p₀ ▸ hmemV p₀
  filter_upwards [eventually_eq_index hf hinj hU
      (Eventually.of_forall fun δ => hedges δ ▸ hmemU δ) ha,
    eventually_eq_index hf hinj hV (Eventually.of_forall fun δ => hedges δ ▸ hmemV δ) hb]
    with δ e₁ e₂
  rw [← e₁, ← e₂]
  exact hcons a b ((congrArg Prod.snd ha).trans (h.trans (congrArg Prod.fst hb).symm)) δ

variable {E : PolyLink n → PolyLink n → Prop}

/-- The conclusion of the lifting: the links with the short edge have resolutions related to
`R`. -/
private def Lifts (E : PolyLink n → PolyLink n → Prop) (j : Fin n) (w : R3)
    (Q : ℝ → PolyLink n) (A B : ℝ → R3) (l : ℝ → List R3) (R : PolyLink n) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ R',
    TResolves (Function.update (Q δ) j (A δ :: (A δ + δ • w) :: B δ :: l δ)) R' ∧
      R'.Braided ∧ E R R'

/-- A resolution of a rotated link, after one step. -/
private theorem exists_tResolves_of_rot (hE : TMarkovRel E) {P S S' R R₁ : PolyLink n}
    (hstep : P.TStep S) (hrot : S'.Rot S) (h : S'.TResolves R₁) (hb : R₁.Braided) (hER : E R R₁) :
    ∃ R', P.TResolves R' ∧ R'.Braided ∧ E R R' := by
  obtain ⟨R₂, h2, h2r⟩ := hrot.tResolves h
  exact ⟨R₂, TResolves.head hstep h2, h2r.braided hb, hE.trans hER (hE.rot hb h2r)⟩

/-- The step on the edge at the short edge. -/
private theorem lifts_head_same (hE : TMarkovRel E) (hw2 : 0 < w 2) {Q : ℝ → PolyLink n}
    (hQ : ContFamily Q) (hadm : (Q 0).Admissible) {A B : ℝ → R3} {l : ℝ → List R3}
    (hA : Continuous A) (hB : Continuous B) (hl : ContList l)
    (hrot : ∀ δ, (Q δ j).IsRotated (A δ :: B δ :: l δ)) (hw : 0 < cross2 (A 0) w)
    {ts : List (R3 × ℝ)} {D : R3} (hneg : cross2 (A 0) (B 0) < 0)
    (hs : IsTransSawtooth (Q 0) (A 0) (B 0) ts D) (hun : (Q 0).Unshaded (A 0, B 0))
    {R : PolyLink n}
    (ih : ∀ (Q₁ : ℝ → PolyLink n) (A₁ B₁ : ℝ → R3) (l₁ : ℝ → List R3), ContFamily Q₁ →
      Q₁ 0 = Function.update (Q 0) j (A 0 :: (sawInner (A 0) (B 0) ts D ++ B 0 :: l 0)) →
      Continuous A₁ → Continuous B₁ → ContList l₁ →
      (∀ δ, (Q₁ δ j).IsRotated (A₁ δ :: B₁ δ :: l₁ δ)) → 0 < cross2 (A₁ 0) w →
      Lifts E j w Q₁ A₁ B₁ l₁ R) :
    Lifts E j w Q A B l R := by
  set C : ℝ → R3 := fun δ => A δ + δ • w with hCdef
  have hC : Continuous C := by fun_prop
  have hC0 : C 0 = A 0 := by simp [hCdef]
  set G : ℝ → PolyLink n := fun δ => Function.update (Q δ) j (C δ :: B δ :: l δ) with hG
  have hGc : ContFamily G := hQ.update j (ContList.cons hC (ContList.cons hB hl))
  have hGrot : ∀ δ, (G δ j).IsRotated (C δ :: B δ :: l δ) := fun δ => by
    rw [hG]; simp only [Function.update_self]; exact List.IsRotated.refl _
  have hG0 : Rot (Q 0) (G 0) := fun k => by
    by_cases hk : k = j
    · subst hk; simp only [hG, Function.update_self, hC0]; exact hrot 0
    · simp only [hG, Function.update_of_ne hk]; exact List.IsRotated.refl _
  set L : ℝ → List R3 := fun δ => sawInner (C δ) (B δ) ts D ++ B δ :: l δ with hL
  have hLc : ContList L := by
    have h := ((hGc.update_sawInner j hC hB hl ts D) j).drop 1
    simpa [hL] using h
  have hLne : ∀ δ, L δ ≠ [] := fun δ => by simp [hL]
  set Q₁ : ℝ → PolyLink n := fun δ => Function.update (Q δ) j (A δ :: L δ) with hQ₁
  have hQ₁0 : Q₁ 0 = Function.update (Q 0) j (A 0 :: (sawInner (A 0) (B 0) ts D ++ B 0 :: l 0)) := by
    simp only [hQ₁, hL, hC0]
  have hih := ih Q₁ A (fun δ => (L δ).getD 0 0) (fun δ => (L δ).drop 1)
    (hQ.update j (ContList.cons hA hLc)) hQ₁0 hA (hLc.2 0) (hLc.drop 1)
    (fun δ => by simp only [hQ₁, Function.update_self, cons_getD_drop (hLne δ)]
                 exact List.IsRotated.refl _) hw
  have hts : ∀ f ∈ ts.map fun a => ((fun _ : ℝ => a.1), a.2), Continuous f.1 := by
    intro f hf
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact continuous_const
  have hmap : ∀ δ : ℝ,
      ((ts.map fun a => ((fun _ : ℝ => a.1), a.2)).map fun f => (f.1 δ, f.2)) = ts := fun δ => by
    simp [List.map_map, Function.comp_def]
  have hsG : IsTransSawtooth (G 0) (C 0) (B 0) ts D := by
    rw [hC0]; exact hs.congr_carrier hG0.carrier_eq.symm
  have hevG : ∀ᶠ δ in 𝓝 (0 : ℝ), IsTransSawtooth (G δ) (C δ) (B δ) ts D := by
    have h := IsTransSawtooth.eventually hGc hC hB hl hGrot hts
      (continuous_const : Continuous fun _ : ℝ => D) (hG0.embedded hadm.embedded)
      (by rw [hC0]; exact hneg) (by rw [hmap]; exact hsG)
    filter_upwards [h] with δ hδ
    rwa [hmap] at hδ
  have hin : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ e ∈ (Q δ).edges, e.2 ≠ A δ ∨ 0 < contactIncrement e.1 (C δ) := by
    refine hQ.eventually_forall_edges hadm.embedded
      (O := {z : ℝ × (R3 × R3) | z.2.2 ≠ A z.1 ∨ 0 < contactIncrement z.2.1 (C z.1)})
      ((isOpen_ne_fun continuous_snd.snd (hA.comp continuous_fst)).union
        (isOpen_lt continuous_const (continuous_contactIncrement continuous_snd.fst
          (hC.comp continuous_fst)))) fun e he => ?_
    by_cases h : e.2 = A 0
    · exact Or.inr (by rw [hC0, ← h]; exact hadm.transverse e he)
    · exact Or.inl h
  have hnegC : ∀ᶠ δ in 𝓝 (0 : ℝ), cross2 (C δ) (B δ) < 0 :=
    (continuous_cross2 hC hB).continuousAt (Iio_mem_nhds (by rw [hC0]; exact hneg))
  filter_upwards [hih, eventually_free_short hQ hadm.embedded hadm.transverse hA hB hrot hw2 hw,
    eventually_not_shades_moved hQ hadm hA hB hrot hw2 hneg hun,
    ((hevG.and hin).and (hnegC.and ((hQ.eventually_embedded hadm.embedded).and
      (hQ.eventually_transverse hadm.transverse)))).filter_mono nhdsWithin_le_nhds]
    with δ ⟨R₁, hR₁, hR₁b, hER⟩ ⟨_, hAC, _, hCB, hAC'⟩ hns ⟨⟨hsδ, hinδ⟩, hnegδ, heδ, hTδ⟩
  set P : PolyLink n := Function.update (Q δ) j (A δ :: C δ :: B δ :: l δ) with hP
  have hfree : ∀ T ∈ sawTeeth (C δ) (B δ) (C δ) ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
      x ∈ P.carrier → x ∈ segment ℝ T.1 T.2.2 := by
    rintro T hT x hx ⟨e, he, hxe⟩
    refine hsδ.isSawtooth.free T hT x hx ?_
    have hCmem : (C δ, B δ) ∈ (G δ).edges := mem_edges_of_isRotated (hGrot δ)
    have hbefore : contactIncrement (C δ) x ≤ 0 → x ∈ (G δ).carrier := fun hle => by
      rcases hsδ.eq_or_contactIncrement_pos hCB hT hx with rfl | h
      · exact left_mem_carrier hCmem
      · exact absurd h (not_lt.2 hle)
    rcases (mem_edges_insert heδ (hrot δ) _).1 he with rfl | rfl | ⟨heQ, hne⟩
    · exact hbefore (contactIncrement_nonpos_of_mem_segment hAC.le hxe)
    · exact ⟨_, hCmem, hxe⟩
    by_cases h2 : e.2 = A δ
    · refine hbefore ?_
      have h1 : 0 < contactIncrement e.1 (C δ) := (hinδ e heQ).resolve_left (not_not.2 h2)
      rw [segment_eq_image_lineMap, h2] at hxe
      obtain ⟨r, hr, rfl⟩ := hxe
      rw [contactIncrement_lineMap, contactIncrement_swap e.1, contactIncrement_swap (A δ)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr.2) h1.le, mul_nonneg hr.1 hAC.le]
    · refine ⟨e, ?_, hxe⟩
      obtain ⟨k, hk⟩ := heQ
      by_cases hkj : k = j
      · subst hkj
        refine ⟨k, ?_⟩
        simp only [hG, Function.update_self]
        rw [mem_edgeList_of_isRotated (hrot δ), edgeList_cons_cons] at hk
        rw [edgeList_cons_cons]
        rcases List.mem_cons.1 hk with rfl | hk
        · exact absurd rfl hne
        · exact List.mem_cons_of_mem _ (mem_zip_of_snd_ne hk h2)
      · exact ⟨k, by simp only [hG, Function.update_of_ne hkj]; exact hk⟩
  have hun' : P.Unshaded (C δ, B δ) := by
    rintro V ⟨hVe, hVneg⟩
    rcases (mem_edges_insert heδ (hrot δ) _).1 hVe with rfl | rfl | ⟨hV, hne⟩
    · exact absurd hVneg hAC'.le.not_gt
    · exact not_shades_self hnegδ.ne (height_lt_of_clockwise hCB hnegδ.le)
    · exact hns V ⟨hV, hVneg⟩ hne
  have hProt : (P j).IsRotated (C δ :: B δ :: (l δ ++ [A δ])) := by
    rw [hP, Function.update_self]
    exact List.isRotated_append (l := [A δ]) (l' := C δ :: B δ :: l δ)
  refine exists_tResolves_of_rot hE ⟨j, C δ, B δ, l δ ++ [A δ], ts, D, hProt, hnegδ,
    hsδ.of_free hfree, hun', rfl⟩ ?_ hR₁ hR₁b hER
  simp only [hQ₁, hP, Function.update_idem, cons_getD_drop (hLne δ)]
  refine rot_update (Q δ) j ?_
  have h := List.isRotated_append (l := [A δ]) (l' := C δ :: L δ)
  simpa [hL, hCdef, List.append_assoc] using h

/-- The step on another edge. -/
private theorem lifts_head_other (hE : TMarkovRel E) (hw2 : 0 < w 2) {Q : ℝ → PolyLink n}
    (hQ : ContFamily Q) (hadm : (Q 0).Admissible) {A B : ℝ → R3} {l : ℝ → List R3}
    (hA : Continuous A) (hB : Continuous B)
    (hrot : ∀ δ, (Q δ j).IsRotated (A δ :: B δ :: l δ)) (hw : 0 < cross2 (A 0) w)
    {i : Fin n} {A' B' : ℝ → R3} {l' : ℝ → List R3} (hA' : Continuous A') (hB' : Continuous B')
    (hl' : ContList l') (hrot' : ∀ δ, (Q δ i).IsRotated (A' δ :: B' δ :: l' δ))
    (hne : A' 0 ≠ A 0) {ts : List (R3 × ℝ)} {D : R3} (hneg : cross2 (A' 0) (B' 0) < 0)
    (hs : IsTransSawtooth (Q 0) (A' 0) (B' 0) ts D) (hun : (Q 0).Unshaded (A' 0, B' 0))
    {R : PolyLink n}
    (ih : ∀ (Q₁ : ℝ → PolyLink n) (A₁ B₁ : ℝ → R3) (l₁ : ℝ → List R3), ContFamily Q₁ →
      Q₁ 0 = Function.update (Q 0) i (A' 0 :: (sawInner (A' 0) (B' 0) ts D ++ B' 0 :: l' 0)) →
      Continuous A₁ → Continuous B₁ → ContList l₁ →
      (∀ δ, (Q₁ δ j).IsRotated (A₁ δ :: B₁ δ :: l₁ δ)) → 0 < cross2 (A₁ 0) w →
      Lifts E j w Q₁ A₁ B₁ l₁ R) :
    Lifts E j w Q A B l R := by
  set C : ℝ → R3 := fun δ => A δ + δ • w with hCdef
  have hC : Continuous C := by fun_prop
  have hC0 : C 0 = A 0 := by simp [hCdef]
  have hemb := hadm.embedded
  have hUmem : ∀ δ, (A' δ, B' δ) ∈ (Q δ).edges := fun δ => mem_edges_of_isRotated (hrot' δ)
  have hABmem : ∀ δ, (A δ, B δ) ∈ (Q δ).edges := fun δ => mem_edges_of_isRotated (hrot δ)
  set Q₁ : ℝ → PolyLink n := fun δ =>
    Function.update (Q δ) i (A' δ :: (sawInner (A' δ) (B' δ) ts D ++ B' δ :: l' δ)) with hQ₁
  have hQ₁c : ContFamily Q₁ := hQ.update_sawInner i hA' hB' hl' ts D
  have hadm₁ : (Q₁ 0).Admissible :=
    TStep.admissible ⟨i, _, _, _, ts, D, hrot' 0, hneg, hs, hun, rfl⟩ hadm
  -- the edge at the short edge after the step
  have hAB₁ : (A 0, B 0) ∈ (Q₁ 0).edges := by
    rw [hQ₁, hs.isSawtooth.edges_update hemb (hrot' 0) hneg]
    exact Or.inr ⟨hABmem 0, fun h => hne (congrArg Prod.fst h).symm⟩
  obtain ⟨k, l₀, hk⟩ := hadm₁.embedded.exists_isRotated hAB₁
  obtain rfl : k = j := by
    by_contra hkj
    refine hadm₁.embedded.disjoint k j hkj (A 0) (hk.mem_iff.2 (by simp)) ?_
    exact mem_update_mid (hrot' 0) _ ((hrot 0).mem_iff.2 (by simp))
  obtain ⟨A₁, B₁, l₁, hA₁, hB₁, hl₁, hA₁0, hB₁0, -, hrot₁⟩ := (hQ₁c k).exists_isRotated hk
  have hw₁ : 0 < cross2 (A₁ 0) w := by rwa [hA₁0]
  have hih := ih Q₁ A₁ B₁ l₁ hQ₁c rfl hA₁ hB₁ hl₁ hrot₁ hw₁
  -- the sawtooth
  have hts : ∀ f ∈ ts.map fun a => ((fun _ : ℝ => a.1), a.2), Continuous f.1 := by
    intro f hf
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact continuous_const
  have hmap : ∀ δ : ℝ,
      ((ts.map fun a => ((fun _ : ℝ => a.1), a.2)).map fun f => (f.1 δ, f.2)) = ts := fun δ => by
    simp [List.map_map, Function.comp_def]
  have hevs : ∀ᶠ δ in 𝓝 (0 : ℝ), IsTransSawtooth (Q δ) (A' δ) (B' δ) ts D := by
    have h := IsTransSawtooth.eventually hQ hA' hB' hl' hrot' hts
      (continuous_const : Continuous fun _ : ℝ => D) hemb hneg (by rw [hmap]; exact hs)
    filter_upwards [h] with δ hδ
    rwa [hmap] at hδ
  have hne' : ∀ᶠ δ in 𝓝 (0 : ℝ), A' δ ≠ A δ ∧ A' δ ≠ C δ :=
    IsOpen.mem_nhds ((isOpen_ne_fun hA' hA).inter (isOpen_ne_fun hA' hC))
      ⟨hne, by rw [hC0]; exact hne⟩
  have hnegU : ∀ᶠ δ in 𝓝 (0 : ℝ), cross2 (A' δ) (B' δ) < 0 :=
    (continuous_cross2 hA' hB').continuousAt (Iio_mem_nhds hneg)
  have hAB₁' : ∀ᶠ δ in 𝓝 (0 : ℝ), (A δ, B δ) ∈ (Q₁ δ).edges := by
    filter_upwards [hevs, hne', hnegU, hQ.eventually_embedded hemb] with δ h₁ h₂ h₃ h₄
    rw [hQ₁, h₁.isSawtooth.edges_update h₄ (hrot' δ) h₃]
    exact Or.inr ⟨hABmem δ, fun h => h₂.1 (congrArg Prod.fst h).symm⟩
  have heqAB := hQ₁c.eventually_eq_of_mem_edges hadm₁.embedded (hA₁.prodMk hB₁) (hA.prodMk hB)
    (Eventually.of_forall fun δ => mem_edges_of_isRotated (hrot₁ δ)) hAB₁'
    (Prod.ext hA₁0 hB₁0)
  -- the teeth avoid the short edge
  obtain ⟨L, hLc, hL⟩ := exists_sawTeeth_map hA' hB' D ts hA'
  have hteeth : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ T ∈ sawTeeth (A' δ) (B' δ) (A' δ) ts D,
      ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle (A δ) (B δ) (C δ) → x ∈ (Q δ).carrier := by
    have hfs := eventually_free_short hQ hemb hadm.transverse hA hB hrot hw2 hw
    have hTev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (Q δ).Transverse :=
      (hQ.eventually_transverse hadm.transverse).filter_mono nhdsWithin_le_nhds
    rcases hemb.disjoint_or_consecutive (hUmem 0) (hABmem 0)
      (fun h => hne (congrArg Prod.fst h)) with h | h | h
    · have hcons := hQ.eventually_snd_eq_fst hemb (U := fun δ => (A δ, B δ))
        (V := fun δ => (A' δ, B' δ)) (hA.prodMk hB) (hA'.prodMk hB') hABmem hUmem h
      filter_upwards [hfs, hTev, (hevs.and hcons).filter_mono nhdsWithin_le_nhds]
        with δ ⟨_, _, _, hCB, _⟩ hTδ ⟨hsδ, hBA⟩ T hT x hx hx'
      have hge : 0 ≤ contactIncrement (B δ) x := by
        rw [show B δ = A' δ from hBA]
        rcases hsδ.eq_or_contactIncrement_pos (hTδ _ (hUmem δ)) hT hx with rfl | h'
        · exact (contactIncrement_self _).ge
        · exact h'.le
      rw [eq_of_mem_triangle_of_contactIncrement_nonneg (hTδ _ (hABmem δ)) hCB
        (mem_triangle_swap₁₂ hx') hge]
      exact right_mem_carrier (hABmem δ)
    · have hcons := hQ.eventually_snd_eq_fst hemb (U := fun δ => (A' δ, B' δ))
        (V := fun δ => (A δ, B δ)) (hA'.prodMk hB') (hA.prodMk hB) hUmem hABmem h
      filter_upwards [hfs, hTev, (hevs.and hcons).filter_mono nhdsWithin_le_nhds]
        with δ ⟨_, hAC, _, _, _⟩ hTδ ⟨hsδ, hBA⟩ T hT x hx hx'
      have hle : contactIncrement (A δ) x ≤ 0 := by
        rw [show A δ = B' δ from hBA.symm]
        exact hsδ.contactIncrement_nonpos (hTδ _ (hUmem δ)) hT hx
      rw [eq_of_mem_triangle_of_contactIncrement_nonpos (hTδ _ (hABmem δ)) hAC hx' hle]
      exact left_mem_carrier (hABmem δ)
    · have key : ∀ f ∈ {f | f ∈ L}, ∀ᶠ δ in 𝓝 (0 : ℝ),
          Disjoint (triangle (f δ).1 (f δ).2.2 (f δ).2.1) (triangle (A δ) (B δ) (C δ)) := by
        intro f hf
        refine (isOpen_setOf_disjoint_triangles.preimage
          (f := fun δ => (((f δ).1, (f δ).2.2, (f δ).2.1), (A δ, B δ, C δ)))
          (((hLc f hf).fst.prodMk ((hLc f hf).snd.snd.prodMk (hLc f hf).snd.fst)).prodMk
            (hA.prodMk (hB.prodMk hC)))).mem_nhds ?_
        refine Set.disjoint_left.2 fun x hx hx' => ?_
        simp only [hC0] at hx'
        have hxAB := triangle_subset_segment (left_mem_segment ℝ _ _) hx'
        have hT : f 0 ∈ sawTeeth (A' 0) (B' 0) (A' 0) ts D := by
          rw [hL]; exact List.mem_map.2 ⟨f, hf, rfl⟩
        obtain ⟨b₁, b₂, -⟩ := hs.isSawtooth.base_mem hneg hT
        exact h x ((convex_segment _ _).segment_subset b₁ b₂
          (hs.isSawtooth.free _ hT x hx ⟨_, hABmem 0, hxAB⟩)) hxAB
      filter_upwards [((L.finite_toSet.eventually_all).2 key).filter_mono nhdsWithin_le_nhds]
        with δ hδ T hT x hx hx'
      rw [hL] at hT
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hT
      exact absurd hx' (Set.disjoint_left.1 (hδ f hf) hx)
  filter_upwards [hih, hteeth, eventually_free_short hQ hemb hadm.transverse hA hB hrot hw2 hw,
    eventually_insertShort hQ hemb hadm.transverse hA hB hrot hw2 hw,
    eventually_insertShort hQ₁c hadm₁.embedded hadm₁.transverse hA₁ hB₁ hrot₁ hw2 hw₁,
    eventually_not_shades_by_moved hQ hadm hA hB hrot hw2 (hA'.prodMk hB') hUmem hneg
      (fun h => hne (congrArg Prod.fst h)) hun,
    (hQ.eventually_unshaded hemb hadm.transverse hadm.axisGeneric hA' hrot' hneg hun).filter_mono
      nhdsWithin_le_nhds,
    ((hevs.and hne').and (hnegU.and (heqAB.and ((hQ.eventually_embedded hemb).and
      (hQ₁c.eventually_embedded hadm₁.embedded))))).filter_mono nhdsWithin_le_nhds]
    with δ ⟨R₁, hR₁, hR₁b, hER⟩ hteeth ⟨_, _, _, _, hAC'⟩ ⟨hPe, _⟩ ⟨hS'e, _⟩ hns hunδ
      ⟨⟨hsδ, hneA, hneC⟩, hnegδ, heq, heδ, he₁δ⟩
  obtain ⟨hA1, hB1⟩ := Prod.mk.inj heq
  set P : PolyLink n := Function.update (Q δ) k (A δ :: C δ :: B δ :: l δ) with hP
  set U : R3 × R3 := (A' δ, B' δ) with hU
  have hUne : U ≠ (A δ, B δ) := fun h => hneA (congrArg Prod.fst h)
  have hUP : U ∈ P.edges := (mem_edges_insert heδ (hrot δ) _).2 (Or.inr (Or.inr ⟨hUmem δ, hUne⟩))
  obtain ⟨i', l'', hi'⟩ := hPe.exists_isRotated hUP
  have hfree : ∀ T ∈ sawTeeth (A' δ) (B' δ) (A' δ) ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
      x ∈ P.carrier → x ∈ segment ℝ T.1 T.2.2 := by
    intro T hT x hx hxc
    refine hsδ.isSawtooth.free T hT x hx ?_
    rcases carrier_insert_subset heδ (hrot δ) _ hxc with h | h | h
    · exact h
    · exact hteeth T hT x hx (segment_left_subset_triangle _ _ _ h)
    · exact hteeth T hT x hx (segment_right_subset_triangle _ _ _ h)
  have hun' : P.Unshaded U := by
    rintro V ⟨hVe, hVneg⟩
    rcases (mem_edges_insert heδ (hrot δ) _).1 hVe with rfl | rfl | ⟨hV, -⟩
    · exact absurd hVneg hAC'.le.not_gt
    · exact hns hVneg
    · exact hunδ V ⟨hV, hVneg⟩
  have hsP : IsTransSawtooth P (A' δ) (B' δ) ts D := hsδ.of_free hfree
  refine exists_tResolves_of_rot hE ⟨i', A' δ, B' δ, l'', ts, D, hi', hnegδ, hsP, hun', rfl⟩ ?_
    hR₁ hR₁b hER
  refine rot_of_edges hS'e (hsP.isSawtooth.embedded_update hPe hi' hnegδ) ?_ fun m => ?_
  · ext e
    rw [mem_edges_insert he₁δ (hrot₁ δ), hA1, hB1, hQ₁,
      hsδ.isSawtooth.edges_update heδ (hrot' δ) hnegδ,
      hsP.isSawtooth.edges_update hPe hi' hnegδ]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [hP, mem_edges_insert heδ (hrot δ)]
    have h1 : e ∈ toothEdges (sawTeeth (A' δ) (B' δ) (A' δ) ts D) → e ≠ (A δ, B δ) := fun he h' =>
      hsδ.isSawtooth.notMem_edges hnegδ he (h' ▸ hABmem δ)
    have h2 : (A δ, C δ) ≠ U := fun h => hneA (congrArg Prod.fst h).symm
    have h3 : (C δ, B δ) ≠ U := fun h => hneC (congrArg Prod.fst h).symm
    constructor
    · rintro (rfl | rfl | ⟨he | ⟨he, he'⟩, hne''⟩)
      · exact Or.inr ⟨Or.inl rfl, h2⟩
      · exact Or.inr ⟨Or.inr (Or.inl rfl), h3⟩
      · exact Or.inl he
      · exact Or.inr ⟨Or.inr (Or.inr ⟨he, hne''⟩), he'⟩
    · rintro (he | ⟨rfl | rfl | ⟨he, hne''⟩, he'⟩)
      · exact Or.inr (Or.inr ⟨Or.inl he, h1 he⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨he, he'⟩, hne''⟩)
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil (Q δ m)
      (List.ne_nil_of_length_pos (lt_of_lt_of_le (by norm_num) (heδ.three_le m)))
    refine ⟨v, ?_, mem_update_mid hi' _ ?_⟩
    · exact mem_update_mid (hrot₁ δ) [A₁ δ + δ • w] (mem_update_mid (hrot' δ) _ hv)
    · exact mem_update_mid (hrot δ) [C δ] hv

/-- **A short edge at the start of an edge keeps the class.** -/
theorem tSameClass_insertShort (hE : TMarkovRel E) {Q : PolyLink n} (hQ : Q.Admissible)
    {A B : R3} {l : List R3} (hrot : (Q j).IsRotated (A :: B :: l)) (hw2 : 0 < w 2)
    (hw : 0 < cross2 A w) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      TSameClass E Q (Function.update Q j (A :: (A + δ • w) :: B :: l)) := by
  have key : ∀ {P R : PolyLink n}, Relation.ReflTransGen TStep P R → R.Positive →
      ∀ (F : ℝ → PolyLink n) (A B : ℝ → R3) (l : ℝ → List R3), ContFamily F → F 0 = P →
        P.Admissible → Continuous A → Continuous B → ContList l →
        (∀ δ, (F δ j).IsRotated (A δ :: B δ :: l δ)) → 0 < cross2 (A 0) w →
        Lifts E j w F A B l R := by
    intro P R hPR hR
    induction hPR using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro F A B l hF hF0 hadm hA hB hl hrot hw
      subst hF0
      have hbr : (F 0).Braided := ⟨hadm.embedded, hR, hadm.transverse⟩
      have hAB : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < cross2 (A δ + δ • w) (B δ) :=
        (continuous_cross2 (by fun_prop) hB).continuousAt
          (Ioi_mem_nhds (by simpa using hR _ (mem_edges_of_isRotated (hrot 0))))
      filter_upwards [eventually_free_short hF hadm.embedded hadm.transverse hA hB hrot hw2 hw,
        ((hF.eventually_tRel hE hbr).and hAB).filter_mono nhdsWithin_le_nhds]
        with δ ⟨hfree, hAC, hlt, hCB, hAC'⟩ ⟨⟨hb, hrel⟩, hCB'⟩
      obtain ⟨h₁, h₂⟩ := hE.rel_insert hb (hrot δ) hfree hAC' hCB' hAC hlt hCB
      exact ⟨_, h₁.positive.tResolves, h₁, hE.trans hrel h₂⟩
    | head hstep _ ih =>
      intro F A B l hF hF0 hadm hA hB hl hrot hw
      subst hF0
      have hadm₁ := hstep.admissible hadm
      obtain ⟨i, A₀, B₀, l₀, ts, D, hrot₀, hneg, hs, hun, rfl⟩ := hstep
      by_cases hAA : A₀ = A 0
      · subst hAA
        obtain ⟨rfl, hBl⟩ := hadm.embedded.eq_of_isRotated_cons hrot₀ (hrot 0)
        obtain ⟨rfl, rfl⟩ := List.cons.inj hBl
        exact lifts_head_same hE hw2 hF hadm hA hB hl hrot hw hneg hs hun
          fun Q₁ A₁ B₁ l₁ h h0 h₁ h₂ h₃ h₄ h₅ => ih Q₁ A₁ B₁ l₁ h h0 hadm₁ h₁ h₂ h₃ h₄ h₅
      · obtain ⟨A', B', l', hA', hB', hl', rfl, rfl, rfl, hrot'⟩ :=
          (hF i).exists_isRotated hrot₀
        exact lifts_head_other hE hw2 hF hadm hA hB hrot hw hA' hB' hl' hrot' hAA hneg hs hun
          fun Q₁ A₁ B₁ l₁ h h0 h₁ h₂ h₃ h₄ h₅ => ih Q₁ A₁ B₁ l₁ h h0 hadm₁ h₁ h₂ h₃ h₄ h₅
  obtain ⟨R, hR, -⟩ := exists_tResolves hQ ∅ (by simp)
  filter_upwards [key hR.1 hR.2 (fun _ => Q) (fun _ => A) (fun _ => B) (fun _ => l)
    (ContFamily.const Q) rfl hQ continuous_const continuous_const (ContList.const l)
    (fun _ => hrot) hw] with δ ⟨R', hR', _, hER⟩
  exact ⟨R, R', hR, hR', hER⟩

end Chain

end PolyLink
