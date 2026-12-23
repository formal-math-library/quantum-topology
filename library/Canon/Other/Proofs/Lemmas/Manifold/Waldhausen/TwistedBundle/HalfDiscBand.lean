import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamColours
import Canon.Other.Proofs.Lemmas.Topology.Plane.ColourCrossings
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A band about a half disc

The circle of a half disc changes colour at its two corners, so it has a band in the sphere of
its ball which is off the slabs and in which the seam is straight. The boundary of a square is
laid along its middle, the lower edge along the arc in the sides of the band.

## Main results

* `Canon.exists_homeomorph_discSquare`
* `Canon.Carving.HalfDisc.exists_band`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The square over which a half disc is spanned. -/
def discSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 1 2

/-- The place along the three upper edges of the square. -/
def upperParam (p : ℝ × ℝ) : ℝ := ((p.2 - 1) * (1 - 2 * p.1) + 3 * p.1) / 3

theorem mem_frontier_discSquare {p : ℝ × ℝ} :
    p ∈ frontier discSquare ↔ p ∈ discSquare ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 ∨ p.2 = 2) := by
  simp only [discSquare, frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one,
    frontier_Icc one_le_two, Set.mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩) <;> simp_all
  · rintro ⟨⟨h1, h2⟩, h | h | h | h⟩ <;> simp_all

/-- On the three upper edges the place is in the unit interval, at an end at the lower corners. -/
theorem upperParam_cases {p : ℝ × ℝ} (hp : p ∈ frontier discSquare) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2) :
    upperParam p ∈ Icc (0 : ℝ) 1 ∧ (upperParam p = 0 ↔ p = (0, 1)) ∧
      (upperParam p = 1 ↔ p = (1, 1)) := by
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, -⟩ := mem_frontier_discSquare.1 hp
  obtain ⟨a, b⟩ := p
  simp only [upperParam, mem_Icc, Prod.mk.injEq] at *
  rcases h with rfl | rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩ <;> first | linarith | (constructor <;> linarith)

/-- The place separates the points of the three upper edges. -/
theorem upperParam_injective {p q : ℝ × ℝ} (hp : p ∈ frontier discSquare) (hq : q ∈ frontier discSquare)
    (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2) (h' : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 2)
    (he : upperParam p = upperParam q) : p = q := by
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, -⟩ := mem_frontier_discSquare.1 hp
  obtain ⟨⟨⟨g1, g1'⟩, g2, g2'⟩, -⟩ := mem_frontier_discSquare.1 hq
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [upperParam] at *
  rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith

/-- The square is a disc. -/
theorem exists_homeomorph_discSquare : ∃ φ : ℝ × ℝ ≃ₜ ℂ,
    φ '' discSquare = closedBall 0 1 ∧ φ '' frontier discSquare = sphere 0 1 := by
  obtain ⟨h₀, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := Complex.equivRealProdCLM ⁻¹' discSquare)
    (((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage
      Complex.equivRealProdCLM.toLinearMap)
    (by
      rw [show (⇑Complex.equivRealProdCLM) = ⇑Complex.equivRealProdCLM.toHomeomorph from rfl,
        ← Homeomorph.preimage_interior]
      refine Set.Nonempty.preimage ⟨(1 / 2, 3 / 2), ?_⟩ (Homeomorph.surjective _)
      rw [discSquare, interior_prod_eq, interior_Icc, interior_Icc]
      norm_num)
    (Complex.equivRealProdCLM.antilipschitz.isBounded_preimage
      ((isCompact_Icc.prod isCompact_Icc).isBounded))
  set φ : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph.trans h₀
  have hφ : φ '' frontier discSquare = sphere 0 1 := by
    rw [← hfr, show (⇑Complex.equivRealProdCLM) = ⇑Complex.equivRealProdCLM.toHomeomorph from rfl,
      ← Homeomorph.preimage_frontier, ← Homeomorph.image_symm, ← image_comp]
    rfl
  refine ⟨φ, ?_, hφ⟩
  rw [← hcl, show (⇑Complex.equivRealProdCLM) = ⇑Complex.equivRealProdCLM.toHomeomorph from rfl,
    ← Homeomorph.preimage_closure, show closure discSquare = discSquare from
      (isClosed_Icc.prod isClosed_Icc).closure_eq,
    ← Homeomorph.image_symm, ← image_comp]
  rfl

namespace Carving.HalfDisc

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

/-- The circle of a half disc along the boundary of the square. -/
private def rim (H : K.HalfDisc) (p : ℝ × ℝ) : W :=
  if p.2 ≤ 1 then H.bandArc.extend p.1 else H.outerArc.extend (upperParam p)

omit [T2Space W] in
private theorem rim_upper (H : K.HalfDisc) {p : ℝ × ℝ} (hp : p ∈ frontier discSquare)
    (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2) : rim H p = H.outerArc.extend (upperParam p) := by
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, -⟩ := mem_frontier_discSquare.1 hp
  by_cases hb : p.2 ≤ 1
  · simp only [rim, if_pos hb]
    have h2e : p.2 = 1 := le_antisymm hb h2
    rcases h with h | h | h
    · rw [(upperParam_cases hp (.inl h)).2.1.2 (Prod.ext h h2e), h, Path.extend_zero,
        Path.extend_zero]
    · rw [(upperParam_cases hp (.inr (.inl h))).2.2.2 (Prod.ext h h2e), h, Path.extend_one,
        Path.extend_one]
    · linarith
  · simp only [rim, if_neg hb]

omit [T2Space W] in
private theorem continuousOn_rim (H : K.HalfDisc) : ContinuousOn (rim H) (frontier discSquare) := by
  have hc : frontier discSquare = frontier discSquare ∩ {p | p.2 = 1} ∪
      frontier discSquare ∩ {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2} := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases (mem_frontier_discSquare.1 hp).2 with h | h | h | h
    exacts [.inr ⟨hp, .inl h⟩, .inr ⟨hp, .inr (.inl h)⟩, .inl ⟨hp, h⟩, .inr ⟨hp, .inr (.inr h)⟩]
  rw [hc]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_frontier.inter (isClosed_eq continuous_snd continuous_const))
    (isClosed_frontier.inter ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const))))
  · exact ((H.bandArc.continuous_extend.comp continuous_fst).continuousOn).congr
      fun p hp => by
        have h2 : p.2 = 1 := hp.2
        simp [rim, h2]
  · refine ((H.outerArc.continuous_extend.comp (by unfold upperParam; fun_prop)).continuousOn).congr
      fun p hp => rim_upper H hp.1 hp.2

omit [T2Space W] in
/-- Both arcs meet the seam at the corners alone, and each other there alone. -/
private theorem eq_corner (H : K.HalfDisc) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : H.bandArc.extend s = H.outerArc.extend t) : (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  rw [Path.extend_apply _ hs, Path.extend_apply _ ht] at h
  have hseam : H.bandArc ⟨s, hs⟩ ∈ K.seam := bandSides_inter_outer.subset
    ⟨(H.bandArc_mem ⟨s, hs⟩).2, h ▸ (H.outerArc_mem ⟨t, ht⟩).2⟩
  have hst : ∀ {a b : I}, a = 0 ∨ a = 1 → H.bandArc a = H.outerArc b → b = 0 ∨ b = 1 →
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
    rintro a b (rfl | rfl) hab (rfl | rfl)
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd (hab.trans H.outerArc.target) (by rw [H.bandArc.source]; exact H.source_ne)
    · exact absurd (hab.trans H.outerArc.source) (by rw [H.bandArc.target]; exact H.source_ne.symm)
    · exact .inr ⟨rfl, rfl⟩
  have ha : (⟨s, hs⟩ : I) = 0 ∨ (⟨s, hs⟩ : I) = 1 := by
    by_contra hn
    rw [not_or] at hn
    exact H.bandArc_notMem_seam _ hn.1 hn.2 hseam
  have hb : (⟨t, ht⟩ : I) = 0 ∨ (⟨t, ht⟩ : I) = 1 := by
    by_contra hn
    rw [not_or] at hn
    exact H.outerArc_notMem_seam _ hn.1 hn.2 (h ▸ hseam)
  rcases hst ha h hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · exact .inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

omit [T2Space W] in
private theorem injOn_rim (H : K.HalfDisc) : InjOn (rim H) (frontier discSquare) := by
  intro p hp q hq h
  have key : ∀ a b : ℝ × ℝ, a ∈ frontier discSquare → b ∈ frontier discSquare → a.2 = 1 →
      (b.1 = 0 ∨ b.1 = 1 ∨ b.2 = 2) → rim H a = rim H b → a = b := fun a b ha hb ha1 hb' hab => by
    rw [rim_upper H hb hb'] at hab
    simp only [rim, if_pos ha1.le] at hab
    rcases eq_corner H (mem_frontier_discSquare.1 ha).1.1 (upperParam_cases hb hb').1 hab with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Prod.ext h1 ha1 : a = (0, 1)).trans ((upperParam_cases hb hb').2.1.1 h2).symm
    · exact (Prod.ext h1 ha1 : a = (1, 1)).trans ((upperParam_cases hb hb').2.2.1 h2).symm
  have side : ∀ {a : ℝ × ℝ}, a ∈ frontier discSquare → a.2 = 1 ∨ (a.1 = 0 ∨ a.1 = 1 ∨ a.2 = 2) :=
    fun ha => by
    rcases (mem_frontier_discSquare.1 ha).2 with h | h | h | h
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inl h, .inr (.inr (.inr h))]
  rcases side hp with hp1 | hp1 <;> rcases side hq with hq1 | hq1
  · simp only [rim, if_pos hp1.le, if_pos hq1.le,
      Path.extend_apply _ (mem_frontier_discSquare.1 hp).1.1,
      Path.extend_apply _ (mem_frontier_discSquare.1 hq).1.1] at h
    exact Prod.ext (congrArg Subtype.val (H.injective_bandArc h) :) (hp1.trans hq1.symm)
  · exact key p q hp hq hp1 hq1 h
  · exact (key q p hq hp hq1 hp1 h.symm).symm
  · rw [rim_upper H hp hp1, rim_upper H hq hq1,
      Path.extend_apply _ (upperParam_cases hp hp1).1,
      Path.extend_apply _ (upperParam_cases hq hq1).1] at h
    exact upperParam_injective hp hq hp1 hq1 (congrArg Subtype.val (H.injective_outerArc h) :)

/-- The circle of a half disc has a band in the sphere of its ball, off the slabs, with the seam
straight. -/
theorem exists_band (H : K.HalfDisc) :
    ∃ (a : sphere (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → W) (ρ : ℝ × ℝ → sphere (0 : ℂ) 1),
      IsEmbedding a ∧ range a ⊆ K.paint ∧
      (∀ i, Disjoint (range a) (range (K.slab i))) ∧
      (∀ u t, a (u, t) ∈ K.seam ↔ a (u, ⟨0, by norm_num⟩) ∈ K.seam) ∧
      ContinuousOn ρ (frontier discSquare) ∧ BijOn ρ (frontier discSquare) univ ∧
      (∀ p ∈ frontier discSquare, p.2 = 1 →
        a (ρ p, ⟨0, by norm_num⟩) = H.bandArc.extend p.1) ∧
      ∀ p ∈ frontier discSquare, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2) →
        a (ρ p, ⟨0, by norm_num⟩) = H.outerArc.extend (upperParam p) := by
  classical
  set S := K.ballSphere H.source
  set Γ := rim H '' frontier discSquare
  have hz : H.source ∈ K.balls := by
    have := (H.outerArc_mem 0).1
    rw [H.outerArc.source] at this
    exact connectedComponentIn_subset _ _ this
  have hΓ : ∀ x ∈ Γ, x ∈ connectedComponentIn K.balls H.source ∧ x ∈ K.paint ∧
      ∀ i, x ∉ range (K.slab i) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [rim]
    split_ifs with h
    · rw [Path.extend_apply _ (mem_frontier_discSquare.1 hp).1.1]
      exact ⟨(H.bandArc_mem _).1, .inr (H.bandArc_mem _).2, H.bandArc_notMem_slab _⟩
    · have hu : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2 := by
        rcases (mem_frontier_discSquare.1 hp).2 with h' | h' | h' | h'
        exacts [.inl h', .inr (.inl h'), absurd h'.le h, .inr (.inr h')]
      rw [Path.extend_apply _ (upperParam_cases hp hu).1]
      exact ⟨(H.outerArc_mem _).1, .inl (H.outerArc_mem _).2, H.outerArc_notMem_slab _⟩
  have hΓS : Γ ⊆ S := fun x hx => ⟨(hΓ x hx).1, .inl (hΓ x hx).2.1⟩
  -- off the slabs the sphere is paint and a neighbourhood in the paint
  set L := ⋃ i, range (K.slab i)
  have hL : IsClosed L :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (K.slabsInBody.isEmbedding i).continuous).isClosed
  have hSL : ∀ x ∈ S, x ∉ L → x ∈ K.paint := fun x hx hxL => hx.2.resolve_right fun h => by
    obtain ⟨p, w, rfl⟩ := mem_iUnion.1 h
    exact hxL (mem_iUnion.2 ⟨p.1, _, rfl⟩)
  have hnear : ∀ x ∈ S, x ∉ L → ∀ᶠ y in 𝓝 x, y ∈ K.paint → y ∈ S := fun x hx hxL => by
    filter_upwards [hL.isOpen_compl.mem_nhds hxL,
      (K.isClosed_balls_sdiff (connectedComponentIn_subset _ _ hx.1)).isOpen_compl.mem_nhds
        (show x ∈ (K.balls \ connectedComponentIn K.balls x)ᶜ from fun h => h.2
          (mem_connectedComponentIn (connectedComponentIn_subset _ _ hx.1)))] with y hy hy' hyp
    have hyb : y ∈ K.balls := ⟨K.slabsInBody'.subset hyp, fun h => by
      obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 h
      exact hy (mem_iUnion.2 ⟨i, mem_range_self w⟩)⟩
    refine ⟨?_, .inl hyp⟩
    rw [connectedComponentIn_eq hx.1]
    exact by_contra fun hn => hy' ⟨hyb, hn⟩
  -- a point of the seam near the source, the pole of the projection
  have hsrcL : H.source ∉ L := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact H.outerArc_notMem_slab 0 i (H.outerArc.source.symm ▸ hi)
  obtain ⟨χ⟩ := K.exists_homeomorph_ballSphere hz
  have hΓseam : ∀ x ∈ Γ, x ∈ K.seam → x = H.source ∨ x = H.target := by
    rintro _ ⟨p, hp, rfl⟩ hx
    simp only [rim] at hx ⊢
    split_ifs at hx ⊢ with h
    · rw [Path.extend_apply _ (mem_frontier_discSquare.1 hp).1.1] at hx ⊢
      by_contra hn
      rw [not_or] at hn
      exact H.bandArc_notMem_seam _ (fun e => hn.1 (by rw [e, H.bandArc.source]))
        (fun e => hn.2 (by rw [e, H.bandArc.target])) hx
    · have hu : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2 := by
        rcases (mem_frontier_discSquare.1 hp).2 with h' | h' | h' | h'
        exacts [.inl h', .inr (.inl h'), absurd h'.le h, .inr (.inr h')]
      rw [Path.extend_apply _ (upperParam_cases hp hu).1] at hx ⊢
      by_contra hn
      rw [not_or] at hn
      exact H.outerArc_notMem_seam _ (fun e => hn.1 (by rw [e, H.outerArc.source]))
        (fun e => hn.2 (by rw [e, H.outerArc.target])) hx
  -- the seam arc at a point of the seam, within the sphere
  have harcS : ∀ x ∈ S, x ∉ L → x ∈ K.seam → ∃ g : ℝ → W, ContinuousOn g (Icc (-1) 1) ∧
      InjOn g (Icc (-1) 1) ∧ g 0 = x ∧ g '' Icc (-1) 1 ⊆ K.seam ∩ S ∧
      ∀ᶠ y in 𝓝 x, y ∈ K.seam → y ∈ g '' Icc (-1) 1 := fun x hxS hxL hx => by
    obtain ⟨g, hg, hgi, hg0, hgs, hgn⟩ := K.exists_seamArc hx
    have hg0' := (hg.continuousAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      (hg0'.eventually (hg0.symm ▸ hnear x hxS hxL))
    set r := min 1 (δ / 2)
    have hr : 0 < r := lt_min one_pos (half_pos hδ)
    have hin : ∀ t ∈ Icc (-1 : ℝ) 1, r * t ∈ Icc (-1 : ℝ) 1 := fun t ht => abs_le.1 <| by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_one₀ (min_le_left _ _) (abs_nonneg _) (abs_le.2 ht)
    refine ⟨fun t => g (r * t), hg.comp (by fun_prop) hin, fun s hs t ht h =>
      mul_left_cancel₀ hr.ne' (hgi (hin s hs) (hin t ht) h), by simp [hg0], ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨hgs (mem_image_of_mem g (hin t ht)), hδ' ?_ ?_⟩
      · rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hr.le, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right hr.le (abs_le.2 ht)).trans_lt ?_
        linarith [min_le_right 1 (δ / 2)]
      · exact .inl (K.seam_subset_outer (hgs (mem_image_of_mem g (hin t ht))))
    · have hfar : x ∉ g '' (Icc (-1) 1 \ Ioo (-r) r) := fun ⟨s, hs, e⟩ => hs.2 <| by
        rw [hgi hs.1 (by norm_num) (e.trans hg0.symm)]
        exact ⟨neg_lt_zero.2 hr, hr⟩
      filter_upwards [hgn, ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
        (hg.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds hfar] with y hy hy' hys
      obtain ⟨s, hs, rfl⟩ := hy hys
      have hsr : s ∈ Ioo (-r) r := by_contra fun hn => hy' ⟨s, ⟨hs, hn⟩, rfl⟩
      refine ⟨s / r, ⟨?_, ?_⟩, by simp [mul_div_cancel₀ _ hr.ne']⟩
      · rw [le_div_iff₀ hr]; linarith [hsr.1]
      · rw [div_le_one hr]; exact hsr.2.le
  have hsrc : H.source ∈ Γ := by
    refine ⟨(0, 1), mem_frontier_discSquare.2 ⟨by norm_num [discSquare], .inl rfl⟩, ?_⟩
    simp [rim]
  obtain ⟨pole, hpole, hpoleΓ⟩ : ∃ pole ∈ S, pole ∉ Γ := by
    obtain ⟨g, -, hgi, -, hgs, -⟩ := harcS _ (hΓS hsrc) hsrcL H.source_mem
    by_contra hn
    simp only [not_exists, not_and, not_not] at hn
    have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, g t ∈ ({H.source, H.target} : Set W) := fun t ht =>
      hΓseam _ (hn _ (hgs (mem_image_of_mem g ht)).2) (hgs (mem_image_of_mem g ht)).1
    exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono (t := g ⁻¹' _ ∩ Icc (-1) 1)
      (fun t ht => ⟨hmem t ht, ht⟩) (Finite.of_finite_image
        ((toFinite ({H.source, H.target} : Set W)).subset (by
          rintro _ ⟨t, ht, rfl⟩; exact ht.1)) (hgi.mono inter_subset_right))
  -- the plane
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set st := stereographic' 2 (χ ⟨pole, hpole⟩)
  set toC := Complex.orthonormalBasisOneI.repr
  let e : ℂ → W := fun z => (χ.symm (st.symm (toC z))).1
  have hst : ∀ z : ℂ, toC z ∈ st.target := fun z => by
    rw [stereographic'_target]; exact mem_univ _
  have hec : Continuous e := continuous_subtype_val.comp (χ.symm.continuous.comp
    (st.continuousOn_symm.comp_continuous toC.continuous hst))
  have heS : ∀ z, e z ∈ S := fun z => (χ.symm _).2
  have hei : Injective e := fun z w h => toC.injective
    (st.symm.injOn (hst z) (hst w) (χ.symm.injective (Subtype.ext h)))
  have her : ∀ x ∈ S, x ≠ pole → ∃ z, e z = x := fun x hx hne => by
    have hs : χ ⟨x, hx⟩ ∈ st.source := by
      rw [stereographic'_source, mem_compl_iff, mem_singleton_iff]
      exact fun h => hne (congrArg Subtype.val (χ.injective h))
    exact ⟨toC.symm (st ⟨_, (χ ⟨x, hx⟩).2⟩), by simp [e, st.left_inv hs]⟩
  have hemb : IsEmbedding e := by
    refine IsEmbedding.subtypeVal.comp (χ.symm.isEmbedding.comp (IsOpenEmbedding.isEmbedding ?_))
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (f := fun z => st.symm (toC z)) (st.continuousOn_symm.comp_continuous toC.continuous hst)
      (fun z w h => toC.injective (st.symm.injOn (hst z) (hst w) h)) fun O hO => ?_
    rw [← image_image st.symm toC]
    exact st.symm.isOpen_image_of_subset_source (toC.toHomeomorph.isOpenMap _ hO) (by
      rintro _ ⟨z, -, rfl⟩; exact hst z)
  have hnear' : ∀ z, e z ∉ L → ∀ᶠ y in 𝓝 (e z), y ∈ K.paint → ∃ w, e w = y := fun z hz => by
    filter_upwards [hnear _ (heS z) hz, isOpen_compl_singleton.mem_nhds (show e z ≠ pole from
      fun h => by
        have h1 : χ.symm (st.symm (toC z)) = ⟨pole, hpole⟩ := Subtype.ext h
        have h2 := st.map_target (hst z)
        rw [show st.symm (toC z) = χ ⟨pole, hpole⟩ by rw [← h1, χ.apply_symm_apply],
          stereographic'_source] at h2
        exact h2 rfl)] with y hy hyp hyF
    exact her y (hy hyF) hyp
  -- the circle in the plane
  obtain ⟨φ, -, hφ⟩ := exists_homeomorph_discSquare
  have hφm : ∀ u : sphere (0 : ℂ) 1, φ.symm u ∈ frontier discSquare := fun u => by
    obtain ⟨p, hp, hpu⟩ := hφ.superset u.2
    rw [← hpu, φ.symm_apply_apply]
    exact hp
  have hΓe : ∀ x ∈ Γ, ∃ z, e z = x := fun x hx => her x (hΓS hx) fun h => hpoleΓ (h ▸ hx)
  choose γ hγ using fun u : sphere (0 : ℂ) 1 => hΓe _ (mem_image_of_mem (rim H) (hφm u))
  have hγc : Continuous γ := by
    rw [hemb.continuous_iff, show e ∘ γ = fun u : sphere (0 : ℂ) 1 => rim H (φ.symm u) from funext hγ]
    exact (continuousOn_rim H).comp_continuous (φ.symm.continuous.comp continuous_subtype_val) hφm
  have hγi : Injective γ := fun u v h => by
    have h1 := injOn_rim H (hφm u) (hφm v) (by rw [← hγ, ← hγ, h])
    exact Subtype.ext (φ.symm.injective h1)
  have hγr : ∀ z, z ∈ range γ ↔ e z ∈ Γ := fun z => by
    constructor
    · rintro ⟨u, rfl⟩
      exact hγ u ▸ mem_image_of_mem _ (hφm u)
    · rintro ⟨p, hp, hpz⟩
      refine ⟨⟨φ p, hφ ▸ mem_image_of_mem φ hp⟩, hei ?_⟩
      rw [hγ, φ.symm_apply_apply, hpz]
  have hΓL : ∀ z ∈ range γ, e z ∉ L := fun z hz h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hΓ _ ((hγr z).1 hz)).2.2 i hi
  have hclose : ∀ (X : Set W) x, x ∈ range γ → e x ∈ closure (Γ \ X) →
      x ∈ closure (range γ \ e ⁻¹' X) := fun X x _ hcl => by
    rw [hemb.isInducing.closure_eq_preimage_closure_image]
    refine closure_mono ?_ hcl
    rintro y ⟨hy, hyX⟩
    obtain ⟨z, rfl⟩ := hΓe y hy
    exact mem_image_of_mem e ⟨(hγr z).2 hy, hyX⟩
  have hends : ∀ x ∈ ({H.source, H.target} : Set W),
      x ∈ closure (Γ \ K.outer) ∧ x ∈ closure (Γ \ K.bandSides) := by
    intro x hx
    obtain ⟨t₀, hb, ho⟩ : ∃ t₀ : I, H.bandArc t₀ = x ∧ H.outerArc t₀ = x := by
      rcases hx with rfl | rfl
      exacts [⟨0, H.bandArc.source, H.outerArc.source⟩, ⟨1, H.bandArc.target, H.outerArc.target⟩]
    set O : Set I := {t | t ≠ 0 ∧ t ≠ 1}
    have hcl : t₀ ∈ closure O := by
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      refine closure_mono (s := Ioo (0 : ℝ) 1) (fun t ht => ?_) (show (t₀ : ℝ) ∈ closure _ by
        rw [closure_Ioo zero_ne_one]; exact t₀.2)
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, ⟨fun e => ht.1.ne' (congrArg Subtype.val e),
        fun e => ht.2.ne (congrArg Subtype.val e)⟩, rfl⟩
    refine ⟨hb ▸ closure_mono ?_ (image_closure_subset_closure_image H.bandArc.continuous
      (mem_image_of_mem _ hcl)), ho ▸ closure_mono ?_ (image_closure_subset_closure_image
        H.outerArc.continuous (mem_image_of_mem _ hcl))⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨((t : ℝ), 1), mem_frontier_discSquare.2 ⟨⟨t.2, by norm_num⟩, .inr (.inr (.inl rfl))⟩,
        by simp [rim, Path.extend_apply _ t.2]⟩, fun h => H.bandArc_notMem_seam t ht.1 ht.2
          (bandSides_inter_outer.subset ⟨(H.bandArc_mem t).2, h⟩)⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, fun h => H.outerArc_notMem_seam t ht.1 ht.2
          (bandSides_inter_outer.subset ⟨h, (H.outerArc_mem t).2⟩)⟩
      obtain ⟨q, hq, hu, hqt⟩ : ∃ q ∈ frontier discSquare, (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 2) ∧
          upperParam q = (t : ℝ) := by
        rcases le_or_gt (t : ℝ) (1 / 3) with h1 | h1
        · exact ⟨(0, 1 + 3 * t), mem_frontier_discSquare.2 ⟨⟨by norm_num, by linarith [t.2.1],
            by linarith⟩, .inl rfl⟩, .inl rfl, by simp only [upperParam]; ring⟩
        rcases le_or_gt (t : ℝ) (2 / 3) with h2 | h2
        · exact ⟨(3 * t - 1, 2), mem_frontier_discSquare.2 ⟨⟨⟨by linarith, by linarith⟩,
            by norm_num⟩, .inr (.inr (.inr rfl))⟩, .inr (.inr rfl),
            by simp only [upperParam]; ring⟩
        · exact ⟨(1, 4 - 3 * t), mem_frontier_discSquare.2 ⟨⟨by norm_num, by linarith [t.2.2],
            by linarith⟩, .inr (.inl rfl)⟩, .inr (.inl rfl), by simp only [upperParam]; ring⟩
      exact ⟨q, hq, by rw [rim_upper H hq hu, hqt, Path.extend_apply _ t.2]⟩
  obtain ⟨A, hA, hAU, hAγ, hAC⟩ := exists_crossedBand_of_colours hγc hγi
    (A := e ⁻¹' K.outer) (B := e ⁻¹' K.bandSides) (C := e ⁻¹' K.seam) (U := e ⁻¹' Lᶜ)
    (K.isClosed_outer.preimage hec) (K.isCompact_bandSides.isClosed.preimage hec)
    (K.isClosed_seam.preimage hec) (fun z hz => bandSides_inter_outer.subset hz.symm)
    (hL.isOpen_compl.preimage hec) hΓL
    ((((toFinite ({H.source, H.target} : Set W)).preimage hei.injOn)).subset fun z hz =>
      hΓseam _ ((hγr z).1 hz.2) hz.1)
    (fun z hz => by
      filter_upwards [(hL.isOpen_compl.preimage hec).mem_nhds (hΓL z hz.2)] with y hy
      exact hSL _ (heS y) hy)
    (fun z hz => by
      obtain ⟨g, hg, hgi, hg0, hgs, hgn⟩ := harcS _ (heS z) (hΓL z hz.2) hz.1
      have hg0' := (hg.continuousAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
        (hg0'.eventually (hg0.symm ▸ hnear' z (hΓL z hz.2)))
      set r := min 1 (δ / 2)
      have hr : 0 < r := lt_min one_pos (half_pos hδ)
      have hin : ∀ t ∈ Icc (-1 : ℝ) 1, r * t ∈ Icc (-1 : ℝ) 1 := fun t ht => abs_le.1 <| by
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_one₀ (min_le_left _ _) (abs_nonneg _) (abs_le.2 ht)
      have hex : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ w, e w = g (r * t) := fun t ht => hδ' (by
        rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hr.le, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right hr.le (abs_le.2 ht)).trans_lt ?_
        linarith [min_le_right 1 (δ / 2)])
        (.inl (K.seam_subset_outer (hgs (mem_image_of_mem g (hin t ht))).1))
      let g' : ℝ → ℂ := fun t => invFun e (g (r * t))
      have hg' : ∀ t ∈ Icc (-1 : ℝ) 1, e (g' t) = g (r * t) := fun t ht => invFun_eq (hex t ht)
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      refine ⟨g', ?_, fun s hs t ht h => ?_, hei (by rw [hg' 0 h0, mul_zero, hg0]), ?_, ?_⟩
      · rw [hemb.isInducing.continuousOn_iff]
        exact (hg.comp (by fun_prop) hin).congr hg'
      · exact mul_left_cancel₀ hr.ne' (hgi (hin s hs) (hin t ht)
          (by rw [← hg' s hs, ← hg' t ht, h]))
      · rintro _ ⟨t, ht, rfl⟩
        show e (g' t) ∈ K.seam
        rw [hg' t ht]
        exact (hgs (mem_image_of_mem g (hin t ht))).1
      · have hfar : e z ∉ g '' (Icc (-1) 1 \ Ioo (-r) r) := fun ⟨s, hs, he⟩ => hs.2 <| by
          rw [hgi hs.1 h0 (he.trans hg0.symm)]
          exact ⟨neg_lt_zero.2 hr, hr⟩
        filter_upwards [hec.continuousAt.eventually (hgn.and
          (((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
            (hg.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds hfar))] with y hy hys
        obtain ⟨s, hs, hse⟩ := hy.1 hys
        have hsr : s ∈ Ioo (-r) r := by_contra fun hn => hy.2 ⟨s, ⟨hs, hn⟩, hse⟩
        have hsI : s / r ∈ Icc (-1 : ℝ) 1 := ⟨by rw [le_div_iff₀ hr]; linarith [hsr.1],
          by rw [div_le_one hr]; exact hsr.2.le⟩
        exact ⟨s / r, hsI, hei (by rw [hg' _ hsI, mul_div_cancel₀ _ hr.ne', hse])⟩)
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hends (e z) (hΓseam _ ((hγr z).1 hz.2) hz.1)
      exact ⟨hclose _ z hz.2 h1, hclose _ z hz.2 h2⟩)
  set t₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hA0 : IsEmbedding fun u => A (u, t₀) :=
    hA.comp (isEmbedding_prodMkLeft t₀)
  have hex : ∀ p ∈ frontier discSquare, ∃ u, e (A (u, t₀)) = rim H p := fun p hp => by
    obtain ⟨z, hz⟩ := hΓe _ (mem_image_of_mem (rim H) hp)
    obtain ⟨u, hu⟩ := hAγ.symm.subset ((hγr z).2 (hz ▸ mem_image_of_mem _ hp))
    exact ⟨u, by rw [show A (u, t₀) = z from hu, hz]⟩
  let ρ : ℝ × ℝ → sphere (0 : ℂ) 1 := fun p =>
    if h : p ∈ frontier discSquare then (hex p h).choose else ⟨1, by simp⟩
  have hρ : ∀ p ∈ frontier discSquare, e (A (ρ p, t₀)) = rim H p := fun p hp => by
    simp only [ρ, dif_pos hp]
    exact (hex p hp).choose_spec
  refine ⟨fun q => e (A q), ρ, hemb.comp hA, ?_, fun i => ?_, fun u t => hAC u t, ?_, ?_,
    fun p hp h1 => (hρ p hp).trans (by simp [rim, h1]),
    fun p hp hu => (hρ p hp).trans (rim_upper H hp hu)⟩
  · rintro _ ⟨q, rfl⟩
    exact hSL _ (heS _) (hAU (mem_range_self q))
  · rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ h
    exact hAU (mem_range_self q) (mem_iUnion.2 ⟨i, h⟩)
  · rw [(hemb.comp hA0).isInducing.continuousOn_iff]
    exact (continuousOn_rim H).congr hρ
  · refine ⟨fun _ _ => mem_univ _, fun p hp q hq h => injOn_rim H hp hq ?_, fun u _ => ?_⟩
    · rw [← hρ p hp, ← hρ q hq, h]
    · obtain ⟨p, hp, hpu⟩ := (hγr _).1 (hAγ.subset (mem_range_self u))
      exact ⟨p, hp, hA0.injective (hei ((hρ p hp).trans hpu))⟩

end Carving.HalfDisc

end Canon

end
