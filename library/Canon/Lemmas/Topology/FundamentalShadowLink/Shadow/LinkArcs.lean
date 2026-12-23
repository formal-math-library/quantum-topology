/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Pieces
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Thickening
import Canon.Lemmas.Topology.LineOrCircle

/-!
# The open arcs of a fundamental shadow link

Each point of a fundamental shadow link lies in an open arc: in the interior of a strand, or in an
arc from the end of a strand on into the next strand.

## Main definitions

* `FundamentalShadowLink.arcPoint`: the points of the strands.

## Main results

* `FundamentalShadowLink.exists_isOpenEmbedding_link`: the open arcs.
-/

noncomputable section

open Set Topology

/-- The interior of an arc is an open arc if it is open. -/
theorem OpenArc.exists_isOpenEmbedding_of_injOn {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (ho : IsOpen (f '' Ioo a b)) : ∃ G : ℝ → X, IsOpenEmbedding G ∧ range G = f '' Ioo a b := by
  obtain ⟨ψ⟩ := nonempty_homeomorph_of_isOpen_isConnected isOpen_Ioo
    (isConnected_Ioo hab)
  have h₁ : IsClosedEmbedding ((Icc a b).domRestrict f) :=
    hf.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)
  have h₂ : range (fun t => f (ψ.symm t)) = f '' Ioo a b := by
    rw [image_eq_range]
    exact ψ.symm.surjective.range_comp fun t : Ioo a b => f t
  exact ⟨fun t => f (ψ.symm t), ⟨h₁.isEmbedding.comp
    ((IsEmbedding.inclusion Ioo_subset_Icc_self).comp ψ.symm.isEmbedding), h₂ ▸ ho⟩, h₂⟩

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The link is compact. -/
theorem compactSpace_link : CompactSpace D.link :=
  have : CompactSpace D.Space := inferInstanceAs (CompactSpace (Quot D.Glued))
  isCompact_iff_compactSpace.1 D.isClosed_link.isCompact

/-- The image of an open set of points of the blocks is open if it is a union of fibres. -/
theorem isOpen_image_mk {O : Set (Fin g × Block × Bool)} (hO : IsOpen O)
    (h : ∀ ⦃x y⦄, SameBlockPoint x y → x ∈ O → y ∈ O)
    (h' : ∀ x ∈ O, ∀ i, x.2.1.1 i = 2 / 3 → D.acrossTriangle x i ∈ O) :
    IsOpen (Quot.mk D.Glued '' O) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  convert hO
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    rcases D.mk_eq_mk_iff.1 e with e | ⟨i, hi, e⟩
    exacts [h e hx, h e (h' x hx i hi)]
  · exact fun hy => ⟨y, hy, rfl⟩

/-- The point of the link on the strand from the corner `i` to the corner `k` with the coordinate
`s` at `i`. -/
def arcPoint (v : Fin g) {i k : Fin 4} (h : i ≠ k) (s : ℝ) : D.link :=
  ⟨_, D.segmentPoint_mem v h (projIcc (1 / 3) (2 / 3) (by norm_num) s) false⟩

/-- The points of a strand depend continuously on the coordinate. -/
theorem continuous_arcPoint (v : Fin g) {i k : Fin 4} (h : i ≠ k) :
    Continuous (D.arcPoint v h) := by
  have h₁ : Continuous fun s : Icc (1 / 3 : ℝ) (2 / 3) =>
      (⟨_, D.segmentPoint_mem v h s false⟩ : D.link) := by
    refine (continuous_quot_mk.comp (continuous_const.prodMk
      (Continuous.prodMk ?_ continuous_const))).subtype_mk _
    refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
    split_ifs
    exacts [continuous_subtype_val, continuous_const.sub continuous_subtype_val, continuous_const]
  exact h₁.comp continuous_projIcc

variable {D}

/-- A point of the link over a point of a block with two coordinates that are not zero. -/
theorem eq_arcPoint {x : D.link} {y : Fin g × Block × Bool} (hx : Quot.mk D.Glued y = x.1)
    {i k : Fin 4} (h : i ≠ k) (hi : y.2.1.1 i ≠ 0) (hk : y.2.1.1 k ≠ 0) :
    x = D.arcPoint y.1 h (y.2.1.1 i) := by
  obtain ⟨v, q, b⟩ := y
  obtain ⟨a, c, hac, ha, hc⟩ := (D.mk_mem_link_iff _).1 (hx ▸ x.2)
  have key : ∀ m, m ≠ i → m ≠ k → q.1 m = 0 := fun m h₁ h₂ => by
    have : ∀ a c i k m : Fin 4, a ≠ c → i ≠ k → a ≠ i → a ≠ k → c ≠ i → c ≠ k → m ≠ i → m ≠ k →
      m = a ∨ m = c := by decide
    rcases this a c i k m hac h (fun e => hi (e ▸ ha)) (fun e => hk (e ▸ ha)) (fun e => hi (e ▸ hc))
      (fun e => hk (e ▸ hc)) h₁ h₂ with rfl | rfl <;> assumption
  have hsum : q.1 i + q.1 k = 1 := by
    rw [← Finset.sum_pair h, Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_, q.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact key m hm.1 hm.2
  have hs : q.1 i ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨by linarith [(q.2.1 k).2], (q.2.1 i).2⟩
  have hq : q = segmentPoint h (projIcc (1 / 3) (2 / 3) (by norm_num) (q.1 i)) :=
    Subtype.ext (funext fun m => by
      rw [projIcc_of_mem _ hs]
      simp only [segmentPoint]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]; linarith
      · exact key m h1 h2)
  refine Subtype.ext (hx.symm.trans (Eq.trans ?_ (D.mk_segmentPoint_layer v h _ b false)))
  exact congrArg (fun r => Quot.mk D.Glued (v, r, b)) hq

/-- The coordinates of the points of a strand. -/
theorem segmentPoint_apply {i k : Fin 4} (h : i ≠ k) {s : ℝ} (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3))
    (m : Fin 4) : (segmentPoint h (projIcc (1 / 3) (2 / 3) (by norm_num) s)).1 m =
      if m = i then s else if m = k then 1 - s else 0 := by
  rw [projIcc_of_mem _ hs]
  rfl

/-- A point of a strand near its end, in the coordinates. -/
theorem arcPoint_mem (D : FundamentalShadowLink g) (v : Fin g) {i k : Fin 4} (h : i ≠ k) {s : ℝ}
    (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) : ∃ q : Block, q.1 i = s ∧ q.1 k = 1 - s ∧
      Quot.mk D.Glued (v, q, false) = (D.arcPoint v h s).1 :=
  ⟨_, by rw [segmentPoint_apply h hs, if_pos rfl],
    by rw [segmentPoint_apply h hs, if_neg h.symm, if_pos rfl], rfl⟩

/-- Two points of strands near their ends. -/
theorem eq_of_arcPoint_eq {v w : Fin g} {i k j l : Fin 4} {h : i ≠ k} {h' : j ≠ l} {s t : ℝ}
    (hs : s ∈ Ioc (1 / 2 : ℝ) (2 / 3)) (ht : t ∈ Ioc (1 / 2 : ℝ) (2 / 3))
    (e : D.arcPoint v h s = D.arcPoint w h' t) :
    s = t ∧ ((v, i) = (w, j) ∨ s = 2 / 3 ∧ D.partner (v, i) = (w, j)) := by
  -- a coordinate that is large
  have key : ∀ {q : Block} {j l : Fin 4} (h' : j ≠ l) {t : ℝ}, t ∈ Ioc (1 / 2 : ℝ) (2 / 3) →
      q = segmentPoint h' (projIcc (1 / 3) (2 / 3) (by norm_num) t) → ∀ m, 1 / 2 < q.1 m →
        m = j ∧ q.1 m = t := by
    rintro _ j l h' t ht rfl m hm
    rw [segmentPoint_apply h' ⟨by linarith [ht.1], ht.2⟩] at hm ⊢
    split_ifs at hm ⊢ with h₁ h₂
    · exact ⟨h₁, rfl⟩
    · linarith [ht.1]
    · norm_num at hm
  have hi : (segmentPoint h (projIcc (1 / 3) (2 / 3) (by norm_num) s)).1 i = s := by
    rw [segmentPoint_apply h ⟨by linarith [hs.1], hs.2⟩, if_pos rfl]
  rcases D.mk_eq_mk_iff.1 (congrArg Subtype.val e) with ⟨h₁, h₂, -⟩ | ⟨m, hm, h₁, h₂, -⟩
  · obtain ⟨h₃, h₄⟩ := key h' ht h₂ i (hs.1.trans_eq hi.symm)
    exact ⟨hi.symm.trans h₄, .inl (Prod.ext h₁ h₃)⟩
  · obtain ⟨rfl, h₃⟩ := key h hs rfl m ((by norm_num : (1 / 2 : ℝ) < 2 / 3).trans_eq hm.symm)
    obtain ⟨h₄, h₅⟩ := key h' ht h₂ (D.gluing (v, m) m) (by
      simp only [acrossTriangle, permBlock, Equiv.symm_apply_apply]
      exact hs.1.trans_eq hi.symm)
    simp only [acrossTriangle, permBlock, Equiv.symm_apply_apply] at h₅
    exact ⟨hi.symm.trans h₅, .inr ⟨h₃.symm.trans hm,
      Prod.ext h₁ ((D.gluing_apply _).symm.trans h₄)⟩⟩

variable (D)

/-- The points of a block near the end of the strand from the corner of `e` to the corner `k`. -/
def endStar (e : Fin g × Fin 4) (k : Fin 4) : Set (Fin g × Block × Bool) :=
  {x | x.1 = e.1 ∧ 7 / 12 < x.2.1.1 e.2 ∧ 0 < x.2.1.1 k}

/-- It is open. -/
theorem isOpen_endStar (e : Fin g × Fin 4) (k : Fin 4) : IsOpen (endStar e k) := by
  have h : ∀ i, Continuous fun x : Fin g × Block × Bool => x.2.1.1 i := fun i =>
    (continuous_coord i).comp (continuous_fst.comp continuous_snd)
  exact ((isOpen_discrete {e.1}).preimage continuous_fst).inter
    ((isOpen_lt continuous_const (h _)).inter (isOpen_lt continuous_const (h _)))

/-- The glued points are near the end of the next strand. -/
theorem acrossTriangle_mem_endStar {e : Fin g × Fin 4} {k : Fin 4} {x : Fin g × Block × Bool}
    (hx : x ∈ endStar e k) {i : Fin 4} (hi : x.2.1.1 i = 2 / 3) :
    D.acrossTriangle x i ∈ endStar (D.partner e) (D.gluing e k) := by
  obtain ⟨v, q, b⟩ := x
  obtain ⟨w, j⟩ := e
  obtain ⟨rfl, h₁, h₂⟩ := hx
  obtain rfl : i = j := by
    by_contra h
    have h₃ := Finset.add_le_sum (fun k _ => (q.2.1 k).1) (Finset.mem_univ i) (Finset.mem_univ j) h
    rw [q.2.2] at h₃
    linarith
  refine ⟨rfl, ?_, ?_⟩
  · rw [← D.gluing_apply]
    simpa [acrossTriangle, permBlock] using h₁
  · simpa [acrossTriangle, permBlock] using h₂

/-- **The open arc at the end of a strand.** -/
theorem exists_isOpenEmbedding_end (e : Fin g × Fin 4) {k : Fin 4} (h : e.2 ≠ k) :
    ∃ G : ℝ → D.link, IsOpenEmbedding G ∧
      ∀ s ∈ Ioc (7 / 12 : ℝ) (2 / 3), D.arcPoint e.1 h s ∈ range G := by
  have := D.t2Space_space
  have h' : (D.partner e).2 ≠ D.gluing e k := by
    rw [← D.gluing_apply]
    exact (D.gluing e).injective.ne h
  let f : ℝ → D.link := fun t =>
    if t ≤ 0 then D.arcPoint e.1 h (2 / 3 + t) else D.arcPoint (D.partner e).1 h' (2 / 3 - t)
  have h₀ : D.arcPoint e.1 h (2 / 3) = D.arcPoint (D.partner e).1 h' (2 / 3) := by
    obtain ⟨q, hq, hq', hx⟩ := D.arcPoint_mem e.1 h (s := 2 / 3) (by norm_num)
    have h₁ : (D.acrossTriangle (e.1, q, false) e.2).2.1.1 (D.partner e).2 = 2 / 3 := by
      rw [← D.gluing_apply]
      simpa [acrossTriangle, permBlock] using hq
    have h₂ : (D.acrossTriangle (e.1, q, false) e.2).2.1.1 (D.gluing e k) = 1 - 2 / 3 := by
      simpa [acrossTriangle, permBlock] using hq'
    have h₃ := (D.mk_eq_mk_iff.2 (.inr ⟨e.2, hq, rfl, rfl, .inl rfl⟩)).symm.trans hx
    refine (eq_arcPoint h₃ h' (by rw [h₁]; norm_num) (by rw [h₂]; norm_num)).trans ?_
    rw [h₁]
    rfl
  have hf₀ : ∀ t ≤ 0, f t = D.arcPoint e.1 h (2 / 3 + t) := fun t ht => if_pos ht
  have hf₁ : ∀ t, 0 ≤ t → f t = D.arcPoint (D.partner e).1 h' (2 / 3 - t) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · simpa [f] using h₀
    · exact if_neg ht.not_ge
  have hf : Continuous f := by
    refine Continuous.if_le ((D.continuous_arcPoint _ _).comp (by fun_prop))
      ((D.continuous_arcPoint _ _).comp (by fun_prop)) continuous_id continuous_const ?_
    rintro _ rfl
    simpa using h₀
  have hi' : ∀ t ∈ Icc (-1 / 12 : ℝ) 0, ∀ u ∈ Icc (0 : ℝ) (1 / 12), f t = f u → t = u := by
    intro t ht u hu e'
    rw [hf₀ t ht.2, hf₁ u hu.1] at e'
    obtain ⟨h₁, h₂ | ⟨h₂, -⟩⟩ := eq_of_arcPoint_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ e'
    · exact absurd h₂.symm (D.partner_ne e)
    · linarith
  have hi : InjOn f (Icc (-1 / 12) (1 / 12)) := by
    intro t ht u hu e'
    rcases le_total t 0 with h₁ | h₁ <;> rcases le_total u 0 with h₂ | h₂
    · rw [hf₀ t h₁, hf₀ u h₂] at e'
      linarith [(eq_of_arcPoint_eq ⟨by linarith [ht.1], by linarith⟩
        ⟨by linarith [hu.1], by linarith⟩ e').1]
    · exact hi' t ⟨ht.1, h₁⟩ u ⟨h₂, hu.2⟩ e'
    · exact (hi' u ⟨hu.1, h₂⟩ t ⟨h₁, ht.2⟩ e'.symm).symm
    · rw [hf₁ t h₁, hf₁ u h₂] at e'
      linarith [(eq_of_arcPoint_eq ⟨by linarith [ht.2], by linarith⟩
        ⟨by linarith [hu.2], by linarith⟩ e').1]
  have hm : f '' Ioo (-1 / 12) (1 / 12) = Subtype.val ⁻¹'
      (Quot.mk D.Glued '' (endStar e k ∪ endStar (D.partner e) (D.gluing e k))) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total t 0 with h₁ | h₁
      · obtain ⟨q, hq, hq', hx⟩ := D.arcPoint_mem e.1 h (s := 2 / 3 + t)
          ⟨by linarith [ht.1], by linarith⟩
        exact ⟨(e.1, q, false), .inl ⟨rfl, lt_of_lt_of_eq (by linarith [ht.1]) hq.symm,
          lt_of_lt_of_eq (by linarith) hq'.symm⟩, hx.trans (congrArg Subtype.val (hf₀ t h₁).symm)⟩
      · obtain ⟨q, hq, hq', hx⟩ := D.arcPoint_mem (D.partner e).1 h' (s := 2 / 3 - t)
          ⟨by linarith [ht.2], by linarith⟩
        exact ⟨((D.partner e).1, q, false), .inr ⟨rfl, lt_of_lt_of_eq (by linarith [ht.2]) hq.symm,
          lt_of_lt_of_eq (by linarith) hq'.symm⟩, hx.trans (congrArg Subtype.val (hf₁ t h₁).symm)⟩
    · rintro ⟨y, ⟨hy, h₁, h₂⟩ | ⟨hy, h₁, h₂⟩, hx⟩
      · have h₃ := (y.2.1.2.1 e.2).2
        refine ⟨y.2.1.1 e.2 - 2 / 3, ⟨by linarith, by linarith⟩, (hf₀ _ (by linarith)).trans ?_⟩
        rw [eq_arcPoint hx h (by linarith) h₂.ne', hy]
        ring_nf
      · have h₃ := (y.2.1.2.1 (D.partner e).2).2
        refine ⟨2 / 3 - y.2.1.1 (D.partner e).2, ⟨by linarith, by linarith⟩,
          (hf₁ _ (by linarith)).trans ?_⟩
        rw [eq_arcPoint hx h' (by linarith) h₂.ne', hy]
        ring_nf
  have ho : IsOpen (f '' Ioo (-1 / 12) (1 / 12)) := by
    rw [hm]
    refine (D.isOpen_image_mk ((isOpen_endStar _ _).union (isOpen_endStar _ _)) ?_ ?_).preimage
      continuous_subtype_val
    · rintro x y ⟨h₁, h₂, -⟩ hx
      simpa only [endStar, mem_union, mem_ofPred_eq, h₁, h₂] using hx
    · rintro x (hx | hx) i hi
      · exact .inr (D.acrossTriangle_mem_endStar hx hi)
      · have := D.acrossTriangle_mem_endStar hx hi
        rw [D.partner_partner, D.gluing_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
        exact .inl this
  obtain ⟨G, hG, hr⟩ := OpenArc.exists_isOpenEmbedding_of_injOn (by norm_num) hf.continuousOn hi ho
  refine ⟨G, hG, fun s hs => hr ▸ ⟨s - 2 / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩⟩
  simp [f, hs.2]

/-- **The open arc in the middle of a strand.** -/
theorem exists_isOpenEmbedding_middle (v : Fin g) {i k : Fin 4} (h : i ≠ k) :
    ∃ G : ℝ → D.link, IsOpenEmbedding G ∧
      ∀ s ∈ Ioo (3 / 8 : ℝ) (5 / 8), D.arcPoint v h s ∈ range G := by
  have := D.t2Space_space
  let O : Set (Fin g × Block × Bool) := {x | x.1 = v ∧ 3 / 8 < x.2.1.1 i ∧ 3 / 8 < x.2.1.1 k}
  have hO : ∀ x ∈ O, ∀ m, x.2.1.1 m ≠ 2 / 3 := by
    rintro ⟨v, q, b⟩ ⟨-, h₁, h₂⟩ m hm
    have h₃ : ∀ m n, m ≠ n → q.1 m + q.1 n ≤ 1 := fun m n hmn =>
      (Finset.add_le_sum (fun k _ => (q.2.1 k).1) (Finset.mem_univ m) (Finset.mem_univ n)
        hmn).trans_eq q.2.2
    by_cases hi : m = i
    · have := h₃ m k (hi ▸ h)
      simp only at hm h₁ h₂
      linarith
    · have := h₃ m i hi
      simp only at hm h₁ h₂
      linarith
  have hi : InjOn (D.arcPoint v h) (Icc (3 / 8) (5 / 8)) := by
    intro s hs t ht e
    have h₁ : ∀ {s : ℝ}, s ∈ Icc (3 / 8 : ℝ) (5 / 8) → s ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases D.mk_eq_mk_iff.1 (congrArg Subtype.val e) with ⟨-, h₂, -⟩ | ⟨m, hm, -⟩
    · have h₃ := congrArg (fun q : Block => q.1 i) h₂
      simp only [segmentPoint_apply h (h₁ hs), segmentPoint_apply h (h₁ ht), if_true] at h₃
      exact h₃
    · simp only [segmentPoint_apply h (h₁ hs)] at hm
      split_ifs at hm <;> linarith [hs.1, hs.2]
  have hm : D.arcPoint v h '' Ioo (3 / 8) (5 / 8) = Subtype.val ⁻¹' (Quot.mk D.Glued '' O) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨q, hq, hq', hx⟩ := D.arcPoint_mem v h (s := s)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨(v, q, false), ⟨rfl, lt_of_lt_of_eq hs.1 hq.symm,
        lt_of_lt_of_eq (by linarith [hs.2]) hq'.symm⟩, hx⟩
    · rintro ⟨y, ⟨hy, h₁, h₂⟩, hx⟩
      have h₃ := Finset.add_le_sum (fun k _ => (y.2.1.2.1 k).1) (Finset.mem_univ i)
        (Finset.mem_univ k) h
      rw [y.2.1.2.2] at h₃
      exact ⟨_, ⟨h₁, by linarith⟩, by rw [eq_arcPoint hx h (by linarith) (by linarith), hy]⟩
  have ho : IsOpen (D.arcPoint v h '' Ioo (3 / 8) (5 / 8)) := by
    have hc : ∀ i, Continuous fun x : Fin g × Block × Bool => x.2.1.1 i := fun i =>
      (continuous_coord i).comp (continuous_fst.comp continuous_snd)
    rw [hm]
    refine (D.isOpen_image_mk (((isOpen_discrete {v}).preimage continuous_fst).inter
      ((isOpen_lt continuous_const (hc _)).inter (isOpen_lt continuous_const (hc _)))) ?_
        fun x hx i hi => absurd hi (hO x hx i)).preimage continuous_subtype_val
    rintro x y ⟨h₁, h₂, -⟩ ⟨h₃, h₄, h₅⟩
    exact ⟨h₁.symm.trans h₃, h₄.trans_eq (congrArg (fun q : Block => q.1 i) h₂),
      h₅.trans_eq (congrArg (fun q : Block => q.1 k) h₂)⟩
  obtain ⟨G, hG, hr⟩ := OpenArc.exists_isOpenEmbedding_of_injOn (by norm_num)
    (D.continuous_arcPoint v h).continuousOn hi ho
  exact ⟨G, hG, fun s hs => hr ▸ ⟨s, hs, rfl⟩⟩

/-- **The open arcs of the link**: each point of the link lies in one. -/
theorem exists_isOpenEmbedding_link (x : D.link) :
    ∃ G : ℝ → D.link, IsOpenEmbedding G ∧ x ∈ range G := by
  obtain ⟨⟨v, q, b⟩, hy⟩ := Quot.mk_surjective x.1
  obtain ⟨a, c, hac, ha, hc⟩ := (D.mk_mem_link_iff _).1 (hy ▸ x.2)
  obtain ⟨i, k, h, hik⟩ : ∃ i k, i ≠ k ∧ ∀ m, m ≠ i → m ≠ k → m = a ∨ m = c := by
    clear ha hc
    revert a c
    decide
  have hsum : q.1 i + q.1 k = 1 := by
    rw [← Finset.sum_pair h, Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_, q.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hik m hm.1 hm.2 with rfl | rfl <;> assumption
  have hi := (q.2.1 i).2
  have hk := (q.2.1 k).2
  have h₁ := eq_arcPoint hy h (by simp only; linarith) (by simp only; linarith)
  have h₂ := eq_arcPoint hy h.symm (by simp only; linarith) (by simp only; linarith)
  rcases lt_or_ge (7 / 12) (q.1 i) with h₃ | h₃
  · obtain ⟨G, hG, hr⟩ := D.exists_isOpenEmbedding_end (v, i) h
    exact ⟨G, hG, h₁ ▸ hr _ ⟨h₃, hi⟩⟩
  rcases lt_or_ge (7 / 12) (q.1 k) with h₄ | h₄
  · obtain ⟨G, hG, hr⟩ := D.exists_isOpenEmbedding_end (v, k) h.symm
    exact ⟨G, hG, h₂ ▸ hr _ ⟨h₄, hk⟩⟩
  · obtain ⟨G, hG, hr⟩ := D.exists_isOpenEmbedding_middle v h
    exact ⟨G, hG, h₁ ▸ hr _ ⟨by linarith, by linarith⟩⟩

end FundamentalShadowLink
