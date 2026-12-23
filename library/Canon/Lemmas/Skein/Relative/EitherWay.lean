/-
The two smoothings of a crossing of bands which meet the framed points either way round.
-/
import Canon.Lemmas.Skein.Relative.RegionGraph
import Canon.Lemmas.Skein.Relative.SameSide

/-!
# Skein triples of bands which meet the framed points either way round

A relative framed link respects the directions of its framed points.  Here the directions are left
open: let a link cross in a ball, and let the link and its two smoothings be relative framed links
for the same intervals, each of the three for directions of its own.  Then they are a skein triple
for some common directions.

The smoothings have bands with the directions of the link as soon as the same side is up on both
strands of the crossing, if these lie on one component or on two rectangles
(`Skein.IsRelLinkParam.isRelSkeinTriple_of_side`).  Two rectangles with the wrong side up are put
right by turning one of them over, which changes the directions at its two ends.  One component
with the wrong side up is impossible: the part of it between the two strands, closed up by a band
of one of the smoothings, would be a Möbius band and a component of a relative framed link.

## Main results

* `Skein.IsRelLinkParam.exists_eq_band`: a component of a relative framed link which misses the
  boundary of the region is one of its closed bands.
* `Skein.IsRelLinkParam.mul_mul_mul_neg_of_loop`: the same side is up on both strands, if one
  rectangle crosses itself and both smoothings are relative framed links, for whatever framed
  points.
* `Skein.IsRelLinkParam.exists_turn`: rectangles turned over, and the directions which they
  respect then.
* `Skein.exists_isRelSkeinTriple`: common directions for a link and its two smoothings.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The components of a relative framed link away from the boundary.**  A connected part of a
relative framed link which is open and closed in the link and misses the boundary of the region
is one of the closed bands of the link. -/
theorem IsRelLinkParam.exists_eq_band (h : IsRelLinkParam I N ξ b a) {K K' : Set W}
    (hK : IsConnected K) (hKc : IsClosed K) (hK'c : IsClosed K') (hd : Disjoint K K')
    (hL : bandSet b ∪ arcSet a = K ∪ K') (hbd : Disjoint K (regionBoundary I N)) :
    ∃ i, K = band b i := by
  have hc : ∀ j, IsCompact (a j '' bandRect) := fun j =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.2.1 j).continuousOn
  have hconn : ∀ j, IsConnected (a j '' bandRect) := fun j =>
    ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      (h.2.2.1 j).continuousOn
  -- the components, closed bands and rectangles
  let C : Fin n ⊕ Fin m → Set W := Sum.elim (band b) fun j => a j '' bandRect
  have hcl : ∀ x, IsClosed (C x) := by
    rintro (i | j)
    · exact (h.1.isCompact_band i).isClosed
    · exact (hc j).isClosed
  have hCc : ∀ x, IsConnected (C x) := by
    rintro (i | j)
    · exact h.1.isConnected_band i
    · exact hconn j
  have hU : ⋃ x, C x = K ∪ K' := by
    rw [← hL, iUnion_sum, bandSet_eq_iUnion, ← arcBandSet_eq_arcSet]
    rfl
  have hmix : ∀ i j, Disjoint (band b i) (a j '' bandRect) := fun i j => by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, t⟩, hp, rfl⟩ ⟨q, hq, he⟩
    exact h.2.2.2.2.2.1 i j s t (abs_le.2 hp.2) q hq he.symm
  have hCd : Pairwise (Function.onFun Disjoint C) := by
    rintro (i | j) (i' | j') hne
    · exact h.1.pairwise_disjoint_band fun e => hne (by rw [e])
    · exact hmix i j'
    · exact (hmix i' j).symm
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
      exact hne (by rw [(h.2.2.2.2.1 j' j p' hp' p hp hpp).1])
  obtain ⟨x, hx⟩ := FinitePieces.exists_subset hcl hCd hK (hU ▸ subset_union_left)
  have hxK : C x ⊆ K := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hCc x).isPreconnected K K' hKc hK'c
      (hU ▸ subset_iUnion C x) (by rw [hd.inter_eq, inter_empty]) with h' | h'
    · exact h'
    · obtain ⟨y, hy⟩ := hK.nonempty
      exact absurd (h' (hx hy)) (Set.disjoint_left.1 hd hy)
  rcases x with i | j
  · exact ⟨i, hx.antisymm hxK⟩
  · have hz : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
      ⟨left_mem_Icc.2 zero_le_one, by norm_num, by norm_num⟩
    exact absurd ((h.2.2.2.2.2.2.1 j _ hz).2.2 (Or.inl rfl))
      (Set.disjoint_left.1 hbd (hxK (mem_image_of_mem _ hz)))

/-- **A twisted loop is not part of a relative framed link.**  Let the band `smoothingArc α β` of a
smoothing of the standard crossing and the embedded rectangle `S` outside the ball be joined at
both ends, the second time with a flip.  The Möbius band which they form is not a component of a
relative framed link, away from the boundary of the region. -/
theorem IsRelLinkParam.not_twisted_loop (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : Continuous φ) (hinj : InjOn φ standardBall)
    (hbd : ∀ p ∈ standardBall, φ p ∉ regionBoundary I N) {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    {S : ℝ × ℝ → W} (hS : ContinuousOn S bandRect) (hSi : InjOn S bandRect)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, S (0, t) = φ (underStrip (3 * β, -(α * t))))
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, S (1, t) = φ (overStrip (3 * α, β * t)))
    (hSB : ∀ p ∈ bandRect, S p ∈ φ '' standardBall → p.1 = 0 ∨ p.1 = 1)
    (hSbd : ∀ p ∈ bandRect, S p ∉ regionBoundary I N) {K' : Set W} (hK' : IsClosed K')
    (hd : Disjoint (S '' bandRect ∪ φ '' smoothingArc α β) K')
    (hL : bandSet b ∪ arcSet a = S '' bandRect ∪ φ '' smoothingArc α β ∪ K') : False := by
  have hz : ((1 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨right_mem_Icc.2 zero_le_one, by norm_num, by norm_num⟩
  have hR : IsCompact (bandRect : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hK : IsConnected (S '' bandRect ∪ φ '' smoothingArc α β) := by
    refine IsConnected.union ⟨S (1, 0), mem_image_of_mem _ hz, ?_⟩
      (((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _ hS)
      (isConnected_image_smoothingArc hφ hα hβ)
    rw [h1 0 hz.2, mul_zero]
    exact mem_image_of_mem _ (overStrip_mem_smoothingArc hα hβ hz.2)
  obtain ⟨i, hi⟩ := h.exists_eq_band hK ((hR.image_of_continuousOn hS).isClosed.union
    (isClosed_image_smoothingArc hφ hα hβ)) hK' hd hL (by
      rw [Set.disjoint_left]
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact hSbd p hp
      · exact hbd p (smoothingArc_subset_standardBall _ _ hp))
  have hmemArc : ∀ p ∈ bandRect, arcPiece α β p ∈ smoothingArc α β := fun p hp => by
    rw [← image_arcPiece hα hβ]
    exact mem_image_of_mem _ hp
  refine Necklace.not_twisted (h.1.annulus i) (h.1.annulus_injective i) S
    (fun p => φ (arcPiece α β p)) hS (hφ.comp (continuous_arcPiece α β)).continuousOn hSi
    (fun p hp q hq hpq => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (fun u hu t ht u' hu' t' ht' he => ?_) ?_
  · exact injOn_arcPiece hα hβ hp hq
      (hinj (smoothingArc_subset_standardBall _ _ (hmemArc p hp))
        (smoothingArc_subset_standardBall _ _ (hmemArc q hq)) hpq)
  · rw [h1 t ht, arcPiece_zero hα hβ ht]
  · rw [h0 (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, arcPiece_one hα hβ ht, mul_neg, neg_neg]
  · exact hSB (u, t) ⟨hu, ht⟩ (he ▸ mem_image_of_mem _
      (smoothingArc_subset_standardBall _ _ (hmemArc (u', t') ⟨hu', ht'⟩)))
  · rw [h.1.range_annulus, ← hi, ← image_arcPiece hα hβ, image_image]
    rfl

/-- Two disjoint intervals `t₁ + c₁ [-3, 3]` and `t₂ + c₂ [-3, 3]` have inner ends
`t₁ + c₁ (3 α)` and `t₂ + c₂ (3 β)`, with signs `α` and `β`; here `d` is the direction from the
first interval to the second one. -/
theorem exists_inner_signs {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hne : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, t₁ + c₁ * x ≠ t₂ + c₂ * y) :
    ∃ d α β : ℝ, (d = 1 ∨ d = -1) ∧ |α| = 1 ∧ |β| = 1 ∧ c₁ * (3 * α) = d * (3 * |c₁|) ∧
      c₂ * (3 * β) = -(d * (3 * |c₂|)) ∧ 3 * |c₁| + 3 * |c₂| < d * (t₂ - t₁) := by
  have hr₁ : 0 < |c₁| := abs_pos.2 hc₁
  have hr₂ : 0 < |c₂| := abs_pos.2 hc₂
  have e₁ : c₁ * (c₁ / |c₁|) = |c₁| := by
    rw [← mul_div_assoc, ← abs_mul_abs_self c₁, mul_div_assoc, div_self hr₁.ne', mul_one]
  have e₂ : c₂ * (c₂ / |c₂|) = |c₂| := by
    rw [← mul_div_assoc, ← abs_mul_abs_self c₂, mul_div_assoc, div_self hr₂.ne', mul_one]
  have a₁ : |(c₁ / |c₁|)| = 1 := by rw [abs_div, abs_abs, div_self hr₁.ne']
  have a₂ : |(c₂ / |c₂|)| = 1 := by rw [abs_div, abs_abs, div_self hr₂.ne']
  have hr : 0 < |c₁| + |c₂| := add_pos hr₁ hr₂
  have hgap : 3 * |c₁| + 3 * |c₂| < |t₂ - t₁| := by
    by_contra hcon
    have hle : |(t₂ - t₁) / (|c₁| + |c₂|)| ≤ 3 := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      linarith [not_lt.1 hcon]
    refine hne ((t₂ - t₁) / (|c₁| + |c₂|) * (c₁ / |c₁|)) ?_
      (-((t₂ - t₁) / (|c₁| + |c₂|) * (c₂ / |c₂|))) ?_ ?_
    · exact abs_le.1 (by rwa [abs_mul, a₁, mul_one])
    · exact abs_le.1 (by rwa [abs_neg, abs_mul, a₂, mul_one])
    · have h1 : (t₂ - t₁) / (|c₁| + |c₂|) * (|c₁| + |c₂|) = t₂ - t₁ := div_mul_cancel₀ _ hr.ne'
      linear_combination (t₂ - t₁) / (|c₁| + |c₂|) * (e₁ + e₂) + h1
  rcases le_total t₁ t₂ with ht | ht
  · refine ⟨1, c₁ / |c₁|, -(c₂ / |c₂|), Or.inl rfl, a₁, by rwa [abs_neg], ?_, ?_, ?_⟩
    · linear_combination 3 * e₁
    · linear_combination -3 * e₂
    · rwa [one_mul, ← abs_of_nonneg (sub_nonneg.2 ht)]
  · refine ⟨-1, -(c₁ / |c₁|), c₂ / |c₂|, Or.inr rfl, by rwa [abs_neg], a₂, ?_, ?_, ?_⟩
    · linear_combination -3 * e₁
    · linear_combination 3 * e₂
    · rwa [neg_one_mul, ← abs_of_nonpos (sub_nonpos.2 ht)]

/-- **The same side is up on a rectangle which crosses itself.**  Let the two bands of a standard
crossing be lengthwise pieces of one rectangle `a j` of a relative framed link.  If both smoothings
of the crossing are relative framed links, for whatever framed points, then `c₁ e₁ c₂ e₂ < 0`: the
same side is up on both strands.  Otherwise the part of the rectangle between the two strands,
closed up by a band of one of the smoothings, is a Möbius band. -/
theorem IsRelLinkParam.mul_mul_mul_neg_of_loop (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : Continuous φ) (hinj : InjOn φ standardBall)
    (hbd : ∀ p ∈ standardBall, φ p ∉ regionBoundary I N) {j : Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ Icc (0 : ℝ) 1 ∧ a j (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ Icc (0 : ℝ) 1 ∧ a j (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {k₀ k₁ : ℕ} {ξ₀ : Fin k₀ → ℝ → W} {ξ₁ : Fin k₁ → ℝ → W} {L0 Li : Set W}
    (h0 : Directed.IsRelLink I N ξ₀ L0) (hi : Directed.IsRelLink I N ξ₁ Li)
    (h0in : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hiin : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (h0out : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (hiout : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall) :
    c₁ * e₁ * (c₂ * e₂) < 0 := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmul : ∀ {ε : ℝ}, |ε| = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun hε t ht => abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)
  have he₁2 := mul_self_eq_one_of_abs_eq_one he₁
  have he₂2 := mul_self_eq_one_of_abs_eq_one he₂
  have hr₁ : 0 < |c₁| := abs_pos.2 hc₁
  have hr₂ : 0 < |c₂| := abs_pos.2 hc₂
  have hinjj : ∀ {j' : Fin m} {p q : ℝ × ℝ}, p ∈ bandRect → q ∈ bandRect → a j p = a j' q →
      j = j' ∧ p = q := fun hp hq he => h.2.2.2.2.1 _ _ _ hp _ hq he
  -- the two strands do not meet
  obtain ⟨d, α, β, hd, hα, hβ, eα, eβ, hgap⟩ := exists_inner_signs hc₁ hc₂
    fun x hx y hy heq => by
      have h1 := (hover x hx 0 hz).2
      have h2 := (hunder y hy 0 hz).2
      rw [mul_zero] at h1 h2
      rw [heq, h2] at h1
      exact overStrip_ne_underStrip (p := (x, 0)) (q := (y, 0)) hz
        (hinj (overStrip_mem_standardBall ⟨hx, hz⟩) (underStrip_mem_standardBall ⟨hy, hz⟩) h1.symm)
  have hα2 := mul_self_eq_one_of_abs_eq_one hα
  have hβ2 := mul_self_eq_one_of_abs_eq_one hβ
  have hbound : ∀ (c : ℝ), ∀ x ∈ Icc (-3 : ℝ) 3, |c * x| ≤ 3 * |c| := fun c x hx => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hx) (abs_nonneg c)
  have h3 : ∀ {ε : ℝ}, |ε| = 1 → 3 * ε ∈ Icc (-3 : ℝ) 3 := fun {ε} hε => by
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> norm_num
  -- the link meets the ball in the two strands
  have hcross : ∀ x ∈ bandSet b ∪ arcSet a, x ∈ φ '' standardBall →
      (∃ y ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, x = a j (t₁ + c₁ * y, s) ∧
        x = φ (overStrip (y, e₁ * s))) ∨
      ∃ y ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, x = a j (t₂ + c₂ * y, s) ∧
        x = φ (underStrip (y, e₂ * s)) := by
    intro x hx hxB
    have hmem : x ∈ φ '' (crossingTangle ∩ standardBall) := by
      rw [← hinter]
      exact ⟨hx, hxB⟩
    rw [crossingTangle_inter_standardBall, image_union] at hmem
    rcases hmem with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    · refine Or.inl ⟨q.1, hq.1, e₁ * q.2, hmul he₁ _ hq.2, ((hover q.1 hq.1 q.2 hq.2).2).symm, ?_⟩
      rw [← mul_assoc, he₁2, one_mul]
    · refine Or.inr ⟨q.1, hq.1, e₂ * q.2, hmul he₂ _ hq.2, ((hunder q.1 hq.1 q.2 hq.2).2).symm, ?_⟩
      rw [← mul_assoc, he₂2, one_mul]
  -- the smoothing which closes up the loop
  obtain ⟨k', ξ', n', m', b', a', hp', hin', hout'⟩ : ∃ (k' : ℕ) (ξ' : Fin k' → ℝ → W) (n' m' : ℕ)
      (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W), IsRelLinkParam I N ξ' b' a' ∧
      (bandSet b' ∪ arcSet a') ∩ φ '' standardBall =
        φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β) ∧
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b' ∪ arcSet a') \ φ '' standardBall := by
    obtain ⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩ := h0
    obtain ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ := hi
    rw [zeroSmoothing_inter_standardBall, image_union] at h0in
    rw [inftySmoothing_inter_standardBall, image_union] at hiin
    rcases eq_or_eq_neg_of_abs_eq hα with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hβ with rfl | rfl
    · exact ⟨k₁, ξ₁, n₁, m₁, b₁, a₁, hp₁, hiin, hiout⟩
    · exact ⟨k₀, ξ₀, n₀, m₀, b₀, a₀, hp₀, by rw [h0in, union_comm, neg_neg], h0out⟩
    · exact ⟨k₀, ξ₀, n₀, m₀, b₀, a₀, hp₀, by rw [h0in, neg_neg], h0out⟩
    · exact ⟨k₁, ξ₁, n₁, m₁, b₁, a₁, hp₁, by rw [hiin, union_comm, neg_neg], hiout⟩
  by_contra hcon
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  -- the signs of the two strands make the loop a twisted one
  have hsign : e₁ * β = -(e₂ * α) := by
    have h1 : 0 < c₁ * e₁ * (c₂ * e₂) := by
      refine lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm ?_)
      have he₁0 : e₁ ≠ 0 := fun h0 => by rw [h0, abs_zero] at he₁; exact zero_ne_one he₁
      have he₂0 : e₂ ≠ 0 := fun h0 => by rw [h0, abs_zero] at he₂; exact zero_ne_one he₂
      exact mul_ne_zero (mul_ne_zero hc₁ he₁0) (mul_ne_zero hc₂ he₂0)
    have h2 : c₁ * α * (c₂ * β) = -(|c₁| * |c₂|) := by
      have h5 : c₁ * α = d * |c₁| := by linear_combination eα / 3
      have h6 : c₂ * β = -(d * |c₂|) := by linear_combination eβ / 3
      rw [h5, h6]
      linear_combination -(|c₁| * |c₂|) * hd2
    have h7 : |e₁ * β| = |e₂ * α| := by rw [abs_mul, abs_mul, he₁, he₂, hα, hβ]
    rcases abs_eq_abs.1 h7 with h8 | h8
    · exfalso
      have h9 : c₁ * α * (c₂ * β) = c₁ * e₁ * (c₂ * e₂) := by
        linear_combination c₁ * c₂ * (α * e₁ * h8 - α * β * he₁2 + e₁ * e₂ * hα2)
      rw [h2] at h9
      linarith [mul_pos hr₁ hr₂]
    · exact h8
  -- the parameters of the loop
  obtain ⟨g, hg⟩ : ∃ g, g = d * (t₂ - t₁) - 3 * |c₁| - 3 * |c₂| := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; linarith
  have o₁ := (hover _ (h3 hα) 0 hz).1
  have o₁' := (hover _ (h3 (by rwa [abs_neg] : |-α| = 1)) 0 hz).1
  have o₂ := (hunder _ (h3 hβ) 0 hz).1
  have o₂' := (hunder _ (h3 (by rwa [abs_neg] : |-β| = 1)) 0 hz).1
  rw [eα] at o₁
  rw [mul_neg, mul_neg, eα] at o₁'
  rw [eβ] at o₂
  rw [mul_neg, mul_neg, eβ] at o₂'
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ u * g ∧ u * g ≤ g := fun u hu =>
    ⟨mul_nonneg hu.1 hg0.le, by nlinarith [hu.2]⟩
  have hσ : |e₁ * β| = 1 := by rw [abs_mul, he₁, hβ, one_mul]
  have hin01 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < t₂ - d * (3 * |c₂|) - d * (u * g) ∧
      t₂ - d * (3 * |c₂|) - d * (u * g) < 1 := by
    intro u hu'
    obtain ⟨h5, h6⟩ := hu u hu'
    obtain ⟨o1, o2⟩ := o₁
    obtain ⟨o3, o4⟩ := o₁'
    obtain ⟨o5, o6⟩ := o₂
    obtain ⟨o7, o8⟩ := o₂'
    rcases hd with rfl | rfl <;> constructor <;> linarith
  have hpar : ∀ q ∈ bandRect,
      ((t₂ - d * (3 * |c₂|) - d * (q.1 * g), e₁ * β * q.2) : ℝ × ℝ) ∈ bandRect := fun q hq =>
    ⟨⟨(hin01 q.1 hq.1).1.le, (hin01 q.1 hq.1).2.le⟩, hmul hσ q.2 hq.2⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ × ℝ → W, S = fun q =>
    a j (t₂ - d * (3 * |c₂|) - d * (q.1 * g), e₁ * β * q.2) := ⟨_, rfl⟩
  have hS0 : ∀ t ∈ Icc (-1 : ℝ) 1, S (0, t) = φ (underStrip (3 * β, -(α * t))) := by
    intro t ht
    rw [hS, ← (hunder _ (h3 hβ) _ (by simpa using hmul (by rwa [abs_neg] : |-α| = 1) t ht)).2, eβ]
    dsimp only
    congr 2
    · ring
    · rw [hsign]
      ring
  have hS1 : ∀ t ∈ Icc (-1 : ℝ) 1, S (1, t) = φ (overStrip (3 * α, β * t)) := by
    intro t ht
    rw [hS, ← (hover _ (h3 hα) _ (hmul hβ t ht)).2, eα]
    dsimp only
    congr 2
    · rw [hg]
      linear_combination -(t₂ - t₁) * hd2
    · ring
  have hSc : ContinuousOn S bandRect := by
    rw [hS]
    exact (h.2.2.1 j).continuousOn.comp (by fun_prop) hpar
  have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hσ0 : e₁ * β ≠ 0 := fun h0 => by rw [h0, abs_zero] at hσ; exact zero_ne_one hσ
  have hSi : InjOn S bandRect := by
    intro q hq q' hq' he
    rw [hS] at he
    have h5 := (hinjj (hpar q hq) (hpar q' hq') he).2
    rw [Prod.mk.injEq] at h5
    refine Prod.ext (mul_right_cancel₀ hg0.ne' (mul_left_cancel₀ hd0 (by linarith [h5.1])))
      (mul_left_cancel₀ hσ0 h5.2)
  have hSL : ∀ q ∈ bandRect, S q ∈ bandSet b ∪ arcSet a := fun q hq => by
    rw [hS]
    exact Or.inr ⟨j, _, _, (hpar q hq).1.1, (hpar q hq).1.2, abs_le.2 (hpar q hq).2, rfl⟩
  have hmemR : ∀ {y t c s : ℝ}, t + c * y ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-1 : ℝ) 1 →
      ((t + c * y, s) : ℝ × ℝ) ∈ bandRect := fun h1 h2 => ⟨h1, h2⟩
  have hSB : ∀ q ∈ bandRect, S q ∈ φ '' standardBall → q.1 = 0 ∨ q.1 = 1 := by
    intro q hq hqB
    obtain ⟨h5, h6⟩ := hu q.1 hq.1
    rcases hcross _ (hSL q hq) hqB with ⟨y, hy, s, hs, he, -⟩ | ⟨y, hy, s, hs, he, -⟩
    · right
      rw [hS] at he
      have h7 := congrArg Prod.fst (hinjj (hpar q hq) (hmemR (hover y hy 0 hz).1 hs) he).2
      dsimp only at h7
      have h8 := abs_le.1 (hbound c₁ y hy)
      refine mul_right_cancel₀ hg0.ne' ?_
      rw [one_mul]
      refine le_antisymm h6 ?_
      rcases hd with rfl | rfl <;> linarith [h8.1, h8.2]
    · left
      rw [hS] at he
      have h7 := congrArg Prod.fst (hinjj (hpar q hq) (hmemR (hunder y hy 0 hz).1 hs) he).2
      dsimp only at h7
      have h8 := abs_le.1 (hbound c₂ y hy)
      refine mul_right_cancel₀ hg0.ne' ?_
      rw [zero_mul]
      refine le_antisymm ?_ h5
      rcases hd with rfl | rfl <;> linarith [h8.1, h8.2]
  have hSbd : ∀ q ∈ bandRect, S q ∉ regionBoundary I N := by
    intro q hq hqb
    rw [hS] at hqb
    have h5 := hin01 q.1 hq.1
    rcases (h.2.2.2.2.2.2.1 j _ (hpar q hq)).2.1 hqb with h6 | h6
    · exact h5.1.ne' h6
    · exact h5.2.ne h6
  -- the rest of the smoothing
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hβ' : |-β| = 1 := by rwa [abs_neg]
  obtain ⟨P, hP⟩ : ∃ P : Fin m → Set (ℝ × ℝ), P = fun j' => {p | p ∈ bandRect ∧
      (j = j' → d * (p.1 - t₁) ≤ -(3 * |c₁|) ∨ 3 * |c₂| ≤ d * (p.1 - t₂))} := ⟨_, rfl⟩
  have hPR : ∀ j', ∀ p ∈ P j', p ∈ bandRect := fun j' p hp => by
    rw [hP] at hp
    exact hp.1
  have hPc : ∀ j', IsCompact (a j' '' P j') := by
    intro j'
    have hcl : IsClosed {p : ℝ × ℝ | j = j' →
        d * (p.1 - t₁) ≤ -(3 * |c₁|) ∨ 3 * |c₂| ≤ d * (p.1 - t₂)} := by
      by_cases hj : j = j'
      · have h5 : {p : ℝ × ℝ | j = j' →
            d * (p.1 - t₁) ≤ -(3 * |c₁|) ∨ 3 * |c₂| ≤ d * (p.1 - t₂)} =
            {p | d * (p.1 - t₁) ≤ -(3 * |c₁|)} ∪ {p | 3 * |c₂| ≤ d * (p.1 - t₂)} := by
          ext p
          simp [hj]
        rw [h5]
        exact (isClosed_le (by fun_prop) (by fun_prop)).union
          (isClosed_le (by fun_prop) (by fun_prop))
      · simp [hj]
    rw [hP]
    exact ((isCompact_Icc.prod isCompact_Icc).inter_right hcl).image_of_continuousOn
      ((h.2.2.1 j').continuousOn.mono inter_subset_left)
  have hrest : ∀ j', ∀ p ∈ P j', a j' p ∈ φ '' standardBall →
      a j' p ∈ φ '' smoothingArc (-α) (-β) := by
    intro j' p hp hpB
    have hpR := hPR j' p hp
    rw [hP] at hp
    rcases hcross _ (Or.inr ⟨j', p.1, p.2, hpR.1.1, hpR.1.2, abs_le.2 hpR.2, rfl⟩) hpB with
      ⟨y, hy, s, hs, he, he'⟩ | ⟨y, hy, s, hs, he, he'⟩
    · obtain ⟨hj, hq⟩ := hinjj (hmemR (hover y hy 0 hz).1 hs) hpR he.symm
      have h5 : p.1 = t₁ + c₁ * y := by rw [← hq]
      have h6 := abs_le.1 (hbound c₁ y hy)
      have h7 : c₁ * y = c₁ * (3 * -α) := by
        rw [mul_neg, mul_neg, eα]
        rcases hp.2 hj with h8 | h8 <;> rw [h5] at h8 <;> rcases hd with rfl | rfl <;>
          linarith [h6.1, h6.2]
      rw [he', mul_left_cancel₀ hc₁ h7]
      exact mem_image_of_mem _ (overStrip_mem_smoothingArc hα' hβ' (hmul he₁ s hs))
    · obtain ⟨hj, hq⟩ := hinjj (hmemR (hunder y hy 0 hz).1 hs) hpR he.symm
      have h5 : p.1 = t₂ + c₂ * y := by rw [← hq]
      have h6 := abs_le.1 (hbound c₂ y hy)
      have h7 : c₂ * y = c₂ * (3 * -β) := by
        rw [mul_neg, mul_neg, eβ]
        rcases hp.2 hj with h8 | h8 <;> rw [h5] at h8 <;> rcases hd with rfl | rfl <;>
          linarith [h6.1, h6.2]
      rw [he', mul_left_cancel₀ hc₂ h7]
      exact mem_image_of_mem _ (underStrip_mem_smoothingArc hα' hβ' (hmul he₂ s hs))
  have hba : ∀ x ∈ bandSet b, ∀ j', ∀ p ∈ bandRect, x ≠ a j' p := by
    rintro _ ⟨i, s, t, ht, rfl⟩ j' p hp
    exact h.2.2.2.2.2.1 i j' s t ht p hp
  have hbB : ∀ x ∈ bandSet b, x ∉ φ '' standardBall := by
    intro x hx hxB
    rcases hcross x (Or.inl hx) hxB with ⟨y, hy, s, hs, he, -⟩ | ⟨y, hy, s, hs, he, -⟩
    · exact hba x hx j _ (hmemR (hover y hy 0 hz).1 hs) he
    · exact hba x hx j _ (hmemR (hunder y hy 0 hz).1 hs) he
  have hSarc : ∀ q ∈ bandRect, S q ∈ φ '' standardBall → S q ∈ φ '' smoothingArc α β := by
    rintro ⟨u, t⟩ hq hqB
    rcases hSB _ hq hqB with h5 | h5
    · have h6 : u = 0 := h5
      rw [h6, hS0 t hq.2]
      exact mem_image_of_mem _ (underStrip_mem_smoothingArc hα hβ
        (by simpa using hmul hα' t hq.2))
    · have h6 : u = 1 := h5
      rw [h6, hS1 t hq.2]
      exact mem_image_of_mem _ (overStrip_mem_smoothingArc hα hβ (hmul hβ t hq.2))
  have harc : Disjoint (φ '' smoothingArc α β) (φ '' smoothingArc (-α) (-β)) :=
    disjoint_image_smoothingArc hinj α β
  have harcB : ∀ {γ δ : ℝ}, ∀ x ∈ φ '' smoothingArc γ δ, x ∈ φ '' standardBall := fun {γ δ} x hx =>
    image_mono (smoothingArc_subset_standardBall γ δ) hx
  have hPL : ∀ j', ∀ p ∈ P j', a j' p ∈ bandSet b ∪ arcSet a := fun j' p hp =>
    Or.inr ⟨j', p.1, p.2, (hPR j' p hp).1.1, (hPR j' p hp).1.2, abs_le.2 (hPR j' p hp).2, rfl⟩
  have hL' : ∀ x ∈ bandSet b ∪ arcSet a, x ∉ φ '' standardBall → x ∈ bandSet b' ∪ arcSet a' :=
    fun x hx hxB => by
      have h5 : x ∈ (bandSet b ∪ arcSet a) \ φ '' standardBall := ⟨hx, hxB⟩
      rw [hout'] at h5
      exact h5.1
  have hin1 : φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β) ⊆ bandSet b' ∪ arcSet a' := by
    rw [← hin']
    exact inter_subset_left
  refine hp'.not_twisted_loop hφ hinj hbd hα hβ hSc hSi hS0 hS1 hSB hSbd
    (K' := bandSet b ∪ (⋃ j', a j' '' P j') ∪ φ '' smoothingArc (-α) (-β)) ?_ ?_ ?_
  · rw [bandSet_eq_iUnion]
    exact ((isClosed_iUnion_of_finite fun i => (h.1.isCompact_band i).isClosed).union
      (isClosed_iUnion_of_finite fun j' => (hPc j').isClosed)).union
      (isClosed_image_smoothingArc hφ hα' hβ')
  · rw [Set.disjoint_left]
    rintro x hx hx'
    have key : ∀ j', ∀ p ∈ P j', ∀ q ∈ bandRect, S q ≠ a j' p := by
      intro j' p hp q hq he
      have h5 := hPR j' p hp
      rw [hS] at he
      obtain ⟨hj, h6⟩ := hinjj (hpar q hq) h5 he
      rw [hP] at hp
      obtain ⟨h7, h8⟩ := hu q.1 hq.1
      rcases hp.2 hj with h9 | h9 <;> rw [← h6] at h9 <;> dsimp only at h9 <;>
        rcases hd with rfl | rfl <;> linarith
    rcases hx with ⟨q, hq, rfl⟩ | hx
    · rcases hx' with (hx' | hx') | hx'
      · rw [hS] at hx'
        exact hba _ hx' j _ (hpar q hq) rfl
      · obtain ⟨j', p, hp, he⟩ := mem_iUnion.1 hx'
        exact key j' p hp q hq he.symm
      · exact Set.disjoint_left.1 harc (hSarc q hq (harcB _ hx')) hx'
    · rcases hx' with (hx' | hx') | hx'
      · exact hbB x hx' (harcB _ hx)
      · obtain ⟨j', p, hp, rfl⟩ := mem_iUnion.1 hx'
        exact Set.disjoint_left.1 harc hx (hrest j' p hp (harcB _ hx))
      · exact Set.disjoint_left.1 harc hx hx'
  · apply Subset.antisymm
    · intro x hx
      by_cases hxB : x ∈ φ '' standardBall
      · have h5 : x ∈ (bandSet b' ∪ arcSet a') ∩ φ '' standardBall := ⟨hx, hxB⟩
        rw [hin'] at h5
        exact h5.imp Or.inr Or.inr
      · have h5 : x ∈ (bandSet b' ∪ arcSet a') \ φ '' standardBall := ⟨hx, hxB⟩
        rw [← hout'] at h5
        rcases h5.1 with h6 | ⟨j', s, t, hs0, hs1, ht, rfl⟩
        · exact Or.inr (Or.inl (Or.inl h6))
        · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
          have hpR : ((s, t) : ℝ × ℝ) ∈ bandRect := ⟨⟨hs0, hs1⟩, ht'⟩
          by_cases hP' : (s, t) ∈ P j'
          · exact Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨j', mem_image_of_mem _ hP'⟩)))
          rw [hP] at hP'
          obtain rfl : j = j' := by
            by_contra hne
            exact hP' ⟨hpR, fun h5 => absurd h5 hne⟩
          have h6 : ¬ (d * (s - t₁) ≤ -(3 * |c₁|) ∨ 3 * |c₂| ≤ d * (s - t₂)) := fun h5 =>
            hP' ⟨hpR, fun _ => h5⟩
          rw [not_or, not_le, not_le] at h6
          have hd1 : |d| = 1 := by rcases hd with rfl | rfl <;> simp
          -- the point lies between the two strands
          have h7 : 3 * |c₁| ≤ d * (s - t₁) := by
            by_contra hlt
            have hy : (s - t₁) / c₁ ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by
              rw [abs_div, div_le_iff₀ hr₁, ← one_mul |s - t₁|, ← hd1, ← abs_mul]
              exact abs_le.2 ⟨h6.1.le, (not_le.1 hlt).le⟩)
            have h8 := (hover _ hy (e₁ * t) (hmul he₁ t ht')).2
            rw [mul_div_cancel₀ _ hc₁, add_sub_cancel, ← mul_assoc, he₁2, one_mul] at h8
            exact hxB (h8 ▸ mem_image_of_mem φ (overStrip_mem_standardBall ⟨hy, hmul he₁ t ht'⟩))
          have h8 : 3 * |c₂| ≤ d * (t₂ - s) := by
            by_contra hlt
            have hy : (s - t₂) / c₂ ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by
              rw [abs_div, div_le_iff₀ hr₂, ← one_mul |s - t₂|, ← hd1, ← abs_mul]
              exact abs_le.2 ⟨by linarith [not_le.1 hlt], h6.2.le⟩)
            have h9 := (hunder _ hy (e₂ * t) (hmul he₂ t ht')).2
            rw [mul_div_cancel₀ _ hc₂, add_sub_cancel, ← mul_assoc, he₂2, one_mul] at h9
            exact hxB (h9 ▸ mem_image_of_mem φ (underStrip_mem_standardBall ⟨hy, hmul he₂ t ht'⟩))
          refine Or.inl (Or.inl ⟨((d * (t₂ - s) - 3 * |c₂|) / g, e₁ * β * t), ⟨⟨?_, ?_⟩,
            hmul hσ t ht'⟩, ?_⟩)
          · exact div_nonneg (by linarith) hg0.le
          · exact (div_le_one hg0).2 (by rw [hg]; linarith)
          · rw [hS]
            dsimp only
            rw [div_mul_cancel₀ _ hg0.ne']
            congr 2
            · linear_combination (s - t₂) * hd2
            · linear_combination t * (β * β * he₁2 + hβ2)
    · rintro x ((⟨q, hq, rfl⟩ | hx) | ((hx | hx) | hx))
      · by_cases hqB : S q ∈ φ '' standardBall
        · exact hin1 (Or.inl (hSarc q hq hqB))
        · exact hL' _ (hSL q hq) hqB
      · exact hin1 (Or.inl hx)
      · exact hL' x (Or.inl hx) (hbB x hx)
      · obtain ⟨j', p, hp, rfl⟩ := mem_iUnion.1 hx
        by_cases hpB : a j' p ∈ φ '' standardBall
        · exact hin1 (Or.inr (hrest j' p hp hpB))
        · exact hL' _ (hPL j' p hp) hpB
      · exact hin1 (Or.inr hx)

/-- **Rectangles turned over.**  If some of the rectangles of a relative framed link are turned
over, `(s, t) ↦ (s, -t)`, then the link has the same bands for other directions of the framed
points. -/
theorem IsRelLinkParam.exists_turn {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) {σ : Fin m → ℝ}
    (hσ : ∀ j, |σ j| = 1) :
    ∃ δ' : Fin k → ℝ, (∀ i, |δ' i| = 1) ∧
      IsRelLinkParam I N (fun i t => ξ i (δ' i * t)) b fun j p => a j (p.1, σ j * p.2) := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hends, hall⟩ := h
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have z0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, hz⟩
  have z1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨right_mem_Icc.2 zero_le_one, hz⟩
  simp only [mul_zero] at hall
  choose J hJ using hall
  have hJu : ∀ {i j}, a j (0, 0) = ξ i 0 ∨ a j (1, 0) = ξ i 0 → J i = j := by
    rintro i j (h1 | h1) <;> rcases hJ i with h2 | h2
    · exact (hinj _ _ _ z0 _ z0 (h2.trans h1.symm)).1
    · exact (hinj _ _ _ z1 _ z0 (h2.trans h1.symm)).1
    · exact (hinj _ _ _ z0 _ z1 (h2.trans h1.symm)).1
    · exact (hinj _ _ _ z1 _ z1 (h2.trans h1.symm)).1
  have hσ2 : ∀ j, σ j * σ j = 1 := fun j => mul_self_eq_one_of_abs_eq_one (hσ j)
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ => ((q.1, σ j * q.2) : ℝ × ℝ)) bandRect bandRect :=
    fun j q hq => ⟨hq.1, abs_le.1 (by rw [abs_mul, hσ, one_mul]; exact abs_le.2 hq.2)⟩
  have hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, σ j * q.2) : ℝ × ℝ) := fun j => by fun_prop
  have hσ0 : ∀ j, σ j ≠ 0 := fun j h0 => by
    have := hσ2 j
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hρinj : ∀ j, ∀ q : ℝ × ℝ,
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => ((q.1, σ j * q.2) : ℝ × ℝ)) q) := by
    intro j q
    have hd : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, σ j * q.2) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ j • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (σ j))
    rw [hd.fderiv]
    intro v v' hv
    exact Prod.ext (Prod.ext_iff.1 hv).1 (mul_left_cancel₀ (hσ0 j) (Prod.ext_iff.1 hv).2)
  refine ⟨fun i => σ (J i) * δ i, fun i => by rw [abs_mul, hσ, hδ, one_mul], hb, hbN,
    fun j => (hsm j).comp (hρ j).contMDiff.contMDiffOn (hmaps j), fun j p hp => ?_,
    fun j j' p hp p' hp' heq => ?_, fun i j s t ht p hp => hba i j s t ht _ (hmaps j hp),
    fun j p hp => hbd j _ (hmaps j hp), fun j => ?_, fun i => ⟨J i, by simpa using hJ i⟩⟩
  · exact KRel.injective_mfderivWithin_comp (hsm j) ((uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc (by norm_num))) (hmaps j) hp
      ((hρ j).differentiable (by simp)).differentiableAt (hρinj j p) (himm j _ (hmaps j hp))
  · obtain ⟨rfl, hpp⟩ := hinj j j' _ (hmaps j hp) _ (hmaps j' hp') heq
    exact ⟨rfl, Prod.ext (Prod.ext_iff.1 hpp).1 (mul_left_cancel₀ (hσ0 j) (Prod.ext_iff.1 hpp).2)⟩
  · obtain ⟨i, i', hii⟩ := hends j
    have e0 : a j (0, 0) = ξ i 0 := by simpa using (hii 0 hz).1
    have e1 : a j (1, 0) = ξ i' 0 := by simpa using (hii 0 hz).2
    refine ⟨i, i', fun t ht => ?_⟩
    have ht' := hii (σ j * t) (hmaps j (x := (0, t)) ⟨z0.1, ht⟩).2
    change a j (0, σ j * t) = ξ i (σ (J i) * δ i * -t) ∧
      a j (1, σ j * t) = ξ i' (σ (J i') * δ i' * t)
    rw [hJu (Or.inl e0), hJu (Or.inr e1), ht'.1, ht'.2]
    exact ⟨congrArg _ (by ring), congrArg _ (by ring)⟩

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- Rectangles turned over sweep out the same set. -/
theorem arcSet_turn (a : Fin m → ℝ × ℝ → W) {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1) :
    arcSet (fun j p => a j (p.1, σ j * p.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, s, σ j * t, hs0, hs1, by rwa [abs_mul, hσ, one_mul], rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    refine ⟨j, s, σ j * t, hs0, hs1, by rwa [abs_mul, hσ, one_mul], ?_⟩
    change a j (s, σ j * (σ j * t)) = a j (s, t)
    rw [← mul_assoc, mul_self_eq_one_of_abs_eq_one (hσ j), one_mul]

/-- **Smoothings with the same side up are relative framed links.**  Let the bands of a relative
framed link of the region `N` cross in the oriented coordinate ball `φ` in the interior of `N`, and
let the same side be up on both strands, if they lie on one component or on two rectangles.  Then
the link and the two sets which agree with it outside the ball and are the standard smoothings
inside form a skein triple. -/
theorem IsRelLinkParam.isRelSkeinTriple_of_side {o : Manifold.Orientation I W}
    (h : IsRelLinkParam I N ξ b a) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N)
    {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0)
    (hp : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {L0 Li : Set W} (h0 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hi : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hp0 : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (hpi : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall) :
    Directed.IsRelSkeinTriple o N ξ (bandSet b ∪ arcSet a) L0 Li := by
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφ.2.1 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  have key : ∀ {L : Set W} {T C : Set (EuclideanSpace ℝ (Fin 3))},
      ((T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) →
      L ∩ φ '' standardBall = φ '' (T ∩ standardBall) →
      (bandSet b ∪ arcSet a) \ φ '' standardBall = L \ φ '' standardBall →
      Directed.IsRelLink I N ξ L := by
    intro L T C hT hin hout
    obtain ⟨n', m', b', a', hp', hset⟩ := h.exists_isRelLinkParam_smoothing_region hφ.1 hφ.2.2
      (fun q _ => injective_mfderiv_of_preserves hφ.2.1 q)
      (fun q _ => isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint) hφN
      hc₁ hc₂ he₁ he₂ hover hunder hp hside hT
    refine ⟨n', m', b', a', hp', ?_⟩
    rw [hset, hout, ← hin]
    exact (Set.sdiff_union_inter _ _).symm
  have hstrip : ∀ {x : Fin n ⊕ Fin m} {t₀ c e : ℝ} {τ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, c ≠ 0 →
      |e| = 1 → (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        t₀ + c * y ∈ coreDom (n := n) (m := m) x ∧
          Sum.elim b a x (t₀ + c * y, e * s) = φ (τ (y, s))) →
      IsCrossStrip b φ τ ∨ IsArcCrossStrip a φ τ := by
    rintro (i | j) t₀ c e τ hc he hs
    · exact Or.inl ⟨i, t₀, c, e, hc, he, fun y hy s hs' => (hs y hy s hs').2⟩
    · exact Or.inr ⟨j, t₀, c, e, hc, he, fun y hy s hs' =>
        ⟨(hs y hy s hs').1.1, (hs y hy s hs').1.2, (hs y hy s hs').2⟩⟩
  exact ⟨key (Or.inl ⟨rfl, rfl⟩) h0 hp0, key (Or.inr ⟨rfl, rfl⟩) hi hpi, φ, hφ, hφN,
    ⟨n, m, b, a, h, rfl, hstrip hc₁ he₁ hover, hstrip hc₂ he₂ hunder⟩, hp, h0, hi, hp0, hpi⟩

/-- **Common directions for a skein triple.**  Let a relative framed link of the region `N` cross in
the oriented coordinate ball `φ` in the interior of `N`, and let its two smoothings there be
relative framed links as well, the three links each for directions of its own of the framed points.
Then they form a skein triple for some common directions. -/
theorem exists_isRelSkeinTriple {o : Manifold.Orientation I W} {δ δ₀ δ₁ : Fin k → ℝ}
    (hδ : ∀ i, |δ i| = 1) {Lp L0 Li : Set W}
    (hL0 : Directed.IsRelLink I N (fun i t => ξ i (δ₀ i * t)) L0)
    (hLi : Directed.IsRelLink I N (fun i t => ξ i (δ₁ i * t)) Li)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) (hLp : Lp = bandSet b ∪ arcSet a)
    (hover : IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    (hp : Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (h0 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hi : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hp0 : Lp \ φ '' standardBall = L0 \ φ '' standardBall)
    (hpi : Lp \ φ '' standardBall = Li \ φ '' standardBall) :
    ∃ δ' : Fin k → ℝ, (∀ i, |δ' i| = 1) ∧
      Directed.IsRelSkeinTriple o N (fun i t => ξ i (δ' i * t)) Lp L0 Li := by
  subst hLp
  have hbd : ∀ q ∈ standardBall, φ q ∉ regionBoundary I N := by
    rintro q hq (h1 | h1)
    · exact h1.2 (hφN (mem_image_of_mem _ hq))
    · exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint) h1.2
  obtain ⟨x₁, t₁, c₁, e₁, hc₁, he₁, hov⟩ := exists_sumElim_of_isCrossStrip hover
  obtain ⟨x₂, t₂, c₂, e₂, hc₂, he₂, hun⟩ := exists_sumElim_of_isCrossStrip hunder
  by_cases hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0
  · exact ⟨δ, hδ, h.isRelSkeinTriple_of_side hφ hφN hc₁ hc₂ he₁ he₂ hov hun hside hp h0 hi hp0 hpi⟩
  rw [Classical.not_imp] at hside
  obtain ⟨hx, hneg⟩ := hside
  have hc0 : ∀ δ' : Fin k → ℝ, ∀ i, ξ i (δ' i * 0) = ξ i (δ i * 0) := fun δ' i => by
    rw [mul_zero, mul_zero]
  rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
  · -- one closed band
    obtain rfl : i₁ = i₂ := by simpa using hx
    exact absurd (h.mul_mul_mul_neg_of_band hφ.1 hφ.2.2 hc₁ hc₂ he₁ he₂
      (fun x hx s hs => (hov x hx s hs).2) (fun y hy s hs => (hun y hy s hs).2) hp (hc0 δ₀) (hc0 δ₁)
      hL0 hLi h0 hi hp0 hpi) hneg
  · simp at hx
  · simp at hx
  · by_cases hj : j₁ = j₂
    · -- one rectangle
      subst hj
      exact absurd (h.mul_mul_mul_neg_of_loop hφ.1.continuous hφ.2.2 hbd hc₁ hc₂ he₁ he₂
        (fun x hx s hs => hov x hx s hs) (fun y hy s hs => hun y hy s hs) hp hL0 hLi h0 hi hp0 hpi)
        hneg
    · -- two rectangles: the first one is turned over
      have hσ : ∀ j, |(fun j => if j = j₁ then -1 else 1 : Fin m → ℝ) j| = 1 := fun j => by
        dsimp only
        split_ifs <;> simp
      obtain ⟨δ', hδ', h'⟩ := h.exists_turn hδ hσ
      refine ⟨δ', hδ', ?_⟩
      have hpos : 0 < c₁ * e₁ * (c₂ * e₂) := by
        have he₁0 : e₁ ≠ 0 := fun h0 => by rw [h0, abs_zero] at he₁; exact zero_ne_one he₁
        have he₂0 : e₂ ≠ 0 := fun h0 => by rw [h0, abs_zero] at he₂; exact zero_ne_one he₂
        exact lt_of_le_of_ne (not_lt.1 hneg)
          (mul_ne_zero (mul_ne_zero hc₁ he₁0) (mul_ne_zero hc₂ he₂0)).symm
      have hset := arcSet_turn a hσ
      rw [← hset] at hp hp0 hpi ⊢
      refine h'.isRelSkeinTriple_of_side hφ hφN (x₁ := Sum.inr j₁)
        (x₂ := Sum.inr j₂) (e₁ := -e₁) hc₁
        hc₂ (by rwa [abs_neg]) he₂ (fun x hx s hs => ⟨(hov x hx s hs).1, ?_⟩)
        (fun y hy s hs => ⟨(hun y hy s hs).1, ?_⟩) (fun _ => by linarith) hp h0 hi hp0 hpi
      · rw [← (hov x hx s hs).2]
        simp
      · rw [← (hun y hy s hs).2]
        simp [Ne.symm hj]

end Skein
