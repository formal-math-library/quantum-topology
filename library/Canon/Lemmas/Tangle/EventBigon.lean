/-
Passing a tangency event of a smooth family of tangles is a tangency move of plane diagrams.
-/
import Canon.Lemmas.Tangle.Events
import Canon.Tangle.DiagramMoves
import Canon.Lemmas.Reidemeister.Smooth.EventTangency

/-!
# Passing a tangency event

At a tangency event of a smooth family `F` of tangles two branches of the projection of `F e` to
the `(x, z)`-plane are tangent at a point `x₀`.  This file shows that the members of the family
shortly before and shortly after the event are related by a tangency move, once the later member
is replaced by the hybrid that follows the family only near `x₀`
(`TangleB.IsTangencyEvent.exists_isTangencyMove`).

The proof is local.  Near the event each of the two branches crosses a small coordinate rectangle
round `x₀` from side to side, the long sides of the rectangle being chosen along the direction in
which both branches move.  Over the rectangle the members of the family and their hybrids
therefore consist of two strands, one in front of the other, and by the normal form of a
nondegenerate tangency (`Reidemeister.Smooth.exists_tangency`) the projections of the two strands
are disjoint on one side of the event time and meet exactly twice on the other side.

All auxiliary statements live in the namespace `TangleB.EventBigon`.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB.EventBigon

variable {a c : ℕ}

/-! ### Two strands over a rectangle -/

/-- The open rectangle is contained in the closed one. -/
theorem openRect_subset_rect (ra rb : ℝ × ℝ) : openRect ra rb ⊆ rect ra rb :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- A curve that crosses a rectangle on the interval `[lo, hi]`, with injective projection, gives
a strand across the rectangle when it is parametrised by the unit interval. -/
theorem isStrandIn_of_crossing {ra rb : ℝ × ℝ} {C : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hc : ContinuousOn C (Icc lo hi)) (hinj : InjOn (fun τ => proj (C τ)) (Icc lo hi))
    (hopen : ∀ τ ∈ Ioo lo hi, proj (C τ) ∈ openRect ra rb)
    (hlo : proj (C lo) ∈ rect ra rb \ openRect ra rb)
    (hhi : proj (C hi) ∈ rect ra rb \ openRect ra rb) :
    IsStrandIn ra rb fun v => C (lo + v * (hi - lo)) := by
  have hpos : 0 < hi - lo := sub_pos.2 hlt
  have hmaps : MapsTo (fun v : ℝ => lo + v * (hi - lo)) (Icc 0 1) (Icc lo hi) := by
    intro v hv
    constructor
    · nlinarith [hv.1]
    · nlinarith [hv.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hc.comp (by fun_prop) hmaps
  · intro v hv v' hv' hvv
    have h1 : lo + v * (hi - lo) = lo + v' * (hi - lo) :=
      hinj (hmaps hv) (hmaps hv') (congrArg proj hvv)
    have h2 : v * (hi - lo) = v' * (hi - lo) := by linarith
    exact mul_right_cancel₀ hpos.ne' h2
  · intro v hv
    refine hopen _ ⟨?_, ?_⟩
    · nlinarith [hv.1]
    · nlinarith [hv.2]
  · simpa using hlo
  · have : lo + 1 * (hi - lo) = hi := by ring
    simpa [this] using hhi

/-- The image of the unit interval under the reparametrised curve is the image of `[lo, hi]`. -/
theorem image_unit_eq_image_Icc (C : ℝ → ℝ × ℝ × ℝ) {lo hi : ℝ} (hlt : lo < hi) :
    (fun v => C (lo + v * (hi - lo))) '' Icc 0 1 = C '' Icc lo hi := by
  have hpos : 0 < hi - lo := sub_pos.2 hlt
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨lo + v * (hi - lo), ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hv.1]
    · nlinarith [hv.2]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨(τ - lo) / (hi - lo), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [hτ.1]) hpos.le
    · rw [div_le_one hpos]
      linarith [hτ.2]
    · simp only
      congr 1
      field_simp
      ring

/-- Over the rectangle with corners `ra` and `rb` the tangle `T` consists of two strands: the
restrictions of the curves `C₁` and `C₂` to the intervals `[lo₁, hi₁]` and `[lo₂, hi₂]`.  Each
restriction has an injective projection, crosses the rectangle (its interior points lie over the
open rectangle and its end points over the boundary), every point of `T` over the rectangle lies
on one of them, and the first strand is in front of the second. -/
structure IsTwoStrands (T : TangleB a c) (ra rb : ℝ × ℝ) (C₁ : ℝ → ℝ × ℝ × ℝ) (lo₁ hi₁ : ℝ)
    (C₂ : ℝ → ℝ × ℝ × ℝ) (lo₂ hi₂ : ℝ) : Prop where
  /-- The first interval is nondegenerate. -/
  lt₁ : lo₁ < hi₁
  /-- The second interval is nondegenerate. -/
  lt₂ : lo₂ < hi₂
  /-- The first curve is continuous on its interval. -/
  continuousOn₁ : ContinuousOn C₁ (Icc lo₁ hi₁)
  /-- The second curve is continuous on its interval. -/
  continuousOn₂ : ContinuousOn C₂ (Icc lo₂ hi₂)
  /-- The first strand is part of the tangle. -/
  subset₁ : C₁ '' Icc lo₁ hi₁ ⊆ T.carrier
  /-- The second strand is part of the tangle. -/
  subset₂ : C₂ '' Icc lo₂ hi₂ ⊆ T.carrier
  /-- The interior points of the first strand lie over the open rectangle. -/
  mem_openRect₁ : ∀ τ ∈ Ioo lo₁ hi₁, proj (C₁ τ) ∈ openRect ra rb
  /-- The interior points of the second strand lie over the open rectangle. -/
  mem_openRect₂ : ∀ τ ∈ Ioo lo₂ hi₂, proj (C₂ τ) ∈ openRect ra rb
  /-- The first strand starts over the boundary of the rectangle. -/
  lo_mem₁ : proj (C₁ lo₁) ∈ rect ra rb \ openRect ra rb
  /-- The first strand ends over the boundary of the rectangle. -/
  hi_mem₁ : proj (C₁ hi₁) ∈ rect ra rb \ openRect ra rb
  /-- The second strand starts over the boundary of the rectangle. -/
  lo_mem₂ : proj (C₂ lo₂) ∈ rect ra rb \ openRect ra rb
  /-- The second strand ends over the boundary of the rectangle. -/
  hi_mem₂ : proj (C₂ hi₂) ∈ rect ra rb \ openRect ra rb
  /-- The projection of the first strand is injective. -/
  injOn₁ : InjOn (fun τ => proj (C₁ τ)) (Icc lo₁ hi₁)
  /-- The projection of the second strand is injective. -/
  injOn₂ : InjOn (fun τ => proj (C₂ τ)) (Icc lo₂ hi₂)
  /-- Every point of the tangle over the rectangle lies on one of the two strands. -/
  cover : T.carrier ∩ proj ⁻¹' rect ra rb ⊆ C₁ '' Icc lo₁ hi₁ ∪ C₂ '' Icc lo₂ hi₂
  /-- The first strand is in front of the second. -/
  front : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂, (C₁ τ).2.1 < (C₂ τ').2.1

namespace IsTwoStrands

variable {T T' : TangleB a c} {ra rb : ℝ × ℝ} {C₁ C₂ C₁' C₂' : ℝ → ℝ × ℝ × ℝ}
  {lo₁ hi₁ lo₂ hi₂ : ℝ}

/-- The points of the first strand lie over the rectangle. -/
theorem mem_rect₁ (h : IsTwoStrands T ra rb C₁ lo₁ hi₁ C₂ lo₂ hi₂) {τ : ℝ}
    (hτ : τ ∈ Icc lo₁ hi₁) : proj (C₁ τ) ∈ rect ra rb := by
  rcases eq_or_lt_of_le hτ.1 with h1 | h1
  · rw [← h1]; exact h.lo_mem₁.1
  rcases eq_or_lt_of_le hτ.2 with h2 | h2
  · rw [h2]; exact h.hi_mem₁.1
  exact openRect_subset_rect ra rb (h.mem_openRect₁ τ ⟨h1, h2⟩)

/-- The points of the second strand lie over the rectangle. -/
theorem mem_rect₂ (h : IsTwoStrands T ra rb C₁ lo₁ hi₁ C₂ lo₂ hi₂) {τ : ℝ}
    (hτ : τ ∈ Icc lo₂ hi₂) : proj (C₂ τ) ∈ rect ra rb := by
  rcases eq_or_lt_of_le hτ.1 with h1 | h1
  · rw [← h1]; exact h.lo_mem₂.1
  rcases eq_or_lt_of_le hτ.2 with h2 | h2
  · rw [h2]; exact h.hi_mem₂.1
  exact openRect_subset_rect ra rb (h.mem_openRect₂ τ ⟨h1, h2⟩)

/-- The part of the tangle over the rectangle is the union of the two strands. -/
theorem carrier_inter (h : IsTwoStrands T ra rb C₁ lo₁ hi₁ C₂ lo₂ hi₂) :
    T.carrier ∩ proj ⁻¹' rect ra rb = C₁ '' Icc lo₁ hi₁ ∪ C₂ '' Icc lo₂ hi₂ := by
  refine Subset.antisymm h.cover ?_
  rintro p (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
  · exact ⟨h.subset₁ ⟨τ, hτ, rfl⟩, h.mem_rect₁ hτ⟩
  · exact ⟨h.subset₂ ⟨τ, hτ, rfl⟩, h.mem_rect₂ hτ⟩

/-- The two strands are disjoint. -/
theorem disjoint (h : IsTwoStrands T ra rb C₁ lo₁ hi₁ C₂ lo₂ hi₂) :
    Disjoint (C₁ '' Icc lo₁ hi₁) (C₂ '' Icc lo₂ hi₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨τ, hτ, rfl⟩ ⟨τ', hτ', heq⟩
  have := h.front τ hτ τ' hτ'
  rw [heq] at this
  exact lt_irrefl _ this

/-- The crossings of the tangle in the rectangle are the common points of the projections of the
two strands. -/
theorem mem_crossings_iff (h : IsTwoStrands T ra rb C₁ lo₁ hi₁ C₂ lo₂ hi₂) {q : ℝ × ℝ} :
    q ∈ T.crossings ∩ rect ra rb ↔
      ∃ τ ∈ Icc lo₁ hi₁, ∃ τ' ∈ Icc lo₂ hi₂, proj (C₁ τ) = q ∧ proj (C₂ τ') = q := by
  constructor
  · rintro ⟨⟨p, hp, p', hp', hne, rfl, hpq⟩, hq⟩
    have hp1 : p ∈ C₁ '' Icc lo₁ hi₁ ∪ C₂ '' Icc lo₂ hi₂ := h.cover ⟨hp, hq⟩
    have hp2 : p' ∈ C₁ '' Icc lo₁ hi₁ ∪ C₂ '' Icc lo₂ hi₂ :=
      h.cover ⟨hp', by rw [mem_preimage, hpq]; exact hq⟩
    rcases hp1 with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩ <;> rcases hp2 with ⟨τ', hτ', rfl⟩ | ⟨τ', hτ', rfl⟩
    · exact absurd (congrArg C₁ (h.injOn₁ hτ hτ' hpq.symm)) hne
    · exact ⟨τ, hτ, τ', hτ', rfl, hpq⟩
    · exact ⟨τ', hτ', τ, hτ, hpq, rfl⟩
    · exact absurd (congrArg C₂ (h.injOn₂ hτ hτ' hpq.symm)) hne
  · rintro ⟨τ, hτ, τ', hτ', rfl, hq⟩
    refine ⟨⟨C₁ τ, h.subset₁ ⟨τ, hτ, rfl⟩, C₂ τ', h.subset₂ ⟨τ', hτ', rfl⟩, ?_, rfl, hq⟩,
      h.mem_rect₁ hτ⟩
    intro heq
    have := h.front τ hτ τ' hτ'
    rw [heq] at this
    exact lt_irrefl _ this

/-- Two tangles that agree away from a rectangle, each consisting of two strands over it with the
same end points, are related by the addition of a bigon when the strands of the first do not
cross and those of the second cross exactly twice. -/
theorem addsBigon (hag : AgreeOutside ra rb T T')
    (hT : IsTwoStrands T ra rb C₁ lo₁ hi₁ C₂ lo₂ hi₂)
    (hT' : IsTwoStrands T' ra rb C₁' lo₁ hi₁ C₂' lo₂ hi₂)
    (hlo₁ : C₁ lo₁ = C₁' lo₁) (hhi₁ : C₁ hi₁ = C₁' hi₁) (hlo₂ : C₂ lo₂ = C₂' lo₂)
    (hhi₂ : C₂ hi₂ = C₂' hi₂)
    (hnone : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂, proj (C₁ τ) ≠ proj (C₂ τ'))
    {τa τb τa' τb' : ℝ} (ha : τa ∈ Icc lo₁ hi₁) (hb : τb ∈ Icc lo₂ hi₂)
    (ha' : τa' ∈ Icc lo₁ hi₁) (hb' : τb' ∈ Icc lo₂ hi₂) (hne : τa ≠ τa' ∨ τb ≠ τb')
    (hab : proj (C₁' τa) = proj (C₂' τb)) (hab' : proj (C₁' τa') = proj (C₂' τb'))
    (honly : ∀ τ ∈ Icc lo₁ hi₁, ∀ τ' ∈ Icc lo₂ hi₂, proj (C₁' τ) = proj (C₂' τ') →
      (τ = τa ∧ τ' = τb) ∨ (τ = τa' ∧ τ' = τb')) :
    AddsBigon T T' := by
  refine ⟨ra, rb, hag, fun v => C₁ (lo₁ + v * (hi₁ - lo₁)), fun v => C₂ (lo₂ + v * (hi₂ - lo₂)),
    fun v => C₁' (lo₁ + v * (hi₁ - lo₁)), fun v => C₂' (lo₂ + v * (hi₂ - lo₂)),
    isStrandIn_of_crossing hT.lt₁ hT.continuousOn₁ hT.injOn₁ hT.mem_openRect₁ hT.lo_mem₁ hT.hi_mem₁,
    isStrandIn_of_crossing hT.lt₂ hT.continuousOn₂ hT.injOn₂ hT.mem_openRect₂ hT.lo_mem₂ hT.hi_mem₂,
    isStrandIn_of_crossing hT'.lt₁ hT'.continuousOn₁ hT'.injOn₁ hT'.mem_openRect₁ hT'.lo_mem₁
      hT'.hi_mem₁,
    isStrandIn_of_crossing hT'.lt₂ hT'.continuousOn₂ hT'.injOn₂ hT'.mem_openRect₂ hT'.lo_mem₂
      hT'.hi_mem₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hlo₁
  · have h1 : lo₁ + 1 * (hi₁ - lo₁) = hi₁ := by ring
    simpa [h1] using hhi₁
  · simpa using hlo₂
  · have h1 : lo₂ + 1 * (hi₂ - lo₂) = hi₂ := by ring
    simpa [h1] using hhi₂
  · rw [image_unit_eq_image_Icc C₁ hT.lt₁, image_unit_eq_image_Icc C₂ hT.lt₂]
    exact hT.carrier_inter
  · rw [image_unit_eq_image_Icc C₁' hT.lt₁, image_unit_eq_image_Icc C₂' hT.lt₂]
    exact hT'.carrier_inter
  · rw [image_unit_eq_image_Icc C₁ hT.lt₁, image_unit_eq_image_Icc C₂ hT.lt₂]
    exact hT.disjoint
  · rw [image_unit_eq_image_Icc C₁' hT.lt₁, image_unit_eq_image_Icc C₂' hT.lt₂]
    exact hT'.disjoint
  · rw [Set.disjoint_left]
    intro q hq hq'
    obtain ⟨τ, hτ, τ', hτ', h1, h2⟩ := hT.mem_crossings_iff.1 ⟨hq, hq'⟩
    exact hnone τ hτ τ' hτ' (h1.trans h2.symm)
  · refine ⟨proj (C₁' τa), proj (C₁' τa'), ?_, ?_, ?_⟩
    · intro heq
      have h1 : τa = τa' := hT'.injOn₁ ha ha' heq
      have h2 : τb = τb' := hT'.injOn₂ hb hb' (by
        change proj (C₂' τb) = proj (C₂' τb')
        rw [← hab, ← hab', heq])
      rcases hne with h | h
      · exact h h1
      · exact h h2
    · ext q
      rw [hT'.mem_crossings_iff]
      constructor
      · rintro ⟨τ, hτ, τ', hτ', rfl, h2⟩
        rcases honly τ hτ τ' hτ' h2.symm with ⟨h3, -⟩ | ⟨h3, -⟩
        · rw [h3]; exact Or.inl rfl
        · rw [h3]; exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨τa, ha, τb, hb, rfl, hab.symm⟩
        · exact ⟨τa', ha', τb', hb', rfl, hab'.symm⟩
    · intro q hq
      obtain ⟨τ, hτ, τ', hτ', h1, h2⟩ := hT'.mem_crossings_iff.1 hq
      rw [image_unit_eq_image_Icc C₁' hT.lt₁, image_unit_eq_image_Icc C₂' hT.lt₂]
      exact ⟨C₁' τ, ⟨τ, hτ, rfl⟩, C₂' τ', ⟨τ', hτ', rfl⟩, h1, h1.trans h2.symm,
        hT'.front τ hτ τ' hτ'⟩

end IsTwoStrands

/-! ### Real functions on windows and coordinate rectangles -/

/-- A real function on an interval whose derivative does not vanish is injective. -/
theorem injOn_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {lo hi : ℝ}
    (hf : ∀ τ ∈ Icc lo hi, HasDerivAt f (f' τ) τ) (hne : ∀ τ ∈ Icc lo hi, f' τ ≠ 0) :
    InjOn f (Icc lo hi) := by
  have key : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x < y → f x ≠ f y := by
    intro x hx y hy hxy heq
    have hsub : Icc x y ⊆ Icc lo hi := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hxy
      (fun τ hτ => (hf τ (hsub hτ)).continuousAt.continuousWithinAt) heq
      (fun τ hτ => hf τ (hsub (Ioo_subset_Icc_self hτ)))
    exact hne z (hsub (Ioo_subset_Icc_self hz)) hz0
  intro x hx y hy heq
  rcases lt_trichotomy x y with h | h | h
  · exact absurd heq (key x hx y hy h)
  · exact h
  · exact absurd heq.symm (key y hy x hx h)

/-- A continuous injective function on an interval that is small at one point and large at the
two ends takes absolute values at most `R` exactly on a subinterval, in the interior of which its
absolute value is less than `R`. -/
theorem exists_Icc_abs_le {f : ℝ → ℝ} {lo hi R : ℝ} (hcont : ContinuousOn f (Icc lo hi))
    (hinj : InjOn f (Icc lo hi)) (hlo : R < |f lo|) (hhi : R < |f hi|) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc lo hi) (hmid : |f τ₀| < R) :
    ∃ τm τp, lo < τm ∧ τm < τp ∧ τp < hi ∧ |f τm| = R ∧ |f τp| = R ∧
      (∀ τ ∈ Icc lo hi, |f τ| ≤ R ↔ τ ∈ Icc τm τp) ∧
      ∀ τ ∈ Icc lo hi, |f τ| < R ↔ τ ∈ Ioo τm τp := by
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg _) hmid
  have hlohi : lo ≤ hi := hτ₀.1.trans hτ₀.2
  have hlo_mem : lo ∈ Icc lo hi := left_mem_Icc.2 hlohi
  have hhi_mem : hi ∈ Icc lo hi := right_mem_Icc.2 hlohi
  have hlo_lt : lo < τ₀ := by
    rcases eq_or_lt_of_le hτ₀.1 with h | h
    · rw [← h] at hmid; exact absurd hmid (not_lt.2 hlo.le)
    · exact h
  have hlt_hi : τ₀ < hi := by
    rcases eq_or_lt_of_le hτ₀.2 with h | h
    · rw [h] at hmid; exact absurd hmid (not_lt.2 hhi.le)
    · exact h
  -- the strictly increasing case
  have main : ∀ g : ℝ → ℝ, ContinuousOn g (Icc lo hi) → StrictMonoOn g (Icc lo hi) →
      R < |g lo| → R < |g hi| → |g τ₀| < R →
      ∃ τm τp, lo < τm ∧ τm < τp ∧ τp < hi ∧ g τm = -R ∧ g τp = R ∧
        (∀ τ ∈ Icc lo hi, |g τ| ≤ R ↔ τ ∈ Icc τm τp) ∧
        ∀ τ ∈ Icc lo hi, |g τ| < R ↔ τ ∈ Ioo τm τp := by
    intro g hg hmono hglo hghi hgmid
    have h1 : g lo < g τ₀ := hmono hlo_mem hτ₀ hlo_lt
    have h2 : g τ₀ < g hi := hmono hτ₀ hhi_mem hlt_hi
    rw [abs_lt] at hgmid
    have hglo' : g lo < -R := by
      rcases lt_abs.1 hglo with h | h
      · linarith
      · linarith
    have hghi' : R < g hi := by
      rcases lt_abs.1 hghi with h | h
      · exact h
      · linarith
    obtain ⟨τm, hτm, hgm⟩ : -R ∈ g '' Icc lo τ₀ :=
      intermediate_value_Icc hlo_lt.le (hg.mono (Icc_subset_Icc_right hτ₀.2))
        ⟨hglo'.le, hgmid.1.le⟩
    obtain ⟨τp, hτp, hgp⟩ : R ∈ g '' Icc τ₀ hi :=
      intermediate_value_Icc hlt_hi.le (hg.mono (Icc_subset_Icc_left hτ₀.1))
        ⟨hgmid.2.le, hghi'.le⟩
    have hτm' : τm ∈ Icc lo hi := ⟨hτm.1, hτm.2.trans hτ₀.2⟩
    have hτp' : τp ∈ Icc lo hi := ⟨hτ₀.1.trans hτp.1, hτp.2⟩
    have hlom : lo < τm := by
      rcases eq_or_lt_of_le hτm.1 with h | h
      · rw [← h] at hgm; linarith
      · exact h
    have hphi : τp < hi := by
      rcases eq_or_lt_of_le hτp.2 with h | h
      · rw [h] at hgp; linarith
      · exact h
    have hmp : τm < τp := by
      by_contra hcon
      have := hmono.monotoneOn hτp' hτm' (not_lt.1 hcon)
      linarith
    refine ⟨τm, τp, hlom, hmp, hphi, hgm, hgp, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · rw [abs_le, ← hgm, ← hgp, hmono.le_iff_le hτm' hτ, hmono.le_iff_le hτ hτp']
      rfl
    · rw [abs_lt, ← hgm, ← hgp, hmono.lt_iff_lt hτm' hτ, hmono.lt_iff_lt hτ hτp']
      rfl
  rcases hcont.strictMonoOn_of_injOn_Icc' hlohi hinj with hmono | hanti
  · obtain ⟨τm, τp, h1, h2, h3, h4, h5, h6, h7⟩ := main f hcont hmono hlo hhi hmid
    exact ⟨τm, τp, h1, h2, h3, by rw [h4, abs_neg, abs_of_pos hR], by rw [h5, abs_of_pos hR],
      h6, h7⟩
  · obtain ⟨τm, τp, h1, h2, h3, h4, h5, h6, h7⟩ := main (fun τ => -f τ) hcont.neg hanti.neg
      (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
    refine ⟨τm, τp, h1, h2, h3, ?_, ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have : f τm = R := by linarith
      rw [this, abs_of_pos hR]
    · have : f τp = -R := by linarith
      rw [this, abs_neg, abs_of_pos hR]
    · rw [← h6 τ hτ, abs_neg]
    · rw [← h7 τ hτ, abs_neg]

/-- A property that holds near a point of the time-parameter plane holds on a whole window of
parameters for all times close to the given one. -/
theorem exists_window_of_eventually {P : ℝ × ℝ → Prop} {e t₀ : ℝ}
    (h : ∀ᶠ z in 𝓝 (e, t₀), P z) :
    ∃ w₀ > 0, ∀ᶠ u in 𝓝 e, ∀ τ, |τ - t₀| ≤ w₀ → P (u, τ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [Metric.ball_mem_nhds e hε] with u hu τ hτ
  refine hP ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by rwa [Metric.mem_ball, Real.dist_eq] at hu, by linarith⟩

/-- The first coordinate of the plane for `b = true` and the second one for `b = false`, as a
continuous linear functional. -/
noncomputable def coordL (b : Bool) : ℝ × ℝ →L[ℝ] ℝ :=
  if b then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- A coordinate of a vector of the plane is bounded by its norm. -/
theorem abs_coordL_le (b : Bool) (q : ℝ × ℝ) : |coordL b q| ≤ ‖q‖ := by
  cases b
  · simpa [coordL] using norm_snd_le q
  · simpa [coordL] using norm_fst_le q

/-- The half-sizes of the rectangle used at an event whose branches move mainly in the direction
of the coordinate `coordL b`: `R` in that direction and `2 * R` in the other one. -/
noncomputable def bandSize (b : Bool) (R : ℝ) : ℝ × ℝ :=
  if b then (R, 2 * R) else (2 * R, R)

/-- Membership in the rectangle with centre `x₀` and half-sizes `bandSize b R`. -/
theorem mem_rect_band_iff (b : Bool) (x₀ q : ℝ × ℝ) (R : ℝ) :
    q ∈ rect (x₀ - bandSize b R) (x₀ + bandSize b R) ↔
      |coordL b (q - x₀)| ≤ R ∧ |coordL (!b) (q - x₀)| ≤ 2 * R := by
  cases b
  · simp only [rect, bandSize, coordL, mem_prod, mem_Icc, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Bool.false_eq_true, if_false, Bool.not_false, if_true,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp only [rect, bandSize, coordL, mem_prod, mem_Icc, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Bool.false_eq_true, if_false, Bool.not_true, if_true,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Membership in the open rectangle with centre `x₀` and half-sizes `bandSize b R`. -/
theorem mem_openRect_band_iff (b : Bool) (x₀ q : ℝ × ℝ) (R : ℝ) :
    q ∈ openRect (x₀ - bandSize b R) (x₀ + bandSize b R) ↔
      |coordL b (q - x₀)| < R ∧ |coordL (!b) (q - x₀)| < 2 * R := by
  cases b
  · simp only [openRect, bandSize, coordL, mem_prod, mem_Ioo, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Bool.false_eq_true, if_false, Bool.not_false, if_true,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp only [openRect, bandSize, coordL, mem_prod, mem_Ioo, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Bool.false_eq_true, if_false, Bool.not_true, if_true,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The open ball of radius `R` lies in the open rectangle with half-sizes `bandSize b R`. -/
theorem ball_subset_openRect_band (b : Bool) (x₀ : ℝ × ℝ) {R : ℝ} (hR : 0 < R) :
    Metric.ball x₀ R ⊆ openRect (x₀ - bandSize b R) (x₀ + bandSize b R) := by
  intro q hq
  rw [Metric.mem_ball, dist_eq_norm] at hq
  rw [mem_openRect_band_iff]
  exact ⟨lt_of_le_of_lt (abs_coordL_le b _) hq,
    lt_of_le_of_lt (abs_coordL_le _ _) (by linarith)⟩

/-- The rectangle with half-sizes `bandSize b R` lies in the closed ball of radius `2 * R`. -/
theorem rect_band_subset_closedBall (b : Bool) (x₀ : ℝ × ℝ) {R : ℝ} (hR : 0 < R) :
    rect (x₀ - bandSize b R) (x₀ + bandSize b R) ⊆ Metric.closedBall x₀ (2 * R) := by
  intro q hq
  rw [mem_rect_band_iff] at hq
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
    Real.norm_eq_abs]
  cases b
  · simp only [coordL, Bool.false_eq_true, if_false, Bool.not_false, if_true,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hq
    exact ⟨hq.2, by linarith [hq.1]⟩
  · simp only [coordL, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hq
    exact ⟨by linarith [hq.1], hq.2⟩

/-! ### The tangency count on closed windows -/

section Tangency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}
  {γ₁ γ₂ : ℝ → ℝ → E}

/-- The common points of two moving plane curves near a nondegenerate tangency, counted on closed
windows of parameters: for arbitrarily small `w` the tangency is the only common point at the time
`s₀` with parameters within `w` of `(t₁, t₂)`, and for all times close to `s₀` there is no such
common point on one side of `s₀` and there are exactly two on the other side. -/
theorem exists_tangency_window (hA : IsAreaForm A)
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) {s₀ t₁ t₂ : ℝ}
    (h0 : γ₁ s₀ t₁ = γ₂ s₀ t₂) (hv₁ : deriv (γ₁ s₀) t₁ ≠ 0)
    (htan : A (deriv (γ₁ s₀) t₁) (deriv (γ₂ s₀) t₂) = 0)
    (hnd : Function.Injective (fderiv ℝ (tangencyMap A γ₁ γ₂) (s₀, t₁, t₂))) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ w₀ > 0, ∃ w, 0 < w ∧ w ≤ w₀ ∧
      (∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w → γ₁ s₀ τ = γ₂ s₀ τ' → τ = t₁ ∧ τ' = t₂) ∧
      ∀ᶠ s in 𝓝 s₀,
        (κ * (s - s₀) < 0 → ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w → γ₁ s τ ≠ γ₂ s τ') ∧
        (0 < κ * (s - s₀) → ∃ a b a' b' : ℝ, |a - t₁| ≤ w ∧ |b - t₂| ≤ w ∧ |a' - t₁| ≤ w ∧
          |b' - t₂| ≤ w ∧ (a ≠ a' ∨ b ≠ b') ∧ γ₁ s a = γ₂ s b ∧ γ₁ s a' = γ₂ s b' ∧
          ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w → γ₁ s τ = γ₂ s τ' →
            (τ = a ∧ τ' = b) ∨ (τ = a' ∧ τ' = b')) := by
  obtain ⟨κ, hκ, H⟩ := exists_tangency hA hγ₁ hγ₂ h0 hv₁ htan hnd
  refine ⟨κ, hκ, fun w₀ hw₀ => ?_⟩
  obtain ⟨δ₁, hδ₁, hδ₁w, ε₁, hε₁, hi₁, hii₁, hiii₁⟩ := H w₀ hw₀
  obtain ⟨δ₂, hδ₂, hδ₂', ε₂, hε₂, -, -, hiii₂⟩ := H (δ₁ / 2) (half_pos hδ₁)
  refine ⟨δ₁ / 2, half_pos hδ₁, by linarith, fun τ τ' hτ hτ' h =>
    hi₁ τ τ' (by linarith) (by linarith) h, ?_⟩
  filter_upwards [Metric.ball_mem_nhds s₀ hε₁, Metric.ball_mem_nhds s₀ hε₂] with s hs1 hs2
  rw [Metric.mem_ball, Real.dist_eq] at hs1 hs2
  refine ⟨fun hneg τ τ' hτ hτ' => hii₁ s hs1 hneg τ τ' (by linarith) (by linarith), fun hpos => ?_⟩
  obtain ⟨a, b, a', b', ha, hb, ha', hb', hab, hab', hdp, hdn, -⟩ := hiii₂ s hs2 hpos
  obtain ⟨p, q, p', q', -, -, -, -, -, -, -, -, hall⟩ := hiii₁ s hs1 hpos
  have hne : a ≠ a' ∨ b ≠ b' := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at hdp
    exact lt_asymm hdp hdn
  refine ⟨a, b, a', b', by linarith, by linarith, by linarith, by linarith, hne, hab, hab',
    fun τ τ' hτ hτ' h => ?_⟩
  have h1 := hall a b (by linarith) (by linarith) hab
  have h2 := hall a' b' (by linarith) (by linarith) hab'
  have h3 := hall τ τ' (by linarith) (by linarith) h
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · rcases hne with h' | h'
    · exact absurd (h1a.trans h2a.symm) h'
    · exact absurd (h1b.trans h2b.symm) h'
  · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · exact Or.inl ⟨h3a.trans h1a.symm, h3b.trans h1b.symm⟩
    · exact Or.inr ⟨h3a.trans h2a.symm, h3b.trans h2b.symm⟩
  · rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · exact Or.inr ⟨h3a.trans h2a.symm, h3b.trans h2b.symm⟩
    · exact Or.inl ⟨h3a.trans h1a.symm, h3b.trans h1b.symm⟩
  · rcases hne with h' | h'
    · exact absurd (h1a.trans h2a.symm) h'
    · exact absurd (h1b.trans h2b.symm) h'

end Tangency

/-! ### Components of a family near a point of the plane -/

section Family

variable {F : ℝ → TangleB a c}

/-- The projection to the `(x, z)`-plane does not increase distances. -/
theorem dist_proj_le (p q : ℝ × ℝ × ℝ) : dist (proj p) (proj q) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

/-- The unit interval lies in the parameter set of every component. -/
theorem Icc_subset_familyDomain (k : Fin a ⊕ Fin c) : Icc (0 : ℝ) 1 ⊆ familyDomain k := by
  cases k with
  | inl i => exact subset_rfl
  | inr j => exact subset_univ _

/-- Shifting the parameter of a closed curve of the family by an integer does not change the
point. -/
theorem familyCurve_sub_int (F : ℝ → TangleB a c) (k : Fin a ⊕ Fin c) (u τ : ℝ) {n : ℤ}
    (hn : k.isLeft = true → n = 0) : familyCurve F k u (τ - n) = familyCurve F k u τ := by
  cases k with
  | inl i => simp [hn rfl]
  | inr j =>
    have h := circle_add_int (F u) j τ (-n)
    rw [Int.cast_neg, ← sub_eq_add_neg] at h
    exact h

/-- Shifting the parameter of a closed curve of a hybrid by an integer does not change the
point. -/
theorem hybridCurve_sub_int (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (k : Fin a ⊕ Fin c)
    (p : ℝ × ℝ) (τ : ℝ) {n : ℤ} (hn : k.isLeft = true → n = 0) :
    hybridCurve F e χ k p (τ - n) = hybridCurve F e χ k p τ := by
  simp only [hybridCurve, hybridTime, projCurve, familyCurve_sub_int F k _ τ hn]

/-- Every point of a member of the family is the point of a component at a parameter of the unit
interval. -/
theorem exists_familyCurve_eq_of_mem_carrier (F : ℝ → TangleB a c) (u : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (F u).carrier) : ∃ k, ∃ τ ∈ Icc (0 : ℝ) 1, familyCurve F k u τ = p := by
  rcases hp with hp | hp
  · obtain ⟨i, τ, hτ, rfl⟩ := mem_iUnion.1 hp
    exact ⟨Sum.inl i, τ, hτ, rfl⟩
  · obtain ⟨j, τ, rfl⟩ := mem_iUnion.1 hp
    refine ⟨Sum.inr j, Int.fract τ, ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, ?_⟩
    have h := circle_add_int (F u) j (Int.fract τ) ⌊τ⌋
    rw [Int.fract_add_floor] at h
    exact h.symm

/-- The points of the components of a member of the family lie on it. -/
theorem familyCurve_mem_carrier (F : ℝ → TangleB a c) (u : ℝ) (k : Fin a ⊕ Fin c) {τ : ℝ}
    (hτ : τ ∈ familyDomain k) : familyCurve F k u τ ∈ (F u).carrier := by
  cases k with
  | inl i => exact Or.inl (mem_iUnion.2 ⟨i, τ, hτ, rfl⟩)
  | inr j => exact Or.inr (mem_iUnion.2 ⟨j, τ, rfl⟩)

/-- Two parameters of a member of the family with the same point belong to the same component
and differ by an integer. -/
theorem exists_int_of_familyCurve_eq (F : ℝ → TangleB a c) (u : ℝ) {k k' : Fin a ⊕ Fin c}
    {τ τ' : ℝ} (hτ : τ ∈ familyDomain k) (hτ' : τ' ∈ familyDomain k')
    (h : familyCurve F k u τ = familyCurve F k' u τ') : k = k' ∧ ∃ n : ℤ, τ - n = τ' := by
  cases k with
  | inl i =>
    cases k' with
    | inl i' =>
      obtain ⟨h1, h2⟩ := (F u).arc_injective i i' τ hτ τ' hτ' h
      exact ⟨by rw [h1], 0, by simpa using h2⟩
    | inr j' => exact absurd h ((F u).arc_ne_circle i j' τ hτ τ')
  | inr j =>
    cases k' with
    | inl i' => exact absurd h.symm ((F u).arc_ne_circle i' j τ' hτ' τ)
    | inr j' =>
      have h1 : ∀ (l : Fin c) (σ : ℝ), (F u).circle l (Int.fract σ) = (F u).circle l σ := by
        intro l σ
        have h := circle_add_int (F u) l (Int.fract σ) ⌊σ⌋
        rw [Int.fract_add_floor] at h
        exact h.symm
      have h2 : (F u).circle j (Int.fract τ) = (F u).circle j' (Int.fract τ') := by
        rw [h1, h1]
        exact h
      obtain ⟨h3, h4⟩ := (F u).circle_injective j j' _ ⟨Int.fract_nonneg τ, Int.fract_lt_one τ⟩ _
        ⟨Int.fract_nonneg τ', Int.fract_lt_one τ'⟩ h2
      refine ⟨by rw [h3], ⌊τ⌋ - ⌊τ'⌋, ?_⟩
      have h5 := Int.fract_add_floor τ
      have h6 := Int.fract_add_floor τ'
      push_cast
      linarith

/-- For times close to `e` the components of the family are uniformly close to those of the
member at time `e` on a compact set of parameters. -/
theorem eventually_dist_lt_of_isCompact (hF : IsSmoothFamily F)
    (k : Fin a ⊕ Fin c) (e : ℝ) {S : Set ℝ} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 e, ∀ τ ∈ S, dist (familyCurve F k u τ) (familyCurve F k e τ) < ε := by
  refine hS.eventually_forall_of_forall_eventually fun τ₀ _ => ?_
  have hc := (hF.contDiff_familyCurve k).continuous
  have hc' : Continuous fun z : ℝ × ℝ =>
      dist (familyCurve F k z.1 z.2) (familyCurve F k e z.2) :=
    hc.dist (hc.comp (continuous_const.prodMk continuous_snd))
  refine hc'.continuousAt.eventually_lt continuousAt_const ?_
  simpa using hε

/-- For times close to `e` all components of the family are uniformly close to those of the
member at time `e`. -/
theorem eventually_dist_familyCurve_lt (hF : IsSmoothFamily F) (e : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 e, ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ε := by
  rw [Filter.eventually_all]
  intro k
  filter_upwards [eventually_dist_lt_of_isCompact hF k e (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hε] with u hu τ hτ
  cases k with
  | inl i => exact hu τ hτ
  | inr j =>
    have h1 := hu (Int.fract τ) ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
    have h2 : ∀ v, familyCurve F (Sum.inr j) v (Int.fract τ) = familyCurve F (Sum.inr j) v τ := by
      intro v
      have h := circle_add_int (F v) j (Int.fract τ) ⌊τ⌋
      rw [Int.fract_add_floor] at h
      exact h.symm
    rwa [h2 u, h2 e] at h1

/-- Localisation at a point of the plane: if the parameters of the member at time `e` over the
point `x₀` lie in open sets `G k`, then for all times close to `e` the parameters of the members
over a small closed ball round `x₀` lie in the sets `G k`. -/
theorem exists_eventually_mem_of_dist_le (hF : IsSmoothFamily F) {e : ℝ}
    {x₀ : ℝ × ℝ} {G : Fin a ⊕ Fin c → Set ℝ} (hG : ∀ k, IsOpen (G k))
    (hover : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, projCurve F k e τ = x₀ → τ ∈ G k) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve F k u τ) x₀ ≤ r → τ ∈ G k := by
  have key : ∀ k, ∃ m > 0, ∀ τ ∈ Icc (0 : ℝ) 1 \ G k, m ≤ dist (projCurve F k e τ) x₀ := by
    intro k
    have hK : IsCompact (Icc (0 : ℝ) 1 \ G k) := isCompact_Icc.diff (hG k)
    have hcont : Continuous fun τ : ℝ => dist (projCurve F k e τ) x₀ :=
      (((hF.contDiff_projCurve k).continuous).comp
        (continuous_const.prodMk continuous_id)).dist continuous_const
    exact hK.exists_forall_le' hcont.continuousOn
      (fun τ hτ => dist_pos.2 fun h => hτ.2 (hover k τ hτ.1 h))
  choose m hm hle using key
  obtain ⟨r, hr, hrm⟩ : ∃ r > 0, ∀ k, 2 * r ≤ m k := by
    rcases isEmpty_or_nonempty (Fin a ⊕ Fin c) with h | h
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty m / 2, ?_, fun k => ?_⟩
      · exact half_pos ((Finset.lt_inf'_iff _).2 fun k _ => hm k)
      · have := Finset.inf'_le m (Finset.mem_univ k)
        linarith
  refine ⟨r, hr, ?_⟩
  have hcl : ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (familyCurve F k u τ) (familyCurve F k e τ) < r := by
    rw [Filter.eventually_all]
    exact fun k => eventually_dist_lt_of_isCompact hF k e isCompact_Icc hr
  filter_upwards [hcl] with u hu k τ hτ hd
  by_contra hnot
  have h1 := hle k τ ⟨hτ, hnot⟩
  have h2 : dist (projCurve F k u τ) (projCurve F k e τ) < r :=
    lt_of_le_of_lt (dist_proj_le _ _) (hu k τ hτ)
  have h3 := dist_triangle (projCurve F k e τ) (projCurve F k u τ) x₀
  rw [dist_comm (projCurve F k e τ) (projCurve F k u τ)] at h3
  linarith [hrm k]

/-- At a tangency event the parameters of the member at the event time over the point of tangency
are the two parameters of the event, up to integers. -/
theorem exists_int_of_projCurve_eq {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    (h : IsTangencyEvent F e k₁ t₁ k₂ t₂) {k : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain k)
    (hp : projCurve F k e τ = projCurve F k₁ e t₁) :
    ∃ n : ℤ, (k = k₁ ∧ τ - n = t₁) ∨ (k = k₂ ∧ τ - n = t₂) := by
  rcases h.alone k τ hτ hp with h1 | h1
  · obtain ⟨h2, n, h3⟩ := exists_int_of_familyCurve_eq F e hτ h.mem₁ h1
    exact ⟨n, Or.inl ⟨h2, h3⟩⟩
  · obtain ⟨h2, n, h3⟩ := exists_int_of_familyCurve_eq F e hτ h.mem₂ h1
    exact ⟨n, Or.inr ⟨h2, h3⟩⟩

/-- Localisation at a tangency event: for all times close to the event time, the parameters of
the members over a small closed ball round the point of tangency lie in the two windows of the
event, up to integers. -/
theorem exists_eventually_window (hF : IsSmoothFamily F) {e : ℝ}
    {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h : IsTangencyEvent F e k₁ t₁ k₂ t₂) {w : ℝ}
    (hw : 0 < w) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve F k u τ) (projCurve F k₁ e t₁) ≤ r →
        ∃ n : ℤ, (k = k₁ ∧ |τ - n - t₁| < w) ∨ (k = k₂ ∧ |τ - n - t₂| < w) := by
  refine exists_eventually_mem_of_dist_le hF
    (G := fun k => {τ | ∃ n : ℤ, (k = k₁ ∧ |τ - n - t₁| < w) ∨ (k = k₂ ∧ |τ - n - t₂| < w)})
    (fun k => ?_) (fun k τ hτ hp => ?_)
  · have hset : {τ : ℝ | ∃ n : ℤ, (k = k₁ ∧ |τ - n - t₁| < w) ∨ (k = k₂ ∧ |τ - n - t₂| < w)} =
        ⋃ n : ℤ, ({τ | k = k₁ ∧ |τ - n - t₁| < w} ∪ {τ | k = k₂ ∧ |τ - n - t₂| < w}) := by
      ext τ
      simp
    rw [hset]
    exact isOpen_iUnion fun n =>
      (isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)).union
        (isOpen_const.and (isOpen_lt (by fun_prop) continuous_const))
  · obtain ⟨n, hn⟩ := exists_int_of_projCurve_eq h (Icc_subset_familyDomain k hτ) hp
    refine ⟨n, ?_⟩
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [h2, sub_self, abs_zero]; exact hw⟩
    · exact Or.inr ⟨h1, by rw [h2, sub_self, abs_zero]; exact hw⟩

/-! ### A regular branch crosses a small rectangle cleanly -/

/-- The plane curve `ζ` crosses the rectangle with corners `ra` and `rb` cleanly on the window
`[lo, hi]`: its parameters in the window over the rectangle form the interval `[τm, τp]` inside
the open window, the interior of this interval goes into the open rectangle and its two ends do
not. -/
structure CrossesCleanly (ζ : ℝ → ℝ × ℝ) (ra rb : ℝ × ℝ) (lo hi τm τp : ℝ) : Prop where
  /-- The interval begins after the window does. -/
  lo_lt : lo < τm
  /-- The interval is nondegenerate. -/
  lt : τm < τp
  /-- The interval ends before the window does. -/
  lt_hi : τp < hi
  /-- The parameters of the window over the rectangle are those of the interval. -/
  mem_rect_iff : ∀ τ ∈ Icc lo hi, ζ τ ∈ rect ra rb ↔ τ ∈ Icc τm τp
  /-- The interior of the interval goes into the open rectangle. -/
  mem_openRect : ∀ τ ∈ Ioo τm τp, ζ τ ∈ openRect ra rb
  /-- The curve enters the rectangle through its boundary. -/
  notMem_lo : ζ τm ∉ openRect ra rb
  /-- The curve leaves the rectangle through its boundary. -/
  notMem_hi : ζ τp ∉ openRect ra rb

/-- Clean crossing of a rectangle by a regular branch.  Let the projected velocity of the
component `k` at time `e` and parameter `t₀` have a nonzero coordinate `coordL b` that dominates
the other coordinate.  Then on a small window round `t₀` this coordinate of the projected velocity
stays away from zero for all times close to `e`, and for all times close to `e` the projected
component crosses cleanly every small rectangle centred at the point of time `e` and parameter
`t₀` with half-sizes `bandSize b R`. -/
theorem exists_crossesCleanly (hF : IsSmoothFamily F) (e : ℝ)
    (k : Fin a ⊕ Fin c) (t₀ : ℝ) {b : Bool}
    (hv : coordL b (deriv (projCurve F k e) t₀) ≠ 0)
    (hdom : |coordL (!b) (deriv (projCurve F k e) t₀)| ≤
      |coordL b (deriv (projCurve F k e) t₀)|) :
    ∃ w₀ > 0, ∃ m > 0,
      (∀ᶠ u in 𝓝 e, ∀ τ, |τ - t₀| ≤ w₀ → m ≤ |coordL b (deriv (projCurve F k u) τ)|) ∧
      ∀ w, 0 < w → w ≤ w₀ → ∀ R, 0 < R → R ≤ m * w → ∀ᶠ u in 𝓝 e, ∃ τm τp,
        CrossesCleanly (projCurve F k u) (projCurve F k e t₀ - bandSize b R)
          (projCurve F k e t₀ + bandSize b R) (t₀ - w) (t₀ + w) τm τp := by
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => projCurve F k p.1 p.2 := hF.contDiff_projCurve k
  have hcv : 0 < |coordL b (deriv (projCurve F k e) t₀)| := abs_pos.2 hv
  -- the derivative stays away from zero
  have hcontD : Continuous fun z : ℝ × ℝ => |coordL b (deriv (projCurve F k z.1) z.2)| :=
    continuous_abs.comp ((coordL b).continuous.comp (contDiff_deriv_moving hΓ).continuous)
  have hev1 : ∀ᶠ z in 𝓝 (e, t₀), |coordL b (deriv (projCurve F k e) t₀)| / 2 <
      |coordL b (deriv (projCurve F k z.1) z.2)| :=
    hcontD.continuousAt.eventually (lt_mem_nhds (by simp only; linarith))
  obtain ⟨w₁, hw₁, hP1⟩ := exists_window_of_eventually hev1
  -- the curve at time `e` near `t₀`
  have hderiv : HasDerivAt (projCurve F k e) (deriv (projCurve F k e) t₀) t₀ :=
    ((contDiff_moving_right hΓ e).differentiable (by simp) t₀).hasDerivAt
  have hlit := (hasDerivAt_iff_isLittleO.1 hderiv).def
    (show 0 < |coordL b (deriv (projCurve F k e) t₀)| / 5 by positivity)
  obtain ⟨ε₂, hε₂, hP2⟩ := Metric.eventually_nhds_iff.1 hlit
  refine ⟨min w₁ (ε₂ / 2), lt_min hw₁ (half_pos hε₂),
    2 / 5 * |coordL b (deriv (projCurve F k e) t₀)|, by positivity, ?_, ?_⟩
  · filter_upwards [hP1] with u hu τ hτ
    have := hu τ (hτ.trans (min_le_left _ _))
    linarith
  intro w hw hww₀ R hR hRm
  have hcl := eventually_dist_lt_of_isCompact hF k e
    (isCompact_Icc (a := t₀ - w) (b := t₀ + w)) (show 0 < R / 6 by positivity)
  filter_upwards [hcl, hP1] with u hu hder
  have hwin : ∀ τ ∈ Icc (t₀ - w) (t₀ + w), |τ - t₀| ≤ w := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- estimates at the time `e`
  have hE : ∀ τ ∈ Icc (t₀ - w) (t₀ + w),
      4 / 5 * |coordL b (deriv (projCurve F k e) t₀)| * |τ - t₀| ≤
        |coordL b (projCurve F k e τ - projCurve F k e t₀)| ∧
      |coordL (!b) (projCurve F k e τ - projCurve F k e t₀)| ≤
        3 / 2 * |coordL b (projCurve F k e τ - projCurve F k e t₀)| := by
    intro τ hτ
    have hτ' : dist τ t₀ < ε₂ := by
      rw [Real.dist_eq]
      have h1 := hwin τ hτ
      have h2 := min_le_right w₁ (ε₂ / 2)
      linarith
    have hz := hP2 hτ'
    rw [Real.norm_eq_abs] at hz
    have hdecomp : projCurve F k e τ - projCurve F k e t₀ =
        (projCurve F k e τ - projCurve F k e t₀ - (τ - t₀) • deriv (projCurve F k e) t₀) +
          (τ - t₀) • deriv (projCurve F k e) t₀ := by abel
    have h1 := (abs_coordL_le b _).trans hz
    have h2 := (abs_coordL_le (!b) _).trans hz
    have h3 : ∀ b' : Bool, coordL b' (projCurve F k e τ - projCurve F k e t₀) =
        coordL b' (projCurve F k e τ - projCurve F k e t₀ -
          (τ - t₀) • deriv (projCurve F k e) t₀) +
          (τ - t₀) * coordL b' (deriv (projCurve F k e) t₀) := by
      intro b'
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, smul_eq_mul]
    have h5 : |τ - t₀| * |coordL b (deriv (projCurve F k e) t₀)| -
        |coordL b (projCurve F k e τ - projCurve F k e t₀ -
          (τ - t₀) • deriv (projCurve F k e) t₀)| ≤
        |coordL b (projCurve F k e τ - projCurve F k e t₀)| := by
      rw [h3 b, ← abs_mul]
      have h := abs_sub_abs_le_abs_sub ((τ - t₀) * coordL b (deriv (projCurve F k e) t₀))
        (-coordL b (projCurve F k e τ - projCurve F k e t₀ -
          (τ - t₀) • deriv (projCurve F k e) t₀))
      rw [abs_neg, sub_neg_eq_add, add_comm] at h
      exact h
    have h6 : |coordL (!b) (projCurve F k e τ - projCurve F k e t₀)| ≤
        |coordL (!b) (projCurve F k e τ - projCurve F k e t₀ -
          (τ - t₀) • deriv (projCurve F k e) t₀)| +
          |τ - t₀| * |coordL b (deriv (projCurve F k e) t₀)| := by
      rw [h3 (!b)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdom (abs_nonneg _))
    constructor
    · nlinarith [abs_nonneg (τ - t₀)]
    · nlinarith [abs_nonneg (τ - t₀)]
  -- comparison of the time `u` with the time `e`
  have hU : ∀ τ ∈ Icc (t₀ - w) (t₀ + w), ∀ b' : Bool,
      |coordL b' (projCurve F k u τ - projCurve F k e t₀) -
        coordL b' (projCurve F k e τ - projCurve F k e t₀)| < R / 6 := by
    intro τ hτ b'
    have h1 : dist (projCurve F k u τ) (projCurve F k e τ) < R / 6 :=
      lt_of_le_of_lt (dist_proj_le _ _) (hu τ hτ)
    rw [dist_eq_norm] at h1
    have h2 : coordL b' (projCurve F k u τ - projCurve F k e t₀) -
        coordL b' (projCurve F k e τ - projCurve F k e t₀) =
        coordL b' (projCurve F k u τ - projCurve F k e τ) := by
      rw [← map_sub]
      congr 1
      abel
    rw [h2]
    exact lt_of_le_of_lt (abs_coordL_le _ _) h1
  have hfd : ∀ τ, HasDerivAt (fun τ => coordL b (projCurve F k u τ - projCurve F k e t₀))
      (coordL b (deriv (projCurve F k u) τ)) τ := by
    intro τ
    have h1 : HasDerivAt (projCurve F k u) (deriv (projCurve F k u) τ) τ :=
      ((contDiff_moving_right hΓ u).differentiable (by simp) τ).hasDerivAt
    exact (coordL b).hasFDerivAt.comp_hasDerivAt τ (h1.sub_const (projCurve F k e t₀))
  have hinj : InjOn (fun τ => coordL b (projCurve F k u τ - projCurve F k e t₀))
      (Icc (t₀ - w) (t₀ + w)) :=
    injOn_of_hasDerivAt_ne_zero (fun τ _ => hfd τ) (fun τ hτ h0 => by
      have := hder τ ((hwin τ hτ).trans (hww₀.trans (min_le_left _ _)))
      rw [h0, abs_zero] at this
      linarith)
  have hcont : ContinuousOn (fun τ => coordL b (projCurve F k u τ - projCurve F k e t₀))
      (Icc (t₀ - w) (t₀ + w)) := fun τ _ => (hfd τ).continuousAt.continuousWithinAt
  have hlo_mem : t₀ - w ∈ Icc (t₀ - w) (t₀ + w) := ⟨le_rfl, by linarith⟩
  have hhi_mem : t₀ + w ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, le_rfl⟩
  have hmid_mem : t₀ ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, by linarith⟩
  have hend : ∀ τ ∈ Icc (t₀ - w) (t₀ + w), |τ - t₀| = w →
      R < |coordL b (projCurve F k u τ - projCurve F k e t₀)| := by
    intro τ hτ hτw
    have h1 := (hE τ hτ).1
    have h2 := hU τ hτ b
    rw [hτw] at h1
    have h4 := abs_sub_abs_le_abs_sub (coordL b (projCurve F k e τ - projCurve F k e t₀))
      (coordL b (projCurve F k u τ - projCurve F k e t₀))
    rw [abs_sub_comm] at h4
    nlinarith
  have hlo := hend _ hlo_mem (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw])
  have hhi := hend _ hhi_mem (by rw [add_sub_cancel_left, abs_of_pos hw])
  have hmid : |coordL b (projCurve F k u t₀ - projCurve F k e t₀)| < R := by
    have h2 := hU t₀ hmid_mem b
    rw [sub_self, map_zero, sub_zero] at h2
    linarith
  obtain ⟨τm, τp, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_Icc_abs_le hcont hinj hlo hhi hmid_mem hmid
  have hdomin : ∀ τ ∈ Icc (t₀ - w) (t₀ + w),
      |coordL b (projCurve F k u τ - projCurve F k e t₀)| ≤ R →
      |coordL (!b) (projCurve F k u τ - projCurve F k e t₀)| < 2 * R := by
    intro τ hτ hfτ
    have h8 := (hE τ hτ).2
    have h9 := hU τ hτ b
    have h10 := hU τ hτ (!b)
    have h11 := abs_sub_abs_le_abs_sub (coordL (!b) (projCurve F k u τ - projCurve F k e t₀))
      (coordL (!b) (projCurve F k e τ - projCurve F k e t₀))
    have h12 := abs_sub_abs_le_abs_sub (coordL b (projCurve F k e τ - projCurve F k e t₀))
      (coordL b (projCurve F k u τ - projCurve F k e t₀))
    rw [abs_sub_comm] at h12
    linarith
  refine ⟨τm, τp, h1, h2, h3, fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_⟩
  · rw [mem_rect_band_iff, ← h6 τ hτ]
    exact ⟨fun h => h.1, fun h => ⟨h, (hdomin τ hτ h).le⟩⟩
  · have hτ' : τ ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [mem_openRect_band_iff]
    have h8 := (h7 τ hτ').2 hτ
    exact ⟨h8, hdomin τ hτ' h8.le⟩
  · rw [mem_openRect_band_iff]
    intro h
    have h4' : |coordL b (projCurve F k u τm - projCurve F k e t₀)| = R := h4
    exact absurd h.1 (by rw [h4']; exact lt_irrefl R)
  · rw [mem_openRect_band_iff]
    intro h
    have h5' : |coordL b (projCurve F k u τp - projCurve F k e t₀)| = R := h5
    exact absurd h.1 (by rw [h5']; exact lt_irrefl R)

/-- The projection of a branch of a hybrid is injective on the window.  If a coordinate of the
projected velocity of the component `k` stays away from zero on a window for all times close to
`e`, then for all pairs of times close to `(e, e)` the same coordinate of the projected component
of the hybrid is injective on the window. -/
theorem eventually_injOn_hybridCurve (hF : IsSmoothFamily F) (e : ℝ)
    (k : Fin a ⊕ Fin c) (t₀ : ℝ) (b : Bool) {w₀ m : ℝ} (hm : 0 < m)
    (hder : ∀ᶠ u in 𝓝 e, ∀ τ, |τ - t₀| ≤ w₀ → m ≤ |coordL b (deriv (projCurve F k u) τ)|)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    ∀ᶠ p in 𝓝 (e, e), InjOn (fun τ => coordL b (proj (hybridCurve F e χ k p τ)))
      (Icc (t₀ - w₀) (t₀ + w₀)) := by
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => projCurve F k p.1 p.2 := hF.contDiff_projCurve k
  obtain ⟨δ₁, hδ₁, hder'⟩ := Metric.eventually_nhds_iff.1 hder
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := e - 1) (b := e + 1)).prod
    (isCompact_Icc (a := t₀ - w₀) (b := t₀ + w₀)) |>.exists_bound_of_continuousOn
    (contDiff_timeDeriv hΓ).continuous.continuousOn
  have hχΓ : ContDiff ℝ ∞ fun τ => χ (projCurve F k e τ) :=
    hχ.comp (contDiff_moving_right hΓ e)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := t₀ - w₀) (b := t₀ + w₀)).exists_bound_of_continuousOn
    (hχΓ.continuous_deriv (by simp)).continuousOn
  have hMLpos : 0 < 2 * (max M 0 * max L 0 + 1) := by positivity
  have hδpos : 0 < min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) :=
    lt_min hδ₁ (lt_min one_pos (div_pos hm hMLpos))
  filter_upwards [Metric.ball_mem_nhds (e, e) hδpos] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hp1 : |p.1 - e| < min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) := hp1
  have hp2 : |p.2 - e| < min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) := hp2
  have hδ1 : min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) ≤ δ₁ := min_le_left _ _
  have hδ2 : min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) * (2 * (max M 0 * max L 0 + 1))
      ≤ m := by
    rw [← le_div_iff₀ hMLpos]
    exact (min_le_right _ _).trans (min_le_right _ _)
  set δ := min δ₁ (min 1 (m / (2 * (max M 0 * max L 0 + 1)))) with hδdef
  have hUmem : ∀ τ, |hybridTime F e χ k p τ - e| < δ := by
    intro τ
    rw [abs_lt] at hp1 hp2
    have h2 := (convex_Ioo (e - δ) (e + δ)).add_smul_sub_mem (x := p.1) (y := p.2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hχ01 (projCurve F k e τ))
    rw [smul_eq_mul, mul_comm] at h2
    have h2' : hybridTime F e χ k p τ ∈ Ioo (e - δ) (e + δ) := h2
    rw [abs_lt]
    exact ⟨by linarith [h2'.1], by linarith [h2'.2]⟩
  have hUd : ∀ τ, HasDerivAt (hybridTime F e χ k p)
      ((p.2 - p.1) * deriv (fun τ => χ (projCurve F k e τ)) τ) τ := by
    intro τ
    exact ((hχΓ.differentiable (by simp) τ).hasDerivAt.const_mul (p.2 - p.1)).const_add p.1
  have hG : ∀ τ, HasDerivAt (fun τ => coordL b (proj (hybridCurve F e χ k p τ)))
      (coordL b (((p.2 - p.1) * deriv (fun τ => χ (projCurve F k e τ)) τ) •
        timeDeriv (projCurve F k) (hybridTime F e χ k p τ) τ +
        deriv (projCurve F k (hybridTime F e χ k p τ)) τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun σ => (hybridTime F e χ k p σ, σ))
        ((p.2 - p.1) * deriv (fun τ => χ (projCurve F k e τ)) τ, (1 : ℝ)) τ :=
      (hUd τ).prodMk (hasDerivAt_id τ)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun σ => (hybridTime F e χ k p σ, σ)) τ
      (hasFDerivAt_moving hΓ (hybridTime F e χ k p τ, τ)) h1
    rw [fderiv_moving_apply' hΓ, one_smul] at h2
    exact (coordL b).hasFDerivAt.comp_hasDerivAt τ h2
  refine injOn_of_hasDerivAt_ne_zero (fun τ _ => hG τ) (fun τ hτ h0 => ?_)
  have hτw : |τ - t₀| ≤ w₀ := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hUτ := hUmem τ
  have hd := hder' (show dist (hybridTime F e χ k p τ) e < δ₁ by
    rw [Real.dist_eq]; linarith) τ hτw
  have hUin : (hybridTime F e χ k p τ, τ) ∈
      Icc (e - 1) (e + 1) ×ˢ Icc (t₀ - w₀) (t₀ + w₀) := by
    rw [abs_lt] at hUτ
    exact ⟨⟨by linarith, by linarith⟩, hτ⟩
  have hMb := hM _ hUin
  have hLb := hL τ hτ
  rw [Real.norm_eq_abs] at hLb
  rw [map_add, map_smul, smul_eq_mul] at h0
  have h3 : coordL b (deriv (projCurve F k (hybridTime F e χ k p τ)) τ) =
      -((p.2 - p.1) * deriv (fun τ => χ (projCurve F k e τ)) τ *
        coordL b (timeDeriv (projCurve F k) (hybridTime F e χ k p τ) τ)) := by linarith
  rw [h3, abs_neg, abs_mul, abs_mul] at hd
  have h4 : |coordL b (timeDeriv (projCurve F k) (hybridTime F e χ k p τ) τ)| ≤ max M 0 :=
    ((abs_coordL_le b _).trans hMb).trans (le_max_left _ _)
  have h5 : |deriv (fun τ => χ (projCurve F k e τ)) τ| ≤ max L 0 := hLb.trans (le_max_left _ _)
  have h6 : |p.2 - p.1| ≤ 2 * δ := by
    rw [abs_le]
    rw [abs_lt] at hp1 hp2
    constructor <;> linarith
  have h7 : |p.2 - p.1| * |deriv (fun τ => χ (projCurve F k e τ)) τ| *
      |coordL b (timeDeriv (projCurve F k) (hybridTime F e χ k p τ) τ)| ≤
      2 * δ * max L 0 * max M 0 := by
    have hL0 : 0 ≤ max L 0 := le_max_right _ _
    have hδ0 : 0 ≤ 2 * δ := (abs_nonneg _).trans h6
    exact mul_le_mul (mul_le_mul h6 h5 (abs_nonneg _) hδ0) h4 (abs_nonneg _)
      (mul_nonneg hδ0 hL0)
  have hδ0 : 0 < δ := hδpos
  nlinarith

/-! ### Hybrids near a point of the plane -/

/-- The points of the hybrid curves lie on the hybrid. -/
theorem hybridCurve_mem_carrier {e : ℝ} {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {H : TangleB a c}
    (hH : IsHybrid F e χ p H) {k : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain k) :
    hybridCurve F e χ k p τ ∈ H.carrier := by
  obtain ⟨-, -, harc, hcirc⟩ := hH
  cases k with
  | inl i => exact Or.inl (mem_iUnion.2 ⟨i, τ, hτ, harc i τ⟩)
  | inr j => exact Or.inr (mem_iUnion.2 ⟨j, τ, hcirc j τ⟩)

/-- Every point of a hybrid is the point of a hybrid curve at a parameter of the unit
interval. -/
theorem exists_hybridCurve_eq_of_mem_carrier {e : ℝ} {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {H : TangleB a c} (hH : IsHybrid F e χ p H) {q : ℝ × ℝ × ℝ} (hq : q ∈ H.carrier) :
    ∃ k, ∃ τ ∈ Icc (0 : ℝ) 1, hybridCurve F e χ k p τ = q := by
  obtain ⟨-, -, harc, hcirc⟩ := hH
  rcases hq with hq | hq
  · obtain ⟨i, τ, hτ, rfl⟩ := mem_iUnion.1 hq
    exact ⟨Sum.inl i, τ, hτ, (harc i τ).symm⟩
  · obtain ⟨j, τ, rfl⟩ := mem_iUnion.1 hq
    refine ⟨Sum.inr j, Int.fract τ, ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, ?_⟩
    have h1 := hybridCurve_sub_int F e χ (Sum.inr j) p τ (n := ⌊τ⌋) (fun h => by simp at h)
    rw [← Int.self_sub_floor, h1]
    exact (hcirc j τ).symm

/-- The time at which a hybrid sits lies between its two times. -/
theorem hybridTime_mem_Ioo {e : ℝ} {χ : ℝ × ℝ → ℝ} (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {lo hi s t' : ℝ} (hs : s ∈ Ioo lo hi) (ht' : t' ∈ Ioo lo hi) (k : Fin a ⊕ Fin c) (τ : ℝ) :
    hybridTime F e χ k (s, t') τ ∈ Ioo lo hi := by
  have h2 := (convex_Ioo lo hi).add_smul_sub_mem hs ht' (hχ01 (projCurve F k e τ))
  rw [smul_eq_mul, mul_comm] at h2
  exact h2

/-- The hybrid curves are continuous. -/
theorem continuous_hybridCurve (hF : IsSmoothFamily F) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e : ℝ) (k : Fin a ⊕ Fin c) (p : ℝ × ℝ) : Continuous (hybridCurve F e χ k p) := by
  have h1 : Continuous fun τ : ℝ => projCurve F k e τ :=
    (hF.contDiff_projCurve k).continuous.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun τ : ℝ => p.1 + (p.2 - p.1) * χ (projCurve F k e τ) :=
    continuous_const.add (continuous_const.mul (hχ.continuous.comp h1))
  exact (hF.contDiff_familyCurve k).continuous.comp (h2.prodMk continuous_id)

/-- A point of a component at a time close to `e` projects into the open rectangle when the
cut-off function does not vanish at the projection of its point at time `e`. -/
theorem projCurve_mem_openRect_of_ne_zero {e : ℝ} {χ : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ} (b : Bool)
    {ρ : ℝ} (hρ : 0 < ρ) (hχ0 : ∀ x, x ∉ Metric.ball x₀ (2 * ρ) → χ x = 0) {u : ℝ}
    {k : Fin a ⊕ Fin c} {τ : ℝ}
    (hclose : dist (familyCurve F k u τ) (familyCurve F k e τ) < ρ / 2)
    (hne : χ (projCurve F k e τ) ≠ 0) :
    projCurve F k u τ ∈ openRect (x₀ - bandSize b (3 * ρ)) (x₀ + bandSize b (3 * ρ)) := by
  have h1 : projCurve F k e τ ∈ Metric.ball x₀ (2 * ρ) := by
    by_contra hcon
    exact hne (hχ0 _ hcon)
  refine ball_subset_openRect_band b x₀ (by positivity) ?_
  rw [Metric.mem_ball] at h1 ⊢
  have h2 : dist (projCurve F k u τ) (projCurve F k e τ) < ρ / 2 :=
    lt_of_le_of_lt (dist_proj_le _ _) hclose
  have h3 := dist_triangle (projCurve F k u τ) (projCurve F k e τ) x₀
  linarith

/-- Transfer of a clean crossing: a space curve `C` that at every parameter of the window either
coincides with the curve `D` or projects, together with `D`, into the open rectangle crosses the
rectangle cleanly on the same interval as `D`, and has the same points as `D` at the two ends of
the interval. -/
theorem CrossesCleanly.transfer {C D : ℝ → ℝ × ℝ × ℝ} {ra rb : ℝ × ℝ} {lo hi τm τp : ℝ}
    (hcc : CrossesCleanly (fun τ => proj (D τ)) ra rb lo hi τm τp)
    (hor : ∀ τ ∈ Icc lo hi, C τ = D τ ∨
      (proj (C τ) ∈ openRect ra rb ∧ proj (D τ) ∈ openRect ra rb)) :
    CrossesCleanly (fun τ => proj (C τ)) ra rb lo hi τm τp ∧ C τm = D τm ∧ C τp = D τp := by
  have hm : τm ∈ Icc lo hi := ⟨hcc.lo_lt.le, (hcc.lt.trans hcc.lt_hi).le⟩
  have hp : τp ∈ Icc lo hi := ⟨(hcc.lo_lt.trans hcc.lt).le, hcc.lt_hi.le⟩
  have hCm : C τm = D τm := by
    rcases hor τm hm with h | h
    · exact h
    · exact absurd h.2 hcc.notMem_lo
  have hCp : C τp = D τp := by
    rcases hor τp hp with h | h
    · exact h
    · exact absurd h.2 hcc.notMem_hi
  refine ⟨⟨hcc.lo_lt, hcc.lt, hcc.lt_hi, fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_⟩, hCm, hCp⟩
  · rcases hor τ hτ with h | h
    · simp only [h]
      exact hcc.mem_rect_iff τ hτ
    · exact ⟨fun _ => (hcc.mem_rect_iff τ hτ).1 (openRect_subset_rect ra rb h.2),
        fun _ => openRect_subset_rect ra rb h.1⟩
  · have hτ' : τ ∈ Icc lo hi := ⟨(hcc.lo_lt.trans hτ.1).le, (hτ.2.trans hcc.lt_hi).le⟩
    rcases hor τ hτ' with h | h
    · simp only [h]
      exact hcc.mem_openRect τ hτ
    · exact h.1
  · simp only [hCm]
    exact hcc.notMem_lo
  · simp only [hCp]
    exact hcc.notMem_hi

/-- A branch of a hybrid crosses the rectangle cleanly on the same interval as the branch of the
member at the first time of the hybrid, with the same end points. -/
theorem crossesCleanly_hybridCurve {e : ℝ} {χ : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ} {b : Bool} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hχ0 : ∀ x, x ∉ Metric.ball x₀ (2 * ρ) → χ x = 0)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hclose : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ρ / 2)
    {s t' : ℝ} (hs : s ∈ Ioo (e - δ) (e + δ)) (ht' : t' ∈ Ioo (e - δ) (e + δ))
    {k : Fin a ⊕ Fin c} {lo hi τm τp : ℝ} (hdom : Icc lo hi ⊆ familyDomain k)
    (hcc : CrossesCleanly (projCurve F k s) (x₀ - bandSize b (3 * ρ))
      (x₀ + bandSize b (3 * ρ)) lo hi τm τp) :
    CrossesCleanly (fun τ => proj (hybridCurve F e χ k (s, t') τ)) (x₀ - bandSize b (3 * ρ))
        (x₀ + bandSize b (3 * ρ)) lo hi τm τp ∧
      hybridCurve F e χ k (s, t') τm = familyCurve F k s τm ∧
      hybridCurve F e χ k (s, t') τp = familyCurve F k s τp := by
  refine CrossesCleanly.transfer (D := familyCurve F k s) hcc (fun τ hτ => ?_)
  by_cases h0 : χ (projCurve F k e τ) = 0
  · left
    simp [hybridCurve, hybridTime, h0]
  · right
    exact ⟨projCurve_mem_openRect_of_ne_zero b hρ hχ0
        (hclose _ (hybridTime_mem_Ioo hχ01 hs ht' k τ) k τ (hdom hτ)) h0,
      projCurve_mem_openRect_of_ne_zero b hρ hχ0 (hclose s hs k τ (hdom hτ)) h0⟩

/-- Away from the open rectangle a hybrid coincides with the member at its first time. -/
theorem carrier_diff_eq_of_isHybrid {e : ℝ} {χ : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ} (b : Bool) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hχ0 : ∀ x, x ∉ Metric.ball x₀ (2 * ρ) → χ x = 0)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hclose : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ρ / 2)
    {s t' : ℝ} (hs : s ∈ Ioo (e - δ) (e + δ)) (ht' : t' ∈ Ioo (e - δ) (e + δ))
    {H : TangleB a c} (hH : IsHybrid F e χ (s, t') H) :
    (F s).carrier \ proj ⁻¹' openRect (x₀ - bandSize b (3 * ρ)) (x₀ + bandSize b (3 * ρ)) =
      H.carrier \ proj ⁻¹' openRect (x₀ - bandSize b (3 * ρ)) (x₀ + bandSize b (3 * ρ)) := by
  ext q
  constructor
  · rintro ⟨hq, hnot⟩
    obtain ⟨k, τ, hτ, rfl⟩ := exists_familyCurve_eq_of_mem_carrier F s hq
    have hτ' := Icc_subset_familyDomain k hτ
    have h0 : χ (projCurve F k e τ) = 0 := by
      by_contra hne
      exact hnot (projCurve_mem_openRect_of_ne_zero b hρ hχ0 (hclose s hs k τ hτ') hne)
    have h1 : hybridCurve F e χ k (s, t') τ = familyCurve F k s τ := by
      simp [hybridCurve, hybridTime, h0]
    rw [← h1] at hnot ⊢
    exact ⟨hybridCurve_mem_carrier hH hτ', hnot⟩
  · rintro ⟨hq, hnot⟩
    obtain ⟨k, τ, hτ, rfl⟩ := exists_hybridCurve_eq_of_mem_carrier hH hq
    have hτ' := Icc_subset_familyDomain k hτ
    have h0 : χ (projCurve F k e τ) = 0 := by
      by_contra hne
      exact hnot (projCurve_mem_openRect_of_ne_zero b hρ hχ0
        (hclose _ (hybridTime_mem_Ioo hχ01 hs ht' k τ) k τ hτ') hne)
    have h1 : hybridCurve F e χ k (s, t') τ = familyCurve F k s τ := by
      simp [hybridCurve, hybridTime, h0]
    rw [h1] at hnot ⊢
    exact ⟨familyCurve_mem_carrier F s k hτ', hnot⟩

/-- A point of a branch of a hybrid over the rectangle whose parameter lies in the window of the
branch, up to an integer, is a point of the interval on which the branch crosses the
rectangle. -/
theorem hybridCurve_mem_image_of_crossesCleanly {e : ℝ} {χ : ℝ × ℝ → ℝ} {k : Fin a ⊕ Fin c}
    {p ra rb : ℝ × ℝ} {t₀ w τm τp : ℝ}
    (hdom : ∀ τ, |τ - t₀| ≤ w → k.isLeft = true → τ ∈ Ioo (0 : ℝ) 1)
    (hc : CrossesCleanly (fun τ => proj (hybridCurve F e χ k p τ)) ra rb (t₀ - w) (t₀ + w) τm τp)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {n : ℤ} (hn : |τ - n - t₀| < w)
    (hr : proj (hybridCurve F e χ k p τ) ∈ rect ra rb) :
    hybridCurve F e χ k p τ ∈ hybridCurve F e χ k p '' Icc τm τp := by
  have hwn : |τ - n - t₀| ≤ w := hn.le
  have hn0 : k.isLeft = true → n = 0 := by
    intro hk
    have h1 := hdom (τ - n) hwn hk
    have h2 : (-1 : ℝ) < n := by linarith [h1.2, hτ.1]
    have h3 : (n : ℝ) < 1 := by linarith [h1.1, hτ.2]
    have h2' : (-1 : ℤ) < n := by exact_mod_cast h2
    have h3' : n < (1 : ℤ) := by exact_mod_cast h3
    omega
  have hshift := hybridCurve_sub_int F e χ k p τ hn0
  have hmem : τ - n ∈ Icc (t₀ - w) (t₀ + w) :=
    ⟨by linarith [(abs_le.1 hwn).1], by linarith [(abs_le.1 hwn).2]⟩
  refine ⟨τ - n, (hc.mem_rect_iff _ hmem).1 ?_, hshift⟩
  rw [hshift]
  exact hr

/-- Over a small rectangle round a point of the plane a hybrid consists of two strands, the
first in front of the second, when near the point the hybrid has only two branches, both of
which cross the rectangle cleanly with one coordinate of the projection strictly monotone, the
first branch staying in front of a fixed depth and the second one behind it. -/
theorem isTwoStrands_of_isHybrid (hF : IsSmoothFamily F) {e : ℝ} {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} {x₀ : ℝ × ℝ} {b : Bool}
    {ρ δ w ymid : ℝ} (hρ : 0 < ρ) (hχ0 : ∀ x, x ∉ Metric.ball x₀ (2 * ρ) → χ x = 0)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hclose : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ρ / 2)
    (hloc : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve F k u τ) x₀ ≤ 6 * ρ →
        ∃ n : ℤ, (k = k₁ ∧ |τ - n - t₁| < w) ∨ (k = k₂ ∧ |τ - n - t₂| < w))
    (hdom₁ : ∀ τ, |τ - t₁| ≤ w → k₁.isLeft = true → τ ∈ Ioo (0 : ℝ) 1)
    (hdom₂ : ∀ τ, |τ - t₂| ≤ w → k₂.isLeft = true → τ ∈ Ioo (0 : ℝ) 1)
    (hy₁ : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ τ, |τ - t₁| ≤ w → (familyCurve F k₁ u τ).2.1 < ymid)
    (hy₂ : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ τ, |τ - t₂| ≤ w → ymid < (familyCurve F k₂ u τ).2.1)
    {s t' : ℝ} (hs : s ∈ Ioo (e - δ) (e + δ)) (ht' : t' ∈ Ioo (e - δ) (e + δ))
    {τm₁ τp₁ τm₂ τp₂ : ℝ}
    (hcc₁ : CrossesCleanly (projCurve F k₁ s) (x₀ - bandSize b (3 * ρ))
      (x₀ + bandSize b (3 * ρ)) (t₁ - w) (t₁ + w) τm₁ τp₁)
    (hcc₂ : CrossesCleanly (projCurve F k₂ s) (x₀ - bandSize b (3 * ρ))
      (x₀ + bandSize b (3 * ρ)) (t₂ - w) (t₂ + w) τm₂ τp₂)
    (hinj₁ : InjOn (fun τ => coordL b (proj (hybridCurve F e χ k₁ (s, t') τ)))
      (Icc (t₁ - w) (t₁ + w)))
    (hinj₂ : InjOn (fun τ => coordL b (proj (hybridCurve F e χ k₂ (s, t') τ)))
      (Icc (t₂ - w) (t₂ + w)))
    {H : TangleB a c} (hH : IsHybrid F e χ (s, t') H) :
    IsTwoStrands H (x₀ - bandSize b (3 * ρ)) (x₀ + bandSize b (3 * ρ))
      (hybridCurve F e χ k₁ (s, t')) τm₁ τp₁ (hybridCurve F e χ k₂ (s, t')) τm₂ τp₂ := by
  have hwin : ∀ {t₀ τ : ℝ}, τ ∈ Icc (t₀ - w) (t₀ + w) → |τ - t₀| ≤ w := fun hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdomain : ∀ {k : Fin a ⊕ Fin c} {t₀ : ℝ},
      (∀ τ, |τ - t₀| ≤ w → k.isLeft = true → τ ∈ Ioo (0 : ℝ) 1) →
      Icc (t₀ - w) (t₀ + w) ⊆ familyDomain k := by
    intro k t₀ hd τ hτ
    cases k with
    | inl i => exact Ioo_subset_Icc_self (hd τ (hwin hτ) rfl)
    | inr j => exact mem_univ _
  have hD₁ := hdomain hdom₁
  have hD₂ := hdomain hdom₂
  obtain ⟨hc₁, -, -⟩ := crossesCleanly_hybridCurve hρ hχ0 hχ01 hclose hs ht' hD₁ hcc₁
  obtain ⟨hc₂, -, -⟩ := crossesCleanly_hybridCurve hρ hχ0 hχ01 hclose hs ht' hD₂ hcc₂
  have hsub₁ : Icc τm₁ τp₁ ⊆ Icc (t₁ - w) (t₁ + w) := Icc_subset_Icc hcc₁.lo_lt.le hcc₁.lt_hi.le
  have hsub₂ : Icc τm₂ τp₂ ⊆ Icc (t₂ - w) (t₂ + w) := Icc_subset_Icc hcc₂.lo_lt.le hcc₂.lt_hi.le
  have hm₁ : τm₁ ∈ Icc τm₁ τp₁ := left_mem_Icc.2 hcc₁.lt.le
  have hp₁ : τp₁ ∈ Icc τm₁ τp₁ := right_mem_Icc.2 hcc₁.lt.le
  have hm₂ : τm₂ ∈ Icc τm₂ τp₂ := left_mem_Icc.2 hcc₂.lt.le
  have hp₂ : τp₂ ∈ Icc τm₂ τp₂ := right_mem_Icc.2 hcc₂.lt.le
  refine
    { lt₁ := hcc₁.lt
      lt₂ := hcc₂.lt
      continuousOn₁ := (continuous_hybridCurve hF hχ e k₁ (s, t')).continuousOn
      continuousOn₂ := (continuous_hybridCurve hF hχ e k₂ (s, t')).continuousOn
      subset₁ := ?_
      subset₂ := ?_
      mem_openRect₁ := hc₁.mem_openRect
      mem_openRect₂ := hc₂.mem_openRect
      lo_mem₁ := ⟨(hc₁.mem_rect_iff τm₁ (hsub₁ hm₁)).2 hm₁, hc₁.notMem_lo⟩
      hi_mem₁ := ⟨(hc₁.mem_rect_iff τp₁ (hsub₁ hp₁)).2 hp₁, hc₁.notMem_hi⟩
      lo_mem₂ := ⟨(hc₂.mem_rect_iff τm₂ (hsub₂ hm₂)).2 hm₂, hc₂.notMem_lo⟩
      hi_mem₂ := ⟨(hc₂.mem_rect_iff τp₂ (hsub₂ hp₂)).2 hp₂, hc₂.notMem_hi⟩
      injOn₁ := ?_
      injOn₂ := ?_
      cover := ?_
      front := ?_ }
  · rintro q ⟨τ, hτ, rfl⟩
    exact hybridCurve_mem_carrier hH (hD₁ (hsub₁ hτ))
  · rintro q ⟨τ, hτ, rfl⟩
    exact hybridCurve_mem_carrier hH (hD₂ (hsub₂ hτ))
  · intro τ hτ τ' hτ' heq
    exact hinj₁ (hsub₁ hτ) (hsub₁ hτ') (congrArg (coordL b) heq)
  · intro τ hτ τ' hτ' heq
    exact hinj₂ (hsub₂ hτ) (hsub₂ hτ') (congrArg (coordL b) heq)
  · rintro q ⟨hq, hqr⟩
    obtain ⟨k, τ, hτ, rfl⟩ := exists_hybridCurve_eq_of_mem_carrier hH hq
    have hqr' : proj (hybridCurve F e χ k (s, t') τ) ∈
        rect (x₀ - bandSize b (3 * ρ)) (x₀ + bandSize b (3 * ρ)) := hqr
    have hball : dist (projCurve F k (hybridTime F e χ k (s, t') τ) τ) x₀ ≤ 6 * ρ := by
      have h1 := rect_band_subset_closedBall b x₀ (show 0 < 3 * ρ by positivity) hqr'
      rw [Metric.mem_closedBall] at h1
      have h2 : projCurve F k (hybridTime F e χ k (s, t') τ) τ =
          proj (hybridCurve F e χ k (s, t') τ) := rfl
      rw [h2]
      linarith
    obtain ⟨n, ⟨hk, hn⟩ | ⟨hk, hn⟩⟩ := hloc _ (hybridTime_mem_Ioo hχ01 hs ht' k τ) k τ hτ hball
    · rw [hk] at hqr' ⊢
      exact Or.inl (hybridCurve_mem_image_of_crossesCleanly hdom₁ hc₁ hτ hn hqr')
    · rw [hk] at hqr' ⊢
      exact Or.inr (hybridCurve_mem_image_of_crossesCleanly hdom₂ hc₂ hτ hn hqr')
  · intro τ hτ τ' hτ'
    have h1 : (hybridCurve F e χ k₁ (s, t') τ).2.1 < ymid :=
      hy₁ _ (hybridTime_mem_Ioo hχ01 hs ht' k₁ τ) τ (hwin (hsub₁ hτ))
    have h2 : ymid < (hybridCurve F e χ k₂ (s, t') τ').2.1 :=
      hy₂ _ (hybridTime_mem_Ioo hχ01 hs ht' k₂ τ') τ' (hwin (hsub₂ hτ'))
    exact h1.trans h2

/-! ### The set-up at a tangency event -/

/-- Two parallel nonzero vectors of the plane have a common dominant coordinate. -/
theorem exists_dominant_coord {v₁ v₂ : ℝ × ℝ} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (hdet : det2 v₁ v₂ = 0) :
    ∃ b : Bool, (coordL b v₁ ≠ 0 ∧ |coordL (!b) v₁| ≤ |coordL b v₁|) ∧
      coordL b v₂ ≠ 0 ∧ |coordL (!b) v₂| ≤ |coordL b v₂| := by
  obtain ⟨x₁, z₁⟩ := v₁
  obtain ⟨x₂, z₂⟩ := v₂
  simp only [det2] at hdet
  have hmul : |x₁| * |z₂| = |z₁| * |x₂| := by
    rw [← abs_mul, ← abs_mul]
    congr 1
    linarith
  rcases le_or_gt |z₁| |x₁| with hle | hlt
  · refine ⟨true, ?_⟩
    simp only [coordL, if_true, Bool.not_true, Bool.false_eq_true, if_false,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    have hx₁ : x₁ ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hle
      exact h₁ (Prod.mk_eq_zero.2 ⟨rfl, abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))⟩)
    have hx₁' : 0 < |x₁| := abs_pos.2 hx₁
    have hle₂ : |z₂| ≤ |x₂| := by
      by_contra hcon
      rw [not_le] at hcon
      linarith [mul_le_mul_of_nonneg_right hle (abs_nonneg x₂), mul_lt_mul_of_pos_left hcon hx₁']
    have hx₂ : x₂ ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hle₂
      exact h₂ (Prod.mk_eq_zero.2 ⟨rfl, abs_eq_zero.1 (le_antisymm hle₂ (abs_nonneg _))⟩)
    exact ⟨⟨hx₁, hle⟩, hx₂, hle₂⟩
  · refine ⟨false, ?_⟩
    simp only [coordL, if_true, Bool.not_false, Bool.false_eq_true, if_false,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    have hz₁ : z₁ ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hlt
      exact absurd hlt (not_lt.2 (abs_nonneg _))
    have hz₁' : 0 < |z₁| := abs_pos.2 hz₁
    have hle₂ : |x₂| ≤ |z₂| := by
      by_contra hcon
      rw [not_le] at hcon
      linarith [mul_le_mul_of_nonneg_right hlt.le (abs_nonneg z₂),
        mul_lt_mul_of_pos_left hcon hz₁']
    have hz₂ : z₂ ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hle₂
      exact h₂ (Prod.mk_eq_zero.2 ⟨abs_eq_zero.1 (le_antisymm hle₂ (abs_nonneg _)), rfl⟩)
    exact ⟨⟨hz₁, hlt.le⟩, hz₂, hle₂⟩

/-- The two branches of a tangency event may be exchanged. -/
theorem isTangencyEvent_symm {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    (h : IsTangencyEvent F e k₁ t₁ k₂ t₂) : IsTangencyEvent F e k₂ t₂ k₁ t₁ where
  mem₁ := h.mem₂
  mem₂ := h.mem₁
  ne := h.ne.symm
  proj_eq := h.proj_eq.symm
  deriv_ne_zero₁ := h.deriv_ne_zero₂
  deriv_ne_zero₂ := h.deriv_ne_zero₁
  det_eq_zero := by
    have h1 := h.det_eq_zero
    simp only [det2] at h1 ⊢
    linarith
  injective_fderiv := h.injective_fderiv'
  injective_fderiv' := h.injective_fderiv
  alone := fun k' t' ht' hp => (h.alone k' t' ht' (hp.trans h.proj_eq.symm)).symm

/-- Round a parameter of an arc whose point projects into the open strip, a whole window of
parameters lies in the open unit interval. -/
theorem exists_window_subset_Ioo (F : ℝ → TangleB a c) {e : ℝ} {k : Fin a ⊕ Fin c} {t₀ : ℝ}
    (hmem : t₀ ∈ familyDomain k)
    (hx : projCurve F k e t₀ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ w > 0, ∀ τ, |τ - t₀| ≤ w → k.isLeft = true → τ ∈ Ioo (0 : ℝ) 1 := by
  cases k with
  | inr j => exact ⟨1, one_pos, fun τ _ hk => by simp at hk⟩
  | inl i =>
    have hmem' : t₀ ∈ Icc (0 : ℝ) 1 := hmem
    have hz : ((F e).arc i t₀).2.2 ∈ Ioo 0 (F e).height := hx.2
    have h0 : t₀ ≠ 0 := by
      rintro rfl
      rcases ((F e).arc_zero_mem i).2.2.2 with h | h
      · rw [h] at hz
        exact lt_irrefl _ hz.1
      · rw [h] at hz
        exact lt_irrefl _ hz.2
    have h1 : t₀ ≠ 1 := by
      rintro rfl
      rcases ((F e).arc_one_mem i).2.2.2 with h | h
      · rw [h] at hz
        exact lt_irrefl _ hz.1
      · rw [h] at hz
        exact lt_irrefl _ hz.2
    have h0' : 0 < t₀ := lt_of_le_of_ne hmem'.1 (Ne.symm h0)
    have h1' : t₀ < 1 := lt_of_le_of_ne hmem'.2 h1
    refine ⟨min t₀ (1 - t₀) / 2, half_pos (lt_min h0' (sub_pos.2 h1')), fun τ hτ _ => ?_⟩
    rw [abs_le] at hτ
    have h2 := min_le_left t₀ (1 - t₀)
    have h3 := min_le_right t₀ (1 - t₀)
    exact ⟨by linarith, by linarith⟩

/-- Near a parameter at which a component is in front of the depth `y`, it stays in front of
this depth on a window of parameters for all times close to the given one. -/
theorem exists_window_depth_lt (hF : IsSmoothFamily F) (e : ℝ) (k : Fin a ⊕ Fin c) (t₀ : ℝ)
    {y : ℝ} (hy : (familyCurve F k e t₀).2.1 < y) :
    ∃ w > 0, ∀ᶠ u in 𝓝 e, ∀ τ, |τ - t₀| ≤ w → (familyCurve F k u τ).2.1 < y := by
  have hc : Continuous fun z : ℝ × ℝ => (familyCurve F k z.1 z.2).2.1 :=
    continuous_fst.comp (continuous_snd.comp (hF.contDiff_familyCurve k).continuous)
  have hev : ∀ᶠ z in 𝓝 (e, t₀), (familyCurve F k z.1 z.2).2.1 < y :=
    hc.continuousAt.eventually (gt_mem_nhds hy)
  obtain ⟨w, hw, hP⟩ := exists_window_of_eventually hev
  exact ⟨w, hw, hP⟩

/-- Near a parameter at which a component is behind the depth `y`, it stays behind this depth on
a window of parameters for all times close to the given one. -/
theorem exists_window_lt_depth (hF : IsSmoothFamily F) (e : ℝ) (k : Fin a ⊕ Fin c) (t₀ : ℝ)
    {y : ℝ} (hy : y < (familyCurve F k e t₀).2.1) :
    ∃ w > 0, ∀ᶠ u in 𝓝 e, ∀ τ, |τ - t₀| ≤ w → y < (familyCurve F k u τ).2.1 := by
  have hc : Continuous fun z : ℝ × ℝ => (familyCurve F k z.1 z.2).2.1 :=
    continuous_fst.comp (continuous_snd.comp (hF.contDiff_familyCurve k).continuous)
  have hev : ∀ᶠ z in 𝓝 (e, t₀), y < (familyCurve F k z.1 z.2).2.1 :=
    hc.continuousAt.eventually (lt_mem_nhds hy)
  obtain ⟨w, hw, hP⟩ := exists_window_of_eventually hev
  exact ⟨w, hw, hP⟩

/-- Away from their only common point the projections of the two branches at the event time
stay a definite distance apart on the windows. -/
theorem exists_le_dist_of_far (hF : IsSmoothFamily F) {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c}
    {t₁ t₂ : ℝ} {x₀ : ℝ × ℝ} {w ρ : ℝ} (hρ : 0 < ρ) (hx₁ : projCurve F k₁ e t₁ = x₀)
    (hx₂ : projCurve F k₂ e t₂ = x₀)
    (huniq : ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w →
      projCurve F k₁ e τ = projCurve F k₂ e τ' → τ = t₁ ∧ τ' = t₂) :
    ∃ μ > 0, ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w →
      ρ / 2 ≤ dist (projCurve F k₁ e τ) x₀ ∨ ρ / 2 ≤ dist (projCurve F k₂ e τ') x₀ →
      μ ≤ dist (projCurve F k₁ e τ) (projCurve F k₂ e τ') := by
  have hc₁ : Continuous fun τ : ℝ => projCurve F k₁ e τ :=
    (hF.contDiff_projCurve k₁).continuous.comp (continuous_const.prodMk continuous_id)
  have hc₂ : Continuous fun τ : ℝ => projCurve F k₂ e τ :=
    (hF.contDiff_projCurve k₂).continuous.comp (continuous_const.prodMk continuous_id)
  have hKc : IsCompact ((Icc (t₁ - w) (t₁ + w) ×ˢ Icc (t₂ - w) (t₂ + w)) ∩
      ({z : ℝ × ℝ | ρ / 2 ≤ dist (projCurve F k₁ e z.1) x₀} ∪
        {z : ℝ × ℝ | ρ / 2 ≤ dist (projCurve F k₂ e z.2) x₀})) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const ((hc₁.comp continuous_fst).dist continuous_const)).union
        (isClosed_le continuous_const ((hc₂.comp continuous_snd).dist continuous_const)))
  have hcont : Continuous fun z : ℝ × ℝ =>
      dist (projCurve F k₁ e z.1) (projCurve F k₂ e z.2) :=
    (hc₁.comp continuous_fst).dist (hc₂.comp continuous_snd)
  have hwin : ∀ {t₀ τ : ℝ}, τ ∈ Icc (t₀ - w) (t₀ + w) → |τ - t₀| ≤ w := fun hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨μ, hμ, hle⟩ := hKc.exists_forall_le' hcont.continuousOn (a := 0) (fun z hz => by
    refine dist_pos.2 fun heq => ?_
    obtain ⟨h1, h2⟩ := huniq z.1 z.2 (hwin hz.1.1) (hwin hz.1.2) heq
    rcases hz.2 with h3 | h3
    · have h4 : ρ / 2 ≤ dist (projCurve F k₁ e z.1) x₀ := h3
      rw [h1, hx₁, dist_self] at h4
      linarith
    · have h4 : ρ / 2 ≤ dist (projCurve F k₂ e z.2) x₀ := h3
      rw [h2, hx₂, dist_self] at h4
      linarith)
  refine ⟨μ, hμ, fun τ τ' hτ hτ' hfar => hle (τ, τ') ⟨⟨?_, ?_⟩, hfar⟩⟩
  · exact ⟨by linarith [(abs_le.1 hτ).1], by linarith [(abs_le.1 hτ).2]⟩
  · exact ⟨by linarith [(abs_le.1 hτ').1], by linarith [(abs_le.1 hτ').2]⟩

/-- Two points of the two branches on the windows, taken at times close to `e`, that have the
same projection come from points of the member at time `e` that project close to the point
`x₀`. -/
theorem dist_lt_of_projCurve_eq {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} {x₀ : ℝ × ℝ}
    {ρ μ δ w : ℝ}
    (hfar : ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w →
      ρ / 2 ≤ dist (projCurve F k₁ e τ) x₀ ∨ ρ / 2 ≤ dist (projCurve F k₂ e τ') x₀ →
      μ ≤ dist (projCurve F k₁ e τ) (projCurve F k₂ e τ'))
    (hclose : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < μ / 2)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo (e - δ) (e + δ)) (hu₂ : u₂ ∈ Ioo (e - δ) (e + δ)) {τ τ' : ℝ}
    (hτ : |τ - t₁| ≤ w) (hτ' : |τ' - t₂| ≤ w) (hd₁ : τ ∈ familyDomain k₁)
    (hd₂ : τ' ∈ familyDomain k₂) (heq : projCurve F k₁ u₁ τ = projCurve F k₂ u₂ τ') :
    dist (projCurve F k₁ e τ) x₀ < ρ / 2 ∧ dist (projCurve F k₂ e τ') x₀ < ρ / 2 := by
  by_contra hcon
  have h1 : ρ / 2 ≤ dist (projCurve F k₁ e τ) x₀ ∨ ρ / 2 ≤ dist (projCurve F k₂ e τ') x₀ := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hcon h
  have h2 := hfar τ τ' hτ hτ' h1
  have h3 : dist (projCurve F k₁ u₁ τ) (projCurve F k₁ e τ) < μ / 2 :=
    lt_of_le_of_lt (dist_proj_le _ _) (hclose u₁ hu₁ k₁ τ hd₁)
  have h4 : dist (projCurve F k₁ u₁ τ) (projCurve F k₂ e τ') < μ / 2 := by
    rw [heq]
    exact lt_of_le_of_lt (dist_proj_le _ _) (hclose u₂ hu₂ k₂ τ' hd₂)
  have h5 := dist_triangle_left (projCurve F k₁ e τ) (projCurve F k₂ e τ')
    (projCurve F k₁ u₁ τ)
  linarith

/-- On the windows the common points of the projections of the two branches of a hybrid are
those of the member at the second time of the hybrid. -/
theorem proj_hybridCurve_eq_iff {e : ℝ} {χ : ℝ × ℝ → ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    {x₀ : ℝ × ℝ} {ρ μ δ w : ℝ} (hρ : 0 < ρ) (hχ1 : ∀ x ∈ Metric.closedBall x₀ ρ, χ x = 1)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hfar : ∀ τ τ', |τ - t₁| ≤ w → |τ' - t₂| ≤ w →
      ρ / 2 ≤ dist (projCurve F k₁ e τ) x₀ ∨ ρ / 2 ≤ dist (projCurve F k₂ e τ') x₀ →
      μ ≤ dist (projCurve F k₁ e τ) (projCurve F k₂ e τ'))
    (hclose : ∀ u ∈ Ioo (e - δ) (e + δ), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < μ / 2)
    {s t' : ℝ} (hs : s ∈ Ioo (e - δ) (e + δ)) (ht' : t' ∈ Ioo (e - δ) (e + δ)) {τ τ' : ℝ}
    (hτ : |τ - t₁| ≤ w) (hτ' : |τ' - t₂| ≤ w) (hd₁ : τ ∈ familyDomain k₁)
    (hd₂ : τ' ∈ familyDomain k₂) :
    proj (hybridCurve F e χ k₁ (s, t') τ) = proj (hybridCurve F e χ k₂ (s, t') τ') ↔
      projCurve F k₁ t' τ = projCurve F k₂ t' τ' := by
  have key : ∀ {u₁ u₂ : ℝ}, u₁ ∈ Ioo (e - δ) (e + δ) → u₂ ∈ Ioo (e - δ) (e + δ) →
      projCurve F k₁ u₁ τ = projCurve F k₂ u₂ τ' →
      hybridCurve F e χ k₁ (s, t') τ = familyCurve F k₁ t' τ ∧
        hybridCurve F e χ k₂ (s, t') τ' = familyCurve F k₂ t' τ' := by
    intro u₁ u₂ hu₁ hu₂ heq
    obtain ⟨h1, h2⟩ := dist_lt_of_projCurve_eq hfar hclose hu₁ hu₂ hτ hτ' hd₁ hd₂ heq
    have h3 : χ (projCurve F k₁ e τ) = 1 := hχ1 _ (Metric.mem_closedBall.2 (by linarith))
    have h4 : χ (projCurve F k₂ e τ') = 1 := hχ1 _ (Metric.mem_closedBall.2 (by linarith))
    constructor
    · simp [hybridCurve, hybridTime, h3]
    · simp [hybridCurve, hybridTime, h4]
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := key (hybridTime_mem_Ioo hχ01 hs ht' k₁ τ)
      (hybridTime_mem_Ioo hχ01 hs ht' k₂ τ') heq
    rw [h1, h2] at heq
    exact heq
  · intro heq
    obtain ⟨h1, h2⟩ := key ht' ht' heq
    rw [h1, h2]
    exact heq

/-- A parameter of the window whose point at time `e` projects close to the centre of the
rectangle lies in the interval on which the branch crosses the rectangle. -/
theorem mem_Icc_of_dist_lt {e : ℝ} {x₀ : ℝ × ℝ} {b : Bool} {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ}
    {k : Fin a ⊕ Fin c} {τ lo hi τm τp : ℝ}
    (hcc : CrossesCleanly (projCurve F k s) (x₀ - bandSize b (3 * ρ))
      (x₀ + bandSize b (3 * ρ)) lo hi τm τp)
    (hτ : τ ∈ Icc lo hi) (hclose : dist (familyCurve F k s τ) (familyCurve F k e τ) < ρ / 2)
    (hd : dist (projCurve F k e τ) x₀ < ρ / 2) : τ ∈ Icc τm τp := by
  refine (hcc.mem_rect_iff τ hτ).1 (openRect_subset_rect _ _
    (ball_subset_openRect_band b x₀ (by positivity) ?_))
  rw [Metric.mem_ball]
  have h2 : dist (projCurve F k s τ) (projCurve F k e τ) < ρ / 2 :=
    lt_of_le_of_lt (dist_proj_le _ _) hclose
  have h3 := dist_triangle (projCurve F k s τ) (projCurve F k e τ) x₀
  linarith

/-! ### Passing the event -/

/-- Passing a tangency event at which the first branch is in front of the second one: the member
of the family shortly before the event and the hybrid shortly after it are related by a tangency
move. -/
theorem exists_isTangencyMove_of_lt (hF : IsSmoothFamily F) {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c}
    {t₁ t₂ : ℝ} (h : IsTangencyEvent F e k₁ t₁ k₂ t₂)
    (hx : projCurve F k₁ e t₁ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height)
    (hlt : (familyCurve F k₁ e t₁).2.1 < (familyCurve F k₂ e t₂).2.1) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F k₁ e t₁) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F k₁ e t₁) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, t) H →
          H.HasGenericProjection → (F s).IsTangencyMove H := by
  -- the direction of the rectangle and the clean crossings of the two branches
  obtain ⟨b, ⟨hv₁, hdom₁⟩, hv₂, hdom₂⟩ :=
    exists_dominant_coord h.deriv_ne_zero₁ h.deriv_ne_zero₂ h.det_eq_zero
  obtain ⟨wa, hwa, m₁, hm₁, hder₁, hcross₁⟩ := exists_crossesCleanly hF e k₁ t₁ hv₁ hdom₁
  obtain ⟨wb, hwb, m₂, hm₂, hder₂, hcross₂⟩ := exists_crossesCleanly hF e k₂ t₂ hv₂ hdom₂
  rw [← h.proj_eq] at hcross₂
  -- the depths of the two branches
  obtain ⟨wc, hwc, hdepth₁⟩ := exists_window_depth_lt hF e k₁ t₁
    (show (familyCurve F k₁ e t₁).2.1 <
      ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 by linarith)
  obtain ⟨wd, hwd, hdepth₂⟩ := exists_window_lt_depth hF e k₂ t₂
    (show ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 <
      (familyCurve F k₂ e t₂).2.1 by linarith)
  -- the windows of parameters
  obtain ⟨we, hwe, hdomain₁⟩ := exists_window_subset_Ioo F h.mem₁ hx
  obtain ⟨wf, hwf, hdomain₂⟩ := exists_window_subset_Ioo F h.mem₂ (h.proj_eq ▸ hx)
  -- the normal form of the tangency
  obtain ⟨κ, hκ, htan⟩ := exists_tangency_window isAreaForm_det2L (hF.contDiff_projCurve k₁)
    (hF.contDiff_projCurve k₂) h.proj_eq h.deriv_ne_zero₁
    (by rw [det2L_apply]; exact h.det_eq_zero) h.injective_fderiv
  obtain ⟨w, hw, hww₀, huniq, hcount⟩ := htan (min (min wa wb) (min (min wc wd) (min we wf)))
    (lt_min (lt_min hwa hwb) (lt_min (lt_min hwc hwd) (lt_min hwe hwf)))
  have hwwa : w ≤ wa := hww₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwwb : w ≤ wb := hww₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwwc : w ≤ wc :=
    hww₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hwwd : w ≤ wd :=
    hww₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hwwe : w ≤ we :=
    hww₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwwf : w ≤ wf :=
    hww₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hwin : ∀ {t₀ τ : ℝ}, |τ - t₀| ≤ w → τ ∈ Icc (t₀ - w) (t₀ + w) := fun hτ =>
    ⟨by linarith [(abs_le.1 hτ).1], by linarith [(abs_le.1 hτ).2]⟩
  have hdm₁ : ∀ τ, |τ - t₁| ≤ w → k₁.isLeft = true → τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    hdomain₁ τ (hτ.trans hwwe)
  have hdm₂ : ∀ τ, |τ - t₂| ≤ w → k₂.isLeft = true → τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    hdomain₂ τ (hτ.trans hwwf)
  have hdomW : ∀ {k : Fin a ⊕ Fin c} {t₀ : ℝ},
      (∀ τ, |τ - t₀| ≤ w → k.isLeft = true → τ ∈ Ioo (0 : ℝ) 1) →
      ∀ τ, |τ - t₀| ≤ w → τ ∈ familyDomain k := by
    intro k t₀ hd τ hτ
    cases k with
    | inl i => exact Ioo_subset_Icc_self (hd τ hτ rfl)
    | inr j => exact mem_univ _
  have hD₁ := hdomW hdm₁
  have hD₂ := hdomW hdm₂
  -- localisation and the strip
  obtain ⟨r₁, hr₁, hloc⟩ := exists_eventually_window hF h hw
  obtain ⟨ε₀, hε₀, hstrip⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.prod isOpen_Ioo) _ hx
  refine ⟨min (min (r₁ / 6) (ε₀ / 7)) (min (m₁ * w / 3) (m₂ * w / 3)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro ρ hρ hρρ₀ χ hχ hχ1 hχ0 hχ01
  have hρ1 : 6 * ρ ≤ r₁ := by
    have := hρρ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hρ2 : 7 * ρ ≤ ε₀ := by
    have := hρρ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hρ3 : 3 * ρ ≤ m₁ * w := by
    have := hρρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρ4 : 3 * ρ ≤ m₂ * w := by
    have := hρρ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have h3ρ : 0 < 3 * ρ := by positivity
  -- pairs of points of the two branches far from the tangency
  obtain ⟨μ, hμ, hfar⟩ := exists_le_dist_of_far hF hρ rfl h.proj_eq.symm huniq
  -- what holds for all times close to the event time
  have hcl := eventually_dist_familyCurve_lt hF e (lt_min (half_pos hρ) (half_pos hμ))
  have hcr₁ := hcross₁ w hw hwwa (3 * ρ) h3ρ hρ3
  have hcr₂ := hcross₂ w hw hwwb (3 * ρ) h3ρ hρ4
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.eventually_nhds_iff.1
    (hcl.and (hloc.and (hcr₁.and (hcr₂.and (hdepth₁.and (hdepth₂.and hcount))))))
  obtain ⟨δ₂, hδ₂, hP⟩ := Metric.eventually_nhds_iff.1
    ((eventually_injOn_hybridCurve hF e k₁ t₁ b hm₁ hder₁ hχ hχ01).and
      (eventually_injOn_hybridCurve hF e k₂ t₂ b hm₂ hder₂ hχ hχ01))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s t hs1 hs2 ht1 ht2 hgenS H hH hgenH
  have hδle₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hδle₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  have hsI : s ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂) := ⟨hs1, by linarith⟩
  have htI : t ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂) := ⟨by linarith, ht2⟩
  have hUu : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), dist u e < δ₁ := by
    intro u hu
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hPp : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      ∀ u' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), dist (u, u') (e, e) < δ₂ := by
    intro u hu u' hu'
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩⟩
  have hclose : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ρ / 2 := fun u hu k τ hτ =>
    lt_of_lt_of_le ((hU (hUu u hu)).1 k τ hτ) (min_le_left _ _)
  have hclose' : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < μ / 2 := fun u hu k τ hτ =>
    lt_of_lt_of_le ((hU (hUu u hu)).1 k τ hτ) (min_le_right _ _)
  have hlocU : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve F k u τ) (projCurve F k₁ e t₁) ≤ 6 * ρ →
        ∃ n : ℤ, (k = k₁ ∧ |τ - n - t₁| < w) ∨ (k = k₂ ∧ |τ - n - t₂| < w) :=
    fun u hu k τ hτ hd => (hU (hUu u hu)).2.1 k τ hτ (hd.trans hρ1)
  obtain ⟨τm₁, τp₁, hcc₁⟩ := (hU (hUu s hsI)).2.2.1
  obtain ⟨τm₂, τp₂, hcc₂⟩ := (hU (hUu s hsI)).2.2.2.1
  have hy₁ : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ, |τ - t₁| ≤ w →
      (familyCurve F k₁ u τ).2.1 <
        ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 :=
    fun u hu τ hτ => (hU (hUu u hu)).2.2.2.2.1 τ (hτ.trans hwwc)
  have hy₂ : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ, |τ - t₂| ≤ w →
      ((familyCurve F k₁ e t₁).2.1 + (familyCurve F k₂ e t₂).2.1) / 2 <
        (familyCurve F k₂ u τ).2.1 :=
    fun u hu τ hτ => (hU (hUu u hu)).2.2.2.2.2.1 τ (hτ.trans hwwd)
  have hinjW : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      InjOn (fun τ => coordL b (proj (hybridCurve F e χ k₁ (s, t') τ)))
        (Icc (t₁ - w) (t₁ + w)) ∧
      InjOn (fun τ => coordL b (proj (hybridCurve F e χ k₂ (s, t') τ)))
        (Icc (t₂ - w) (t₂ + w)) := by
    intro t' ht'
    obtain ⟨h1, h2⟩ := hP (hPp s hsI t' ht')
    exact ⟨h1.mono (Icc_subset_Icc (by linarith) (by linarith)),
      h2.mono (Icc_subset_Icc (by linarith) (by linarith))⟩
  -- both tangles are hybrids, and hybrids consist of two strands over the rectangle
  have two : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ T' : TangleB a c,
      IsHybrid F e χ (s, t') T' →
      IsTwoStrands T' (projCurve F k₁ e t₁ - bandSize b (3 * ρ))
        (projCurve F k₁ e t₁ + bandSize b (3 * ρ))
        (hybridCurve F e χ k₁ (s, t')) τm₁ τp₁ (hybridCurve F e χ k₂ (s, t')) τm₂ τp₂ :=
    fun t' ht' T' hT' => isTwoStrands_of_isHybrid hF hχ hρ hχ0 hχ01 hclose hlocU hdm₁ hdm₂ hy₁
      hy₂ hsI ht' hcc₁ hcc₂ (hinjW t' ht').1 (hinjW t' ht').2 hT'
  have ends₁ : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      hybridCurve F e χ k₁ (s, t') τm₁ = familyCurve F k₁ s τm₁ ∧
        hybridCurve F e χ k₁ (s, t') τp₁ = familyCurve F k₁ s τp₁ := fun t' ht' =>
    (crossesCleanly_hybridCurve hρ hχ0 hχ01 hclose hsI ht'
      (fun τ hτ => hD₁ τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)) hcc₁).2
  have ends₂ : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      hybridCurve F e χ k₂ (s, t') τm₂ = familyCurve F k₂ s τm₂ ∧
        hybridCurve F e χ k₂ (s, t') τp₂ = familyCurve F k₂ s τp₂ := fun t' ht' =>
    (crossesCleanly_hybridCurve hρ hχ0 hχ01 hclose hsI ht'
      (fun τ hτ => hD₂ τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)) hcc₂).2
  have hrect : rect (projCurve F k₁ e t₁ - bandSize b (3 * ρ))
      (projCurve F k₁ e t₁ + bandSize b (3 * ρ)) ⊆
      Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height := by
    intro q hq
    have h1 := rect_band_subset_closedBall b _ h3ρ hq
    rw [Metric.mem_closedBall] at h1
    exact hstrip (Metric.mem_ball.2 (by linarith))
  have hnonempty : (openRect (projCurve F k₁ e t₁ - bandSize b (3 * ρ))
      (projCurve F k₁ e t₁ + bandSize b (3 * ρ))).Nonempty :=
    ⟨_, ball_subset_openRect_band b _ h3ρ (Metric.mem_ball_self h3ρ)⟩
  -- common points of the projections of the strands
  have pairs : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ τ', |τ - t₁| ≤ w →
      |τ' - t₂| ≤ w →
      (proj (hybridCurve F e χ k₁ (s, t') τ) = proj (hybridCurve F e χ k₂ (s, t') τ') ↔
        projCurve F k₁ t' τ = projCurve F k₂ t' τ') := fun t' ht' τ τ' hτ hτ' =>
    proj_hybridCurve_eq_iff hρ hχ1 hχ01 hfar hclose' hsI ht' hτ hτ' (hD₁ τ hτ) (hD₂ τ' hτ')
  have inIcc : ∀ t' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ τ τ', |τ - t₁| ≤ w →
      |τ' - t₂| ≤ w → projCurve F k₁ t' τ = projCurve F k₂ t' τ' →
      τ ∈ Icc τm₁ τp₁ ∧ τ' ∈ Icc τm₂ τp₂ := by
    intro t' ht' τ τ' hτ hτ' heq
    obtain ⟨h1, h2⟩ := dist_lt_of_projCurve_eq hfar hclose' ht' ht' hτ hτ' (hD₁ τ hτ)
      (hD₂ τ' hτ') heq
    exact ⟨mem_Icc_of_dist_lt hρ hcc₁ (hwin hτ) (hclose s hsI k₁ τ (hD₁ τ hτ)) h1,
      mem_Icc_of_dist_lt hρ hcc₂ (hwin hτ') (hclose s hsI k₂ τ' (hD₂ τ' hτ')) h2⟩
  have hwin₁ : ∀ τ ∈ Icc τm₁ τp₁, |τ - t₁| ≤ w := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1, hcc₁.lo_lt], by linarith [hτ.2, hcc₁.lt_hi]⟩
  have hwin₂ : ∀ τ ∈ Icc τm₂ τp₂, |τ - t₂| ≤ w := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1, hcc₂.lo_lt], by linarith [hτ.2, hcc₂.lt_hi]⟩
  -- a bigon appears between a time without common points and a time with two of them
  have bigon : ∀ u ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂),
      ∀ u' ∈ Ioo (e - min δ₁ δ₂) (e + min δ₁ δ₂), ∀ T T' : TangleB a c,
      IsHybrid F e χ (s, u) T → IsHybrid F e χ (s, u') T' → T.HasGenericProjection →
      T'.HasGenericProjection → κ * (u - e) < 0 → 0 < κ * (u' - e) → AddsBigon T T' := by
    intro u hu u' hu' T T' hT hT' hgT hgT' hneg hpos
    have hnone := (hU (hUu u hu)).2.2.2.2.2.2.1 hneg
    obtain ⟨a₀, b₀, a₀', b₀', ha, hb, ha', hb', hneab, hab, hab', honly⟩ :=
      (hU (hUu u' hu')).2.2.2.2.2.2.2 hpos
    obtain ⟨haI, hbI⟩ := inIcc u' hu' a₀ b₀ ha hb hab
    obtain ⟨haI', hbI'⟩ := inIcc u' hu' a₀' b₀' ha' hb' hab'
    have hag : AgreeOutside (projCurve F k₁ e t₁ - bandSize b (3 * ρ))
        (projCurve F k₁ e t₁ + bandSize b (3 * ρ)) T T' := by
      refine ⟨hT.1.trans hT'.1.symm, hT.2.1.trans hT'.2.1.symm, hgT, hgT', ?_, hnonempty, ?_⟩
      · rw [hT.1, hT.2.1]
        exact hrect
      · exact (carrier_diff_eq_of_isHybrid b hρ hχ0 hχ01 hclose hsI hu hT).symm.trans
          (carrier_diff_eq_of_isHybrid b hρ hχ0 hχ01 hclose hsI hu' hT')
    exact IsTwoStrands.addsBigon hag (two u hu T hT) (two u' hu' T' hT')
      ((ends₁ u hu).1.trans (ends₁ u' hu').1.symm) ((ends₁ u hu).2.trans (ends₁ u' hu').2.symm)
      ((ends₂ u hu).1.trans (ends₂ u' hu').1.symm) ((ends₂ u hu).2.trans (ends₂ u' hu').2.symm)
      (fun τ hτ τ' hτ' heq => hnone τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')
        ((pairs u hu τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')).1 heq))
      haI hbI haI' hbI' hneab ((pairs u' hu' a₀ b₀ ha hb).2 hab)
      ((pairs u' hu' a₀' b₀' ha' hb').2 hab')
      (fun τ hτ τ' hτ' heq => honly τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')
        ((pairs u' hu' τ τ' (hwin₁ τ hτ) (hwin₂ τ' hτ')).1 heq))
  have hHs : IsHybrid F e χ (s, s) (F s) := isHybrid_diag hF e χ s
  rcases lt_or_gt_of_ne hκ with hκneg | hκpos
  · exact Or.inr (bigon t htI s hsI H (F s) hH hHs hgenH hgenS
      (mul_neg_of_neg_of_pos hκneg (by linarith)) (mul_pos_of_neg_of_neg hκneg (by linarith)))
  · exact Or.inl (bigon s hsI t htI (F s) H hHs hH hgenS hgenH
      (mul_neg_of_pos_of_neg hκpos (by linarith)) (mul_pos hκpos (by linarith)))

/-- Passing a tangency event.  Let the family `F` have a tangency event at the time `e`, over a
point `x₀` of the open strip.  For every small radius `ρ` and every cut-off function `χ` that is
`1` on the closed ball of radius `ρ` round `x₀` and vanishes outside the ball of radius `2 * ρ`,
the member `F s` shortly before the event and the hybrid that follows the family up to a time `t`
shortly after the event near `x₀`, and only up to the time `s` away from `x₀`, are related by a
tangency move as soon as both are in generic position.  The proof is local at `x₀`: it uses
neither the fixed ends of the family nor the genericity of `F e` away from `x₀`. -/
theorem _root_.TangleB.IsTangencyEvent.exists_isTangencyMove {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) (_hE : HasFixedEnds F) {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    (h : IsTangencyEvent F e k₁ t₁ k₂ t₂)
    (_hgen : (F e).GenericOff (projCurve F k₁ e t₁))
    (hx : projCurve F k₁ e t₁ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F k₁ e t₁) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F k₁ e t₁) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, t) H →
          H.HasGenericProjection → (F s).IsTangencyMove H := by
  rcases lt_trichotomy (familyCurve F k₁ e t₁).2.1 (familyCurve F k₂ e t₂).2.1 with
    hlt | heq | hgt
  · exact exists_isTangencyMove_of_lt hF h hx hlt
  · exfalso
    have h1 : (projCurve F k₁ e t₁).1 = (projCurve F k₂ e t₂).1 := congrArg Prod.fst h.proj_eq
    have h2 : (projCurve F k₁ e t₁).2 = (projCurve F k₂ e t₂).2 := congrArg Prod.snd h.proj_eq
    exact h.ne (Prod.ext h1 (Prod.ext heq h2))
  · have hx' : projCurve F k₂ e t₂ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height := h.proj_eq ▸ hx
    have key := exists_isTangencyMove_of_lt hF (isTangencyEvent_symm h) hx' hgt
    rw [← h.proj_eq] at key
    exact key

end Family

end TangleB.EventBigon
