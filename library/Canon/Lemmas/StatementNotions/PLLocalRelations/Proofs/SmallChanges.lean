import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedFields
import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLLocalRelations.OneGluing
import Canon.Lemmas.StatementNotions.PLLocalRelations.Proofs.Localise
import Canon.Lemmas.StatementNotions.PLLocalRelations.Proofs.PointBalls

/-!
# Small changes of glued fields

Let two fields differ by a relation in a small ball around a point, and agree outside of it.  Then
the same holds for the fields that are glued from them.

## Main definitions

* `PLBlob.IsRelatedBelow U F s m m'`: the fields differ by a relation below a level.

## Main results

* `PLBlob.IsLocalRelation.exists_isRelatedBelow_glue`: one gluing.
-/

open Set Function PLTopology
open scoped Manifold

universe w

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]

/-- The fields `m` and `m'` **differ by a relation below the level** `s` of the function `F`: they
agree above the level, the part below the level is a ball, and there their difference is a
relation. -/
def IsRelatedBelow (U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
    Submodule K (S.Field B →₀ K)) {M : Manifold (n + 1)} (F : M → ℝ) (s : ℝ) (m m' : S.Field M) :
    Prop :=
  ∃ (L R : Manifold (n + 1)) (i : L → M) (c : R → M) (hL : L.IsBall) (l l' : S.Field L)
    (r : S.Field R), IsPiece i {p | F p ≤ s} ∧ IsPiece c {p | s ≤ F p} ∧ S.Restricts i m l ∧
      S.Restricts i m' l' ∧ S.Restricts c m r ∧ S.Restricts c m' r ∧ S.bd l = S.bd l' ∧
        Finsupp.single l 1 - Finsupp.single l' 1 ∈ U L hL (S.bd l)

variable {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
  Submodule K (S.Field B →₀ K)} (hU : IsLocalRelation S U)

/-- Fields that agree on a part agree on every smaller part. -/
theorem eq_of_range_subset {M D R : Manifold (n + 1)} {c : R → M} {A : Set M} (hc : IsPiece c A)
    {d : D → M} (hd : IsPL d) (hdA : ∀ x, d x ∈ A) {m m' : S.Field M} {r : S.Field R}
    {f f' : S.Field D} (hr : S.Restricts c m r) (hr' : S.Restricts c m' r)
    (hf : S.Restricts d m f) (hf' : S.Restricts d m' f') : f = f' := by
  obtain ⟨q, hq, hqd⟩ := exists_lift hc.isPL hc.injective hd fun x ↦ hc.range_eq ▸ hdA x
  obtain rfl : c ∘ q = d := funext hqd
  exact S.restricts_unique (S.restricts_of_comp hq hr hf) (S.restricts_of_comp hq hr' hf')

include hU

/-- **Small changes of a glued field.** -/
theorem IsLocalRelation.exists_isRelatedBelow_glue {Z W : Manifold (n + 1)} (g : Gluing Z W)
    (a : Z) {F : W → ℝ} (hF : PL.IsPLMap 𝓘(ℝ, ℝ) F) (h0 : F (g.proj a) = 0)
    (hpos : ∀ w, w ≠ g.proj a → 0 < F w) :
    ∃ G : Z → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) G ∧ G a = 0 ∧ (∀ v, v ≠ a → 0 < G v) ∧
      ∃ s₀ > 0, ∀ z z' w w', S.Restricts g.proj w z → S.Restricts g.proj w' z' →
        ∃ T, IsMeagre T ∧ ∀ s ∈ Ioo 0 s₀ \ T, IsRelatedBelow U G s z z' →
          IsRelatedBelow U F s w w' := by
  obtain ⟨G, hG, hGa, hGpos, hFG, s₁, hs₁, hloc⟩ := exists_localise g a hF h0 hpos
  obtain ⟨s₂, hs₂, hball⟩ := exists_isBall_sublevel hF h0 hpos
  refine ⟨G, hG, hGa, hGpos, min s₁ s₂, lt_min hs₁ hs₂, fun z z' w w' hz hz' ↦ ?_⟩
  have hFg := isPLMap_comp hF g.isPL_proj
  obtain ⟨T₁, hT₁, h₁⟩ := exists_finite_isPiece W hF
  obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_isPiece Z hFg
  obtain ⟨T₃, hT₃, h₃⟩ := exists_finite_isPiece g.seam
    (isPLMap_comp hFg (Z.isPL_incl.comp g.isPL_fst))
  obtain ⟨T₄, hT₄, h₄⟩ := exists_isMeagre_restricts hF w
  obtain ⟨T₅, hT₅, h₅⟩ := exists_isMeagre_restricts hF w'
  obtain ⟨T₆, hT₆, h₆⟩ := exists_isMeagre_restricts hFg z
  obtain ⟨T₇, hT₇, h₇⟩ := exists_isMeagre_restricts hFg z'
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅ ∪ T₆ ∪ T₇, ((((((hT₁.isMeagre.union hT₂.isMeagre).union
    hT₃.isMeagre).union hT₄).union hT₅).union hT₆).union hT₇), ?_⟩
  rintro s ⟨⟨hs0, hs⟩, hsT⟩ ⟨L, R, i, c, hL, l, l', r, hi, hc, hl, hl', hr, hr', hll, hmem⟩
  simp only [mem_union, not_or] at hsT
  obtain ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hsT
  obtain ⟨hclosed, hinj, hinj'⟩ := hloc s (hs.trans_le (min_le_left _ _))
  obtain ⟨L', i', hL', hi'⟩ := hball s ⟨hs0, hs.trans_le (min_le_right _ _)⟩
  obtain ⟨-, R', c', hc'⟩ := h₁ s hs1
  obtain ⟨⟨P, p, hp⟩, Q, q, hq⟩ := h₂ s hs2
  obtain ⟨⟨N, ν, hν⟩, N', ν', hν'⟩ := h₃ s hs3
  obtain ⟨g₁, hg₁⟩ := exists_gluing_restrict g hi' hp hν
  obtain ⟨g₂, hg₂⟩ := exists_gluing_restrict g hc' hq hν'
  obtain ⟨ω, hω⟩ := h₄ s hs4 _ _ (.inl hi')
  obtain ⟨ω', hω'⟩ := h₅ s hs5 _ _ (.inl hi')
  obtain ⟨ρ, hρ⟩ := h₄ s hs4 _ _ (.inr hc')
  obtain ⟨ρ', hρ'⟩ := h₅ s hs5 _ _ (.inr hc')
  obtain ⟨π, hπ⟩ := h₆ s hs6 _ _ (.inl hp)
  obtain ⟨π', hπ'⟩ := h₇ s hs7 _ _ (.inl hp)
  obtain ⟨κ, hκ⟩ := h₆ s hs6 _ _ (.inr hq)
  obtain ⟨κ', hκ'⟩ := h₇ s hs7 _ _ (.inr hq)
  have hp' (x) : F (g.proj (p x)) ≤ s := hp.range_eq.subset (mem_range_self x)
  have hi'' (x) : G (i x) ≤ s := hi.range_eq.subset (mem_range_self x)
  -- the fields agree above the level
  have hgq : c' ∘ g₂.proj = g.proj ∘ q := funext hg₂
  obtain rfl : κ = κ' := eq_of_range_subset hc hq.isPL (fun x ↦
    (hq.range_eq.subset (mem_range_self x) : s ≤ F (g.proj (q x))).trans (hFG _)) hr hr' hκ hκ'
  obtain rfl : ρ = ρ' := S.eq_of_restricts_surjective g₂.proj_surjective
    (S.restricts_of_comp g₂.isPL_proj hρ (hgq ▸ S.restricts_comp hz hκ))
    (S.restricts_of_comp g₂.isPL_proj hρ' (hgq ▸ S.restricts_comp hz' hκ'))
  -- the points over the sublevel
  obtain ⟨u, hu, hup⟩ := exists_lift hp.isPL hp.injective hi.isPL fun x ↦
    hp.range_eq.superset ((hFG _).trans (hi'' x))
  have huinj : Injective u := fun x y hxy ↦ hi.injective (by rw [← hup, hxy, hup])
  have hrange : (range u)ᶜ = p ⁻¹' {v | F (g.proj v) ≤ s ∧ s < G v} := by
    ext x
    rw [mem_preimage, mem_ofPred_eq, and_iff_right (hp' x), ← not_le, mem_compl_iff, not_iff_not]
    constructor
    · rintro ⟨y, rfl⟩
      exact hup y ▸ hi'' y
    · intro hx
      obtain ⟨y, hy⟩ := hi.range_eq.superset hx
      exact ⟨y, hp.injective ((hup y).trans hy)⟩
  obtain ⟨D, v, huv⟩ := Manifold.exists_isSum hu huinj ⟨(isCompact_range hu.continuous).isClosed,
    isClosed_compl_iff.1 (hrange ▸ hclosed.preimage hp.isPL.continuous)⟩
  have hv (x) : p (v x) ∈ {v | F (g.proj v) ≤ s ∧ s < G v} := by
    rw [← mem_preimage, ← hrange, huv.isCompl_range.compl_eq]
    exact mem_range_self x
  obtain ⟨d, hd⟩ := S.exists_restricts_summand (IsSum.symm huv) π
  obtain ⟨d', hd'⟩ := S.exists_restricts_summand (IsSum.symm huv) π'
  obtain rfl : d = d' := eq_of_range_subset hc (hp.isPL.comp huv.isPL_right) (fun x ↦ (hv x).2.le)
    hr hr' (S.restricts_comp hπ hd) (S.restricts_comp hπ' hd')
  -- glue the ball and the other part
  have hgp : i' ∘ g₁.proj = g.proj ∘ p := funext hg₁
  have hωπ := S.restricts_of_comp g₁.isPL_proj hω (hgp ▸ S.restricts_comp hz hπ)
  have hωπ' := S.restricts_of_comp g₁.isPL_proj hω' (hgp ▸ S.restricts_comp hz' hπ')
  have hpu : p ∘ u = i := funext hup
  have key := hU.single_sub_single_mem hL hL' g₁ huv (fun x y hxy ↦ hi.injective <|
      hinj (hi'' x) (hi'' y) (by simpa [hg₁, hup] using congrArg i' hxy))
    (fun x y hxy ↦ huv.injective_right <| hp.injective <|
      hinj' (hv x) (hv y) (by simpa [hg₁] using congrArg i' hxy))
    (S.restricts_comp hωπ (S.restricts_of_comp hu hπ (hpu ▸ hl))) (S.restricts_comp hωπ hd)
    (S.restricts_comp hωπ' (S.restricts_of_comp hu hπ' (hpu ▸ hl'))) (S.restricts_comp hωπ' hd')
    hll hmem
  exact ⟨L', R', i', c', hL', ω, ω', ρ, hi', hc', hω, hω', hρ, hρ', key⟩

/-- **Small changes of a field that is glued in several steps.** -/
theorem IsLocalRelation.exists_isRelatedBelow : ∀ {Z W : Manifold (n + 1)}
    (h : GluingSequence Z W) (a : Z) {F : W → ℝ}, PL.IsPLMap 𝓘(ℝ, ℝ) F → F (h.proj a) = 0 →
      (∀ w, w ≠ h.proj a → 0 < F w) → ∃ G : Z → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) G ∧ G a = 0 ∧
        (∀ v, v ≠ a → 0 < G v) ∧ ∃ s₀ > 0, ∀ z z' w w', S.Splits h w z → S.Splits h w' z' →
          ∃ T, IsMeagre T ∧ ∀ s ∈ Ioo 0 s₀ \ T, IsRelatedBelow U G s z z' →
            IsRelatedBelow U F s w w'
  | _, _, .homeo e, a, F, hF, h0, hpos => by
    refine ⟨F ∘ e, isPLMap_comp hF e.isPL, h0, fun v hv ↦ hpos _ ((EquivLike.injective e).ne hv), 1,
      one_pos, fun z z' w w' hz hz' ↦ ⟨∅, .empty, ?_⟩⟩
    rintro s - ⟨L, R, i, c, hL, l, l', r, hi, hc, hl, hl', hr, hr', hll, hmem⟩
    have key {P : ℝ → Prop} {L : Manifold (n + 1)} {i : L → _} (hi : IsPiece i {v | P (F (e v))}) :
        IsPiece (e ∘ i) {w | P (F w)} := ⟨e.isPL.comp hi.isPL,
      (EquivLike.injective e).comp hi.injective, by
        rw [range_comp, hi.range_eq]
        exact image_preimage_eq {w | P (F w)} (EquivLike.surjective e)⟩
    exact ⟨L, R, e ∘ i, e ∘ c, hL, l, l', r, key (P := (· ≤ s)) hi, key (P := (s ≤ ·)) hc,
      S.restricts_comp hz hl, S.restricts_comp hz' hl', S.restricts_comp hz hr,
      S.restricts_comp hz' hr', hll, hmem⟩
  | _, _, .glue g h, a, F, hF, h0, hpos => by
    obtain ⟨G', hG', hG0', hGpos', s₁, hs₁, h₁⟩ :=
      IsLocalRelation.exists_isRelatedBelow h (g.proj a) hF h0 hpos
    obtain ⟨G, hG, hG0, hGpos, s₂, hs₂, h₂⟩ := hU.exists_isRelatedBelow_glue g a hG' hG0' hGpos'
    refine ⟨G, hG, hG0, hGpos, min s₁ s₂, lt_min hs₁ hs₂, ?_⟩
    rintro z z' w w' ⟨y, hwy, hyz⟩ ⟨y', hwy', hyz'⟩
    obtain ⟨T, hT, h⟩ := h₁ y y' w w' hwy hwy'
    obtain ⟨T', hT', h'⟩ := h₂ z z' y y' hyz hyz'
    refine ⟨T ∪ T', hT.union hT', fun s ⟨⟨hs0, hs⟩, hsT⟩ hr ↦ ?_⟩
    exact h s ⟨⟨hs0, hs.trans_le (min_le_left _ _)⟩, fun h ↦ hsT (.inl h)⟩
      (h' s ⟨⟨hs0, hs.trans_le (min_le_right _ _)⟩, fun h ↦ hsT (.inr h)⟩ hr)

end PLBlob
