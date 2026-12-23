import Canon.Models.TangleStacking.CompactSupportRelation
import Canon.Models.TangleStacking.StackingUnique

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Two tangles with the same ends assembled from the same flags are isotopic through the
constant isotopy, whose support is empty. -/
theorem isotopicCS_of_isAssembledFrom {T T' : RibbonTangle Lab}
    {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F)
    (hs : T.source = T'.source) (ht : T.target = T'.target) : IsotopicCS T T' := by
  set hK := range_eq_of_isAssembledFrom h h'
  have hρb : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin T.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' _) (hi T' _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa ha using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, label_sumMap h h', fun b p => (hb b p).symm ▸ rfl,
    fun j q => (ha j q).symm ▸ rfl, fun j => annulus_reparam_clause h h' (ha j),
    ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩⟩

/-- Stacking is unique up to isotopy with compact support: two stackings of `T₁` and `T₂` with
the same ends are isotopic through the constant isotopy. -/
theorem isotopicCS_of_isStacking {T₁ T₂ T T' : RibbonTangle Lab} (h : T₁.IsStacking T₂ T)
    (h' : T₁.IsStacking T₂ T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    IsotopicCS T T' :=
  isotopicCS_of_isAssembledFrom h h' hs ht

end TangleStacking
