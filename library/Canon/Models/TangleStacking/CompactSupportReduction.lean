import Canon.Models.TangleStacking.CompactSupportRelation

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Juxtaposition respecting isotopy with compact support (every placing, both sides) gives the
uniqueness of juxtaposition up to isotopy: apply it to the constant isotopies. -/
theorem isotopic_of_isJuxtaposition_of_respects
    (hresp : ∀ {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}, IsotopicCS T₁ T₁' →
      IsotopicCS T₂ T₂' → T.source = T₁.source ++ T₂.source →
      T.target = T₁.target ++ T₂.target → T'.source = T₁'.source ++ T₂'.source →
      T'.target = T₁'.target ++ T₂'.target → T₁.IsJuxtaposition T₂ T →
      T₁'.IsJuxtaposition T₂' T' → T.Isotopic T')
    {T₁ T₂ T T' : RibbonTangle Lab}
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁.source ++ T₂.source) (ht' : T'.target = T₁.target ++ T₂.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁.IsJuxtaposition T₂ T') : T.Isotopic T' :=
  hresp (isotopicCS_refl T₁) (isotopicCS_refl T₂) hs ht hs' ht' h h'

/-- The uniqueness of juxtaposition up to isotopy, and the statement that a juxtaposition of
`T₁`, `T₂` is isotopic to some juxtaposition of `T₁'`, `T₂'` when `T₁ ~ T₁'`, `T₂ ~ T₂'` with
compact support, give juxtaposition respecting isotopy with compact support. -/
theorem isJuxtaposition_isotopic_of_isotopicCS_of
    (huniq : ∀ {T₁ T₂ T T' : RibbonTangle Lab}, T.source = T₁.source ++ T₂.source →
      T.target = T₁.target ++ T₂.target → T'.source = T₁.source ++ T₂.source →
      T'.target = T₁.target ++ T₂.target → T₁.IsJuxtaposition T₂ T →
      T₁.IsJuxtaposition T₂ T' → T.Isotopic T')
    (hsome : ∀ {T₁ T₁' T₂ T₂' T : RibbonTangle Lab}, IsotopicCS T₁ T₁' → IsotopicCS T₂ T₂' →
      T.source = T₁.source ++ T₂.source → T.target = T₁.target ++ T₂.target →
      T₁.IsJuxtaposition T₂ T → ∃ T'' : RibbonTangle Lab,
        T''.source = T₁'.source ++ T₂'.source ∧ T''.target = T₁'.target ++ T₂'.target ∧
        T₁'.IsJuxtaposition T₂' T'' ∧ T.Isotopic T'')
    {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : IsotopicCS T₁ T₁') (h₂ : IsotopicCS T₂ T₂')
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁'.source ++ T₂'.source) (ht' : T'.target = T₁'.target ++ T₂'.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁'.IsJuxtaposition T₂' T') : T.Isotopic T' := by
  obtain ⟨T'', hs'', ht'', hj'', hiso⟩ := hsome h₁ h₂ hs ht h
  exact isotopic_trans hiso (huniq hs'' ht'' hs' ht' hj'' h')

end TangleStacking
