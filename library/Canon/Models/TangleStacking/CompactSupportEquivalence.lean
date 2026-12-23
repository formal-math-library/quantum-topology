import Canon.Models.TangleStacking.CompactSupportStacking

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Isotopy with compact support is reflexive: the constant isotopy, with empty support. -/
theorem isotopic_reflCS (T : RibbonTangle Lab) : IsotopicCS T T :=
  isotopicCS_refl T

/-- Isotopy with compact support is symmetric: the reversed isotopy has the same support. -/
theorem isotopic_symmCS {T T' : RibbonTangle Lab} (h : IsotopicCS T T') : IsotopicCS T' T :=
  h.symm

/-- Isotopy with compact support is transitive: the composite isotopy is the identity outside
the union of the two supports. -/
theorem isotopic_transCS {T T' T'' : RibbonTangle Lab} (h : IsotopicCS T T')
    (h' : IsotopicCS T' T'') : IsotopicCS T T'' :=
  h.trans h'

/-- Isotopy with compact support is an equivalence relation on ribbon tangles. -/
theorem isotopic_equivalenceCS : Equivalence (@IsotopicCS Lab) :=
  ⟨isotopic_reflCS, isotopic_symmCS, isotopic_transCS⟩

/-- Stacking is unique up to isotopy with compact support: two stackings of `T₁` and `T₂` with
the same ends are isotopic through the constant isotopy, whose support is empty. -/
theorem isotopic_of_isStackingCS {T₁ T₂ T T' : RibbonTangle Lab} (h : T₁.IsStacking T₂ T)
    (h' : T₁.IsStacking T₂ T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    IsotopicCS T T' :=
  isotopicCS_of_isStacking h h' hs ht

end TangleStacking
