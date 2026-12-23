import Canon.Models.TangleStacking.CompactSupportImage
import Canon.Models.TangleStacking.JuxtapositionUnit

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The empty tangle is a unit for juxtaposition on the left, with compact support:
`E ⊗ T` is isotopic to `T` through an isotopy with compact support. -/
theorem IsJuxtaposition.isotopicCS_empty_left {E T S : RibbonTangle Lab} (hEb : E.bands = 0)
    (hEa : E.annuli = 0) (hs : S.source = T.source) (ht : S.target = T.target)
    (h : E.IsJuxtaposition T S) : IsotopicCS S T := by
  obtain ⟨f₁, f₂, g, -, hf₂, -, hp₂, -, -, hA⟩ := h
  rw [iUnion_flagsOf_eq_empty hEb hEa, Set.image_empty, Set.empty_union] at hA
  exact (isotopicCS_of_isAssembledFrom_levelMap hf₂ hp₂ hA hs ht).symm

/-- The empty tangle is a unit for juxtaposition on the right, with compact support:
`T ⊗ E` is isotopic to `T` through an isotopy with compact support. -/
theorem IsJuxtaposition.isotopicCS_empty_right {E T S : RibbonTangle Lab} (hEb : E.bands = 0)
    (hEa : E.annuli = 0) (hs : S.source = T.source) (ht : S.target = T.target)
    (h : T.IsJuxtaposition E S) : IsotopicCS S T := by
  obtain ⟨f₁, f₂, g, hf₁, -, hp₁, -, -, -, hA⟩ := h
  rw [iUnion_flagsOf_eq_empty hEb hEa, Set.image_empty, Set.union_empty] at hA
  exact (isotopicCS_of_isAssembledFrom_levelMap hf₁ hp₁ hA hs ht).symm

end TangleStacking
