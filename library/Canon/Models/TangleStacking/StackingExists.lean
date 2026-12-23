import Canon.Models.TangleStacking.StackingFlagSplit

open Set

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Stacking exists: `T₂` can be placed above `T₁` whenever the top of `T₁` is the bottom of
`T₂`. -/
theorem exists_isStacking (T₁ T₂ : RibbonTangle Lab) (h : T₁.target = T₂.source) :
    ∃ T : RibbonTangle Lab, T.source = T₁.source ∧ T.target = T₂.target ∧ T₁.IsStacking T₂ T := by
  refine ⟨stackTangle T₁ T₂ h, rfl, rfl, union_subset ?_ ?_, fun q hq => flag_split hq⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    exact lower_flag_mem hc
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    exact upper_flag_mem hc

end TangleStacking
