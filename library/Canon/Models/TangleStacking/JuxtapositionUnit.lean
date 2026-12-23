import Canon.Models.TangleStacking.HorizontalMove

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A tangle without bands and annuli has no flags. -/
theorem iUnion_flagsOf_eq_empty {E : RibbonTangle Lab} (hEb : E.bands = 0) (hEa : E.annuli = 0) :
    (⋃ c, E.flagsOf c) = ∅ := by
  ext q
  simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  rintro (b | j)
  · exact Fin.elim0 (hEb ▸ b)
  · exact Fin.elim0 (hEa ▸ j)

/-- The empty tangle is a unit for juxtaposition on the left: `E ⊗ T` is isotopic to `T`. -/
theorem IsJuxtaposition.isotopic_empty_left {E T S : RibbonTangle Lab} (hEb : E.bands = 0)
    (hEa : E.annuli = 0) (_hEs : E.source = []) (_hEt : E.target = []) (hs : S.source = T.source)
    (ht : S.target = T.target) (h : E.IsJuxtaposition T S) : S.Isotopic T := by
  obtain ⟨f₁, f₂, g, -, hf₂, -, hp₂, -, -, hA⟩ := h
  rw [iUnion_flagsOf_eq_empty hEb hEa, Set.image_empty, Set.empty_union] at hA
  exact isotopic_symm (isotopic_of_isAssembledFrom_levelMap hf₂ hp₂ hA hs ht)

/-- The empty tangle is a unit for juxtaposition on the right: `T ⊗ E` is isotopic to `T`. -/
theorem IsJuxtaposition.isotopic_empty_right {E T S : RibbonTangle Lab} (hEb : E.bands = 0)
    (hEa : E.annuli = 0) (_hEs : E.source = []) (_hEt : E.target = []) (hs : S.source = T.source)
    (ht : S.target = T.target) (h : T.IsJuxtaposition E S) : S.Isotopic T := by
  obtain ⟨f₁, f₂, g, hf₁, -, hp₁, -, -, -, hA⟩ := h
  rw [iUnion_flagsOf_eq_empty hEb hEa, Set.image_empty, Set.union_empty] at hA
  exact isotopic_symm (isotopic_of_isAssembledFrom_levelMap hf₁ hp₁ hA hs ht)

end TangleStacking
