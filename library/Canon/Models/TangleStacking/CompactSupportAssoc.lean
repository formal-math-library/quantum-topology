import Canon.Models.TangleStacking.AssocLaw
import Canon.Models.TangleStacking.CompactSupportUnitLaw

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The criterion with covers, with compact support: two tangles with the same labelled points
and the same ends, the forward annulus flags of the first covered by flags of the second, are
isotopic through the constant isotopy. -/
theorem isotopic_of_labelledPoints_eq_covCS {T T' : RibbonTangle Lab}
    (h₁ : labelledPointsU T ⊆ labelledPointsU T') (h₂ : labelledPointsU T' ⊆ labelledPointsU T)
    (ha : AnnuliCover T T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    IsotopicCS T T' := by
  have hmem : ∀ (R : RibbonTangle Lab) (x : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I)),
      (R.toFun x, R.label (compOf x)) ∈ labelledPointsU R := fun R x => ⟨x, rfl, rfl⟩
  have hK : range T.toFun = range T'.toFun := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx', -⟩ := h₁ (hmem T x)
      exact ⟨x', hx'⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx', -⟩ := h₂ (hmem T' x)
      exact ⟨x', hx'⟩
  have hl : ∀ x, ∃ x', T'.toFun x' = T.toFun x ∧ T'.label (compOf x') = T.label (compOf x) :=
    fun x => by
      obtain ⟨x', hx', hlx⟩ := h₁ (hmem T x)
      exact ⟨x', hx', hlx⟩
  exact isotopicCS_of_range_eq_of_side hs ht hK (label_sumMap_of_range_eq hK hl)
    (fun _ _ hρ => annulus_reparam_clause_cov ha hρ)

/-- The height reparametrisation of associativity moves `T` through an isotopy with compact
support. -/
theorem isotopicCS_assocMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64) :
    IsotopicCS T (assocMove T hη hη') :=
  isotopicCS_vertMove T _ _ _ _ _ _

/-- **Associativity of stacking, with compact support.** If `T₁₂` stacks `T₁` on `T₂`, `L` stacks
`T₁₂` on `T₃`, `T₂₃` stacks `T₂` on `T₃` and `R` stacks `T₁` on `T₂₃` (with the ends of their
factors), then `L` and `R` are isotopic through an isotopy with compact support. -/
theorem IsStacking.assocCS {T₁ T₂ T₃ T₁₂ T₂₃ L R : RibbonTangle Lab}
    (_hs₁₂ : T₁₂.source = T₁.source) (_ht₁₂ : T₁₂.target = T₂.target)
    (_hs₂₃ : T₂₃.source = T₂.source) (_ht₂₃ : T₂₃.target = T₃.target)
    (hsL : L.source = T₁.source) (htL : L.target = T₃.target)
    (hsR : R.source = T₁.source) (htR : R.target = T₃.target)
    (h₁₂ : T₁.IsStacking T₂ T₁₂) (hL : T₁₂.IsStacking T₃ L) (h₂₃ : T₂.IsStacking T₃ T₂₃)
    (hR : T₁.IsStacking T₂₃ R) : IsotopicCS L R := by
  obtain ⟨ε₁, h1⟩ := exists_straightAt T₁
  obtain ⟨ε₂, h2⟩ := exists_straightAt T₂
  obtain ⟨ε₃, h3⟩ := exists_straightAt T₃
  have e1 := h1.1
  have e2 := h2.1
  have e3 := h3.1
  set ε := min (min ε₁ ε₂) (min ε₃ (1 / 2)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη : 0 < ε / 32 := by positivity
  have hη' : ε / 32 ≤ 1 / 64 := by linarith
  have hT₁ : StraightAt T₁ (32 * (ε / 32)) := h1.mono (by positivity) (by linarith)
  have hT₂ : StraightAt T₂ (32 * (ε / 32)) := h2.mono (by positivity) (by linarith)
  have hT₃ : StraightAt T₃ (32 * (ε / 32)) := h3.mono (by positivity) (by linarith)
  have hXR : IsotopicCS (assocMove L hη hη') R :=
    isotopic_of_labelledPoints_eq_covCS
      (assocMove_subset hη hη' hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR)
      (subset_assocMove hη hη' hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR)
      (annuliCover_assocMove hη hη' hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR)
      (hsL.trans hsR.symm) (htL.trans htR.symm)
  exact (isotopicCS_assocMove L hη hη').trans hXR

end TangleStacking
