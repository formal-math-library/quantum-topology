import Canon.Models.TangleStacking.UnitLawRight
import Canon.Models.TangleStacking.CompactSupportVertical

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The criterion by the same points, with compact support: two tangles with the same ends and
the same points, such that every labelled point of the first is a labelled point of the second and
every forward annulus flag of the first is a concatenation of flags of the second, are isotopic
through the constant isotopy. -/
theorem isotopic_of_range_eqUCS {T T' : RibbonTangle Lab} (hK : range T.toFun = range T'.toFun)
    (hl : ∀ x, ∃ x', T'.toFun x' = T.toFun x ∧ T'.label (compOf x') = T.label (compOf x))
    (ha : AnnuliRefine T T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    IsotopicCS T T' :=
  isotopicCS_of_range_eq_of_side hs ht hK (label_sumMap_of_range_eq hK hl)
    (fun _ _ hρ => annulus_reparam_clause_of_refine ha hρ)

/-- The criterion by labelled points, with compact support: two tangles with the same labelled
points and the same ends, the first refining the second on annuli, are isotopic through the
constant isotopy. -/
theorem isotopic_of_labelledPoints_eqUCS {T T' : RibbonTangle Lab}
    (h₁ : labelledPointsU T ⊆ labelledPointsU T') (h₂ : labelledPointsU T' ⊆ labelledPointsU T)
    (ha : AnnuliRefine T T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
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
  refine isotopic_of_range_eqUCS hK (fun x => ?_) ha hs ht
  obtain ⟨x', hx', hl⟩ := h₁ (hmem T x)
  exact ⟨x', hx', hl⟩

/-- The upper move of `T` is isotopic to `T` through an isotopy with compact support. -/
theorem isotopicCS_upperMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    IsotopicCS T (upperMove T hη hη') :=
  isotopicCS_vertMove T _ _ _ _ _ _

/-- The lower move of `T` is isotopic to `T` through an isotopy with compact support. -/
theorem isotopicCS_lowerMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    IsotopicCS T (lowerMove T hη hη') :=
  isotopicCS_vertMove T _ _ _ _ _ _

/-- **The left unit law, with compact support.** A stacking `S` of a vertical tangle `V` on the
source of `T` (no annuli, bands in the front plane with horizontal position independent of the
height) with `T` is isotopic to `T` through an isotopy with compact support. -/
theorem isStacking_vertical_leftCS (V T S : RibbonTangle Lab) (hV : V.source = T.source)
    (hV' : V.target = T.source) (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (hs : S.source = T.source) (ht : S.target = T.target) (h : V.IsStacking T S) :
    IsotopicCS S T := by
  obtain ⟨ε, hT⟩ := exists_straightAt T
  set η := min ε (1 / 2) / 8 with hηdef
  have hε := hT.1
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 16 := by
    have := min_le_right ε (1 / 2)
    linarith
  have hT' : StraightAt T (8 * η) :=
    hT.mono (by positivity) (by rw [hηdef]; linarith [min_le_left ε (1 / 2)])
  have hXS : IsotopicCS (upperMove T hη (by linarith)) S :=
    isotopic_of_labelledPoints_eqUCS (upperMove_subset_left hη hη' hT' hV hv h)
      (subset_upperMove_left hη hη' hT' hV (hV'.trans hV.symm) ha hv h)
      (annuliRefine_upperMove_left hη hη' hT' h) hs.symm ht.symm
  exact ((isotopicCS_upperMove T hη _).trans hXS).symm

/-- **The right unit law, with compact support.** A stacking `S` of `T` with a vertical tangle
`V` on the target of `T` is isotopic to `T` through an isotopy with compact support. -/
theorem isStacking_vertical_rightCS (T V S : RibbonTangle Lab) (hV : V.source = T.target)
    (hV' : V.target = T.target) (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (hs : S.source = T.source) (ht : S.target = T.target) (h : T.IsStacking V S) :
    IsotopicCS S T := by
  obtain ⟨ε, hT⟩ := exists_straightAt T
  set η := min ε (1 / 2) / 8 with hηdef
  have hε := hT.1
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 16 := by
    have := min_le_right ε (1 / 2)
    linarith
  have hT' : StraightAt T (8 * η) :=
    hT.mono (by positivity) (by rw [hηdef]; linarith [min_le_left ε (1 / 2)])
  have hXS : IsotopicCS (lowerMove T hη (by linarith)) S :=
    isotopic_of_labelledPoints_eqUCS (lowerMove_subset_right hη hη' hT' hV hv h)
      (subset_lowerMove_right hη hη' hT' hV (hV'.trans hV.symm) ha hv h)
      (annuliRefine_lowerMove_right hη hη' hT' h) hs.symm ht.symm
  exact ((isotopicCS_lowerMove T hη _).trans hXS).symm

end TangleStacking
