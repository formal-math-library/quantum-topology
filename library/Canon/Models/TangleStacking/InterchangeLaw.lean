import Canon.Models.TangleStacking.InterchangeMap
import Canon.Models.TangleStacking.InterchangeSideOff

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The annulus reparametrisations induced by the level map of the interchange law, for annuli
that meet the middle zone, satisfy the annulus clause. -/
theorem interchange_annulus_clause_seam {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ φ : ℝ × ℝ → ℝ} {gAB gA'B' : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁) (hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
    (hP₁ : ∀ p, 0 < fderiv ℝ F₁ p (1, 0)) (hP₂ : ∀ p, 0 < fderiv ℝ F₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < gAB (A.toFun x).2.2)
    (hs₂ : ∀ x, gAB (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hs₁' : ∀ x, f₁' ((A'.toFun x).1, (A'.toFun x).2.2) < gA'B' (A'.toFun x).2.2)
    (hs₂' : ∀ x, gA'B' (B'.toFun x).2.2 < f₂' ((B'.toFun x).1, (B'.toFun x).2.2))
    (hABa : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hA'B'a : A'B'.IsAssembledFrom ((flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A'.flagsOf c) ∪ (flagMap (fun p => (f₂' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B'.flagsOf c)))
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hRa : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c)))
    (hA : A.target = A'.source) (hB : B.target = B'.source)
    (hABt : AB.target = A.target ++ B.target) (hA'B's : A'B'.source = A'.source ++ B'.source)
    {η : ℝ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η))
    (hεAB : StraightAt AB (4 * η)) (hεA'B' : StraightAt A'B' (4 * η))
    (eA : ∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
      seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2))
    (eB : ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
      seamBlend f₂ f₂' (A.target.length : ℝ) η ((BB'.toFun y).1, (BB'.toFun y).2.2)) :
    ∀ (j : Fin R.annuli) (j' : Fin L.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q))) →
      (∃ q, 1 / 2 - 2 * η ≤ (R.toFun (.inr (j, q))).2.2 ∧
        (R.toFun (.inr (j, q))).2.2 ≤ 1 / 2 + 2 * η) →
        AnnulusClause ρ := by
  intro j j' ρ hρ _
  exact annulusClause_of_sideLoopForward
    (interchange_sideLoopForward hf₁ hf₂ hf₁' hf₂' hF₁ hF₂ hp₁ hp₂ hp₁' hp₂' hP₁ hP₂ hs₁ hs₂
      hs₁' hs₂' hABa hA'B'a hL hAA' hBB' hRa hA hB hABt hA'B's hη hη2 hεA hεA' hεB hεB' hεAB
      hεA'B' eA eB j j' ρ hρ)
    (interchange_side_rise_of_off hf₁ hf₂ hf₁' hf₂' hF₁ hF₂ hp₁ hp₂ hp₁' hp₂' hP₁ hP₂ hs₁ hs₂
      hs₁' hs₂' hABa hA'B'a hL hAA' hBB' hRa hA hB hABt hA'B's hη hη2 hεA hεA' hεB hεB' hεAB
      hεA'B' eA eB j j' ρ hρ
      (interchange_side_off_seam hF₁ hF₂ hP₁ hP₂ hAA' hBB' hRa hA hB hη2 hεA hεA' hεB hεB' j))

/-- The interchange law: a stacking of two juxtapositions is isotopic to the juxtaposition of the
two stackings. -/
theorem isStacking_isJuxtaposition_interchange
    {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    (hA : A.target = A'.source) (hB : B.target = B'.source)
    (hABs : AB.source = A.source ++ B.source) (hABt : AB.target = A.target ++ B.target)
    (hA'B's : A'B'.source = A'.source ++ B'.source)
    (hA'B't : A'B'.target = A'.target ++ B'.target)
    (hLs : L.source = AB.source) (hLt : L.target = A'B'.target)
    (hAA's : AA'.source = A.source) (hAA't : AA'.target = A'.target)
    (hBB's : BB'.source = B.source) (hBB't : BB'.target = B'.target)
    (hRs : R.source = AA'.source ++ BB'.source) (hRt : R.target = AA'.target ++ BB'.target)
    (hAB : A.IsJuxtaposition B AB) (hA'B' : A'.IsJuxtaposition B' A'B')
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hR : AA'.IsJuxtaposition BB' R) : L.Isotopic R := by
  obtain ⟨f₁, f₂, gAB, hf₁, hf₂, hp₁, hp₂, hs₁, hs₂, hABa⟩ := hAB
  obtain ⟨f₁', f₂', gA'B', hf₁', hf₂', hp₁', hp₂', hs₁', hs₂', hA'B'a⟩ := hA'B'
  obtain ⟨F₁, F₂, gR, hF₁, hF₂, hP₁, hP₂, hsR₁, hsR₂, hRa⟩ := hR
  obtain ⟨εA, hSA⟩ := exists_straightAt A
  obtain ⟨εB, hSB⟩ := exists_straightAt B
  obtain ⟨εA', hSA'⟩ := exists_straightAt A'
  obtain ⟨εB', hSB'⟩ := exists_straightAt B'
  obtain ⟨εAB, hSAB⟩ := exists_straightAt AB
  obtain ⟨εA'B', hSA'B'⟩ := exists_straightAt A'B'
  set ε := min (min (min εA εB) (min εA' εB')) (min (min εAB εA'B') (1 / 2)) with hε
  have hε0 : 0 < ε := lt_min (lt_min (lt_min hSA.1 hSB.1) (lt_min hSA'.1 hSB'.1))
    (lt_min (lt_min hSAB.1 hSA'B'.1) (by norm_num))
  set η := ε / 8 with hηdef
  have hη : 0 < η := by positivity
  have h4 : 4 * η ≤ ε := by rw [hηdef]; linarith
  have h4p : 0 < 4 * η := by positivity
  have hη2 : 4 * η ≤ 1 / 2 :=
    h4.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεA : StraightAt A (4 * η) := hSA.mono h4p
    (h4.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hεB : StraightAt B (4 * η) := hSB.mono h4p
    (h4.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hεA' : StraightAt A' (4 * η) := hSA'.mono h4p
    (h4.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεB' : StraightAt B' (4 * η) := hSB'.mono h4p
    (h4.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hεAB : StraightAt AB (4 * η) := hSAB.mono h4p
    (h4.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hεA'B' : StraightAt A'B' (4 * η) := hSA'B'.mono h4p
    (h4.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨φ, hφ, hφp, eA, eB⟩ := exists_interchange_glue hf₁ hf₂ hf₁' hf₂' hF₁ hF₂ hp₁ hp₂ hp₁'
    hp₂' hP₁ hP₂ hs₁ hs₂ hs₁' hs₂' hsR₁ hsR₂ hAA' hBB' hA hη hη2 hεA hεA' hεB hεB'
  have hpt := interchange_points_forward hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hs₁ hs₂ hs₁' hs₂'
    hABa hA'B'a hL hAA' hBB' hRa hA hABt hA'B's hη hη2 hεA hεA' hεB hεB' hεAB hεA'B' eA eB
  have hpt' := interchange_points_backward hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hs₁ hs₂ hs₁' hs₂'
    hABa hA'B'a hL hAA' hBB' hRa hA hABt hA'B's hη hη2 hεA hεA' hεB hεB' hεAB hεA'B' eA eB
  have hseam := interchange_annulus_clause_seam hf₁ hf₂ hf₁' hf₂' hF₁ hF₂ hp₁ hp₂ hp₁' hp₂' hP₁
    hP₂ hs₁ hs₂ hs₁' hs₂' hABa hA'B'a hL hAA' hBB' hRa hA hB hABt hA'B's hη hη2 hεA hεA' hεB
    hεB' hεAB hεA'B' eA eB
  have hcl : ∀ (j : Fin R.annuli) (j' : Fin L.annuli) (ρ : Circle × I ≃ₜ Circle × I),
      (∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q))) →
        AnnulusClause ρ := fun j j' ρ hρ => by
    by_cases hout : ∀ q, (R.toFun (.inr (j, q))).2.2 < 1 / 2 - 2 * η ∨
        1 / 2 + 2 * η < (R.toFun (.inr (j, q))).2.2
    · exact interchange_annulus_clause_outside hη hABa hA'B'a hL hAA' hBB' hRa eA eB j j' ρ hρ hout
    · push Not at hout
      exact hseam j j' ρ hρ hout
  refine isotopic_symm (isotopic_of_levelMap_points_clause hφ hφp hpt hpt' hcl ?_ ?_)
  · rw [hLs, hRs, hABs, hAA's, hBB's]
  · rw [hLt, hRt, hA'B't, hAA't, hBB't]

end TangleStacking
