import Canon.Models.TangleStacking.InterchangeBackward

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- One smooth level map with positive horizontal slope carries the labelled points of the
juxtaposition of the two stackings onto those of the stacking of the two juxtapositions. -/
theorem exists_interchange_points {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    (hA : A.target = A'.source) (hABt : AB.target = A.target ++ B.target)
    (hA'B's : A'B'.source = A'.source ++ B'.source)
    (hAB : A.IsJuxtaposition B AB) (hA'B' : A'.IsJuxtaposition B' A'B')
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hR : AA'.IsJuxtaposition BB' R) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ p, 0 < fderiv ℝ φ p (1, 0)) ∧
      (∀ x, ∃ x', L.toFun x' = levelMap φ (R.toFun x) ∧
        L.label (compOf x') = R.label (compOf x)) ∧
      ∀ x', ∃ x, L.toFun x' = levelMap φ (R.toFun x) := by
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
  exact ⟨φ, hφ, hφp,
    interchange_points_forward hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hs₁ hs₂ hs₁' hs₂' hABa
      hA'B'a hL hAA' hBB' hRa hA hABt hA'B's hη hη2 hεA hεA' hεB hεB' hεAB hεA'B' eA eB,
    interchange_points_backward hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hs₁ hs₂ hs₁' hs₂' hABa
      hA'B'a hL hAA' hBB' hRa hA hABt hA'B's hη hη2 hεA hεA' hεB hεB' hεAB hεA'B' eA eB⟩

end TangleStacking
