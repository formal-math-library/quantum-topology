import Canon.Models.TangleStacking.InterchangeFamilies

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The level map of the interchange law carries every labelled point of the juxtaposition of the
two stackings to a labelled point of the stacking of the two juxtapositions. -/
theorem interchange_points_forward {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ φ : ℝ × ℝ → ℝ} {gAB gA'B' : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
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
    (hA : A.target = A'.source) (hABt : AB.target = A.target ++ B.target)
    (hA'B's : A'B'.source = A'.source ++ B'.source)
    {η : ℝ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η))
    (hεAB : StraightAt AB (4 * η)) (hεA'B' : StraightAt A'B' (4 * η))
    (eA : ∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
      seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2))
    (eB : ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
      seamBlend f₂ f₂' (A.target.length : ℝ) η ((BB'.toFun y).1, (BB'.toFun y).2.2)) :
    ∀ x, ∃ x', L.toFun x' = levelMap φ (R.toFun x) ∧
      L.label (compOf x') = R.label (compOf x) := by
  have hLG := isAssembledFrom_of_isStacking_juxt hABa hA'B'a hL
  have hsA : flagMap (lowPlace f₁) '' ⋃ c, A.flagsOf c ⊆ ⋃ c, L.flagsOf c :=
    fun q hq => hLG.1 (Or.inl (Or.inl hq))
  have hsB : flagMap (lowPlace f₂) '' ⋃ c, B.flagsOf c ⊆ ⋃ c, L.flagsOf c :=
    fun q hq => hLG.1 (Or.inl (Or.inr hq))
  have hsA' : flagMap (highPlace f₁') '' ⋃ c, A'.flagsOf c ⊆ ⋃ c, L.flagsOf c :=
    fun q hq => hLG.1 (Or.inr (Or.inl hq))
  have hsB' : flagMap (highPlace f₂') '' ⋃ c, B'.flagsOf c ⊆ ⋃ c, L.flagsOf c :=
    fun q hq => hLG.1 (Or.inr (Or.inr hq))
  have hlenA : A'.source.length = A.target.length := by rw [hA]
  have rowHigh := fun h (hh : 1 - 4 * η < h) (h1 : h ≤ 1) =>
    juxt_row_high hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hABa hABt hεA hεB hεAB hη2 hh h1
  have rowLow := fun h (h0 : 0 ≤ h) (hh : h < 4 * η) =>
    juxt_row_low hf₁' hf₂' hp₁' hp₂' hs₁' hs₂' hA'B'a hA'B's hεA' hεB' hεA'B' hη2 h0 hh
  intro z
  rcases labelled_point_cases hRa z with ⟨X, hX, hlX⟩ | ⟨Y, hY, hlY⟩
  · have hmove : levelMap φ (R.toFun z) = (seamBlend f₁ f₁' 0 η ((AA'.toFun X).1,
        (AA'.toFun X).2.2), (AA'.toFun X).2.1, (AA'.toFun X).2.2) := by
      rw [hX]
      simp only [levelMap]
      rw [eA X]
    rcases labelled_point_cases hAA' X with ⟨W, hW, hlW⟩ | ⟨W, hW, hlW⟩
    · obtain ⟨z', hz', hl'⟩ := lower_family_point (nOff := 0) (f' := f₁') hη hη2 hf₁ hsA hεA
        (fun h hh h1 k => by
          obtain ⟨a, b, c⟩ := (rowHigh h hh h1).1 k
          simp only [zero_add]
          exact ⟨a, b, c⟩) W
      refine ⟨z', ?_, ?_⟩
      · rw [hz', hmove, hW]
        simp only [Nat.cast_zero]
      · rw [hl', hlX, hlW]
    · obtain ⟨z', hz', hl'⟩ := upper_family_point (nOff := 0) (f := f₁) hη hη2 hf₁' hsA' hεA'
        (fun h h0 hh k => by
          obtain ⟨a, b, c⟩ := (rowLow h h0 hh).1 k
          simp only [zero_add]
          exact ⟨a, b, c⟩) W
      refine ⟨z', ?_, ?_⟩
      · rw [hz', hmove, hW]
        simp only [Nat.cast_zero]
      · rw [hl', hlX, hlW]
  · have hmove : levelMap φ (R.toFun z) = (seamBlend f₂ f₂' (A.target.length : ℝ) η
        ((BB'.toFun Y).1, (BB'.toFun Y).2.2), (BB'.toFun Y).2.1, (BB'.toFun Y).2.2) := by
      rw [hY]
      simp only [levelMap]
      rw [eB Y]
    rcases labelled_point_cases hBB' Y with ⟨W, hW, hlW⟩ | ⟨W, hW, hlW⟩
    · obtain ⟨z', hz', hl'⟩ := lower_family_point (nOff := A.target.length) (f' := f₂') hη hη2
        hf₂ hsB hεB (fun h hh h1 k => (rowHigh h hh h1).2 k) W
      refine ⟨z', ?_, ?_⟩
      · rw [hz', hmove, hW]
      · rw [hl', hlY, hlW]
    · obtain ⟨z', hz', hl'⟩ := upper_family_point (nOff := A.target.length) (f := f₂) hη hη2
        hf₂' hsB' hεB' (fun h h0 hh k => by
          have := (rowLow h h0 hh).2 k
          rw [hlenA] at this
          exact this) W
      refine ⟨z', ?_, ?_⟩
      · rw [hz', hmove, hW]
      · rw [hl', hlY, hlW]

end TangleStacking
