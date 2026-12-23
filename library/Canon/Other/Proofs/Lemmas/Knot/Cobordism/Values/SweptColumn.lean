import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep

/-!
# What a step sweeps out stays one elementary column

The surface swept out by one step of a movie has during its interval one elementary column, and so
has every surface near it. In particular no such surface has there two critical points.

## Main results

* `LinkHomology.MovieStep.IsSweptOut.exists_stable_elementaryColumn`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology

open LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'}

/-- A step sweeps out an elementary column, up to small shifts. -/
theorem MovieStep.IsSweptOut.exists_stable_elementaryColumn {step : MovieStep D D'}
    (h : step.IsSweptOut T a b V V') (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hL' : T.IsSliceAt b L') :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
        ∃ c r d, S.IsElementaryColumn c r a b d := by
  have hisotopy : ∀ {c r}, T.IsColumn c r a b → T.IsIsotopyWindow c r a b →
      ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
        S.carrier = (fun q => q + w q) '' T.carrier →
          ∃ c r d, S.IsElementaryColumn c r a b d := fun {c r} hcol hwin => by
    obtain ⟨ε₁, hε₁, hwin'⟩ := hwin.exists_stable
    obtain ⟨ε₂, hε₂, hcol'⟩ := hcol.exists_stable
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw S hS => ⟨c, r, 0,
      { toIsColumn := hcol' w (hw.mono (min_le_right _ _)) S hS
        kind := .inl ⟨rfl, hwin' w (hw.mono (min_le_left _ _)) S hS a b hcol.subset
          (by simpa using hε₁.le) (by simpa using hε₁.le) id id⟩ }⟩⟩
  have hmorse : ∀ {c r} {d : ℤ}, (∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsElementaryColumn c r a b d) →
      ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
        S.carrier = (fun q => q + w q) '' T.carrier →
          ∃ c r d, S.IsElementaryColumn c r a b d := fun {c r d} ⟨ε, hε, h⟩ =>
    ⟨ε, hε, fun w hw S hS => ⟨c, r, d, h w hw S hS⟩⟩
  cases step with
  | relabel M =>
    obtain ⟨c, r, hcol, hout⟩ :=
      IsPlanarIsotopyPiece.exists_column (h := h) hab hsub
    obtain ⟨ε₁, hε₁, hcol'⟩ := hcol.exists_stable
    obtain ⟨ε₂, hε₂, hmiss⟩ :=
      exists_stable_missed (T := T) (a := a) (b := b) fun p hp _ => hout p hp
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw S hS => ⟨c, r, 0, isElementaryColumn_of_missed
      (hcol' w (hw.mono (min_le_left _ _)) S hS)
      (hmiss w (hw.mono (min_le_right _ _)) S hS)⟩⟩
  | move m =>
    obtain ⟨c, r₀, hloc, hm⟩ := h
    have hr₀ : r₀ ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hm.nonempty
      have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
      nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]
    obtain ⟨r, γ, -, hcol, hwin, -⟩ := hloc.exists_stepColumn hr₀ hL' V V' fun ρ hρ =>
      hloc.exists_isotopyWindow_of_move hab hsub hL' hm hρ
    exact hisotopy hcol hwin
  | unmove m =>
    obtain ⟨c, r₀, hloc, hm⟩ := h
    have hr₀ : r₀ ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hm.nonempty
      have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
      nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]
    obtain ⟨r, γ, -, hcol, hwin, -⟩ := hloc.exists_stepColumn hr₀ hL' V V' fun ρ hρ =>
      hloc.exists_isotopyWindow_of_unmove hab hsub hL' hm hρ
    exact hisotopy hcol hwin
  | birth =>
    obtain ⟨c, r, hcol, -, hwin, hext, -⟩ := h.2.exists_morseColumn hab hsub
    exact hmorse (hwin.exists_stable_column hcol (d := 1)
      fun p hp hpc => .inl ⟨rfl, hext p hp hpc⟩)
  | death =>
    obtain ⟨c, r, hcol, -, hwin, hext, -⟩ := h.2.exists_morseColumn hab hsub
    exact hmorse (hwin.exists_stable_column hcol (d := 1)
      fun p hp hpc => .inl ⟨rfl, hext p hp hpc⟩)
  | saddle _ band =>
    obtain ⟨c, r₀, r, -, hcol, -, hwin, hext, -⟩ := IsSaddlePiece.exists_morseColumn hab hsub h
    exact hmorse (hwin.exists_stable_column hcol (d := -1)
      fun p hp hpc => .inr ⟨rfl, hext p hp hpc⟩)

end Canon.LinkHomology

end
