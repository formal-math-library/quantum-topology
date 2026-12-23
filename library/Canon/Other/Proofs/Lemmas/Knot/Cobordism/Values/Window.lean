import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Independence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowStretches

/-!
# The value of window neighbours is read in the window

Two fine surfaces differing in one window have, before and after the time of the window, the same
values. So where values are unique the two have one value as soon as, between common drawings at
the ends of the time of a common window, their values agree.

## Main definitions

* `LinkCobordism.IsWindowPair`.

## Main results

* `LinkCobordism.WindowStep.exists_isWindowPair`;
* `LinkCobordism.ColumnTheory.eq_of_windowStep`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory

/-- Two surfaces with a common window between times of general position, cut into stretches,
outside which they agree. -/
structure IsWindowPair {L₀ L₁ : Link} (G G' : LinkCobordism L₀ L₁) (centre : ℝ × ℝ)
    (radius a b : ℝ) : Prop where
  /-- The window is of one kind for both. -/
  kind : G.IsIsotopyWindow centre radius a b ∧ G'.IsIsotopyWindow centre radius a b ∨
    G.IsLayeredWindow centre radius a b ∧ G'.IsLayeredWindow centre radius a b ∨
    G.IsFlatWindow centre radius a b ∧ G'.IsFlatWindow centre radius a b
  /-- The first time is of general position. -/
  generic_start : G.IsGenericOver a univ ∧ G'.IsGenericOver a univ
  /-- The last time is of general position. -/
  generic_end : G.IsGenericOver b univ ∧ G'.IsGenericOver b univ
  /-- Off the open disc, and a little beyond its time, the frames are the same, and a
  homeomorphism that rests there carries the one surface to the other. -/
  agree : ∃ a₁ b₁, a < a₁ ∧ b₁ < b ∧
    (∀ p u v, (0 < a ∧ p.2 < a₁ ∨ b < 1 ∧ b₁ < p.2 ∨
        shadowPoint p ∉ openRoundDisc centre radius) →
      (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v)) ∧
    ∃ e : SpaceTime ≃ₜ SpaceTime, e '' G.carrier = G'.carrier ∧
      ∀ p, (0 < a ∧ p.2 < a₁ ∨ b < 1 ∧ b₁ < p.2 ∨
        shadowPoint p ∉ openRoundDisc centre radius) → e p = p
  /-- Its time is cut into stretches as small as desired, the first and the last without events. -/
  exists_stretches : ∃ s t, (G.IsColumn centre radius a s ∧ G'.IsColumn centre radius a s) ∧
    (G.IsColumn centre radius t b ∧ G'.IsColumn centre radius t b) ∧
    ∀ δ > 0, Relation.ReflTransGen
      (fun u v => s ≤ u ∧ u < v ∧ v ≤ t ∧ IsWindowStretch δ G G' centre radius u v) s t

theorem IsWindowPair.isWindow {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {centre : ℝ × ℝ}
    {radius a b : ℝ} (h : IsWindowPair G G' centre radius a b) :
    G.IsWindow centre radius a b ∧ G'.IsWindow centre radius a b := by
  rcases h.kind with k | k | k <;> exact ⟨k.1.toIsWindow, k.2.toIsWindow⟩

/-- Fine neighbours have such a window. -/
theorem WindowStep.exists_isWindowPair {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} (hG : G.IsFine)
    (hG' : G'.IsFine) (h : WindowStep G G') :
    ∃ centre radius a b, IsWindowPair G G' centre radius a b :=
  let ⟨c, r, a, b, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_stretches hG hG'
  ⟨c, r, a, b, h₁, h₂, h₃, h₄, h₅⟩

namespace ColumnTheory

variable {C : Type*} [Category C] {Θ : ColumnTheory C}

variable {X Y : DrawnDiagram} (hΘ : Θ.IsLawful) {G G' : LinkCobordism X.link Y.link}

include hΘ

/-- **Fine neighbours have one value** when, inside the common window between common drawings,
their values agree. -/
theorem eq_of_windowStep (hG : G.IsFine) (hG' : G'.IsFine) (h : WindowStep G G')
    (hE : Θ.HasSmallValues G) (hL : Θ.ColumnsAbsorb G) (hE' : Θ.HasSmallValues G')
    (hL' : Θ.ColumnsAbsorb G')
    (hmid : ∀ centre radius a b, IsWindowPair G G' centre radius a b →
      ∀ U V : DrawnDiagram, G.IsSliceAt a U.link → G'.IsSliceAt a U.link →
        G.IsSliceAt b V.link → G'.IsSliceAt b V.link →
          ∀ ψ ψ', Θ.HasValue G a U b V ψ → Θ.HasValue G' a U b V ψ' → ψ = ψ')
    {φ φ' : Θ.obj X ⟶ Θ.obj Y} (hφ : Θ.HasValue G 0 X 1 Y φ)
    (hφ' : Θ.HasValue G' 0 X 1 Y φ') : φ = φ' := by
  obtain ⟨c, r, a, b, hp⟩ := h.exists_isWindowPair hG hG'
  obtain ⟨hw, -⟩ := hp.isWindow
  have haI := hw.subset (left_mem_Icc.2 hw.lt.le)
  have hbI := hw.subset (right_mem_Icc.2 hw.lt.le)
  obtain ⟨a₁, b₁, ha₁, hb₁, hframe, -⟩ := hp.agree
  -- common drawings at the two times
  obtain ⟨U, hU, hU', hbefore⟩ : ∃ U : DrawnDiagram, G.IsSliceAt a U.link ∧
      G'.IsSliceAt a U.link ∧
        ∀ ψ, Θ.HasValue G 0 X a U ψ → Θ.HasValue G' 0 X a U ψ := by
    rcases haI.1.eq_or_lt with ha | ha
    · subst ha
      refine ⟨X, G.slice_zero, G'.slice_zero, fun ψ hψ => ?_⟩
      rw [hψ.unique hΘ hE hL (HasValueWithin.refl (P := fun _ _ _ _ => True) G.slice_zero)]
      exact .refl G'.slice_zero
    have hlow : ∀ p u v, p.2 ∈ Ioo (-1) (a₁) →
        (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v) :=
      fun p u v hp => hframe p u v (.inl ⟨ha, hp.2⟩)
    have hsub : Icc (0 : ℝ) a ⊆ Ioo (-1) (a₁) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨U, hU⟩ := exists_drawnDiagram (T := G) haI hp.generic_start.1
    refine ⟨U, hU, (isSliceAt_congr (a := a) (b := a) (fun p u v ht => hlow p u v
        (hsub ⟨haI.1.trans ht.1, ht.2⟩)) ⟨le_rfl, le_rfl⟩).1 hU,
      fun ψ hψ => hψ.congr hΘ hlow hsub⟩
  obtain ⟨V, hV, hV', hafter⟩ : ∃ V : DrawnDiagram, G.IsSliceAt b V.link ∧
      G'.IsSliceAt b V.link ∧
        ∀ ψ, Θ.HasValue G b V 1 Y ψ → Θ.HasValue G' b V 1 Y ψ := by
    rcases hbI.2.eq_or_lt with hb | hb
    · subst hb
      refine ⟨Y, G.slice_one, G'.slice_one, fun ψ hψ => ?_⟩
      rw [hψ.unique hΘ hE hL (HasValueWithin.refl (P := fun _ _ _ _ => True) G.slice_one)]
      exact .refl G'.slice_one
    have hhigh : ∀ p u v, p.2 ∈ Ioo b₁ 2 →
        (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v) :=
      fun p u v hp => hframe p u v (.inr (.inl ⟨hb, hp.1⟩))
    have hsub : Icc b (1 : ℝ) ⊆ Ioo b₁ 2 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨V, hV⟩ := exists_drawnDiagram (T := G) hbI hp.generic_end.1
    refine ⟨V, hV, (isSliceAt_congr (a := b) (b := b) (fun p u v ht => hhigh p u v
        (hsub ⟨ht.1, ht.2.trans hbI.2⟩)) ⟨le_rfl, le_rfl⟩).1 hV,
      fun ψ hψ => hψ.congr hΘ hhigh hsub⟩
  -- split both values there
  obtain ⟨φ₁, φr, h₁, hr, rfl⟩ := hφ.exists_split hΘ hE hL haI hU
  obtain ⟨φ₂, φ₃, h₂, h₃, rfl⟩ := hr.exists_split hΘ hE hL ⟨hw.lt.le, hbI.2⟩ hV
  obtain ⟨ψ₁, ψr, k₁, kr, rfl⟩ := hφ'.exists_split hΘ hE' hL' haI hU'
  obtain ⟨ψ₂, ψ₃, k₂, k₃, rfl⟩ := kr.exists_split hΘ hE' hL' ⟨hw.lt.le, hbI.2⟩ hV'
  rw [(hbefore φ₁ h₁).unique hΘ hE' hL' k₁, hmid c r a b hp U V hU hU' hV hV' φ₂ ψ₂ h₂ k₂,
    (hafter φ₃ h₃).unique hΘ hE' hL' k₃]

end ColumnTheory

end Canon.LinkCobordism
