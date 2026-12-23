/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.ForkShort
import Canon.Lemmas.NormalSurfaces.Confluence.TurnPairs

/-!
# Two reductions of a state without bigons

Two reductions of a spherical state without bigons are linked below its weight, unless the turns
of the state all lie on one curve with no two of them adjacent; then that curve is the only one
that meets an edge twice, and none does so three times.

* `NormalSurfaces.State.linkedBelow_or_crossesTwice`: the fork at a state without bigons.
-/

open StateCircles Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q A B : State g N}

/-- A crossing of a curve seen in the face of another crossing of it on that edge. -/
private theorem exists_seen_inFace {φ ψ : Q.Crossing} {p q} (hφ : φ.OnEdge p q)
    (hψ : ψ.OnEdge p q) (hc : circleSetoid Q.endPerm Q.sidePerm φ ψ) :
    ∃ χ : Q.Crossing, χ.tetrahedron = φ.tetrahedron ∧ χ.face = φ.face ∧ χ.OnEdge p q ∧
      χ.switchIndex p q = ψ.switchIndex p q ∧ circleSetoid Q.endPerm Q.sidePerm φ χ :=
  let ⟨χ, ht, hf, hχ, hi, hc'⟩ := hψ.exists_inFace hφ.face_ne.1 hφ.face_ne.2
  ⟨χ, ht.trans (conn_of_sameCurve hc).1, hf, hχ, hi, Setoid.trans' _ hc hc'⟩

/-- Two turns next to each other on an edge give linked steps of the two sides. -/
theorem switchIndex_ne_of_isTurn [Finite τ] (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    (hn : ∀ A, ¬ BigonFill Q A)
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hflip : ∀ {y z a b : State g N}, Flip y z → BigonFill y a → BigonFill z b →
      LinkedBelow y.weight a b)
    (hmixed : ∀ {E F}, Q.ShortFill E → Q.dual.ShortFill F.dual → ¬ LinkedBelow Q.weight E F)
    {φ ψ χ : Q.Crossing} (hφψ : Q.IsTurn φ ψ) (hψχ : Q.IsTurn ψ χ) {p q}
    (hφ : φ.OnEdge p q) (hψ : ψ.OnEdge p q) (hχ : χ.OnEdge p q)
    (hi : ψ.switchIndex p q = φ.switchIndex p q + 1) :
    χ.switchIndex p q ≠ ψ.switchIndex p q + 1 := by
  intro hi'
  obtain ⟨ψ', ht₁, hf₁, hψ', hj₁, hc₁⟩ := exists_seen_inFace hφ hψ hφψ.1
  obtain ⟨χ', ht₂, hf₂, hχ', hj₂, hc₂⟩ := exists_seen_inFace hφ hχ (Setoid.trans' _ hφψ.1 hψχ.1)
  have hc₁₂ := Setoid.trans' _ (Setoid.symm' _ hc₁) hc₂
  have e₁ : ψ'.switchIndex p q = φ.switchIndex p q + 1 := hj₁.trans hi
  have e₂ : χ'.switchIndex p q = ψ'.switchIndex p q + 1 := by omega
  obtain ⟨hw₁, hk₁⟩ := exists_isGapPair_of_succ hφ hψ' ht₁ hf₁ e₁ hc₁
  obtain ⟨hw₂, hk₂⟩ := exists_isGapPair_of_succ hψ' hχ' (ht₂.trans ht₁.symm)
    (hf₂.trans hf₁.symm) e₂ hc₁₂
  have halt := near_lt_far_of_succ hψ' hχ' (ht₂.trans ht₁.symm) (hf₂.trans hf₁.symm) e₂
  have hd₁ := hψ'.step
  have hd₂ := hχ'.step
  have hcommon : ∀ {E F}, Q.IsGapPair φ ψ' E → Q.IsGapPair ψ' χ' F →
      LinkedBelow Q.weight E F := fun hE hF =>
    hE.symm.linkedBelow_of_common hrev hQ hn hone hflip (Setoid.symm' _ hc₁) hF hc₁₂
  by_cases hd : ψ'.far.1 q < ψ'.near.1 q
  · obtain ⟨E, hE, hE'⟩ := hw₁ hd
    obtain ⟨F, hF, hF'⟩ := hk₂ (by omega)
    exact hmixed hE' hF' (hcommon hE hF)
  · obtain ⟨E, hE, hE'⟩ := hk₁ (by omega)
    by_cases hd' : χ'.far.1 q < χ'.near.1 q
    · obtain ⟨F, hF, hF'⟩ := hw₂ hd'
      exact hmixed hF' hE' (EqvGen.symm _ _ (hcommon hE hF))
    · -- the colours alternate
      have := near_lt_far_of_succ (Q := Q.dual) (φ := Q.crossingDualEquiv ψ')
        (ψ := Q.crossingDualEquiv χ') (onEdge_crossingDualEquiv_iff.2 hψ')
        (onEdge_crossingDualEquiv_iff.2 hχ') (ht₂.trans ht₁.symm) (hf₂.trans hf₁.symm)
        (by rw [switchIndex_crossingDualEquiv, switchIndex_crossingDualEquiv, e₂])
        (show χ'.near.1 q < χ'.far.1 q by omega)
      exact hd this

/-- **Two reductions of a state without bigons** are linked below its weight, or the state has
the curves of one octagon among triangles and squares. -/
theorem linkedBelow_or_crossesTwice [Finite τ] (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    (hn : ∀ A, ¬ BigonFill Q A)
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hflip : ∀ {y z a b : State g N}, Flip y z → BigonFill y a → BigonFill z b →
      LinkedBelow y.weight a b)
    (htube : (∀ A, ¬ Q.Step A) → ∀ A B, Reduction Q A → Reduction Q B →
      LinkedBelow Q.weight A B)
    (ha : Reduction Q A) (hb : Reduction Q B) :
    LinkedBelow Q.weight A B ∨ (Q.HasNoReturn ∧ Q.HasNoTriple ∧
      (∃ φ ψ, Q.CrossesTwice φ ψ) ∧ ∀ φ ψ φ' ψ', Q.CrossesTwice φ ψ → Q.CrossesTwice φ' ψ' →
        circleSetoid Q.endPerm Q.sidePerm φ φ') := by
  by_cases hstep : ∀ A, ¬ Q.Step A
  · exact .inl (htube hstep A B ha hb)
  push Not at hstep
  obtain ⟨C₀, hC₀⟩ := hstep
  -- every reduction is linked with a step
  have hto : ∀ {A}, Reduction Q A → ∃ C, Q.Step C ∧ LinkedBelow Q.weight A C := by
    intro A hA
    obtain ⟨φ, ψ, hφψ, hj⟩ := hA.exists_isGapPair hn
    by_cases hs : circleSetoid Q.endPerm Q.sidePerm φ ψ
    · exact ⟨A, hφψ.step hs, EqvGen.refl _⟩
    obtain ⟨χ, ω, hχω, hturn⟩ := hC₀.exists_isGapPair
    exact ⟨C₀, hC₀, hφψ.linkedBelow_of_short hrev hQ hn hone hflip hj hχω hturn.1 (.inl hs)⟩
  by_cases hall : ∀ C D, Q.Step C → Q.Step D → LinkedBelow Q.weight C D
  · obtain ⟨C, hC, hAC⟩ := hto ha
    obtain ⟨D, hD, hBD⟩ := hto hb
    exact .inl (EqvGen.trans _ _ _ hAC (EqvGen.trans _ _ _ (hall C D hC hD) (EqvGen.symm _ _ hBD)))
  right
  push Not at hall
  obtain ⟨C, D, hC, hD, hCD⟩ := hall
  obtain ⟨φ₀, ψ₀, h₀, hturn₀⟩ := hC.exists_isGapPair
  obtain ⟨φ₁, ψ₁, h₁, hturn₁⟩ := hD.exists_isGapPair
  have hoff : ∀ {E φ ψ χ ω} {F : State g N}, Q.IsGapPair φ ψ E → Q.IsTurn φ ψ →
      Q.IsGapPair χ ω F → Q.IsTurn χ ω → ¬ circleSetoid Q.endPerm Q.sidePerm φ χ →
      LinkedBelow Q.weight E F :=
    fun hE htE hF htF hne =>
      hE.linkedBelow_of_short hrev hQ hn hone hflip (.inl htE.1) hF htF.1 (.inr hne)
  have h₀₁ : circleSetoid Q.endPerm Q.sidePerm φ₀ φ₁ :=
    by_contra fun e => hCD (hoff h₀ hturn₀ h₁ hturn₁ e)
  have hone' : ∀ φ ψ, Q.IsTurn φ ψ → circleSetoid Q.endPerm Q.sidePerm φ₀ φ := by
    rintro φ ψ ⟨hc, p, q, hφ, hψ, hi⟩
    obtain ⟨χ, ht, hf, hχ, hi', hc'⟩ := exists_seen_inFace hφ hψ hc
    obtain ⟨E, hE⟩ : ∃ E, Q.IsGapPair φ χ E := by
      obtain ⟨hw, hk⟩ := exists_isGapPair_of_succ hφ hχ ht hf (hi'.trans hi) hc'
      rcases hχ.step with e | e
      · exact (hw (by omega)).imp fun _ h => h.1
      · exact (hk (by omega)).imp fun _ h => h.1
    have hturn : Q.IsTurn φ χ := ⟨hc', p, q, hφ, hχ, hi'.trans hi⟩
    by_contra e
    refine hCD (EqvGen.trans _ _ _ (hoff h₀ hturn₀ hE hturn e) (hoff hE hturn h₁ hturn₁ ?_))
    exact fun e' => e (Setoid.trans' _ h₀₁ (Setoid.symm' _ e'))
  have hturns : ∀ φ ψ φ' ψ', Q.IsTurn φ ψ → Q.IsTurn φ' ψ' →
      circleSetoid Q.endPerm Q.sidePerm φ φ' := fun φ ψ φ' ψ' h h' =>
    Setoid.trans' _ (Setoid.symm' _ (hone' φ ψ h)) (hone' φ' ψ' h')
  -- steps of the two sides are never linked
  have hmixed : ∀ {E F}, Q.ShortFill E → Q.dual.ShortFill F.dual →
      ¬ LinkedBelow Q.weight E F := by
    intro E F hE hF hEF
    have hto' : ∀ {G}, Q.Step G → LinkedBelow Q.weight E G := fun hG => hG.elim
      (fun hG => linkedBelow_of_shortFill hrev hQ (.inl ⟨hE, hG⟩))
      fun hG => EqvGen.trans _ _ _ hEF (linkedBelow_of_shortFill hrev hQ (.inr ⟨hF, hG⟩))
    exact hCD (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hto' hC)) (hto' hD))
  have hadj : ∀ φ ψ χ, Q.IsTurn φ ψ → Q.IsTurn ψ χ → ∀ p q, φ.OnEdge p q → ψ.OnEdge p q →
      χ.OnEdge p q → ψ.switchIndex p q = φ.switchIndex p q + 1 →
        χ.switchIndex p q ≠ ψ.switchIndex p q + 1 := fun _ _ _ h h' _ _ =>
    switchIndex_ne_of_isTurn hrev hQ hn hone hflip hmixed h h'
  have hnr : Q.HasNoReturn := hasNoReturn_of_forall_not_isBigon
    (fun f x y h => hn _ h.bigonFill) fun f x y h => hn _ (Q.dual_dual ▸ h.bigonFill.dual)
  exact ⟨hnr, hasNoTriple_of_isTurn hturns hadj, ⟨φ₀, ψ₀, hturn₀.crossesTwice⟩,
    fun φ ψ φ' ψ' h h' => Setoid.trans' _
      (sameCurve_of_crossesTwice_of_isTurn hturns hadj hnr h hturn₀)
      (Setoid.symm' _ (sameCurve_of_crossesTwice_of_isTurn hturns hadj hnr h' hturn₀))⟩

end NormalSurfaces.State
