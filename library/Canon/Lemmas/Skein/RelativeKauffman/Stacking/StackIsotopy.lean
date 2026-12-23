/-
Stacks of isotopic tangles are isotopic.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Quadruples
import Canon.Lemmas.FurtherNotions.TransverseEnds.Regions
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Isotopies
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackLinks
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StraightStack
import Canon.Lemmas.Skein.RelativeKauffman.StraightTransverse

/-!
# Stacks of isotopic tangles are isotopic

Let the tangles `L₁`, `L₁'` and the tangles `L₂`, `L₂'` of the cylinder, all straight near their
ends, be isotopic.  Then the stack of `L₁` on `L₂` is isotopic to the stack of `L₁'` on `L₂'`.  For
the links whose rectangles may touch the boundary the two tangles are moved one after the other,
through tangles that are straight near their ends; links that are transverse to the boundary have
the same isotopies.

## Main results

* `Skein.RelKauffmanCylinder.isMadeTransverse`: links of the cylinder can be made transverse.
* `Skein.RelKauffmanCylinder.IsStackPts.relIsotopic_iff`: isotopies of straight tangles.
* `Skein.RelKauffmanCylinder.IsStackPts.relIsotopic_stackSet`: stacks of isotopic tangles.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- The links, isotopies and Kauffman skein relations of the cylinder can be made transverse to the
boundary. -/
theorem isMadeTransverse (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) : IsMadeTransverse o cyl ξ :=
  (FurtherNotions.TransverseEnds.isPushable_of_convex convex_cyl
    ⟨_, ctr_mem_interior_cyl⟩).isMadeTransverse hξ
      (fun i t ht => regionBoundary_cyl_subset (hξ.2.2.2 i t ht)) o

/-- Two tangles that are straight near their ends are isotopic through transverse links exactly when
they are isotopic through links whose rectangles may touch the boundary. -/
theorem IsStackPts.relIsotopic_iff (hξ : IsStackPts ξ) {L L' : Set E3}
    (s : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L) (s' : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L')
    (r : IsRelLink 𝓘(ℝ, E3) cyl ξ L) (r' : IsRelLink 𝓘(ℝ, E3) cyl ξ L')
    (g : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) (g' : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L') :
    RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L, r⟩ ⟨L', r'⟩ ↔
      Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L, g⟩ ⟨L', g'⟩ := by
  obtain ⟨d, hd, s⟩ := s
  obtain ⟨d', hd', s'⟩ := s'
  exact (isMadeTransverse (Manifold.Orientation.euclidean 3) hξ.framed).isotopic_iff
    ⟨L, s.isDirectedRelLink hd⟩ ⟨L', s'.isDirectedRelLink hd'⟩

/-- The stack of isotopic tangles whose rectangles may touch the boundary. -/
theorem IsStackPts.directed_relIsotopic_stackSet (hξ : IsStackPts ξ)
    {L₁ L₂ L₁' L₂' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ} {d₁ d₂ d₁' d₂' : ℝ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hd₁' : 0 < d₁') (hd₂' : 0 < d₂') (s₁ : IsStraightLink ξ d₁ L₁.1)
    (s₂ : IsStraightLink ξ d₂ L₂.1) (s₁' : IsStraightLink ξ d₁' L₁'.1)
    (s₂' : IsStraightLink ξ d₂' L₂'.1) (i₁ : Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ L₁ L₁')
    (i₂ : Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ L₂ L₂')
    (rK : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet L₁.1 L₂.1))
    (rK' : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet L₁'.1 L₂'.1)) :
    Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨stackSet L₁.1 L₂.1, rK⟩ ⟨stackSet L₁'.1 L₂'.1, rK'⟩ := by
  obtain ⟨e₁, he₁, g₁⟩ := hξ.exists_eqvGen_straightStep hd₁ hd₁' s₁ s₁' (Quot.sound i₁)
  obtain ⟨e₂, he₂, g₂⟩ := hξ.exists_eqvGen_straightStep hd₂ hd₂' s₂ s₂' (Quot.sound i₂)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the first tangle moves, over the fixed second tangle `L₂`
  have left : ∀ A B, Relation.EqvGen (StraightStep ξ e₁) A B →
      ((∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d A) ↔ ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d B) ∧
      ((∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d A) → ∀ hA hB,
        Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨stackSet A L₂.1, hA⟩ ⟨stackSet B L₂.1, hB⟩) := by
    intro A B hAB
    induction hAB with
    | rel A B hstep =>
      have hiso := relBandIsotopic_stackSet_left hξ he₁ hd₂ hstep s₂
      obtain ⟨n, m, b, a, hfam, hs, rfl, rfl⟩ := hstep
      have sA : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d (bandSet (b 0) ∪ arcSet (a 0)) :=
        ⟨e₁, he₁, n, m, b 0, a 0, hfam.2.2 0 h0, hs 0 h0, rfl⟩
      have sB : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d (bandSet (b 1) ∪ arcSet (a 1)) :=
        ⟨e₁, he₁, n, m, b 1, a 1, hfam.2.2 1 h1, hs 1 h1, rfl⟩
      exact ⟨⟨fun _ => sB, fun _ => sA⟩, fun _ hA hB => Relation.EqvGen.rel _ _ hiso⟩
    | refl A => exact ⟨Iff.rfl, fun _ hA hB => Relation.EqvGen.refl _⟩
    | symm A B _ ih =>
      exact ⟨ih.1.symm, fun sB hB hA => Relation.EqvGen.symm _ _ (ih.2 (ih.1.2 sB) hA hB)⟩
    | trans A C B _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun sA hA hB => ?_⟩
      obtain ⟨dC, hdC, sC⟩ := ih₁.1.1 sA
      obtain ⟨dS, -, sCL⟩ := isStraightLink_stackSet hξ sC s₂ hdC hd₂
      exact Relation.EqvGen.trans _ _ _ (ih₁.2 sA hA sCL.isRelLink)
        (ih₂.2 ⟨dC, hdC, sC⟩ sCL.isRelLink hB)
  -- the second tangle moves, under the fixed first tangle `L₁'`
  have right : ∀ A B, Relation.EqvGen (StraightStep ξ e₂) A B →
      ((∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d A) ↔ ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d B) ∧
      ((∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d A) → ∀ hA hB,
        Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨stackSet L₁'.1 A, hA⟩ ⟨stackSet L₁'.1 B, hB⟩) := by
    intro A B hAB
    induction hAB with
    | rel A B hstep =>
      have hiso := relBandIsotopic_stackSet_right hξ he₂ hd₁' hstep s₁'
      obtain ⟨n, m, b, a, hfam, hs, rfl, rfl⟩ := hstep
      have sA : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d (bandSet (b 0) ∪ arcSet (a 0)) :=
        ⟨e₂, he₂, n, m, b 0, a 0, hfam.2.2 0 h0, hs 0 h0, rfl⟩
      have sB : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d (bandSet (b 1) ∪ arcSet (a 1)) :=
        ⟨e₂, he₂, n, m, b 1, a 1, hfam.2.2 1 h1, hs 1 h1, rfl⟩
      exact ⟨⟨fun _ => sB, fun _ => sA⟩, fun _ hA hB => Relation.EqvGen.rel _ _ hiso⟩
    | refl A => exact ⟨Iff.rfl, fun _ hA hB => Relation.EqvGen.refl _⟩
    | symm A B _ ih =>
      exact ⟨ih.1.symm, fun sB hB hA => Relation.EqvGen.symm _ _ (ih.2 (ih.1.2 sB) hA hB)⟩
    | trans A C B _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun sA hA hB => ?_⟩
      obtain ⟨dC, hdC, sC⟩ := ih₁.1.1 sA
      obtain ⟨dS, -, sCL⟩ := isStraightLink_stackSet hξ s₁' sC hd₁' hdC
      exact Relation.EqvGen.trans _ _ _ (ih₁.2 sA hA sCL.isRelLink)
        (ih₂.2 ⟨dC, hdC, sC⟩ sCL.isRelLink hB)
  obtain ⟨dM, -, sM⟩ := isStraightLink_stackSet hξ s₁' s₂ hd₁' hd₂
  exact Relation.EqvGen.trans _ _ _ ((left _ _ g₁).2 ⟨d₁, hd₁, s₁⟩ rK sM.isRelLink)
    ((right _ _ g₂).2 ⟨d₂, hd₂, s₂⟩ sM.isRelLink rK')

/-- **Stacks of isotopic tangles are isotopic.** -/
theorem IsStackPts.relIsotopic_stackSet (hξ : IsStackPts ξ) {L₁ L₂ L₁' L₂' : Set E3}
    (s₁ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₁) (s₂ : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₂)
    (s₁' : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₁') (s₂' : ∃ d : ℝ, 0 < d ∧ IsStraightLink ξ d L₂')
    (r₁ : IsRelLink 𝓘(ℝ, E3) cyl ξ L₁) (r₂ : IsRelLink 𝓘(ℝ, E3) cyl ξ L₂)
    (r₁' : IsRelLink 𝓘(ℝ, E3) cyl ξ L₁') (r₂' : IsRelLink 𝓘(ℝ, E3) cyl ξ L₂')
    (i₁ : RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L₁, r₁⟩ ⟨L₁', r₁'⟩)
    (i₂ : RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L₂, r₂⟩ ⟨L₂', r₂'⟩)
    (rK : IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet L₁ L₂))
    (rK' : IsRelLink 𝓘(ℝ, E3) cyl ξ (stackSet L₁' L₂')) :
    RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨stackSet L₁ L₂, rK⟩ ⟨stackSet L₁' L₂', rK'⟩ := by
  have j₁ := (hξ.relIsotopic_iff s₁ s₁' r₁ r₁' s₁.choose_spec.2.isRelLink
    s₁'.choose_spec.2.isRelLink).1 i₁
  have j₂ := (hξ.relIsotopic_iff s₂ s₂' r₂ r₂' s₂.choose_spec.2.isRelLink
    s₂'.choose_spec.2.isRelLink).1 i₂
  obtain ⟨d₁, hd₁, s₁⟩ := s₁
  obtain ⟨d₂, hd₂, s₂⟩ := s₂
  obtain ⟨d₁', hd₁', s₁'⟩ := s₁'
  obtain ⟨d₂', hd₂', s₂'⟩ := s₂'
  have sK := isStraightLink_stackSet hξ s₁ s₂ hd₁ hd₂
  have sK' := isStraightLink_stackSet hξ s₁' s₂' hd₁' hd₂'
  exact (hξ.relIsotopic_iff sK sK' rK rK' sK.choose_spec.2.isRelLink sK'.choose_spec.2.isRelLink).2
    (hξ.directed_relIsotopic_stackSet hd₁ hd₂ hd₁' hd₂' s₁ s₂ s₁' s₂' j₁ j₂ _ _)

end RelKauffmanCylinder

end Skein
