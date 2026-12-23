import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.WiderDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.CircleInverse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.SaddleInside

/-!
# The maps of a small Morse event over a larger disc

Let inside a replacement be the crossingless codes of a birth, a death or a saddle. A map of their
degree that is not null stays not null over a larger disc where, for a birth or death, the identity
on the side without the circle is not null, and, for a saddle, every strand of the tangle
before reaches the rim and it has non-null scalars: for composed with a map back it is a non-zero
multiple of the identity, or of `π_{n-1}` of two ends.

## Main results

* `InnerTangle.not_isNullHomotopic_restrict_of_birth`;
* `InnerTangle.not_isNullHomotopic_restrict_of_death`;
* `InnerTangle.not_isNullHomotopic_restrict_of_saddle`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {n : ℕ} {L : DiagramMatching D D'}
  {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

private lemma numCrossings_eq_zero {b : ℕ} (T : VirtualTangleDiagram b)
    [IsEmpty (Fin T.numCrossings)] : T.numCrossings = 0 :=
  Nat.eq_zero_of_not_pos fun h => isEmptyElim (⟨0, h⟩ : Fin T.numCrossings)

namespace InnerTangle

open DiagramMatching

variable {b b' : ℕ} {T T' : VirtualTangleDiagram b} {U U' : VirtualTangleDiagram b'}
  {ν : Marking U} {ν' : Marking U'} [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
  (I : InnerTangle L (Marking.minimal T) (Marking.minimal T'))

include I in
/-- **A birth is not null over a larger disc** where the identity of the tangle before is
not null. -/
theorem not_isNullHomotopic_restrict_of_birth [IsEmpty (Fin b)] (hn : 0 < n)
    (hf₀ : T.numFreeCircles = 0) (hf₁ : T'.numFreeCircles = 1) (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν')
    (hid : ¬ ν.IsStateNull ν n 0 0 LinearMap.id) (hf : L.IsChainMap n 1 (1 - (n : ℤ)) f)
    (hpure : I.source.IsPure I.target f) (hfne : ¬ L.IsNullHomotopic n 1 (1 - (n : ℤ)) f) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n 1 (1 - (n : ℤ)) f := by
  obtain ⟨g, hg, -, hgf⟩ := I.exists_leftInverse_of_birth hn hf₀ hf₁ hf hpure hfne
  have e₁ : (1 : ZMod 2) + 1 = 0 := by decide
  have e₂ : (1 - (n : ℤ)) + ((n : ℤ) - 1) = 0 := by ring
  refine DiagramMatching.not_isNullHomotopic_restrict_of_comp hτ hα hg
    (h := LinearMap.id) (by rw [e₁, e₂]; exact hgf) ?_
  rw [e₁, e₂]
  exact J.not_isNullHomotopic_source_id hid

include I in
/-- **A death is not null over a larger disc** where the identity of the tangle after is
not null. -/
theorem not_isNullHomotopic_restrict_of_death [IsEmpty (Fin b)] (hn : 0 < n)
    (hf₁ : T.numFreeCircles = 1) (hf₀ : T'.numFreeCircles = 0) (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν')
    (hid : ¬ ν'.IsStateNull ν' n 0 0 LinearMap.id) (hf : L.IsChainMap n 1 (1 - (n : ℤ)) f)
    (hpure : I.source.IsPure I.target f) (hfne : ¬ L.IsNullHomotopic n 1 (1 - (n : ℤ)) f) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n 1 (1 - (n : ℤ)) f := by
  obtain ⟨g, hg, -, hfg⟩ := I.exists_rightInverse_of_death hn hf₁ hf₀ hf hpure hfne
  have e₁ : (1 : ZMod 2) + 1 = 0 := by decide
  have e₂ : ((n : ℤ) - 1) + (1 - (n : ℤ)) = 0 := by ring
  refine DiagramMatching.not_isNullHomotopic_restrict_of_comp' hτ hα hg
    (h := LinearMap.id) (by rw [e₁, e₂]; exact hfg) ?_
  rw [e₁, e₂]
  exact J.symm.not_isNullHomotopic_source_id hid

include I in
/-- **A saddle is not null over a larger disc** without free circle before, all of whose strands
reach the rim and with non-null scalars. -/
theorem not_isNullHomotopic_restrict_of_saddle (hn : 0 < n) (hin : T'.isInward = T.isInward)
    (hf₀ : T.numFreeCircles = 0) (hf₀' : T'.numFreeCircles = 0) {i : Fin b}
    (hne : T'.stateOtherEnd ∅ i ≠ T.stateOtherEnd ∅ i)
    (hcover : ∀ x, x = i ∨ x = T.stateOtherEnd ∅ i ∨ x = T'.stateOtherEnd ∅ i ∨
      x = T.stateOtherEnd ∅ (T'.stateOtherEnd ∅ i))
    (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν')
    [IsEmpty (Fin U.numFreeCircles)]
    (hrim : ∀ z, ∃ o, generatedSetoid U.edge U.opposite z (Sum.inr o))
    (hU : HasNonNullScalars n U) (hle : ∀ o, I.source.mark (.inr o) ∈ Set.range J.source.mark)
    (hf : L.IsChainMap n 1 ((n : ℤ) - 1) f) (hfne : ¬ L.IsNullHomotopic n 1 ((n : ℤ) - 1) f) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n 1 ((n : ℤ) - 1) f := by
  obtain ⟨o, j, j', h, h', hz⟩ := I.exists_hasPair_of_exchange hf₀ hf₀' hin hne hcover
  have hback : HasGenerator n T' T (-1) := by
    have := (hasGenerator_of_exchange (n := n) hn hin hne hcover).2
    simpa [hf₀, hf₀'] using this
  obtain ⟨g, hg, hgne⟩ := I.symm.exists_isChainMap_not_isNullHomotopic hback
  simp only [Int.cast_neg, Int.cast_one, numCrossings_eq_zero T, numCrossings_eq_zero T',
    Nat.cast_zero, add_zero, mul_neg, mul_one, neg_sub, ZMod.neg_eq_self_mod_two] at hg hgne
  exact h.not_isNullHomotopic_restrict h'
    (fun k => by simpa using hz k) hn hτ hα J hrim hU (fun k => hle (o k)) hf hfne hg hgne

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
