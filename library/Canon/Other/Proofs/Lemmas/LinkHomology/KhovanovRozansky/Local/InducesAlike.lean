import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsidePure
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureTransfer

/-!
# Replacements with one inside and the same maps in homology

Two replacements of one pair of diagrams with one inside induce alike when chain maps that act on
the inside alike induce the same maps in homology. So do a replacement and one that it collapses
outside onto, and the relation is an equivalence; then a pure map of either gives one of the other
with the same maps in homology.

## Main definitions

* `InnerTangle.InducesAlike`.

## Main results

* `InnerTangle.InducesAlike.symm`, `InnerTangle.InducesAlike.trans`;
* `DiagramMatching.OutsideCollapse.inducesAlike`;
* `InnerTangle.InducesAlike.exists_isPure`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b} {ν : Marking T}
  {ν' : Marking T'} {L M K : DiagramMatching D D'}

namespace InnerTangle

/-- Chain maps of two replacements that act on their common inside alike induce the same maps in
homology. -/
def InducesAlike (I : InnerTangle L ν ν') (J : InnerTangle M ν ν') : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃p : ZMod 2⦄ ⦃q : ℤ⦄ ⦃f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain⦄
    ⦃g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain⦄ ⦃φ : ν.StateChain → ν'.StateChain⦄,
    L.IsChainMap n p q f → M.IsChainMap n p q g →
      resolutionParity D + p = resolutionParity D' →
        (∀ w, f (I.source.extend w) = I.target.extend (φ w)) →
          (∀ w, g (J.source.extend w) = J.target.extend (φ w)) →
            ∀ ψ : GradedMap n D D', L.Induces n q f ψ ↔ M.Induces n q g ψ

variable {I : InnerTangle L ν ν'} {J : InnerTangle M ν ν'} {H : InnerTangle K ν ν'}

lemma InducesAlike.symm (h : I.InducesAlike J) : J.InducesAlike I :=
  fun _ _ _ _ _ _ hg hf hp hgφ hfφ ψ => (h hf hg hp hfφ hgφ ψ).symm

lemma InducesAlike.trans (h : I.InducesAlike J) (h' : J.InducesAlike H) : I.InducesAlike H := by
  intro n p q f g φ hf hg hp hfφ hgφ ψ
  obtain ⟨e, φ', -, he, -, hfe, heφ, -, -⟩ :=
    I.exists_isPure_same J hf fun w => ⟨_, hfφ w⟩
  have hφ : ∀ w, φ' w = φ w := fun w => by
    rw [← I.target.coefficient_zero_extend (φ' w), ← hfe, hfφ, I.target.coefficient_zero_extend]
  simp only [hφ] at heφ
  exact (h hf he hp hfφ heφ ψ).trans (h' he hg hp heφ hgφ ψ)

/-- A pure chain map of a replacement gives one, acting on the inside alike, of a replacement
inducing alike: it induces the same maps in homology, is null exactly when the first is and is an
equivalence if that is one. -/
theorem InducesAlike.exists_isPure (hIJ : I.InducesAlike J) {n : ℕ} {p : ZMod 2} {q : ℤ}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsChainMap n p q f)
    (hfp : I.source.IsPure I.target f) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ (g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain)
      (φ : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain),
      M.IsChainMap n p q g ∧ J.source.IsPure J.target g ∧
      (∀ w, f (I.source.extend w) = I.target.extend (φ w)) ∧
      (∀ w, g (J.source.extend w) = J.target.extend (φ w)) ∧
      (M.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) ∧
      (q = 0 → L.IsHomotopyEquivalence n p f → M.IsHomotopyEquivalence n p g) ∧
      ∀ ψ : GradedMap n D D', M.Induces n q g ψ ↔ L.Induces n q f ψ := by
  obtain ⟨g, φ, -, hg, hgp, hfφ, hgφ, hnull, heq⟩ := I.exists_isPure_same J hf hfp
  exact ⟨g, φ, hg, hgp, hfφ, hgφ, hnull, heq, fun ψ => (hIJ hf hg hp hfφ hgφ ψ).symm⟩

end InnerTangle

/-- A replacement induces alike with one that it collapses outside onto, the inside of the finer
lying over that of the coarser. -/
theorem DiagramMatching.OutsideCollapse.inducesAlike (C : DiagramMatching.OutsideCollapse M L)
    (I : InnerTangle L ν ν') (J : InnerTangle M ν ν')
    (hs : I.source.LiesOver C.left.mark C.left.arc J.source)
    (ht : I.target.LiesOver C.right.mark C.right.arc J.target) : I.InducesAlike J := by
  intro n p q f g φ hf hg hp hfφ hgφ ψ
  obtain ⟨g₁, hg₁, -, hind, hc⟩ := C.exists_up hg hp
  obtain rfl : g₁ = f := I.ext_of_extend hg₁.1 hf.1 fun w =>
    (hc J.source J.target _ _ hs ht w _ (hgφ w)).trans (hfφ w).symm
  exact hind ψ

end Canon.LinkHomology.KhovanovRozansky

end
