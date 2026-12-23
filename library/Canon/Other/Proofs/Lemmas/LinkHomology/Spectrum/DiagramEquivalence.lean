import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovSpectrumChoices

/-!
# Diagrams with equivalent Khovanov spectra

For planar diagrams one pair of functors and refinements with stably equivalent spectra is
enough: all other choices for the same ladybug pair follow.
-/

noncomputable section

namespace Canon.LinkHomology

/-- In degree `j` and for the pair `left`, some Khovanov spectra of `D` and `D'`, built in
dimensions above the numbers of crossings, are stably equivalent. -/
def HaveEquivalentSpectra (left : Bool) (j : ℤ) (D D' : LinkDiagram) : Prop :=
  ∃ (F : BurnsideCubeFunctor D.numCrossings) (hF : IsKhovanovFunctor D {j} F left) (k : ℕ)
    (r : SpatialRefinement F k) (F' : BurnsideCubeFunctor D'.numCrossings)
    (hF' : IsKhovanovFunctor D' {j} F' left) (k' : ℕ) (r' : SpatialRefinement F' k'),
    D.numCrossings < k ∧ D'.numCrossings < k' ∧
      AreStablyEquivalent (khovanovSpectrum hF r) (khovanovSpectrum hF' r')

namespace HaveEquivalentSpectra

variable {left : Bool} {j : ℤ} {D D' D'' : LinkDiagram}

/-- A planar diagram has the spectra of itself. -/
theorem refl (hD : D.IsPlanar) : HaveEquivalentSpectra left j D D := by
  obtain ⟨F, hF⟩ := exists_isKhovanovFunctor_pair hD {j} left
  obtain ⟨r⟩ := nonempty_spatialRefinement F (Nat.le_succ D.numCrossings)
  exact ⟨F, hF, _, r, F, hF, _, r, Nat.lt_succ_self _, Nat.lt_succ_self _,
    khovanovSpectrum_areStablyEquivalent hD hF hF (Nat.lt_succ_self _) (Nat.lt_succ_self _) r r⟩

theorem symm (h : HaveEquivalentSpectra left j D D') : HaveEquivalentSpectra left j D' D :=
  let ⟨F, hF, k, r, F', hF', k', r', hk, hk', e⟩ := h
  ⟨F', hF', k', r', F, hF, k, r, hk', hk, e.symm⟩

theorem trans (hD' : D'.IsPlanar) (h : HaveEquivalentSpectra left j D D')
    (h' : HaveEquivalentSpectra left j D' D'') : HaveEquivalentSpectra left j D D'' :=
  let ⟨F, hF, k, r, _, hF₁, _, r₁, hk, hk₁, e⟩ := h
  let ⟨_, hF₂, _, r₂, F', hF', k', r', hk₂, hk', e'⟩ := h'
  ⟨F, hF, k, r, F', hF', k', r', hk, hk', e.trans
    ((khovanovSpectrum_areStablyEquivalent hD' hF₁ hF₂ hk₁ hk₂ r₁ r₂).trans e')⟩

/-- Then all spectra of that pair and degree are equivalent. -/
theorem areStablyEquivalent (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : HaveEquivalentSpectra left j D D') {F : BurnsideCubeFunctor D.numCrossings}
    (hF : IsKhovanovFunctor D {j} F left) {k : ℕ} (hk : D.numCrossings < k)
    (r : SpatialRefinement F k) {F' : BurnsideCubeFunctor D'.numCrossings}
    (hF' : IsKhovanovFunctor D' {j} F' left) {k' : ℕ} (hk' : D'.numCrossings < k')
    (r' : SpatialRefinement F' k') :
    AreStablyEquivalent (khovanovSpectrum hF r) (khovanovSpectrum hF' r') :=
  let ⟨_, hF₁, _, r₁, _, hF₂, _, r₂, hk₁, hk₂, e⟩ := h
  (khovanovSpectrum_areStablyEquivalent hD hF hF₁ hk hk₁ r r₁).trans
    (e.trans (khovanovSpectrum_areStablyEquivalent hD' hF₂ hF' hk₂ hk' r₂ r'))

end HaveEquivalentSpectra

end Canon.LinkHomology

end
