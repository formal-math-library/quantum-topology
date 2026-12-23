import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.Curl.Pair
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ReflectionRepresents
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.IsomorphicCodes

/-!
# From single moves to isotopic links and both ladybug pairs

If the Khovanov spectra of a planar diagram are kept by the second and third moves and by the
removal of a curl at an even slot, then they are kept by all first moves, hence by Reidemeister
equivalence and by isotopy of links. As a diagram turned over represents the same link and
exchanges the two ladybug pairs, the pair does not matter either.
-/

noncomputable section

namespace Canon.LinkHomology

/-- In every degree and for either pair the spectra of two planar diagrams related by `R` are
equivalent. -/
def KeepsKhovanovSpectra (R : LinkDiagram → LinkDiagram → Prop) : Prop :=
  ∀ D D', D.IsPlanar → D'.IsPlanar → R D D' →
    ∀ (left : Bool) (j : ℤ), HaveEquivalentSpectra left j D D'

/-- `D'` is `D` with a curl taken out whose kink begins at an even slot. -/
def IsEvenCurlRemoval (D D' : LinkDiagram) : Prop :=
  ∃ c s e, D.IsKink c s ∧ (s : ℕ) % 2 = 0 ∧ D.IsErasure {c} D'.toUnorientedDiagram e ∧
    ∀ x, D'.isPositive x = D.isPositive (e x)

variable {D D' : LinkDiagram}

/-- A curl at an odd slot is traded for one at an even slot by a second move. -/
theorem keepsKhovanovSpectra_reidemeisterOne (one : KeepsKhovanovSpectra IsEvenCurlRemoval)
    (two : KeepsKhovanovSpectra LinkDiagram.IsReidemeisterTwo) :
    KeepsKhovanovSpectra LinkDiagram.IsReidemeisterOne := by
  rintro E D hE hD ⟨c, s, e, hk, he, hsign⟩ left j
  by_cases hs : (s : ℕ) % 2 = 0
  · exact one E D hE hD ⟨c, s, e, hk, hs, he, hsign⟩ left j
  obtain ⟨X, old, d, v, hX, hXD, -, hv, hXk, -, hXE, hXsign, -⟩ :=
    LinkDiagram.exists_curlPair hE hk (by omega) he hsign
  exact (one X E hX hE ⟨d, v, old, hXk, hv, hXE, fun i => (hXsign i).symm⟩ left j).symm.trans hX
    (two X D hX hD hXD left j)

/-- Reidemeister equivalent planar diagrams have equivalent spectra. -/
theorem haveEquivalentSpectra_of_reidemeisterEquiv
    (one : KeepsKhovanovSpectra IsEvenCurlRemoval)
    (two : KeepsKhovanovSpectra LinkDiagram.IsReidemeisterTwo)
    (three : KeepsKhovanovSpectra LinkDiagram.IsReidemeisterThree)
    (h : D.ReidemeisterEquiv D') (hD : D.IsPlanar) (left : Bool) (j : ℤ) :
    HaveEquivalentSpectra left j D D' := by
  suffices (D.IsPlanar ↔ D'.IsPlanar) ∧
      (D.IsPlanar → HaveEquivalentSpectra left j D D') from this.2 hD
  clear hD
  induction h with
  | refl X => exact ⟨Iff.rfl, fun hX => .refl hX⟩
  | symm X Y _ ih => exact ⟨ih.1.symm, fun hY => (ih.2 (ih.1.2 hY)).symm⟩
  | trans X Y Z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hX => (ih.2 hX).trans (ih.1.1 hX) (ih'.2 (ih.1.1 hX))⟩
  | rel X Y hXY =>
    obtain hiso | ⟨X', Y', hX, hY, hX', hY', hmove⟩ := hXY
    · exact ⟨hiso.toUnoriented.isPlanar_iff,
        fun h => haveEquivalentSpectra_of_isIso hiso h left j⟩
    have hXp := hX.toUnoriented.isPlanar_iff.2 hX'
    have hYp := hY.toUnoriented.isPlanar_iff.2 hY'
    refine ⟨iff_of_true hXp hYp, fun _ => ?_⟩
    have main : ∀ {A B : LinkDiagram}, A.IsPlanar → B.IsPlanar →
        (A.IsReidemeisterOne B ∨ A.IsReidemeisterTwo B ∨ A.IsReidemeisterThree B) →
          HaveEquivalentSpectra left j A B := by
      rintro A B hA hB (h₁ | h₂ | h₃)
      exacts [keepsKhovanovSpectra_reidemeisterOne one two A B hA hB h₁ left j,
        two A B hA hB h₂ left j, three A B hA hB h₃ left j]
    have key : HaveEquivalentSpectra left j X' Y' :=
      hmove.elim (main hX' hY') fun h => (main hY' hX' h).symm
    exact (haveEquivalentSpectra_of_isIso hX hXp left j).trans hX'
      (key.trans hY' (haveEquivalentSpectra_of_isIso hY hYp left j).symm)

/-- For planar diagrams of isotopic links, in every degree, the spectra of either pairs are stably
equivalent, whatever the choices. -/
theorem khovanovSpectrum_areStablyEquivalent_of_isIsotopic
    (one : KeepsKhovanovSpectra IsEvenCurlRemoval)
    (two : KeepsKhovanovSpectra LinkDiagram.IsReidemeisterTwo)
    (three : KeepsKhovanovSpectra LinkDiagram.IsReidemeisterThree)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {L L' : Link} (hL : D.Represents L)
    (hL' : D'.Represents L') (hiso : L.IsIsotopic L') {j : ℤ} {P P' : Bool}
    {F : BurnsideCubeFunctor D.numCrossings} (hF : IsKhovanovFunctor D {j} F P) {k : ℕ}
    (hk : D.numCrossings < k) (r : SpatialRefinement F k)
    {F' : BurnsideCubeFunctor D'.numCrossings} (hF' : IsKhovanovFunctor D' {j} F' P') {k' : ℕ}
    (hk' : D'.numCrossings < k') (r' : SpatialRefinement F' k') :
    AreStablyEquivalent (khovanovSpectrum hF r) (khovanovSpectrum hF' r') := by
  by_cases hP : P = P'
  · subst hP
    exact HaveEquivalentSpectra.areStablyEquivalent hD hD'
      (haveEquivalentSpectra_of_reidemeisterEquiv one two three
        (hL.reidemeisterEquiv hL' hiso) hD P j) hF hk r hF' hk' r'
  obtain rfl : P' = !P := by cases P <;> cases P' <;> simp_all
  have hT : D'.turnedOver.IsPlanar := hD'.turnedOver D'.toUnorientedDiagram D'.isPositive
  have hF'T : IsKhovanovFunctor D'.turnedOver {j} F' P :=
    (isKhovanovFunctor_turnedOver_iff hD').2 hF'
  exact HaveEquivalentSpectra.areStablyEquivalent hD hT
    (haveEquivalentSpectra_of_reidemeisterEquiv one two three
      (hL.reidemeisterEquiv hL'.turnedOver hiso) hD P j) hF hk r hF'T hk' r'

end Canon.LinkHomology

end
