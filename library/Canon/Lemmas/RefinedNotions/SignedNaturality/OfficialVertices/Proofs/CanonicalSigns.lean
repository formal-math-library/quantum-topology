/-
Canonical systems of orientations have the absolute signs.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Recognition
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.StageSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.CoordinateSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.StatementNotions.SignedStepMap.SignChanges

/-!
# Canonical systems and the absolute signs

The homology `HF⁻` tells the canonical systems of orientations of a diagram from the others, and for
systems with the absolute signs it is the same for all diagrams.  So when some diagram has a
canonical system with the absolute signs, all canonical systems have them.

## Main results

* `RefinedNotions.SignedNaturality.IsAbsoluteFor.of_isCanonicalOrientation`: the statement.
-/

open HeegaardFloer FloerAnalysis FarFloer.Signs StatementNotions

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D₀ : AnalyticDiagram X.orientation}

/-- **Canonical systems have the absolute signs** when a canonical system of some diagram has
them. -/
theorem IsAbsoluteFor.of_isCanonicalOrientation {o : D.Orientations} {o₀ : D₀.Orientations}
    (ha : IsAbsoluteFor s o₀) (h₀ : D₀.IsCanonicalOrientation o₀ s) (hD₀ : 0 < D₀.genus)
    (h : D.IsCanonicalOrientation o s) (hD : 0 < D.genus) : IsAbsoluteFor s o := by
  have habs {E : AnalyticDiagram X.orientation} (hE : 0 < E.genus) {c : E.Orientations}
      (hc : IsCoordinateOrientation c) : IsAbsoluteFor s c :=
    (exists_isAbsolute_of_isCoordinateOrientation hE hc).imp fun _ h x _ y _ =>
      h x trivial y trivial
  have hequiv {E : AnalyticDiagram X.orientation} (hE : 0 < E.genus) {c c' : E.Orientations} :
      (∃ ε, DifferBySigns c c' (E.spinGenerators s) ε) ↔
        E.AreEquivalent c c' (E.spinGenerators s) :=
    exists_differBySigns_iff hE fun x hx y hy => SpinClass.joined_of_mem_spinGenerators E hx hy
  have hminus {E : AnalyticDiagram X.orientation} (hE : E.IsAdmissibleFor .infinity s) :
      E.IsAdmissibleFor .minus s :=
    ⟨fun _ => hE.1 trivial, fun hm => absurd (show (-1 : ℤ) < 0 by norm_num) hm⟩
  obtain ⟨c, hc⟩ := exists_isCoordinateOrientation D
  obtain ⟨c₀, hc₀⟩ := exists_isCoordinateOrientation D₀
  by_cases hne : D.AreEquivalent o c (D.spinGenerators s)
  · obtain ⟨ε, hε⟩ := (hequiv hD).2 hne
    exact (isAbsoluteFor_iff_of_differBySigns hε).2 (habs hD hc)
  obtain ⟨P, P₀, hP, hP₀, e⟩ :=
    exists_integralHomology_equiv hD hD₀ (hminus h.1) (hminus h₀.1) hc hc₀
  obtain ⟨J, hJ, hr⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hP (h.recognises hD))
  obtain ⟨J₀, hJ₀, hr₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hP₀ (h₀.recognises hD₀))
  obtain ⟨e⟩ := e J J₀ hJ hJ₀
  obtain ⟨e₀⟩ := Orientation.nonempty_integralHomology_equiv D₀ hD₀
    ((hequiv hD₀).1 (exists_differBySigns_of_isAbsoluteFor ha (habs hD₀ hc₀))) J₀ .minus
  exact absurd ((hr.minus_of_ne _ hne).congr (e.trans e₀.symm)) hr₀.minus

end RefinedNotions.SignedNaturality
