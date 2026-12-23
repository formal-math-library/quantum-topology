import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CanonicalExists
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.CanonicalSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.IntegralHomology
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedPlugs

/-!
# Canonical systems of orientations with absolute signs

A structure has a Heegaard diagram where the signs of coordinate frames are canonical. These signs
are absolute.  So the canonical systems of all diagrams have the absolute signs.

## Main results

* `RefinedNotions.SignedNaturality.exists_isCanonicalOrientation_isAbsoluteFor`: one diagram.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_of_isCanonicalOrientation`: all diagrams.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerTheory.CorrectionTermTests (isAdmissibleFor_plus_of_infinity)

namespace RefinedNotions.SignedNaturality

/-- **Every structure has a vertex whose absolute signs are canonical**, in each flavour. -/
theorem exists_isCanonicalOrientation_isAbsoluteFor (X : BasedThreeManifold) (f : Flavour)
    (s : X.SpinClass) : ∃ (n : FloerVertex X f s) (o : n.diagram.Orientations),
      0 < n.diagram.genus ∧ n.diagram.IsCanonicalOrientation o s ∧ IsAbsoluteFor s o := by
  obtain ⟨D, o, hD, ho, ⟨hadm, hne, hc⟩, -⟩ :=
    FloerTheory.TwistedInfinity.exists_isCanonicalOrientation_isCheckHomology
      (fun hE he _ hor _ => hE.isCheckHomology (hE.hasPlugCounts_int hor he)) X.orientation s
  -- the basepoint is moved to that of the manifold
  obtain ⟨φ, hφw, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := X.carrier) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ (D.inclusion D.basepoint))
    (mem_univ X.basepoint)
  have hφ := hφo X.orientation
  have hs := isCarriedBy_self_of_isSmoothlyIsotopicRefl hφi s
  have hG := spinGenerators_pushforwardDiagram D φ hφ hs
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (pushforwardDiagram D φ hφ)
  obtain ⟨ε, hε⟩ :=
    exists_isAbsolute_of_isCoordinateOrientation (D := pushforwardDiagram D φ hφ) hD ho
  exact ⟨{
    diagram := pushforwardDiagram D φ hφ
    path := J
    inclusion_basepoint := hφw
    isAdmissible := isAdmissibleFor_pushforwardDiagram ⟨fun _ => hadm.1 trivial,
      fun _ => (isAdmissibleFor_plus_of_infinity hadm).2 (show ¬(0 : ℤ) ≤ -1 by simp)⟩ φ hφ hs
    mem_generic := hJ }, o, hD,
      ⟨isAdmissibleFor_pushforwardDiagram hadm φ hφ hs, hG ▸ hne, hG ▸ hc⟩,
      ε, fun x _ y _ => hε x trivial y trivial⟩

/-- **Canonical systems of orientations have the absolute signs.** -/
theorem isAbsoluteFor_of_isCanonicalOrientation {X : BasedThreeManifold} {s : X.SpinClass}
    {D : AnalyticDiagram X.orientation} {o : D.Orientations} (hD : 0 < D.genus)
    (h : D.IsCanonicalOrientation o s) : IsAbsoluteFor s o :=
  let ⟨_, _, hD₀, h₀, ha⟩ := exists_isCanonicalOrientation_isAbsoluteFor X .hat s
  ha.of_isCanonicalOrientation h₀ hD₀ h hD

end RefinedNotions.SignedNaturality
