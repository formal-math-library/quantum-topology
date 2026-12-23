/-
Lemmas only: regular paths and families are regular for all exponents.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularPath
import Canon.Lemmas.Links5.RegularTriangle

/-!
# Exponents

The moduli spaces of discs and of triangles are cut out transversally in the Sobolev spaces of one
exponent larger than two exactly when they are for another one.

## Main results

* `RefinedNotions.SignedNaturality.isRegularPath_of_exponent`,
  `RefinedNotions.SignedNaturality.isRegularFamily_of_exponent`: paths and families.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 2 < p) (hp' : p ≠ ⊤) (hq : 2 < q) (hq' : q ≠ ⊤)
include hp hp' hq hq'

/-- Regular paths are regular for all exponents. -/
theorem isRegularPath_of_exponent {hij : i ≠ j} {P : D.PathOn} (h : Δ.IsRegularPath p i j hij P) :
    Δ.IsRegularPath q i j hij P :=
  (Published2.Links.FloerAnalysis.isRegularPath_iff_isTransverse Δ hij hq hq').2
    ((Published2.Links.FloerAnalysis.isRegularPath_iff_isTransverse Δ hij hp hp').1 h)

/-- Regular families are regular for all exponents. -/
theorem isRegularFamily_of_exponent (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {J : Fin N → Fin N → D.PathOn}
    (h₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (h₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    (h₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) : Δ.IsRegularFamily q J i j l K :=
  let ⟨hr, T, hT, hfam⟩ := hK
  ⟨(Links5.hasRegularTriangles_iff Δ hij hjl hil h₁ h₂ h₃ hfam hq hq').1
    ((Links5.hasRegularTriangles_iff Δ hij hjl hil h₁ h₂ h₃ hfam hp hp').2 hr), T, hT, hfam⟩

end RefinedNotions.SignedNaturality
