/-
Characters of classes that tell the two triangles at the tops of the surgery triangle apart.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTorusCoordinates
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter

/-!
# Characters for the tops of the surgery triangle

The three upper families of the surgery triangle bound two triangles at their distinguished
generators.  For the exact triangle with signs they have to cancel.  When they do not, the signs are
changed by a character of classes with the values `1` and `-1` on the two triangles.

## Main definition

* `RefinedNotions.SignedNaturality.IsTopCharacter`: such characters.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Gen Cls)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- A character that tells the two triangles at the tops apart: on discs of the first and second and
of the second and third upper family it is a product of signs of the ends, and it is `-1` on the
difference of the two triangles.  The sample points lie in the two triangles on the torus. -/
structure IsTopCharacter (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (χ : ClassCharacter S (t + 1)) : Prop where
  /-- On discs of the first and second family it is a product of signs of the ends. -/
  first : ∃ e : Gen F.meridianSystem (F.middleSystem hε hε') → ℤˣ,
    ∀ {x x'} (φ : Cls F.meridianSystem (F.middleSystem hε hε') x x'), χ.disc φ = e x * e x'
  /-- On discs of the second and third family it is a product of signs of the ends. -/
  second : ∃ e : Gen (F.middleSystem hε hε') (F.longitudeSystem ε) → ℤˣ,
    ∀ {x x'} (φ : Cls (F.middleSystem hε hε') (F.longitudeSystem ε) x x'), χ.disc φ = e x * e x'
  /-- It has different values on the triangles that cover the one or the other sample point. -/
  tops (x : Gen F.meridianSystem (F.middleSystem hε hε'))
    (y : Gen (F.middleSystem hε hε') (F.longitudeSystem ε))
    (v : Gen F.meridianSystem (F.longitudeSystem ε))
    (ψ ψ' : TriangleClass (torus (range ∘ F.meridianSystem))
      (torus (range ∘ F.middleSystem hε hε')) (torus (range ∘ F.longitudeSystem ε)) x.1 y.1 v.1) :
    IsTriangleMultiplicity F.base ψ 0 → IsTriangleMultiplicity F.base ψ' 0 →
    IsTriangleMultiplicity (F.squeezedTorus ε (1 / 10, 1 / 10)) ψ 1 →
    IsTriangleMultiplicity (F.squeezedTorus ε (1 / 10, 1 / 10)) ψ' 0 →
    IsTriangleMultiplicity (F.squeezedTorus ε (7 / 10, 7 / 10)) ψ 0 →
    IsTriangleMultiplicity (F.squeezedTorus ε (7 / 10, 7 / 10)) ψ' 1 →
      χ.triangle (x := x) (y := y) (v := v) ψ' = -χ.triangle (x := x) (y := y) (v := v) ψ

end RefinedNotions.SignedNaturality
