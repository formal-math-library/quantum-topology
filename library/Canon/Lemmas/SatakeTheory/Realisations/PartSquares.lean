import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Exact.RelativeDimension
import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.SatakeTheory.Realisations.Invariance
import Canon.Lemmas.SatakeTheory.Realisations.PartPoints

/-!
# The jets on the ambient of a part of a realisation

The action of the jets on the ambient of a realisation and its projection lie over those on the
ambient of a part, in cartesian squares of smooth varieties.

## Main definitions

* `SatakeTheory.jetVariety`, `SatakeTheory.jetAction`, `SatakeTheory.jetProjection`

## Main results

* `SatakeTheory.isPullback_jetAction`, `SatakeTheory.isPullback_jetProjection`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsSatake LanglandsStatement
  LanglandsStatement.MatrixRealisation ClassicalLanglands.ProperComparison

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  (ρ : MatrixRealisation k H) (N : ℕ)

/-- The ambient times the jets. -/
abbrev jetVariety : SmoothVariety k :=
  haveI := JetAlgebra.smooth k H (2 * N)
  ⟨_, smoothSeparated_familySource ρ (JetAlgebra k H (2 * N)) N⟩

/-- The action of the jets. -/
abbrev jetAction : jetVariety ρ N ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (ρ.ambientAction N)

/-- The projection from the jets. -/
abbrev jetProjection : jetVariety ρ N ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (ρ.ambientProjection N (JetAlgebra k H (2 * N)))

variable {τ : MatrixRealisation k H} {m : ℕ} {e : Fin m → Fin τ.count} (he : τ.Generates e)

/-- The projection to the ambient of a part, times the jets. -/
abbrev partJetHom : jetVariety τ N ⟶ jetVariety (part he) N :=
  ObjectProperty.homMk ((Over.map _).map (partProjection he N (JetAlgebra k H (2 * N))))

/-- The square of the actions is cartesian. -/
theorem isPullback_jetAction :
    IsPullback (toSchemeHom (jetAction τ N)) (toSchemeHom (partJetHom N he))
      (partProjection he N k).left (toSchemeHom (jetAction (part he) N)) :=
  isPullback_partProjection_family he N _ (fun j => τ.jetMatrix j N)
    fun j => τ.jetMatrix_rightInverse j N

/-- The square of the projections is cartesian. -/
theorem isPullback_jetProjection :
    IsPullback (toSchemeHom (jetProjection τ N)) (toSchemeHom (partJetHom N he))
      (partProjection he N k).left (toSchemeHom (jetProjection (part he) N)) :=
  isPullback_partProjection_family he N _ (fun _ => 1) fun _ => ⟨1, one_mul _⟩

end SatakeTheory

end
