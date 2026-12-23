import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepFamily

/-!
# The bundle of a deep family

A deep family of torsors on two charts of a curve is a bundle over the same parameters. It is smooth
over the stack of bundles, and over the gerbe of square roots of a line.

## Main definitions

* `SatakeTheory.CoarseFunctor.DeepFamily.bundle`
* `SatakeTheory.CoarseFunctor.DeepFamily.restriction`: its restriction to the charts.

## Main results

* `SatakeTheory.CoarseFunctor.DeepFamily.hasInfinitesimalLifting_ofGenerator`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry
open HopfAlgebra (PointDerivation adjointCoact BorelTorus)
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

universe u

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {P : BorelTorus k H Λ} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  (D : DeepFamily C.toTwoChartCurve P hd)

/-- The bundle of a deep family. -/
def bundle : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) :=
  ⟨D.family.base, (exists_isRealisation_torsor D.family.family).choose⟩

/-- The family is the restriction of its bundle to the charts. -/
def restriction : Restriction C D.bundle :=
  let h := (exists_isRealisation_torsor D.family.family).choose_spec
  ⟨D.family.family, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- Deep families are smooth over the stack of bundles. -/
theorem hasInfinitesimalLifting_bundle :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting D.bundle := by
  intro t t₀ p hp hp₀ f
  let R (d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) := Presentation.restriction C d
  obtain ⟨g, hg⟩ := D.hasInfinitesimalLifting ((R t).arrow (R t₀) p) hp hp₀
    (D.restriction.arrow (R t₀) f)
  obtain ⟨g, rfl⟩ := (D.restriction.arrow_bijective (R t)).surjective g
  exact ⟨g, (D.restriction.arrow_bijective (R t₀)).injective
    ((D.restriction.arrow_comp (R t) (R t₀) g p).trans hg)⟩

/-- Deep families are smooth over the gerbe of square roots of a line. -/
theorem hasInfinitesimalLifting_ofGenerator
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {l : L.module D.bundle}
    (hl : Submodule.span
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj D.bundle) {l} = ⊤) :
    (squareRootGerbe L).HasInfinitesimalLifting (SquareRootPoint.ofGenerator D.bundle l hl) :=
  SquareRootPoint.hasInfinitesimalLifting_ofGenerator (IsUnit.mk0 _ two_ne_zero) hl
    D.hasInfinitesimalLifting_bundle

end SatakeTheory.CoarseFunctor.DeepFamily
