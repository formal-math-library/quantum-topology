import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.MainEquivalence.FramedPoint
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Frames of a torus bundle normalised by differentials

Let a torus bundle on a curve have sections on two charts, and let the second one have a
differential for each simple root. A frame of the bundle on a disc in the second chart is the
section there moved by an arc in the torus. It is normalised by the differentials if these are `dt`,
divided by the values of the simple roots at the arc.

## Main definitions

* `PowerSeries.pullbackForm`: the inverse image of differentials on power series.
* `LanglandsStatement.TorusFrame.IsNormalised`: normalised frames.
* `SatakeTheory.MainEquivalence.FramedPoint.seriesFrame`: the frame at a framed point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra KaehlerDifferential SatakeTheory.MainEquivalence
open Multiplicative (ofAdd)

namespace PowerSeries

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (φ : B →ₐ[k] PowerSeries A)

/-- The inverse image of differentials on power series: `u dv` goes to `u (t) v' (t)`. -/
def pullbackForm : Ω[B⁄k] →ₗ[k] PowerSeries A :=
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k B (PowerSeries A) := .of_algebraMap_eq' φ.comp_algebraMap.symm
  (((derivative A).restrictScalars k).compAlgebraMap B).liftKaehlerDifferential.restrictScalars k

theorem pullbackForm_smul (u : B) (η : Ω[B⁄k]) :
    pullbackForm φ (u • η) = φ u * pullbackForm φ η := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k B (PowerSeries A) := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact map_smul (((derivative A).restrictScalars k).compAlgebraMap B).liftKaehlerDifferential u η

theorem pullbackForm_D (v : B) : pullbackForm φ (D k B v) = derivative A (φ v) := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k B (PowerSeries A) := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact Derivation.liftKaehlerDifferential_comp_D _ v

end PowerSeries

/-- **Normalised frames**: `f` is the section on the second chart, moved by an arc `θ` in the torus,
and the differentials `η i` are `dt` divided by the values of the simple roots at `θ`. -/
def LanglandsStatement.TorusFrame.IsNormalised {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)
    {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
    (η : b.support → Ω[w.curve.A₁⁄k]) {A : CommAlgCat.{u} k} (f : discOver k A ⟶ F.tot) : Prop :=
  ∃ (φ : w.curve.A₁ →ₐ[k] PowerSeries A) (θ : Multiplicative Λ →* PowerSeries A),
    f = lift (algHomEquivSpec φ ≫ w.sect₁) (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ θ)) ≫
        F.act ∧
      ∀ i : b.support, θ (ofAdd (D.P.root i)) * PowerSeries.pullbackForm φ (η i) = 1

/-- The frame at a framed point, on the disc of power series in the coordinate. -/
def SatakeTheory.MainEquivalence.FramedPoint.seriesFrame {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {P : BunPoint X G} (F : FramedPoint P) :
    discOver k P.algebra ⟶ P.torsor.tot :=
  seriesOn F.isAffineOpen F.isCoordinate (D := pointDisc F.point)
    (isDiscIn_pointDisc fun _ _ => F.le_preimage trivial) ≫ F.frame.hom

end
