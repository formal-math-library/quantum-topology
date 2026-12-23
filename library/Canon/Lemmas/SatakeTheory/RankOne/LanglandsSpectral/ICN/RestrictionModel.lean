import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Cover
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Charts.Affine
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ChartRestrictions

/-!
# Restrictions of a bundle with connection to two charts

The torsors of a bundle with connection at the classical points of two reduced charts and their
overlap are its restrictions: a family on the two charts with these torsors realises the bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian ClassicalLanglands DerivedGeometry
open DeRhamCrystal
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor)

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

section

open _root_.AlgebraicGeometry.SchemeTorsor SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {S : Type u} [CommRing S] [Algebra k S] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}

/-- The point of an affine restriction makes its torsor a base change. -/
theorem isBaseChange_point (r : AffineRestriction P j) :
    BeilinsonDrinfeldGrassmannian.IsBaseChange r.torsor.torsor P j r.point := by
  have := r.torsor.isTorsor.finitePresentation
  let e := (SchemeTorsor.isModel_ofAlgebra r.torsor.isAlgebraCoaction
    r.torsor.isTorsor).isoOfEquivariant
    r.isModel AlgEquiv.refl (fun _ => rfl) (LinearMap.ext fun x => by simp)
  have h := (isBaseChange_hom e.hom).comp (isBaseChange_pullbackFst P j)
  rw [Category.id_comp] at h
  have he : e.hom.hom = r.iso.inv :=
    (Category.id_comp _).trans ((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _))
  rw [he] at h
  exact h

end

end SatakeTheory.RankOne.LanglandsSpectral

end
