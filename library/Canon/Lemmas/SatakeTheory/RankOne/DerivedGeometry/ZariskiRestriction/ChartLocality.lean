import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeConnective
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.QuasiSmooth.Charts.Locality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.CartesianHom.OfInjective

/-!
# Conditions on the homology of sheaves are read on a cover by charts

Let charts of a prestack cover it.  Near each point with values in a field a chart agrees with a
member of the cover up to localisations and maps bijective on homology, all flat, so a sheaf whose
homology in one degree vanishes, or is finitely generated, at the members has that property at
every chart: coconnective and coherent are read on the cover.  Connective needs no flatness: a
sheaf connective at the members is connective at every dg point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.LinearMap.IsSemilinearBaseChange

open SatakeTheory.RankOne

variable {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {φ : R →+* S} {g : M →ₛₗ[φ] N}

/-- A base change of the zero module is zero. -/
theorem subsingleton (hg : g.IsSemilinearBaseChange) [Subsingleton M] : Subsingleton N :=
  subsingleton_of_forall_eq 0 fun x => hg.induction (p := fun y => y = 0) x rfl
    (fun _ _ hx hy => by rw [hx, hy, add_zero])
    fun s m => by rw [Subsingleton.elim m 0, map_zero, smul_zero]

end SatakeTheory.RankOne.LinearMap.IsSemilinearBaseChange

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- Vanishing of homology in one degree passes along flat maps of dg points. -/
theorem homologyVanishes_of_flatEdge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1} (hφ : IsFlatMap φ)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) {n : ℤ}
    (h : ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple Y F y').obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨M, N, hM, hN, hg⟩ := exists_homology_baseChange F e hφ he
  rw [hM] at h
  rw [hN]
  obtain ⟨g, hg⟩ := hg n
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (h (0 : Fin 1))
  exact fun _ => (DGModule.homologyVanishes_iff_subsingleton n).2 hg.subsingleton

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
