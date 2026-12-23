import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Hecke.TorsorModelMap

/-!
# Restrictions of a torsor to affine schemes

The inverse image of a torsor along a map from an affine scheme is described by an affine torsor,
with a point of the total space.  Maps of torsors induce unique compatible maps of these.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.AffineRestriction`: an affine torsor describing a restriction.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_affineRestriction`
* `AlgebraicGeometry.SchemeTorsor.AffineRestriction.exists_hom`
* `AlgebraicGeometry.SchemeTorsor.AffineRestriction.hom_ext`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HopfAlgebra

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S] {S' : Type u} [CommRing S'] [Algebra k S']
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {P₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y'}

variable (P j) in
/-- An affine torsor describing the inverse image of a torsor on an affine scheme. -/
structure AffineRestriction where
  /-- The affine torsor. -/
  torsor : AffineTorsor k H S
  /-- Its spectrum is the total space. -/
  iso : (P.pullback j).tot ≅ (Spec (.of torsor.A)).asOver (Spec (.of k))
  /-- It carries projection and action to those of the algebra. -/
  isModel : IsModel (P.pullback j) torsor.isAlgebraCoaction iso

variable (P j) in
/-- Restrictions to affine schemes are described by affine torsors. -/
theorem exists_affineRestriction : Nonempty (AffineRestriction P j) := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, he⟩ := exists_isModel (P.pullback j)
  exact ⟨⟨{ A := A, coaction := ρ, isAlgebraCoaction := hρ, isTorsor := he.isTorsor }, e, he⟩⟩

/-- A torsor algebra is a model of a torsor on its base that receives its torsor. -/
theorem isModel_of_mapOver (T : AffineTorsor k H S) [Algebra.FinitePresentation S T.A]
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of S)).asOver (Spec (.of k)))}
    (m : MapOver (𝟙 _) (ofAlgebra T.isAlgebraCoaction T.isTorsor) Q) [IsIso m.hom] :
    IsModel Q T.isAlgebraCoaction (asIso m.hom).symm where
  isTorsor := T.isTorsor
  inv_proj := (m.isPullback.w.trans (Category.comp_id _))
  act_eq := by
    have h : (specTensorIso T.A H).hom ≫ specAct T.isAlgebraCoaction =
        algHomEquivSpec T.isAlgebraCoaction.algHom := Iso.hom_inv_id_assoc _ _
    show _ ≫ lift (fst _ _ ≫ m.hom) (snd _ _) ≫ Q.act = _ ≫ m.hom
    refine (congrArg (_ ≫ ·) m.act_hom.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.hom) h)

namespace AffineRestriction

/-- The point of the torsor given by the spectrum of the algebra. -/
def point (r : AffineRestriction P j) :
    (Spec (.of r.torsor.A)).asOver (Spec (.of k)) ⟶ P.tot :=
  r.iso.inv ≫ P.pullbackFst j

/-- The point lies over the inclusion. -/
@[reassoc]
theorem point_proj (r : AffineRestriction P j) :
    r.point ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S r.torsor.A) ≫ j := by
  rw [point, Category.assoc, (P.isPullback_pullbackFst j).w, ← Category.assoc, r.isModel.inv_proj]

/-- A map into a torsor from the restriction of another gives a map of the affine
restrictions. -/
theorem exists_hom_of_mapOver (r : AffineRestriction P j) (r' : AffineRestriction P₁ j')
    {ψ : S →ₐ[k] S'} {h : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y}
    (e : MapOver h (P₁.pullback j') P) (w : algHomEquivSpec ψ ≫ j = h) :
    ∃ φ : AffineTorsor.Hom ψ r.torsor r'.torsor,
      algHomEquivSpec φ.toAlgHom ≫ r.point = r'.iso.inv ≫ e.hom := by
  obtain ⟨φ, hS, hφ, hm⟩ := r.isModel.exists_algHom_of_mapOver r'.isModel
    ((MapOver.ofPullback P j).lift e (algHomEquivSpec ψ) w)
  refine ⟨⟨φ, hφ, hS⟩, ?_⟩
  have h' := MapOver.lift_hom_fst (MapOver.ofPullback P j) e (algHomEquivSpec ψ) w
  rw [hm] at h'
  rw [point, ← cancel_epi r'.iso.hom, Iso.hom_inv_id_assoc]
  exact h'

/-- A map of torsors gives a map of the affine restrictions. -/
theorem exists_hom (r : AffineRestriction P j) (r' : AffineRestriction P₁ j') {ψ : S →ₐ[k] S'}
    {f : Y' ⟶ Y} (e : MapOver f P₁ P) (w : algHomEquivSpec ψ ≫ j = j' ≫ f) :
    ∃ φ : AffineTorsor.Hom ψ r.torsor r'.torsor,
      algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ e.hom := by
  obtain ⟨φ, hφ⟩ := r.exists_hom_of_mapOver r' ((MapOver.ofPullback P₁ j').comp e) w
  exact ⟨φ, hφ.trans (Category.assoc _ _ _).symm⟩

/-- Maps of affine restrictions are determined by their composites with the point. -/
theorem hom_ext (r : AffineRestriction P j) (r' : AffineRestriction P₁ j') {ψ : S →ₐ[k] S'}
    {φ φ' : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (h : algHomEquivSpec φ.toAlgHom ≫ r.point = algHomEquivSpec φ'.toAlgHom ≫ r.point) :
    φ = φ' := by
  obtain ⟨m, hm⟩ := r.isModel.exists_mapOver_of_algHom r'.isModel φ.toAlgHom φ.map_algebraMap
    φ.isEquivariant
  obtain ⟨m', hm'⟩ := r.isModel.exists_mapOver_of_algHom r'.isModel φ'.toAlgHom
    φ'.map_algebraMap φ'.isEquivariant
  have h' : m.hom ≫ P.pullbackFst j = m'.hom ≫ P.pullbackFst j := by
    rw [hm, hm', Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (r'.iso.hom ≫ ·) h
  have e := congrArg MapOver.hom ((MapOver.ofPullback P j).hom_ext_of_comp h')
  rw [hm, hm', cancel_epi, cancel_mono] at e
  exact AffineTorsor.Hom.ext (algHomEquivSpec.injective e)

end AffineRestriction

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor
