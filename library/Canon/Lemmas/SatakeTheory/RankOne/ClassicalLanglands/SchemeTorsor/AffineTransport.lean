import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Hecke.AffineRestriction

/-!
# Torsors on schemes isomorphic to affine ones

A torsor on a scheme with an isomorphism from `Spec S` is described by its affine torsor over `S`:
every affine torsor occurs, and the maps of torsors are the maps of affine torsors.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_affineRestriction_torsor_eq`
* `AlgebraicGeometry.SchemeTorsor.AffineRestriction.exists_mapOver`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HopfAlgebra

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

section Inverse

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}

/-- The inverse of a map of torsors over an isomorphism of the bases. -/
def MapOver.inverse [IsIso f] (m : MapOver f Q P) : MapOver (inv f) P Q :=
  m.lift (MapOver.idMap P rfl) (inv f) (IsIso.inv_hom_id f)

/-- The inverse followed by the map is the identity. -/
@[reassoc]
theorem MapOver.inverse_hom_comp [IsIso f] (m : MapOver f Q P) :
    m.inverse.hom ≫ m.hom = 𝟙 P.tot :=
  MapOver.lift_hom_fst ..

/-- A map of torsors over an isomorphism is an isomorphism. -/
theorem MapOver.isIso_hom [IsIso f] (m : MapOver f Q P) : IsIso m.hom :=
  IsPullback.isIso_fst_of_isIso m.isPullback inferInstance

end Inverse

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S] {S' : Type u} [CommRing S'] [Algebra k S']
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {P₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y'}

/-- **Every affine torsor describes a torsor on an isomorphic scheme.** -/
theorem exists_affineRestriction_torsor_eq [Algebra.FinitePresentation k H] [IsIso j]
    (T : AffineTorsor k H S) :
    ∃ (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) (r : AffineRestriction Q j),
      r.torsor = T := by
  have : Algebra.FinitePresentation S T.A := T.isTorsor.finitePresentation
  let Q₀ := ofAlgebra T.isAlgebraCoaction T.isTorsor
  let Q := Q₀.pullback (inv j)
  let m : MapOver (𝟙 _) Q₀ (Q.pullback j) :=
    (MapOver.ofPullback Q j).lift (MapOver.ofPullback Q₀ (inv j)).inverse (𝟙 _)
      (by rw [Category.id_comp, IsIso.inv_inv])
  have := m.isIso_hom
  exact ⟨Q, ⟨T, _, isModel_of_mapOver T m⟩, rfl⟩

namespace AffineRestriction

/-- On an isomorphic affine scheme the point is the whole torsor. -/
theorem isIso_point [IsIso j] (r : AffineRestriction P j) : IsIso r.point := by
  have : IsIso (P.pullbackFst j) := (MapOver.ofPullback P j).isIso_hom
  exact IsIso.comp_isIso

/-- **A map of affine torsors is a map of torsors.** -/
theorem exists_mapOver [IsIso j'] (r : AffineRestriction P j) (r' : AffineRestriction P₁ j')
    {ψ : S →ₐ[k] S'} (φ : AffineTorsor.Hom ψ r.torsor r'.torsor) {f : Y' ⟶ Y}
    (w : algHomEquivSpec ψ ≫ j = j' ≫ f) :
    ∃ e : MapOver f P₁ P, algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ e.hom := by
  obtain ⟨m, hm⟩ := r.isModel.exists_mapOver_of_algHom r'.isModel φ.toAlgHom φ.map_algebraMap
    φ.isEquivariant
  let a := (MapOver.ofPullback P₁ j').inverse
  refine ⟨(a.comp m).compOver (MapOver.ofPullback P j)
    (by rw [Category.assoc, w, IsIso.inv_hom_id_assoc]), ?_⟩
  have : IsIso (P₁.pullbackFst j') := (MapOver.ofPullback P₁ j').isIso_hom
  have ha : P₁.pullbackFst j' ≫ a.hom = 𝟙 _ := by
    rw [← cancel_mono (P₁.pullbackFst j'), Category.assoc, Category.id_comp]
    exact (congrArg (_ ≫ ·) (MapOver.ofPullback P₁ j').inverse_hom_comp).trans (Category.comp_id _)
  show _ = (r'.iso.inv ≫ P₁.pullbackFst j') ≫ (a.hom ≫ m.hom) ≫ P.pullbackFst j
  rw [point, hm]
  simp only [Category.assoc, reassoc_of% ha, Iso.inv_hom_id_assoc]

end AffineRestriction

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
