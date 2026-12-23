import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.Grassmannian.Roots
import Canon.Lemmas.SatakeTheory.PointFibre.Classification

/-!
# The rational points of the fibre at a rational point

For a connected reductive group over an algebraically closed field of characteristic zero, two
rational points of the fibre of the Grassmannian with roots at a rational point are isomorphic
exactly when their points of the affine Grassmannian are equal: the gerbe of roots adds no
isomorphism classes of rational points to the affine Grassmannian.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 3.1.9.

## Main results

* `SatakeTheory.PointFibre.exists_lastSection`: the second bundle has a section.
* `SatakeTheory.PointFibre.nonempty_iso_iff_pointClass_eq`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement InfinityCat
open LanglandsTheory.ChainMoves (Disc)
open scoped PowerSeries

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
  (ht : IsUniformizerAt (ratPoint x) t)

include ht

/-- The second bundle of a rational point has a section on the disc. -/
theorem exists_lastSection {A : RootedGrassmannianPoint k H X 0}
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k) :
    ∃ s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot,
      s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _ := by
  let := uniquePoint A hA
  let c : (A.point.chain.algebra : Type u)⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
    AlgEquiv.ofAlgHom (PowerSeries.mapAlgHom e.hom.hom) (PowerSeries.mapAlgHom e.inv.hom)
      (AlgHom.ext fun f => PowerSeries.ext fun n => by
        simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
          AlgHom.id_apply]
        exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.inv_hom_id) _)
      (AlgHom.ext fun f => PowerSeries.ext fun n => by
        simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
          AlgHom.id_apply]
        exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) _)
  exact LanglandsTheory.exists_torsor_section
    ((functionsEquiv (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _)).trans c) _

variable [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]

/-- **The rational points of the fibre at a rational point are those of the affine
Grassmannian**, up to isomorphism. -/
theorem nonempty_iso_iff_pointClass_eq (hH : HopfAlgebra.IsReductive k H)
    (a b : (grassmannianGerbeAt (H := H) x).obj)
    (ea : a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k)
    (eb : b.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) :
    Nonempty (a ≅ b) ↔
      (torsorGrassmannian (hopfGroup k H)).map (ea ≪≫ eb.symm).hom
        (pointClass a.obj.obj ht a.property) = pointClass b.obj.obj ht b.property := by
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  let ra : k ≃+* A.point.chain.algebra := (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv
  let rb : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  constructor
  · rintro ⟨ψ⟩
    have hm : (ea ≪≫ eb.symm).hom = ψ.hom.hom.hom.hom.chain.map := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
      obtain ⟨c, rfl⟩ := (CommAlgCat.algEquivOfIso ea.symm).surjective r
      exact (((ea ≪≫ eb.symm).hom.hom.comp (CommAlgCat.algEquivOfIso ea.symm).toAlgHom).commutes
        c).trans ((ψ.hom.hom.hom.hom.chain.map.hom.comp
          (CommAlgCat.algEquivOfIso ea.symm).toAlgHom).commutes c).symm
    rw [hm]
    exact (pointClass_hom ht a.property b.property ψ.hom.hom.hom).symm
  intro hc
  obtain ⟨sA, hsA⟩ := exists_lastSection ht a.property ea
  obtain ⟨sB, hsB⟩ := exists_lastSection ht b.property eb
  have : IsLocalRing A.point.chain.algebra := ra.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩
  obtain ⟨f, hf, hfo, hfF⟩ :=
    exists_chainHom_of_pointClass_eq ht a.property b.property hsA hsB _ hc
  obtain ⟨φ, rfl⟩ := LanglandsTheory.Grassmannian.exists_hom_of_chainHom hH hsq f hfo
    (hfF (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation))
  let ψ : a ⟶ b := ObjectProperty.homMk (ObjectProperty.homMk φ)
  have hψ : (grassmannianGerbeAt (H := H) x).p.map ψ = (ea ≪≫ eb.symm).hom := hf
  have := (grassmannianGerbeAt (H := H) x).isStronglyCocartesian ψ
  have : IsIso ((grassmannianGerbeAt (H := H) x).p.map ψ) := hψ ▸ Iso.isIso_hom _
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (grassmannianGerbeAt (H := H) x).p
    ((grassmannianGerbeAt (H := H) x).p.map ψ) ψ
  exact ⟨asIso ψ⟩

end SatakeTheory.PointFibre

end
