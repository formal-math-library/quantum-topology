import Canon.Lemmas.MainEquivalence.Centre.PointCharacters
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.Projectors
import Canon.MainEquivalence.IsogenyHom

/-!
# Points of the kernel of an isogeny

The kernel of an isogeny lies in the centre, and it acts on crystals as the centre does.

## Main results

* `SatakeTheory.MainEquivalence.exists_centralAction_eq`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory HopfAlgebra
  ClassicalLanglands LanglandsStatement AlgebraicGeometry.SchemeTorsor
open scoped MonObj
open _root_.MainEquivalence.IsIsogeny (kernelHom)

namespace SatakeTheory.MainEquivalence

/-- The action of a point of a central subgroup depends on its image alone. -/
theorem bunCentre_eq_of_comp_eq {k : CommRingCat.{u}} {X F F' G : Over (Spec k)} [GrpObj F]
    [GrpObj F'] [GrpObj G] {j : F ⟶ G} {j' : F' ⟶ G} [IsMonHom j] [IsMonHom j']
    (hj : IsCentralPoint j) (hj' : IsCentralPoint j') {z : 𝟙_ (Over (Spec k)) ⟶ F}
    {z' : 𝟙_ (Over (Spec k)) ⟶ F'} (h : z ≫ j = z' ≫ j') :
    bunCentre (X := X) hj z = bunCentre hj' z' := by
  have key (A : BunPoint X G) {t t' : X ⊗ (algSpec k).obj (.op A.algebra) ⟶ G}
      (ht : IsCentralPoint t) (ht' : IsCentralPoint t') (e : t = t') :
      (A.torsor.translateBy ht).hom = (A.torsor.translateBy ht').hom := by
    subst e
    rfl
  have h' (A : BunPoint X G) : centralHom hj z A = centralHom hj' z' A :=
    BunPoint.Hom.ext rfl (key A (hj.comp (toUnit _ ≫ z)) (hj'.comp (toUnit _ ≫ z'))
      (by rw [Category.assoc, h, Category.assoc]))
  exact Subtype.ext (NatTrans.ext (funext h'))

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H Hd Λ Λ' : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ'] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {g : Λ' →+ Λ} (D : LanglandsDatum X P Pd)

/-- **The kernel of an isogeny lies in the centre**, and acts on crystals as the centre does. -/
theorem exists_centralAction_eq (hs : P.simpleRoots ⊆ g.range)
    (hj : IsCentralPoint (kernelInclusion P g)) (hZ : IsCentralPoint (centreMap P))
    (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k (Λ ⧸ g.range))) :
    ∃ z' : CentrePoints P,
      (∀ x : Λ, centreCharacter P x z' = pointCharacter (k := k) (x : Λ ⧸ g.range) z) ∧
        centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z D.isDetLine) z =
          D.centreAction hZ z' := by
  let p : Λ ⧸ AddSubgroup.closure P.simpleRoots →+ Λ ⧸ g.range :=
    QuotientAddGroup.map _ _ (.id Λ) ((AddSubgroup.closure_le _).2 hs)
  let q : AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots) →ₐ[k]
    AddMonoidAlgebra k (Λ ⧸ g.range) := AddMonoidAlgebra.mapDomainBialgHom k p
  refine ⟨z ≫ algHomEquivSpec q, fun x => Units.ext ?_, ?_⟩
  · have h : algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫
        z ≫ algHomEquivSpec q) = (algHomEquivSpec.symm (toUnit _ ≫ z)).comp q := by
      rw [Equiv.symm_apply_eq, algHomEquivSpec_comp, Equiv.apply_symm_apply, Category.assoc]
    rw [val_pointCharacter, h, val_pointCharacter, AlgHom.comp_apply]
    exact congrArg _ AddMonoidAlgebra.mapDomain_single
  · let r : AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots) :=
      AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' (.closure P.simpleRoots))
    have h : (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' g.range) :
        AddMonoidAlgebra k Λ →ₐ[k] _) = q.comp r := algHom_ext_single fun x => by simp [q, p, r]
    have h' : (kernelHom P g : H →ₐ[k] _) = q.comp (P.centreHom : H →ₐ[k] _) :=
      AlgHom.ext fun a => AlgHom.congr_fun h (P.torus a)
    refine congrArg (crystalCentre D.L) (Subtype.ext (bunCentre_eq_of_comp_eq hj hZ ?_))
    rw [Category.assoc]
    exact congrArg (z ≫ ·) ((congrArg algHomEquivSpec h').trans (algHomEquivSpec_comp _ _))

end SatakeTheory.MainEquivalence

end
