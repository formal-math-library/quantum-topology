import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Proofs.AffineTrivial
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# Line bundles on a prestack are trivial near each point

Let `M` be a line bundle on a prestack over a field of characteristic zero.  Near each prime of the
ring of a point of the prestack there is a function outside the prime such that `M` is trivial on
every affine prestack mapping to a point where the function is invertible.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.3.1.4.

## Main results

* `SatakeTheory.Tori.exists_forall_isUnit_zeroHomologyMap`: edges of points as maps of dg algebras.
* `SatakeTheory.Tori.exists_forall_pullbackClass_eq_one`: the function.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CartesianMonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Edges of points are maps of dg algebras.**  The ring of a point is `H₀` of the algebra of a
dg point under it, and edges out of the point lift to dg points with the same map on `H₀`. -/
theorem exists_forall_isUnit_zeroHomologyMap {x : Y.points _⦋0⦌}
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : hoObj w.1.1 ≅ hoObj x) :
    ∃ α : (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ≃ₐ[k]
        pointRing (animatedAlgebras.piZero k) Y.proj x,
      ∀ {z : Y.points _⦋0⦌} (e : SSet.Edge x z) (w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (_ : hoObj w'.1.1 ≅ hoObj z),
        ∃ (ε : SSet.Edge w w') (φ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
            (algebraOf ((dgPoints.algebra Y).app _ w')).1),
          (dgPoints.algebra Y).app _ ε.edge = (algebraEdge φ).edge ∧
            ∀ r, IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom (α r)) →
              IsUnit (CommDGAlgCat.zeroHomologyMap φ r) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq a.hom
  have : IsIso (homMk c.toTruncated) := hc ▸ a.isIso_hom
  have hci : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj c) := isIso_homEquiv_map _ c
  refine ⟨(dgPoints.piZeroEquiv w).trans (CommAlgCat.algEquivOfIso
    (asIso (pointMap (animatedAlgebras.piZero k) Y.proj c))), fun {z} e w' b => ?_⟩
  obtain ⟨ε, hε⟩ := exists_dgPointsEdge_of_hom (isEquivalence_toAnimated k) (w := w) (w' := w')
    (a.hom ≫ homMk e.toTruncated ≫ b.inv)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
    (R := algebraOf ((dgPoints.algebra Y).app _ w)) (S := algebraOf ((dgPoints.algebra Y).app _ w'))
    (SSet.Edge.mk (ε.map (dgPoints.algebra Y)).edge
      ((ε.map (dgPoints.algebra Y)).src_eq.trans (CoherentNerve.eq_vertexOf_obj _))
      ((ε.map (dgPoints.algebra Y)).tgt_eq.trans (CoherentNerve.eq_vertexOf_obj _)))
  refine ⟨ε, φ, hφ.symm, fun r hr => ?_⟩
  let ε' : SSet.Edge w.1.1 w'.1.1 := ε.map ((dgPoints Y).ι ≫ fst _ _)
  obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq b.hom
  have : IsIso (homMk c'.toTruncated) := hc' ▸ b.isIso_hom
  have hci' : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj c') := isIso_homEquiv_map _ c'
  have hsq : pointMap (animatedAlgebras.piZero k) Y.proj ε' ≫
        pointMap (animatedAlgebras.piZero k) Y.proj c' =
      pointMap (animatedAlgebras.piZero k) Y.proj c ≫
        pointMap (animatedAlgebras.piZero k) Y.proj e :=
    homEquiv_map_comm _ (e := ε') (f := c') (e' := c) (f' := e)
      (((congrArg₂ (· ≫ ·) hε hc').trans ((Category.assoc _ _ _).trans
        (congrArg (a.hom ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) b.inv_hom_id).trans (Category.comp_id _)))))).trans
        (congrArg (· ≫ _) hc.symm))
  let β := CommAlgCat.algEquivOfIso (asIso (pointMap (animatedAlgebras.piZero k) Y.proj c'))
  have h : β (dgPoints.piZeroEquiv w' (CommDGAlgCat.zeroHomologyMap φ r)) =
      (pointMap (animatedAlgebras.piZero k) Y.proj e).hom
        ((pointMap (animatedAlgebras.piZero k) Y.proj c).hom (dgPoints.piZeroEquiv w r)) := by
    rw [← dgPoints.pointMap_piZeroEquiv ε hφ.symm ε' rfl r]
    exact ConcreteCategory.congr_hom hsq (dgPoints.piZeroEquiv w r)
  exact (isUnit_map_iff ((dgPoints.piZeroEquiv w').trans β) _).1 (h.symm ▸ hr)

/-- **Near each prime of a point a line bundle is trivial on affine prestacks.** -/
theorem exists_forall_pullbackClass_eq_one {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : IsLineBundle Y M) (x : Y.points _⦋0⦌)
    (q : Ideal (pointRing (animatedAlgebras.piZero k) Y.proj x)) [q.IsPrime] :
    ∃ r, r ∉ q ∧ ∀ {z : Y.points _⦋0⦌} (e : SSet.Edge x z),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom r) →
        ∀ {A : (animatedAlgebras k) _⦋0⦌} (g : Spec A ⟶ Y),
          (Hom.points g).app _ (Spec.identityPoint A) = z → pullbackClass g (sheafClass M) = 1 := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨w, ⟨a⟩⟩ := exists_dgPoint_iso Y x
  obtain ⟨α, hα⟩ := exists_forall_isUnit_zeroHomologyMap w a
  let R := algebraOf ((dgPoints.algebra Y).app _ w)
  have hR : (dgPoints.algebra Y).app _ w = algebraVertex R := CoherentNerve.eq_ofNerve_zero _
  have : (q.comap α).IsPrime := Ideal.IsPrime.comap (f := α)
  obtain ⟨f, hf, hfz⟩ := exists_forall_nonempty_value_iso_unit
    (isSymmetricMonoidal_qcohProj hq Y) hR hM (q.comap α)
  refine ⟨α f, hf, fun {z} e hu {A} g hz => ?_⟩
  subst hz
  -- a dg point under the identity of the affine prestack
  have := (Spec A).property.innerFibration
  have : Quasicategory (Spec A).points := quasicategory_of_innerFibration (Spec A).proj
  obtain ⟨w', ⟨i⟩⟩ := exists_dgPoint_iso (Spec A) (Spec.identityPoint A)
  have hw' : IsStronglyInitial w' := by
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq i.inv
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk c (hc ▸ i.symm.isIso_hom)
    exact isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) _
      ((HomInitial.isStronglyInitial_identity A).of_invStruct I)
  let z := (dgPointsMap g).app _ w'
  obtain ⟨ε, φ, hε, hφ⟩ := hα e z ((hoFunctor.map (Hom.points g)).toFunctor.mapIso i)
  let S := algebraOf ((dgPoints.algebra Y).app _ z)
  have hS : (dgPoints.algebra Y).app _ z = algebraVertex S := CoherentNerve.eq_ofNerve_zero _
  obtain ⟨j⟩ := hfz hS φ ε hε (hφ f hu)
  obtain ⟨u₁⟩ := nonempty_module_iso_unitObject _ hS j
  have hS' : (dgPoints.algebra (Spec A)).app _ w' = algebraVertex S := hS
  obtain ⟨u₂⟩ := nonempty_structureSheaf_module_iso_unitObject
    (isSymmetricMonoidal_qcohProj hq (Spec A)) hS'
  let P := (hoFunctor.map (pointValue hS')).toFunctor
  have : P.IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hS' hw')
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (underlyingPullback_comp_pointValue g hS' rfl hS) (op ⦋0⦌)) M
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf]
  exact sheafClass_eq_iff.2 ⟨P.preimageIso (eqToIso (congrArg hoObj e) ≪≫ u₁ ≪≫ u₂.symm)⟩

end SatakeTheory.Tori

end
