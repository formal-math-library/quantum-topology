import Canon.Lemmas.MainEquivalence.Isogeny.InducedRootedMaps
import Canon.Lemmas.MainEquivalence.Isogeny.InducedRoots
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterLifts
import Canon.Lemmas.MainEquivalence.Isogeny.TransportedObjects
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints

/-!
# Lifting a chain with a lift of its outer part

A chain of modifications with a lift of its outer part along an isogeny is seen by the map to the
image of the lift.  When this map factors over the chain induced by a chain of the first group, over
the same operation and an isomorphism of algebras, the chain of the first group is a lift of the
whole: it gets square roots as its determinants are those of the induced chain.

## Main results

* `MainEquivalence.outerMap`: the map to the image of the lift of the outer part.
* `MainEquivalence.exists_rootedChain_over`: square roots for a chain of the first group.
* `MainEquivalence.not_mem_pointsOff_of_chain`: chains with such a factorisation lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke SatakeTheory.HeckeKernel
  ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (fiberProduct)

namespace MainEquivalence

/-- A point that maps to the image of one over a nonzero algebra lifts at a field. -/
theorem not_mem_pointsOff_of_hom {k : Type u} [Field k] {E P : ClassicalPrestack k}
    {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {b : P.obj} {a : E.obj} (m : b ⟶ Φ.obj a)
    (ha : Nontrivial (E.p.obj a)) : b ∉ pointsOff Φ := fun hb => by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (E.p.obj a)
  obtain ⟨a', n, hn⟩ := E.exists_lift a (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  refine (hb a' ?_).false (m ≫ Φ.map n)
  rw [IsHomLift.codomain_eq E.p (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) n]
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).1 hI

section OuterMap

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {hφ : DetTransfer.{u, u + 1} φ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X))}
  {hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))}
  {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}

/-- The map from a chain to the image of the lift of its outer part. -/
abbrev outerMap (b : (outerLifts hφ hL₁ hL₂ o).obj) :
    b.fst.1 ⟶ (rootedFunctor hφ X).obj b.snd.1 :=
  transportHom (RootedChainPoint.toBase k H₂ X) (exists_isHomLift_of_leftFibrations hL₂) o b.fst ≫
    b.iso.hom.1

/-- A chain maps to the image of a lift that is compatible with the lift of its outer part. -/
theorem nonempty_hom_toOuterLifts {b : (outerLifts hφ hL₁ hL₂ o).obj}
    {a : (localFibre hL₁ ρ).obj} (m : b.fst ⟶ (localFibreMap hφ hL₁ hL₂ ρ).obj a)
    (hm : IsIso ((RootedChainPoint.toBase k H₂ X).map m.1).2) (ν : a.1 ⟶ b.snd.1)
    (h : m.1 ≫ (rootedFunctor hφ X).map ν = outerMap b) :
    Nonempty (b ⟶ (toOuterLifts hφ hL₁ hL₂ o).obj a) := by
  obtain ⟨n, hn⟩ := exists_hom_to_transportObj (p := RootedChainPoint.toBase k H₁ X)
    (p' := RootedChainPoint.toBase k H₂ X) (G := rootedFunctor hφ X) (hG := rfl)
    (hlift := exists_isHomLift_of_leftFibrations hL₁)
    (hfac := existsUnique_factor_of_leftFibrations hL₁)
    (hlift' := exists_isHomLift_of_leftFibrations hL₂)
    (hfac' := existsUnique_factor_of_leftFibrations hL₂) (x := b.fst) (y := b.snd) b.iso m hm ν h
  exact ⟨⟨m, n, hn⟩⟩

/-- The operations under the map to the image of the lift. -/
theorem operation_outerMap (b : (outerLifts hφ hL₁ hL₂ o).obj) :
    ChainPoint.Hom.operation (RootedChainPoint.Hom.chain (outerMap b)) =
      eqToHom b.fst.2 ≫ o ≫ eqToHom b.snd.2.symm :=
  let p := RootedChainPoint.toBase k H₂ X
  let t := transportHom p (exists_isHomLift_of_leftFibrations hL₂) o b.fst
  (congrArg Prod.fst (p.map_comp t b.iso.hom.1)).trans ((congrArg₂ (· ≫ ·) (congrArg Prod.fst
    (map_transportHom p (exists_isHomLift_of_leftFibrations hL₂) o b.fst))
      (fiber_map_fst p b.iso.hom)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (o ≫ ·) (eqToHom_trans _ _))))))

/-- The algebras under the map to the image of the lift are isomorphic. -/
theorem isIso_map_outerMap (b : (outerLifts hφ hL₁ hL₂ o).obj) :
    IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (outerMap b))) := by
  let p := RootedChainPoint.toBase k H₂ X
  have hR := exists_isHomLift_of_leftFibrations hL₂
  have i₁ : IsIso (p.map b.iso.hom.1).2 := by
    have : IsIso b.iso.hom.1 := ⟨b.iso.inv.1, congrArg Subtype.val b.iso.hom_inv_id,
      congrArg Subtype.val b.iso.inv_hom_id⟩
    exact inferInstanceAs (IsIso ((p ⋙ CategoryTheory.Prod.snd _ _).map b.iso.hom.1))
  refine (congrArg IsIso ((congrArg Prod.snd (p.map_comp (transportHom p hR o b.fst)
    b.iso.hom.1)).trans (congrArg (· ≫ (p.map b.iso.hom.1).2) (congrArg Prod.snd
      (map_transportHom p hR o b.fst))))).mpr ?_
  exact @IsIso.comp_isIso _ _ _ _ _ (eqToHom (transportObj_snd p hR o b.fst)) _ inferInstance i₁

end OuterMap

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  {hφ : DetTransfer.{u, u + 1} φ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A chain has roots** if a chain with roots maps to the chain that it induces. -/
theorem exists_rootedChain_over (hH₂ : IsReductive k H₂) {E : RootedChainPoint.{u, u + 1} k H₂ X}
    {P : ChainPoint.{u, u + 1} X (hopfGroup k H₁)} (χ : E.chain ⟶ (chainFunctor φ X).obj P) :
    ∃ (A : RootedChainPoint.{u, u + 1} k H₁ X) (h : A.chain = P)
      (n : E ⟶ (rootedFunctor hφ X).obj A),
        RootedChainPoint.Hom.chain n ≫ (chainFunctor φ X).map (eqToHom h) = χ := by
  have : Algebra.FinitePresentation k H₂ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨B, m, e, hm⟩ := exists_rootedChainPoint_over (invertible_runDet_chainPoint (X := X) hH₂)
    (fun {_ _} g {_ _} h => exists_runPushMap hH₂ g h)
    (fun Q {_ _ _} h => (RunMul.exists_bijective_runCompositeMap hH₂ Q h).imp fun _ h => h.2)
    (fun {_ _} g {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH₂ g h₁ h₂ h₃ h h') E χ
  obtain ⟨A, rfl, rfl⟩ := exists_rootedFunctor_obj_eq hφ e
  exact ⟨A, rfl, m, (congrArg (RootedChainPoint.Hom.chain m ≫ ·)
    ((chainFunctor φ X).map_id A.chain)).trans hm⟩

variable {hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X))}
  {hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))}
  {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}

/-- **A chain with a lift of its outer part lifts** if its map to the image factors over a chain of
the first group with its operation and its algebra. -/
theorem not_mem_pointsOff_of_chain (hH₂ : IsReductive k H₂) {b : (outerLifts hφ hL₁ hL₂ o).obj}
    {P : ChainPoint.{u, u + 1} X (hopfGroup k H₁)} (hP : Nontrivial P.algebra)
    (eP : P.operation = ρ) (c : P ⟶ b.snd.1.chain)
    (χ : b.fst.1.chain ⟶ (chainFunctor φ X).obj P)
    (ho : ChainPoint.Hom.operation χ = eqToHom (b.fst.2.trans eP.symm))
    (hm : IsIso (ChainPoint.Hom.map χ))
    (h : χ ≫ (chainFunctor φ X).map c = RootedChainPoint.Hom.chain (outerMap b)) :
    b ∉ pointsOff (toOuterLifts hφ hL₁ hL₂ o) := by
  obtain ⟨A, hA, n, hn⟩ := exists_rootedChain_over (hφ := hφ) hH₂ χ
  subst hA
  obtain rfl : RootedChainPoint.Hom.chain n = χ :=
    (Category.comp_id _).symm.trans ((congrArg (RootedChainPoint.Hom.chain n ≫ ·)
      ((chainFunctor φ X).map_id A.chain).symm).trans hn)
  let a : (localFibre hL₁ ρ).obj := ⟨A, eP⟩
  let m : b.fst ⟶ (localFibreMap hφ hL₁ hL₂ ρ).obj a :=
    ⟨n, IsHomLift.of_fac' _ _ _ b.fst.2 eP (ho.trans ((eqToHom_trans b.fst.2
      eP.symm).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)))⟩
  let w : (RootedChainPoint.toBase k H₂ X).obj ((rootedFunctor hφ X).obj A) ⟶
      (RootedChainPoint.toBase k H₂ X).obj ((rootedFunctor hφ X).obj b.snd.1) :=
    Prod.mkHom (ChainPoint.Hom.operation ((chainFunctor φ X).map c))
      (ChainPoint.Hom.map ((chainFunctor φ X).map c))
  obtain ⟨g, ⟨hg, hng⟩, -⟩ := existsUnique_factor_of_leftFibrations hL₂ n (outerMap b) w
    (Prod.ext (congrArg ChainPoint.Hom.operation h) (congrArg ChainPoint.Hom.map h))
  have hc : (chainFunctor φ X).map c = RootedChainPoint.Hom.chain g :=
    (LanglandsSpectral.ChainPoint.existsUnique_factor (RootedChainPoint.Hom.chain n)
      (RootedChainPoint.Hom.chain (outerMap b)) (ChainPoint.Hom.operation
        ((chainFunctor φ X).map c)) (ChainPoint.Hom.map ((chainFunctor φ X).map c))
          (congrArg ChainPoint.Hom.operation h) (congrArg ChainPoint.Hom.map h)).unique
            ⟨rfl, rfl, h⟩ ⟨congrArg Prod.fst hg, congrArg Prod.snd hg,
              congrArg RootedChainPoint.Hom.chain hng⟩
  obtain ⟨ν, -, hν⟩ := exists_rootedMap_eq hφ hc
  obtain ⟨l⟩ := nonempty_hom_toOuterLifts m hm ν ((congrArg (n ≫ ·) hν).trans hng)
  exact not_mem_pointsOff_of_hom l hP

end MainEquivalence
