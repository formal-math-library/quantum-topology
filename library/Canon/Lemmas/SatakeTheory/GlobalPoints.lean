import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# Dg points of the global spaces with a given chain

Over an algebra without line bundles every operation and every tuple of points of the curve have a
chain with roots, that of the trivial bundle.  Every chain over the reduced components of a dg
algebra is the chain of a dg point.  Those of the ground field are a field.

## Main results

* `SatakeTheory.GlobalPoints.exists_chain`: chains with given points.
* `SatakeTheory.GlobalPoints.exists_dgPoint`: dg points with a given chain.
* `SatakeTheory.GlobalPoints.isField_ground`: the reduced components of the ground field.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsTheory.ColourChains
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.GlobalPoints

/-- Over an algebra without line bundles every chain has square roots at its cuts. -/
theorem exists_root {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L : StackLine (bunStack X G))
    (C : GlobalChain.{u, w} X G) [Subsingleton (CommRing.Pic C.algebra)] :
    ∃ A : RootedGlobalChain.{u, w} L, A.chain = C := by
  let M (c : GlobalCut C.operation) : ModuleCat C.algebra := L.module (C.cutBundle c.1 c.2)
  have : ∀ c, Module.Invertible C.algebra (M c) := fun c => L.invertible (C.cutBundle c.1 c.2)
  let e (c) : M c ≃ₗ[C.algebra] C.algebra :=
    (Module.Invertible.free_iff_linearEquiv.1 inferInstance).some
  let q (c) : C.algebra →ₗ[C.algebra] C.algebra →ₗ[C.algebra] M c :=
    (LinearMap.mul C.algebra C.algebra).compr₂ (e c).symm.toLinearMap
  have hq (c) : Function.Surjective (TensorProduct.lift (q c)) := fun y =>
    ⟨(1 : C.algebra) ⊗ₜ[C.algebra] e c y, by
      refine (TensorProduct.lift.tmul _ _).trans ?_
      exact (congrArg (e c).symm (one_mul (e c y))).trans ((e c).symm_apply_apply y)⟩
  exact ⟨⟨C, fun _ => ModuleCat.of C.algebra C.algebra,
    fun _ => inferInstanceAs (Module.Invertible C.algebra C.algebra), q, hq⟩, rfl⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

variable (L) in
/-- Every tuple of points over such an algebra has a chain with roots. -/
theorem exists_chain (ρ : ModuleOperation.{w}) {R : CommAlgCat.{u} k}
    [Subsingleton (CommRing.Pic R)] (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    ∃ (A : RootedGlobalChain.{u, w} L) (P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)),
      A.chain = constantChain ρ x P := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  let P := SchemeTorsor.trivial (hopfGroup k H) (X ⊗ testScheme R)
  have : Subsingleton (CommRing.Pic (constantChain ρ x P).algebra) := ‹_›
  obtain ⟨A, hA⟩ := exists_root L (constantChain ρ x P)
  exact ⟨A, P, hA⟩

/-! ## Dg points -/

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- The reduced components of a dg algebra. -/
abbrev reducedComponents (R : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) : ComposableArrows _ 0).left

/-- Every chain over the reduced components of a dg algebra is the chain of a dg point. -/
theorem exists_dgPoint (R : (DGAlgebra k) _⦋0⦌) (c : HeckeChain χ hχ)
    (h : ((HeckeChain.toBase χ hχ).obj c).2 = reducedComponents R) :
    ∃ y : Δ[0] ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ),
      y ≫ globalOperations χ hχ =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ((HeckeChain.toBase χ hχ).obj c).1) ∧
      y ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ c) ∧
      y ≫ pullback.snd _ _ = SSet.yonedaEquiv.symm R := by
  let z : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) _⦋0⦌ :=
    (ComposableArrows.mk₀ ((HeckeChain.toBase χ hχ).obj c).1, (toAnimated k).app _ R)
  let d : (nerve (HeckeChain χ hχ)) _⦋0⦌ := ComposableArrows.mk₀ c
  have h₀ : (reducedHeckeChains (k := k)).app _ z =
      (nerveMap (HeckeChain.toBase χ hχ)).app _ d :=
    ComposableArrows.ext₀ (Prod.ext rfl h.symm)
  have e : SSet.yonedaEquiv.symm z ≫ reducedHeckeChains (k := k) =
      SSet.yonedaEquiv.symm d ≫ nerveMap (HeckeChain.toBase χ hχ) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  let w : Δ[0] ⟶ (globalAutomorphicPoints χ hχ).left := pullback.lift _ _ e
  have hw : w ≫ (globalAutomorphicPoints χ hχ).hom = SSet.yonedaEquiv.symm z :=
    pullback.lift_fst _ _ e
  have e' : w ≫ globalAutomorphicPoints.toAlgebras χ hχ =
      SSet.yonedaEquiv.symm R ≫ toAnimated k := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hw).trans ?_)
    exact (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv_symm_comp R (toAnimated k)).symm
  refine ⟨pullback.lift _ _ e', ?_, ?_, pullback.lift_snd _ _ _⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ globalAutomorphicPoints.toOperation χ hχ) (pullback.lift_fst _ _ e')).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hw).trans
      (SSet.yonedaEquiv_symm_comp _ _))
  · exact (pullback.lift_fst_assoc _ _ e' _).trans (pullback.lift_snd _ _ e)

variable (k) in
/-- The reduced components of the ground field are a field. -/
theorem isField_ground [CharZero k] :
    IsField (reducedComponents (algebraVertex (groundSemifree k))) :=
  (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
    (AlgEquiv.quotientBot k k)).symm.trans
      ((nilradicalQuotientEquiv (zeroHomologyGroundEquiv k).symm).trans
        (reducedPiZeroEquiv (algebraVertex (groundSemifree k))))).symm.toMulEquiv.isField
          (Field.toIsField k)

end SatakeTheory.GlobalPoints

end
