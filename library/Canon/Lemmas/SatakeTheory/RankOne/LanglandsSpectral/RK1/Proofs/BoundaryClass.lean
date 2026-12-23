import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DerivedPointComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.RigidifiedDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DerivedHalf.CurveCover

/-!
# Positive deformations of rigidified local systems from a derived point

Let `R` be the local systems of rank one on a curve rigidified at a point, `O` a left fibration
corepresented over `k ⊕ k[1]` and connected over ordinary algebras, and `b : O ⟶ R` constant at
the ground field and not on the corepresenting point.  If the deformations of the constant family
over the `k ⊕ U[1]` are transports of one along linear maps, `b` gives all deformations in
positive degrees, each once.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.positiveComponents_of_generated`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open CommDGAlgCat
open SSet (overFibreMap leftFibrations hoObj)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Coalgebra.IsCocomm k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Positive deformations from one class.** -/
theorem positiveComponents_of_generated (hη : IsClassifyingStack k H η)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H))
    {J O : Over (animatedAlgebras k : SSet.{u + 1})} (hJ : leftFibrations J.hom)
    (hO : leftFibrations O.hom)
    (a : J ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
    (b : O ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
    (ha : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B)))
    (hJd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      ∀ z : Δ[0] ⟶ algebraFibre J B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hOd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre O B)))
    {c : (algebraFibre O (squareZeroShift k k k 1)) _⦋0⦌}
    (hc : InfinityCat.IsStronglyInitial ((pullback.fst _ _ : _ ⟶ O.left).app _ c))
    (hbk : ∀ o, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) o =
      SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _))
    (hne : SSet.mapπ₀ (overFibreMap b (resolvedPoint (squareZeroShift k k k 1))) (SSet.π₀.mk c) ≠
      SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _))
    (r₁ : SSet.π₀ (algebraFibre
      (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
      (squareZeroShift k k k 1)))
    (hr₁ : transportComponents (pathFibreProduct.leftFibrations_hom
        (mappingFibration.evalSection (pointSection p) Z.obj) e (localSystems X Z).property
        (leftFibrations_id _) Z.property) (projectionClass k 1) r₁ =
      SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _))
    (hgen : ∀ (U : Type u) [AddCommGroup U] [Module k U] [Module kᵐᵒᵖ U] [IsCentralScalar k U]
      (r : SSet.π₀ (algebraFibre
        (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
        (squareZeroShift k k U 1))),
      transportComponents (pathFibreProduct.leftFibrations_hom
          (mappingFibration.evalSection (pointSection p) Z.obj) e (localSystems X Z).property
          (leftFibrations_id _) Z.property) (projectionClass U 1) r =
        SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _) →
      ∃ v : k →ₗ[k] U, transportComponents (pathFibreProduct.leftFibrations_hom
          (mappingFibration.evalSection (pointSection p) Z.obj) e (localSystems X Z).property
          (leftFibrations_id _) Z.property) (resolvedClass (linearShift 1 v)) r₁ = r)
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ) :
    Function.Injective (SSet.mapπ₀
        (overFibreMap b (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))) ∧
      ∀ r o, Transports (resolvedClass
          (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) r
          ((overFibreMap b _).app _ o) →
        ∃ o', SSet.π₀.mk ((overFibreMap b
          (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))).app _ o') = SSet.π₀.mk r := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  have hR := pathFibreProduct.leftFibrations_hom
    (mappingFibration.evalSection (pointSection p) Z.obj) e (localSystems X Z).property
    (leftFibrations_id _) Z.property
  have hOu : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      Nonempty (Unique (SSet.π₀ (algebraFibre O B))) := fun B hB => by
    have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u + 1}
    have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u + 1})) :=
      HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.bijective_mapπ₀.2.subsingleton
    have := (hOd B hB).bijective_mapπ₀.1.subsingleton
    obtain ⟨o, -⟩ := (hOd B hB).bijective_mapπ₀.2
      (SSet.mapπ₀ (toUnit (Δ[0] : SSet.{u + 1}))
        (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0)))
    exact ⟨⟨⟨o⟩, fun _ => Subsingleton.elim _ _⟩⟩
  have hεd := mapπ₀_eq_sectionValue_of_ground hR hO b (rigidifiedUnit p e) hOu hbk
  obtain _ | n := n
  · obtain ⟨μ, hμl, hμr⟩ := exists_rigidifiedShears p e hη hv
    let _ : Module kᵐᵒᵖ N := Module.compHom N ((RingHom.id k).fromOpposite mul_comm)
    have : IsCentralScalar k N := ⟨fun _ _ => rfl⟩
    refine components_of_groundField T N hR hO b (m := 1)
      (fun T _ _ N _ _ _ _ _ _ _ _ => isLocalAlong_cone_rigidified p e hη _ 1 (.inl one_ne_zero))
      (fun B hB z => subsingleton_π₀_loops_of_overFibreMap hJ hR a B (ha B hB) (hJd B hB) z)
      hOu (exists_transports_pointSequence_one hO hc T N) ?_
    exact components_of_generated 1 hR hO b μ (rigidifiedUnit p e) hεd (fun A => hμl _)
      (fun A => hμr _) (SSet.π₀.mk c)
      (fun U _ _ _ _ o => exists_linearShift_transportComponents_eq hO hc U o) hne r₁ hr₁ hgen
  · have hm : 2 ≤ n + 1 + 1 := by omega
    have := subsingleton_π₀_squareZeroShift_of_two_le hO hc T N (j := (n + 1 + 1 : ℕ))
      (by exact_mod_cast hm)
    refine ⟨fun x y _ => Subsingleton.elim x y, fun r o hr => ?_⟩
    have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
    have hloop := isInitialOver_torsorArrows_of_finiteType hη
      (Translation.torsor (CommAlgCat.of k k))
    have hlZ := isPostnikovLocal_of_isClassifyingStack hT hη hloop
    obtain ⟨W, U₁, U₂, _, _, _, _, _, _, u, u', c₁, c₂, _, _, hpb, hcov, hW, h₁, h₂, q, hq⟩ :=
      exists_curveCover p
    have hconst : ∀ x y, Transports (resolvedClass
        (commQuotientMap (splitSquareZero k T N (n + 1 + 1 : ℕ)).isDGIdeal_ann)) x
          ((overFibreMap b _).app _ y) →
        SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv
          (constantsPoint e (𝟙 _) p (resolvedPoint (squareZeroShift k T N (n + 1 + 1 : ℕ))))) :=
      fun x y hxy => by
        refine π₀_mk_eq_constants_of_two_le η e hv hT hloop hη.2.1 hlZ hpb hcov hW h₁ h₂ q hq T N
          hm x hxy ?_
        rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk,
          hεd _ (fun i hi => splitSquareZero_quotient_discrete k T N _ i hi),
          π₀_mk_rigidifiedUnit]
        exact π₀_mk_fst_constantsPoint e (𝟙 _) p _
    obtain ⟨o', -⟩ := Transports.exists_right hO
      (resolvedClass (splitSection k T N (n + 1 + 1 : ℕ))) o
    obtain ⟨y, hy⟩ := Transports.exists_right hO (resolvedClass
      (commQuotientMap (splitSquareZero k T N (n + 1 + 1 : ℕ)).isDGIdeal_ann)) o'
    exact ⟨o', (hconst _ y (hy.map b)).trans (hconst r o hr).symm⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
