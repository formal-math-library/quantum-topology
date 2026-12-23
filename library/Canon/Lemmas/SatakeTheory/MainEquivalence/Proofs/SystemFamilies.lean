/-
Families of local systems over ordinary algebras.
-/
import Canon.Lemmas.InfinityCat.FibreVertices
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemMap

/-!
# Families of local systems are torsors with connection

Every affine family of local systems over an ordinary algebra is given by a torsor with connection.

## Main definitions and results

* `SatakeTheory.MainEquivalence.AffineFamily.IsGivenBy`: the family is given by a torsor.
* `SatakeTheory.MainEquivalence.IsSystemMap.exists_isGivenBy`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite ClassicalLanglands
  LanglandsStatement DerivedGeometry InfinityCat SSet

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}

/-- **Points over ordinary algebras are given by torsors with connection.** -/
theorem IsSystemMap.exists_isInvertibleEdge {η : classifyingPoints k H ⟶ BG.obj}
    {φ : SystemMap H X BG} (hφ : IsSystemMap η φ) {R : CommAlgCat.{u} k}
    {y : (localSystems X BG).points _⦋0⦌} (hy : (localSystems X BG).proj.app _ y =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    ∃ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (e : Edge y (φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩))),
        A.toBunPoint.algebra = R ∧ IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ψ, ρ, hρ, -, hρc, hψ, hφ⟩ := hφ
  have hq : leftFibrations (mappingFibration (schemeDeRham X).obj BG.obj).hom :=
    (localSystems X BG).property
  have hw := hφ.isWeakEquivalence_familyAt (hΦ := propertyTorsors_forget ⊤) (R := R)
    (x := Functor.Fiber.fiberInclusion) (hx := Functor.Fiber.fiberInclusion_comp_eq_const)
    (isEquivalence_toAnimated k) (fun _ => inferInstance) (schemeDeRham X).property hρc
    (fun _ => isLocalAlong_classicalPointsMap X
      (mappingFibration.leftFibrations_hom BG.property)) hψ
    (isEquivalence_curried_connectionTorsors ⊤ R fun _ _ => trivial)
  obtain ⟨A, e, he⟩ := hq.exists_isInvertibleEdge hy hw
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  exact ⟨A.1.obj, e.ofEq rfl ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst _ _ _) (op ⦋0⦌)) _).trans (congrArg (φ.left.app _)
      (ComposableArrows.ext₀ rfl))), A.2, isInvertibleEdge_of_edge_eq (f := e) rfl he⟩

/-- The family `F` is given by the torsor with connection `A`. -/
def AffineFamily.IsGivenBy (φ : SystemMap H X BG) {R : Type u} [CommRing R] [Algebra k R]
    (F : AffineFamily (localSystems X BG) R)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) : Prop :=
  ∃ E : Edge ((Prestack.Hom.points F.map).app _ F.point)
      (φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)), IsInvertibleEdge E

/-- **Families over ordinary algebras are given by torsors with connection.** -/
theorem IsSystemMap.exists_isGivenBy {η : classifyingPoints k H ⟶ BG.obj} {φ : SystemMap H X BG}
    (hφ : IsSystemMap η φ) {R : CommAlgCat.{u} k} (F : AffineFamily (localSystems X BG) R) :
    ∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      A.toBunPoint.algebra = R ∧ F.IsGivenBy φ A := by
  obtain ⟨A, e, hA, he⟩ := hφ.exists_isInvertibleEdge ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (Prestack.Hom.points_proj F.map) (op ⦋0⦌)) F.point).trans F.proj_point)
  exact ⟨A, hA, e, he⟩

end SatakeTheory.MainEquivalence
