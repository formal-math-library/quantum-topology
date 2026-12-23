import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineToDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineConservative
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.CanonicalPoint

/-!
# An étale chart is a base change of the line

The fibre product of the affine line with a functor with étale coordinate, over the de Rham prestack
of the line, has the canonical crystal point of the functor as strongly initial dg point.

## Main results

* `SatakeTheory.HeckeUnit.exists_isStronglyInitial_chart`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CommDGAlgCat
open scoped Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.HeckeUnit

variable {k : Type u} [Field k] [CharZero k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {G : CommAlgCat.{u} k ⥤ Type u} {O : CommAlgCat.{u} k}
  {η₀ : G.obj O} (hη : ∀ B, Function.Bijective fun f : O ⟶ B => G.map f η₀)
  (α : G ⟶ forget (CommAlgCat.{u} k))
  (hα : (Polynomial.aeval (α.app O η₀ : O) : k[X] →ₐ[k] O).toRingHom.Etale)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

include hη hα hT in
/-- The canonical dg point of the fibre product of a line with an étale coordinate. -/
theorem exists_dgPoint_fibreProduct_line (hR : ∀ n ≠ 0, Subsingleton (R.1.homologyModule n))
    {t : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶
      (functorDeRham k).obj (forget (CommAlgCat.{u} k))} {τ : zeroRing R}
    (ht : Hom.points t ≫ functorDeRhamToReduced _ =
      animatedAlgebras.underPiZero _ ≫ nerveMap (reductionElements τ))
    (hτ : Function.Bijective (Polynomial.aeval τ : k[X] →ₐ[k] zeroRing R))
    {F : R.1 ⟶ (resolvedObj k O).1}
    (h : (zeroRingMap F).hom τ =
      ((resolvedPiZeroIso k).symm.app O ≪≫ eqToIso (ringAt_eq rfl).symm :
        O ≅ zeroRing (resolvedObj k O)).hom.hom (α.app O η₀)) :
    ∃ z : (dgPoints (fibreProduct t ((functorDeRham k).map α)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial z ∧ (dgPointsMap (fibreProduct.snd t ((functorDeRham k).map α))).app _ z =
        CrystalPoint.dgPoint (reductionPoint η₀) := by
  have he := isEtale_algebraEdge_of_coordinate hR
    (fun n hn => subsingleton_homologyModule_resolvedObj O hn) (F := F) hτ hα _ h
  obtain ⟨v, hv, hvB, hvG⟩ := exists_isStronglyInitial_fibreProduct_line hT hη α hα he ht hτ _ h
  exact ⟨⟨(v, algebraVertex (resolvedObj k O)), hvB⟩, isStronglyInitial_dgPoint_of_point hT _ hv,
    eq_dgPoint_reductionPoint η₀ rfl rfl hvG⟩

omit [CharZero k] in
/-- Equal elements have equal classes in the reduction, as one equation with the ring. -/
private theorem quotient_pair_eq {Z : Type*} {A : CommAlgCat.{u} k} {f g : Z → A}
    (h : ∀ z, f z = g z) :
    (⟨CommAlgCat.of k (A ⧸ nilradical A), fun z => Ideal.Quotient.mk _ (f z)⟩ :
      Σ A : CommAlgCat.{u} k, Z → A) =
      ⟨CommAlgCat.of k (A ⧸ nilradical A), fun z => Ideal.Quotient.mk _ (g z)⟩ :=
  congrArg (Sigma.mk _) (funext fun z => congrArg _ (h z))

omit [CharZero k] in
/-- The reduced ring with the residues of cycles is the reduction of `π₀` with their classes. -/
private theorem residue_eq [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (⟨LinePoints.residueRing R, LinePoints.residue R⟩ :
      Σ A : CommAlgCat.{u} k, R.1.zeroCycles → A) =
      ⟨CommAlgCat.of k (zeroRing R ⧸ nilradical (zeroRing R)), fun τ => Ideal.Quotient.mk _
        (animatedAlgebras.vertexPiZeroEquiv R (zeroCycleClass R.1 τ))⟩ :=
  (quotient_pair_eq fun τ => (animatedAlgebras.vertexPiZeroEquiv_zeroCycleClass R τ).symm :)

omit [CharZero k] in
/-- The point over the reduction of the point of a cycle is its class. -/
theorem functorDeRhamToReduced_pointAt [Algebra ℚ k] (τ : R.1.zeroCycles) :
    (functorDeRhamToReduced (forget (CommAlgCat.{u} k))).app (op ⦋0⦌)
        ((dgPoints.point _).app _ (LinePoints.pointAt R τ)) =
      nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ forget (CommAlgCat.{u} k))
        (reduction.obj (zeroRing R)) (Ideal.Quotient.mk _
          (animatedAlgebras.vertexPiZeroEquiv R (zeroCycleClass R.1 τ)))) :=
  functorDeRhamToReduced_eq (P := reduction.obj (zeroRing R))
    (congrArg (fun p : Σ A : CommAlgCat.{u} k, R.1.zeroCycles → A =>
      nerveEquiv.symm (Functor.elementsMk (forget (CommAlgCat.{u} k)) p.1 (p.2 τ))) (residue_eq R))

omit [CharZero k] in
/-- A coordinate of a quotient by the zero ideal is one. -/
theorem bijective_aeval_of_quotient {R : Type*} [CommRing R] [Algebra k R] {I : Ideal R} {t : R}
    (hI : Function.Injective (Ideal.Quotient.mk I))
    (h : Function.Bijective (Polynomial.aeval (Ideal.Quotient.mk I t) : k[X] →ₐ[k] R ⧸ I)) :
    Function.Bijective (Polynomial.aeval t : k[X] →ₐ[k] R) := by
  have e : (Ideal.Quotient.mkₐ k I).comp (Polynomial.aeval t) =
      Polynomial.aeval (Ideal.Quotient.mk I t) :=
    Polynomial.algHom_ext (by simp)
  refine (Function.Bijective.of_comp_iff' ⟨hI, Ideal.Quotient.mk_surjective⟩ _).1 ?_
  exact (congrArg (fun f : k[X] →ₐ[k] R ⧸ I => Function.Bijective f) e).mpr h

omit [CharZero k] in
/-- A cycle whose residue is a coordinate has a coordinate as class when `π₀` is reduced. -/
theorem bijective_aeval_zeroCycleClass [Algebra ℚ k] {τ : R.1.zeroCycles}
    (hinj : Function.Injective (Ideal.Quotient.mk (nilradical (zeroRing R))))
    (hτ : Function.Bijective (Polynomial.aeval (LinePoints.residue R τ) :
      k[X] →ₐ[k] LinePoints.residueRing R)) :
    Function.Bijective (Polynomial.aeval (animatedAlgebras.vertexPiZeroEquiv R
      (zeroCycleClass R.1 τ)) : k[X] →ₐ[k] zeroRing R) :=
  bijective_aeval_of_quotient hinj ((congrArg (fun p : Σ A : CommAlgCat.{u} k,
    R.1.zeroCycles → A => Function.Bijective (Polynomial.aeval (p.2 τ) : k[X] →ₐ[k] p.1))
      (residue_eq R)).mp hτ)

include hη hα hT in
/-- **The canonical dg point of the base change of a line with a coordinate.** -/
theorem exists_dgPoint_of_coordinate (hR : ∀ n ≠ 0, Subsingleton (R.1.homologyModule n))
    (hinj : Function.Injective (Ideal.Quotient.mk (nilradical (zeroRing R)))) {τ : R.1.zeroCycles}
    (hlift : ∀ z : (resolvedObj k O).1.zeroCycles, ∃ F : R.1 ⟶ (resolvedObj k O).1,
      zeroCyclesMap F τ = z)
    (hτ : Function.Bijective (Polynomial.aeval (LinePoints.residue R τ) :
      k[X] →ₐ[k] LinePoints.residueRing R))
    {q : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶
      (functorDeRham k).obj (forget (CommAlgCat.{u} k))}
    (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex R)) =
      LinePoints.pointAt R τ) :
    ∃ z : (dgPoints (fibreProduct q ((functorDeRham k).map α)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial z ∧ (dgPointsMap (fibreProduct.snd q ((functorDeRham k).map α))).app _ z =
        CrystalPoint.dgPoint (reductionPoint η₀) := by
  obtain ⟨F, hF⟩ := exists_zeroRingMap_eq hlift
    (((resolvedPiZeroIso k).symm.app O ≪≫ eqToIso (ringAt_eq rfl).symm :
        O ≅ zeroRing (resolvedObj k O)).hom.hom (α.app O η₀))
  exact exists_dgPoint_fibreProduct_line hT hη α hα hR
    (comp_functorDeRhamToReduced_eq hinj ((congrArg ((functorDeRhamToReduced _).app (op ⦋0⦌))
      (congrArg ((dgPoints.point _).app _) hq)).trans (functorDeRhamToReduced_pointAt τ)))
    (bijective_aeval_zeroCycleClass hinj hτ) hF

omit [CharZero k] in
/-- `π₀` is reduced where cycles are seen by their residues. -/
theorem injective_mk_nilradical_zeroRing [Algebra ℚ k]
    (h : Function.Injective fun a : R.1.zeroCycles => LinePoints.residue R a) :
    Function.Injective (Ideal.Quotient.mk (nilradical (zeroRing R))) :=
  Function.Injective.of_comp_right ((congrArg (fun p : Σ A : CommAlgCat.{u} k,
    R.1.zeroCycles → A => Function.Injective p.2) (residue_eq R)).mp h)
      ((animatedAlgebras.vertexPiZeroEquiv R).surjective.comp zeroCycleClass_surjective)

omit [CharZero k] in
/-- The polynomials in one variable have no homology outside degree zero. -/
theorem subsingleton_homologyModule_polynomial {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((polynomialDGAlgebra k 1).1.homologyModule n) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective n c
  have hz : z.1 = 0 := eq_zero_of_mem_degreeZeroDeg hn (mem_homogeneousCycles.1 z.2).1
  exact (congrArg _ (Subtype.ext hz : z = 0)).trans (map_zero _)

include hη hα hT in
/-- **An étale chart is the base change of the line over its de Rham prestack.** -/
theorem exists_isStronglyInitial_chart
    {q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
      (ClassicalPrestack.affineLine k).deRham} {τ : (polynomialDGAlgebra k 1).1.zeroCycles}
    (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
      LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
    (hτ : Function.Bijective
      (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
        Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1))) :
    ∃ z : (dgPoints (fibreProduct q ((functorDeRham k).map α)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial z ∧ (dgPointsMap (fibreProduct.snd q ((functorDeRham k).map α))).app _ z =
        CrystalPoint.dgPoint (reductionPoint η₀) :=
  exists_dgPoint_of_coordinate hT hη α hα (fun _ hn => subsingleton_homologyModule_polynomial hn)
    (injective_mk_nilradical_zeroRing LinePoints.bijective_residue.1)
    (LinePoints.exists_map_eq (LinePoints.bijective_aeval_of_residue τ hτ)) hτ hq

end SatakeTheory.HeckeUnit
