import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.LineDeRhamEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.Proofs.SurjectionConservative

/-!
# Pullback from the de Rham line to the line detects zero sheaves

A cycle of degree zero of a semifree algebra is the image of a coordinate of the polynomial line
under some map of algebras, so every dg point of the de Rham prestack of the line is the image of
a dg point of the line.  The same holds after base change to a fibre product, so pullback of
sheaves along the base change of the map from the line detects zero sheaves.

## Main results

* `DerivedGeometry.LinePoints.exists_map_eq`: maps with a given value at a coordinate.
* `DerivedGeometry.Prestack.exists_dgPointsMap_eq_line`: the lifts of dg points.
* `DerivedGeometry.Prestack.isZero_of_pullback_mapLeft_line`: detection of zero sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A map out of the polynomial line can send a coordinate to any cycle of degree zero. -/
theorem LinePoints.exists_map_eq {τ : (polynomialDGAlgebra k 1).1.zeroCycles}
    (hτ : Function.Bijective (Polynomial.aeval (τ.1 : MvPolynomial (Fin 1) k) :
      Polynomial k →ₐ[k] MvPolynomial (Fin 1) k))
    {R : CommDGAlgCat.{u} k} (z : R.zeroCycles) :
    ∃ χ : (polynomialDGAlgebra k 1).1 ⟶ R, zeroCyclesMap χ τ = z := by
  let e := AlgEquiv.ofBijective _ hτ
  let h : MvPolynomial (Fin 1) k →ₐ[k] R.zeroCycles :=
    (Polynomial.aeval z).comp e.symm.toAlgHom
  refine ⟨ObjectProperty.homMk
    { toAlgHom := R.zeroCycles.val.comp h
      map_mem := fun {n x} hx => ?_
      map_d := fun x => (map_zero _).trans (h x).2.2.symm }, Subtype.ext ?_⟩
  · by_cases hn : n = 0
    · subst hn
      exact (h x).2.1
    · rw [eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
      exact zero_mem _
  · refine congrArg Subtype.val (show h τ.1 = z from ?_)
    have he : e.symm τ.1 = Polynomial.X :=
      e.injective ((e.apply_symm_apply _).trans (Polynomial.aeval_X _).symm)
    exact (congrArg (Polynomial.aeval z) he).trans (Polynomial.aeval_X _)

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
    (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
  (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
    LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
  (hτ : Function.Bijective
    (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
      Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1)))

include hq hτ

/-- **Every dg point of the de Rham line is the image of one of the line.** -/
theorem exists_dgPointsMap_eq_line
    (y : (dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ p : (dgPoints (Spec ((toAnimated k).app _
        (algebraVertex (polynomialDGAlgebra k 1)))) : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap q).app _ p = y := by
  let P := polynomialDGAlgebra k 1
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra _).app _ y)
  obtain ⟨z, rfl⟩ := LinePoints.exists_eq_pointAt hR.symm
  obtain ⟨χ, rfl⟩ := LinePoints.exists_map_eq (LinePoints.bijective_aeval_of_residue τ hτ) z
  let X := Spec ((toAnimated k).app _ (algebraVertex P))
  have hl : SSet.leftFibrations (dgPoints.algebra X) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2
  obtain ⟨d, hd, hda⟩ := hl.exists_lift_edge (Spec.dgIdentityPoint (algebraVertex P))
    (algebraEdge (R := P) (S := R) χ).edge (algebraEdge (R := P) (S := R) χ).src_eq
  let g : SSet.Edge (Spec.dgIdentityPoint (algebraVertex P))
      ((dgPoints X : SSet.{u + 1}).δ 0 d) := SSet.Edge.mk d hd rfl
  exact ⟨(dgPoints X : SSet.{u + 1}).δ 0 d, LinePoints.eq_pointAt_of_edge χ
    (g.map (dgPointsMap q)) hq ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra q) (op ⦋1⦌)) d).trans hda)⟩

/-- **Pullback to the line over a fibre product with the de Rham line detects zero sheaves.** -/
theorem isZero_of_pullback_mapLeft_line {V S : Prestack k}
    (g : (ClassicalPrestack.affineLine k).deRham ⟶ V) (t : S ⟶ V)
    (hS : ∀ T : Prestack k, IsStableCategory (QCoh T : SSet.{u + 1}))
    (hdet : ∀ (T : Prestack k) (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (QCoh T : SSet.{u + 1})) (x : (QCoh T : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
        ∀ y : (dgPoints T : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation T y)
            ((underlyingEvaluation T y).app _ x)))
    (M : qcohHo.obj (op (Prestack.fibreProduct g t)))
    (hM : IsZero ((sheafPullback (fibreProduct.mapLeft (g := t) q rfl :
      Prestack.fibreProduct (q ≫ g) t ⟶ Prestack.fibreProduct g t)).obj M)) :
    IsZero M := by
  obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  refine (isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) F).2 fun y n a => ?_
  let m : Prestack.fibreProduct (q ≫ g) t ⟶ Prestack.fibreProduct g t := fibreProduct.mapLeft q rfl
  have hz := (isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _)
    ((underlyingPullback m).app _ F)).1 hM
  have hsq := isPullback_dgPointsMap_of_points (fibreProduct.isPullback_fst_mapLeft q g t)
    (fibreProduct.mapLeft_fst q rfl).symm
  obtain ⟨p, hp⟩ := exists_dgPointsMap_eq_line q τ hq hτ
    ((dgPointsMap (fibreProduct.fst g t)).app _ y)
  obtain ⟨x, -, hx⟩ := ((Types.isPullback_iff _ _ _ _).1
    (hsq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 p y hp
  have h := hz x n
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    ((valueTuple_pullback m F x).trans (congrArg (valueTuple _ F) hx))).mp h a

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
