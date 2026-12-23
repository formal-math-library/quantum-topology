import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeCrystals

/-!
# The powers of a curve are determined at a point

The de Rham prestack of a smooth integral scheme over an algebraically closed field of
characteristic zero is determined at every point.  This applies to the powers of a smooth connected
curve.

## Main results

* `SatakeTheory.Tori.isDeterminedAt_schemeDeRham`;
* `SatakeTheory.Tori.isDeterminedAt_tuplesDeRham`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsTheory
  LanglandsTheory.CrystalPoint LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- The reduced components of a resolved algebra. -/
theorem reducedPiZero_resolvedObj (A : CommAlgCat.{u} k) :
    nerveEquiv ((ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) (algebraVertex (resolvedObj k A))) =
      (resolvedReduction k).obj A := by
  let a : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm A
  rw [show algebraVertex (resolvedObj k A) = (resolvedPoints k).app _ a from
    algebraVertex_algebraOf ((resolvedPoints k).app _ a), ← NatTrans.comp_app_apply,
    resolvedPoints_reducedPiZero]
  rfl

/-- A point of a de Rham prestack over a resolved algebra is the algebra with a point in its
reduction. -/
theorem exists_dgPoint_eq {X : ClassicalPrestack k} {A : CommAlgCat.{u} k}
    {y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra X.deRham).app _ y = algebraVertex (resolvedObj k A)) :
    ∃ z : CrystalPoint X, z.alg = A ∧ dgPoint z = y := by
  let z : CrystalPoint X := ⟨A, ClassicalPrestack.classicalPointAt y,
    (ClassicalPrestack.obj_classicalPointAt hy).trans (reducedPiZero_resolvedObj A)⟩
  have ha := (algebra_dgPoint z).trans hy.symm
  refine ⟨z, rfl, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ha)⟩
  · have e : toDgPoints X ≫ ClassicalPrestack.classicalPoints X = nerveMap (toPoint X) :=
      ((reassoc_of% (isPullback_dgPoints X.deRham).lift_fst _ _ (toDeRham_proj X)) _).trans
        ((isPullback_fibreProduct _ _).lift_fst _ _ (nerveMap_toPoint_proj X))
    have h : ∀ w : CrystalPoint X, ClassicalPrestack.classicalPointAt (dgPoint w) = w.pt :=
      fun w => congrArg nerveEquiv
        (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (nerveEquiv.symm w))
    exact nerveEquiv.injective (h z)
  · exact (dgPoint z).2.trans ((congrArg ((toAnimated k).app _) ha).trans y.2.symm)

/-- Morphisms with the same pullback have the same values at the points that come from there. -/
theorem valueFunctor_map_eq_of_pullback {Y Z : Prestack k} (f : Y ⟶ Z)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (h : (dgPointsMap f).app _ y = z) (hz : (dgPoints.algebra Z).app _ z = algebraVertex R)
    {M N : qcohHo.obj (op Z)} {φ ψ : M ⟶ N}
    (hφ : (sheafPullback f).map φ = (sheafPullback f).map ψ) :
    (valueFunctor hz).map φ = (valueFunctor hz).map ψ := by
  exact (map_eq_iff_of_iso (eqToIso (congrArg Cat.Hom.toFunctor
    ((congrArg hoFunctor.map (underlyingPullback_comp_pointValue f hy h hz)).symm.trans
      (hoFunctor.map_comp _ _)))) φ ψ).2 (congrArg (valueFunctor hy).map hφ)

/-- Being determined at points passes along isomorphisms. -/
theorem IsDeterminedAt.of_isIso {Y Z : Prestack k} (e : Y ⟶ Z) [IsIso e] {I : Type*}
    {y : I → (point k ⟶ Y)} (h : IsDeterminedAt Z fun i => y i ≫ e) : IsDeterminedAt Y y := by
  intro N hN f g hfg
  have := isEquivalence_sheafPullback_of_isIso (inv e)
  refine (sheafPullback (inv e)).map_injective (h.eq_of_iso
    (eqToIso (sheafPullback_unitSheaf (inv e))) (connectiveHo_pullback (inv e) hN) fun i => ?_)
  have hi : (y i ≫ e) ≫ inv e = y i := by simp
  exact (map_eq_iff_of_iso (eqToIso ((congrArg sheafPullback hi).symm.trans
    (sheafPullback_comp _ _))) f g).1 (hfg i)

variable [IsAlgClosed k]

/-- **The de Rham prestack of a smooth integral scheme is determined at every point.** -/
theorem isDeterminedAt_schemeDeRham {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsSeparated X.hom] [IsIntegral X.left] (x : point k ⟶ (schemeDeRham k).obj X) :
    IsDeterminedAt ((schemeDeRham k).obj X) fun _ : Unit => x := by
  intro N hN f g h
  have key : ∀ A : CommAlgCat.{u} k, Function.Bijective (algebraMap k A) → f = g := fun A hA => by
    let a := algebraVertex (resolvedObj k A)
    let p : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _ a, a), rfl⟩
    obtain ⟨z, rfl, hz⟩ := exists_dgPoint_eq (X := schemePrestack X) (y := (dgPointsMap x).app _ p)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra x) (op ⦋0⦌)) p)
    exact eq_of_agreeAt hN hA
      (valueFunctor_map_eq_of_pullback x (y := p) rfl hz.symm (algebra_dgPoint z) (h ()))
  exact key (CommAlgCat.of k k) Function.bijective_id

/-- **The powers of a smooth connected curve are determined at every point.** -/
theorem isDeterminedAt_tuplesDeRham {X : Over (Spec (CommRingCat.of k))}
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left] {K : Type u}
    [Finite K] (x : point k ⟶ tuplesDeRham X K) :
    IsDeterminedAt (tuplesDeRham X K) fun _ : Unit => x := by
  have := isIso_points_tuplesToPower X K
  let e := tuplesToPower X K
  have : IsIso ((Over.forget _).map e.hom) := this
  have : IsIso e.hom := isIso_of_reflects_iso e.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map e) := this
  have : IsIso e := isIso_of_fully_faithful (ObjectProperty.ι _) e
  obtain ⟨_, _⟩ := smooth_and_connectedSpace_power (X := X) (I := K)
  have := isIntegral_power (X := X) (I := K)
  have := property_power_hom (X := X) @IsSeparated inferInstance K
  exact .of_isIso e (isDeterminedAt_schemeDeRham (x ≫ e))

end SatakeTheory.Tori

end
