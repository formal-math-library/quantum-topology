import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FramePaths
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.DeRhamPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ParameterFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RationalPoints

/-!
# Points of a family of curves over the ground field

Let `S` be the affine prestack of an algebra that is the ground field.  Every point of `S × X_dR`
is the value of the tensor points at a rational point of `X`.  On a curve the rational point lies in
a chart.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_chartPoint`: charts at a rational point.
* `SatakeTheory.MainEquivalence.exists_edge_tensorPoint`: points of `S × X_dR`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsStatement SatakeTheory.CoarseFunctor
open DeRhamCrystal (parameters)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **Every rational point of a curve lies in a chart.** -/
theorem exists_hom_chartPoint [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (x : parameters (CommAlgCat.of k k) ⟶ X) :
    ∃ (q : ReductionPoint X) (_ : q ⟶ chartPoint k x), LanglandsStatement.IsChartPoint q := by
  obtain ⟨q, hq, hp⟩ := exists_isChartPoint (x.left (IsLocalRing.closedPoint k))
  have := hq.2
  have hr : Set.range x.left ⊆ Set.range (pointLift q).left := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum k) t (IsLocalRing.closedPoint k)]
  have hl := IsOpenImmersion.lift_fac (pointLift q).left x.left hr
  let l : parameters (CommAlgCat.of k k) ⟶ parameters q.1.obj :=
    Over.homMk (IsOpenImmersion.lift (pointLift q).left x.left hr) (by
      rw [← Over.w (pointLift q), ← Category.assoc, hl, Over.w x])
  obtain ⟨β, hβ⟩ := algHomEquivSpec.surjective l
  obtain ⟨f, -⟩ := exists_hom_of_comp_eq (x' := chartPoint k x) (reductionInclusion_pointLift q)
    (a' := x) rfl β ((congrArg (· ≫ pointLift q) hβ).trans (Over.OverMorphism.ext hl))
  exact ⟨q, f, hq⟩

/-- Rational points are points with values in the ground field. -/
theorem exists_parameters_left_eq (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ x : parameters (CommAlgCat.of k k) ⟶ X,
      @Eq (Spec (CommRingCat.of k) ⟶ X.left) x.left x₀.left := by
  have h₁ : (parameters (CommAlgCat.of k k)).hom = 𝟙 (Spec (CommRingCat.of k)) := Spec.map_id _
  obtain ⟨f, hf⟩ : ∃ f : Spec (CommRingCat.of k) ⟶ X.left, x₀.left = f := ⟨_, rfl⟩
  have h₂ : f ≫ X.hom = 𝟙 _ := (congrArg (· ≫ X.hom) hf.symm).trans (Over.w x₀)
  exact ⟨Over.homMk (U := parameters (CommAlgCat.of k k)) f (h₂.trans h₁.symm), hf.symm⟩

variable [CharZero k]

/-- The resolution of the ground field is initial. -/
theorem isStronglyInitial_resolvedPoints {A : CommAlgCat.{u} k}
    (hA : Function.Bijective (algebraMap k A)) :
    IsStronglyInitial ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)) := by
  have := quasicategory_dgAlgebra k
  let e : CommAlgCat.of k k ≅ A := CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k A) hA)
  have h : (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k k)) =
      algebraVertex (TrivialTorsors.resolvedGround k) :=
    congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  obtain ⟨I⟩ := ((isInvertibleEdge_edgeMk_of_isIso e.hom).map (resolvedPoints k)).nonempty_invStruct
  exact IsStronglyInitial.of_invStruct
    (h ▸ TrivialTorsors.isStronglyInitial_resolvedGround (k := k)) I

variable {S : Prestack k} {R : CommAlgCat.{u} k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}

/-- Points of `X_dR` are the charts of rational points. -/
theorem exists_isChartPoint_point (hP : IsTensorPoints R P) (c : point k ⟶ schemeDeRham X) :
    ∃ (x : parameters (CommAlgCat.of k k) ⟶ X) (z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌)
      (v : (dgPoints (prod S (point k)) : SSet.{u + 1}) _⦋0⦌), IsStronglyInitial z ∧
        SatakeTheory.CoarseFunctor.IsChartPoint R P (chartPoint k x) c z v := by
  obtain ⟨x₀, hx₀⟩ := exists_toPoint_comp_eq c
  obtain ⟨x, hx⟩ := exists_parameters_left_eq x₀
  obtain ⟨z, hz, h⟩ := exists_isStronglyInitial_rationalPoint hx₀ hx
  obtain ⟨v, hv⟩ := hP.exists_isChartPoint hz h
  exact ⟨x, z, v, hz, hv⟩

/-- **Points of `S × X_dR`** are the tensor points at rational points. -/
theorem exists_edge_tensorPoint (hP : IsTensorPoints R P)
    (hR : Function.Bijective (algebraMap k R)) (x : point k ⟶ prod S (schemeDeRham X)) :
    ∃ (x' : parameters (CommAlgCat.of k k) ⟶ X) (z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌),
      IsStronglyInitial z ∧ Nonempty (Edge ((dgPointsMap x).app _ z)
        (P.app (op ⦋0⦌) (nerveEquiv.symm (chartPoint k x')))) := by
  have := quasicategory_dgPoints (prod S (point k))
  obtain ⟨x', z, v, hz, hv⟩ := exists_isChartPoint_point hP (x ≫ prod.snd S (schemeDeRham X))
  let a : point k ⟶ prod S (point k) := prod.lift (x ≫ prod.fst _ _) (𝟙 _)
  have ha : a ≫ prod.map (𝟙 S) (x ≫ prod.snd S (schemeDeRham X)) = x := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.id_comp]
  obtain ⟨E⟩ := hv.isStronglyInitial.nonempty_edge ((dgPointsMap a).app _ z)
  have hv₀ : IsStronglyInitial ((dgPoints.algebra _).app _ v) := by
    rw [hv.isOverResolution]
    exact isStronglyInitial_resolvedPoints
      ((Algebra.TensorProduct.rid k k R).symm.bijective.comp hR)
  have hz₀ : IsStronglyInitial ((dgPoints.algebra _).app _ ((dgPointsMap a).app _ z)) := by
    have h : (dgPoints.algebra _).app _ ((dgPointsMap a).app _ z) =
        (dgPoints.algebra (point k)).app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra a) (op ⦋0⦌)) z
    rw [h]
    exact (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point z).2 hz
  have hE := isIso_homMk_of_algebra hz₀ hv₀ E
  obtain ⟨E', -⟩ := TwoCells.exists_homMk_eq (E := (dgPoints (prod S (point k)) : SSet.{u + 1}))
    (inv (HomotopyCategory.homMk E.toTruncated))
  refine ⟨x', z, hz, ⟨(E'.map (dgPointsMap (prod.map (𝟙 S) _))).ofEq ?_ hv.map_eq⟩⟩
  rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, ha]

end SatakeTheory.MainEquivalence

end
