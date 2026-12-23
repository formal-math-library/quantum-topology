import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.PointValue
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ChartPoints
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalFamily

/-!
# Classical points of the de Rham prestack of a scheme

A rational point of a scheme is a map from the point to its de Rham prestack.  The initial dg point
goes to the rational point.  The classical point of an affine open subset is an open immersion.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isStronglyInitial_rationalPoint`: rational points.
* `SatakeTheory.CoarseFunctor.isOpenImmersion_chartPoint`: affine open subsets.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat Opposite
  Simplicial SSet LanglandsStatement
open DerivedGeometry.TrivialTorsors (isStronglyInitial_resolvedGround resolvedGround)
open DeRhamCrystal (parameters)
open LanglandsTheory.CrystalPoint (finiteTypePoints finiteTypePoints_algebra finiteTypePoints_natural
  schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **The initial dg point at a rational point** of a scheme. -/
theorem exists_isStronglyInitial_rationalPoint [CharZero k]
    {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {z₁ : point k ⟶ (schemePrestack X).deRham}
    (hz₁ : toPoint _ ≫ z₁ = (schemeDeRham k).map x₀) {x' : parameters (CommAlgCat.of k k) ⟶ X}
    (hx' : @Eq (Spec (CommRingCat.of k) ⟶ X.left) x'.left x₀.left) :
    ∃ z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial z ∧
      (dgPointsMap z₁).app (op ⦋0⦌) z =
        (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm (chartPoint k x')) := by
  let o : parameters (CommAlgCat.of k k) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Spec.map_id _).symm)
  let p := (finiteTypePoints _).app (op ⦋0⦌) (nerveEquiv.symm (chartPoint k o))
  have ev {A B : SSet.{u + 1}} {f g : A ⟶ B} (h : f = g) (a : A _⦋0⦌) : f.app _ a = g.app _ a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a
  refine ⟨(dgPointsMap (toPoint _)).app _ p, ?_, ?_⟩
  · refine (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point _).1 ?_
    have h : (dgPoints.algebra (point k)).app (op ⦋0⦌) ((dgPointsMap (toPoint _)).app _ p) =
        algebraVertex (resolvedGround k) :=
      (ev (dgPointsMap_algebra (toPoint _)) p).trans
        ((ev (finiteTypePoints_algebra _) (nerveEquiv.symm (chartPoint k o))).trans
          (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
            (ComposableArrows.ext₀ rfl)))
    exact h ▸ isStronglyInitial_resolvedGround (k := k)
  · refine (ev (dgPointsMap_comp _ z₁) p).symm.trans ?_
    refine (congrArg (fun f => (dgPointsMap f).app _ p) hz₁).trans ?_
    refine (ev (finiteTypePoints_natural x₀) _).symm.trans ?_
    refine congrArg ((finiteTypePoints X).app (op ⦋0⦌))
      (ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq ?_)))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Over.OverMorphism.ext ((Category.id_comp _).trans hx'.symm)))

/-- The inclusion of an affine open subset, up to an isomorphism. -/
private theorem isOpenImmersion_and_range_eq {Y T : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W)
    {f : T ⟶ Spec Γ(Y, W)} (hf : IsIso f) {g : T ⟶ Y} (h : f ≫ hW.fromSpec = g) :
    IsOpenImmersion g ∧ Set.range g = W := by
  subst h
  exact ⟨inferInstance, (congrArg SetLike.coe (Scheme.Hom.opensRange_comp_of_isIso f
    hW.fromSpec)).trans hW.range_fromSpec⟩

/-- **The classical point of an affine open subset** is an open immersion. -/
theorem isOpenImmersion_chartPoint {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] {W : X.left.Opens} (hW : IsAffineOpen W) (ψ : Γ(X.left, W) ≃+* A)
    {c : parameters (CommAlgCat.of k A) ⟶ X}
    (hc : c.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW.fromSpec) :
    IsOpenImmersion (chartPoint A c).2.left ∧ Set.range (chartPoint A c).2.left = W := by
  have : IsIso ((CommAlgCat.toReduction k).app (CommAlgCat.of k A)) := by
    have hb : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical A)) :=
      ⟨fun a b h => sub_eq_zero.1 (IsReduced.eq_zero _
        (mem_nilradical.1 (Ideal.Quotient.eq.1 h))), Ideal.Quotient.mkₐ_surjective _ _⟩
    exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ hb)).isIso_hom
  have : IsIso (ReductionPoint.reductionInclusion (CommAlgCat.of k A)) := inferInstance
  have h₁ : IsIso (ReductionPoint.reductionInclusion (CommAlgCat.of k A)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ReductionPoint.reductionInclusion _)))
  have h₂ : IsIso (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map ψ.toCommRingCatIso.hom))
  exact isOpenImmersion_and_range_eq hW (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hc.symm))

end SatakeTheory.CoarseFunctor

end
