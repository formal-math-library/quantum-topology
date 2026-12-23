import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.LineToDeRham
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.LaurentModel
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.ProjectiveLineCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.Proofs.LineOverlap

/-!
# The maps of the overlap of two lines

The Laurent model has two maps from the polynomial line, sending the coordinate to mutually inverse
cycles.  They give two maps of affine prestacks `V₀₁ ⟶ V`, and, as maps from an affine prestack to
a discrete de Rham prestack are their values at the identity point, these lie over the two maps of
the de Rham prestack of units to that of the line.  Both squares are fibre products by paths.

## Main results

* `DerivedGeometry.Prestack.exists_specMap_edge`: the map of affine prestacks of a map of algebras.
* `DerivedGeometry.Prestack.exists_lineChartMaps`: the maps of the overlap, over the coordinate,
  and the two squares.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory CommDGAlgCat CoherentNerve

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A map of semifree algebras gives a map of affine prestacks, with an edge over it from the
identity point to the image of the identity point. -/
theorem exists_specMap_edge {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) :
    ∃ v : Spec ((toAnimated k).app _ (algebraVertex S)) ⟶
        Spec ((toAnimated k).app _ (algebraVertex R)),
      ∃ η : SSet.Edge (Spec.dgIdentityPoint (algebraVertex R))
          ((dgPointsMap v).app _ (Spec.dgIdentityPoint (algebraVertex S))),
        (dgPoints.algebra _).app _ η.edge = (algebraEdge φ).edge := by
  have := animatedAlgebras.quasicategory k
  let Y := Spec ((toAnimated k).app _ (algebraVertex R))
  let T := (toAnimated k).app _ (algebraVertex S)
  have hl : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨e, he₁, he⟩ := hl.exists_lift_edge (Spec.dgIdentityPoint (algebraVertex R))
    (algebraEdge φ).edge (algebraEdge φ).src_eq
  obtain ⟨⟨⟨p, S'⟩, hp⟩, hy⟩ : ∃ y, (dgPoints Y : SSet.{u + 1}).δ 0 e = y := ⟨_, rfl⟩
  obtain rfl : algebraVertex S = S' :=
    (algebraEdge φ).tgt_eq.symm.trans ((congrArg ((DGAlgebra k).δ 0) he.symm).trans
      ((δ_naturality_apply (dgPoints.algebra Y) 0 e).symm.trans
        (congrArg ((dgPoints.algebra Y).app _) hy)))
  obtain ⟨f, hf, hfp⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.2 (Spec T).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) p
    (hp.trans (Spec.proj_identityPoint _).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf),
    SSet.Edge.mk e he₁ (hy.trans (Subtype.ext (Prod.ext hfp.symm rfl))), he⟩

/-- An element over the reduced ring of a semifree algebra, as a point of a de Rham prestack. -/
abbrev elementPoint (F : CommAlgCat.{u} k ⥤ Type u) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (c : F.obj (LinePoints.residueRing R)) : (deRhamOfFunctor.obj F).points _⦋0⦌ :=
  ⟨(ComposableArrows.mk₀ (⟨LinePoints.residueRing R, c⟩ : F.Elements),
    (toAnimated k).app _ (algebraVertex R)), ComposableArrows.ext₀ rfl⟩

/-- An element over the reduced ring gives a map out of the affine prestack. -/
theorem exists_map_elementPoint (F : CommAlgCat.{u} k ⥤ Type u)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (c : F.obj (LinePoints.residueRing R)) :
    ∃ m : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ deRhamOfFunctor.obj F,
      (Hom.points m).app _ (Spec.identityPoint _) = elementPoint F R c := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf, hfp⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (deRhamOfFunctor.obj F).2 (Spec ((toAnimated k).app _ (algebraVertex R))).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) (elementPoint F R c)
    (Spec.proj_identityPoint _).symm
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), hfp⟩

/-- A map to the de Rham prestack of the line with the point of a cycle factors through a map of
functors as soon as the class of the cycle is the image of the element. -/
theorem eq_comp_map_of_pointAt {F : CommAlgCat.{u} k ⥤ Type u}
    (α : F ⟶ forget (CommAlgCat.{u} k)) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {g : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ (ClassicalPrestack.affineLine k).deRham}
    {m : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ deRhamOfFunctor.obj F}
    {c : F.obj (LinePoints.residueRing R)} {z : R.1.zeroCycles}
    (hg : (dgPointsMap g).app _ (Spec.dgIdentityPoint (algebraVertex R)) = LinePoints.pointAt R z)
    (hm : (Hom.points m).app _ (Spec.identityPoint _) = elementPoint F R c)
    (hc : α.app _ c = LinePoints.residue R z) : g = m ≫ deRhamOfFunctor.map α := by
  have := animatedAlgebras.quasicategory k
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isDiscreteLeftFibration_functorDeRham
      (forget (CommAlgCat.{u} k))).hom_ext_of_isStronglyInitial
      (InfinityCat.HomInitial.isStronglyInitial_identity _)
      ((Over.w _).trans (Over.w _).symm) ?_))
  change (Hom.points g).app _ (Spec.identityPoint _) =
    (Hom.points (deRhamOfFunctor.map α)).app _ ((Hom.points m).app _ (Spec.identityPoint _))
  rw [hm, show (Hom.points g).app _ (Spec.identityPoint _) = (LinePoints.pointAt R z).1.1 from
    congrArg (fun w : (dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ =>
      w.1.1) hg]
  exact Subtype.ext (Prod.ext (ComposableArrows.ext₀
    (congrArg (ClassicalPrestack.affineLine.point k _) hc.symm)) rfl)

/-- Inverse classes of homology have inverse classes in the reduced ring. -/
theorem residue_mul_residue [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {a b : R.1.zeroCycles}
    (h : CommDGAlgCat.toZeroHomology R.1 a * CommDGAlgCat.toZeroHomology R.1 b = 1) :
    LinePoints.residue R a * LinePoints.residue R b = 1 := by
  have e : piZeroClass (algebraVertex R) 0 a * piZeroClass (algebraVertex R) 0 b = 1 :=
    (map_mul (zeroHomologyEquiv (algebraVertex R) 0) _ _).symm.trans
      ((congrArg (zeroHomologyEquiv (algebraVertex R) 0) h).trans (map_one _))
  exact (map_mul (Ideal.Quotient.mk _) _ _).symm.trans ((congrArg _ e).trans (map_one _))

/-- The image of the inversion of units is the units. -/
theorem exists_inverseCoordinate_eq_iff (R : CommAlgCat.{u} k) (x : R) :
    (∃ h, (LineCover.inverseCoordinate k).app R h = x) ↔ IsUnit x := by
  refine ⟨fun ⟨h, e⟩ => ?_, fun hx => ⟨⟨Ring.inverse x, hx.ringInverse⟩, ?_⟩⟩
  · subst e
    exact (h.2 : IsUnit (h.1 : R)).ringInverse
  · obtain ⟨u, rfl⟩ := hx
    exact (congrArg Ring.inverse (Ring.inverse_unit u)).trans (Ring.inverse_unit u⁻¹)

/-- **The two maps of the overlap**, over the two maps of inverse units, with cartesian squares. -/
theorem exists_lineChartMaps {k : Type u} [Field k] [CharZero k] :
    ∃ (B : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (ψ₀ ψ₁ : (polynomialDGAlgebra k 1).1 ⟶ B.1) (t : zeroCycles (polynomialDGAlgebra k 1).1)
      (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
        (ClassicalPrestack.affineLine k).deRham)
      (v₀ v₁ : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶
        Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
      (q₀₁ : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶
        deRhamOfFunctor.obj (LineCover.unitPoints k).toFunctor),
      IsFlatMap ψ₀ ∧ IsFlatMap ψ₁ ∧
      (letI := (zeroHomologyMap ψ₀).toRingHom.toAlgebra
       IsLocalization.Away (CommDGAlgCat.toZeroHomology _ t) B.1.zeroHomology) ∧
      (letI := (zeroHomologyMap ψ₁).toRingHom.toAlgebra
       IsLocalization.Away (CommDGAlgCat.toZeroHomology _ t) B.1.zeroHomology) ∧
      (t.1 = MvPolynomial.X 0 ∧ zeroHomologyMap ψ₀ (CommDGAlgCat.toZeroHomology _ t) *
          zeroHomologyMap ψ₁ (CommDGAlgCat.toZeroHomology _ t) = 1) ∧
      (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
          LinePoints.pointAt (polynomialDGAlgebra k 1) t ∧
      Function.Bijective (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) t) :
        Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1)) ∧
      (∃ η : SSet.Edge (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
          ((dgPointsMap v₀).app _ (Spec.dgIdentityPoint (algebraVertex B))),
        (dgPoints.algebra _).app _ η.edge = (algebraEdge ψ₀).edge) ∧
      (∃ η : SSet.Edge (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
          ((dgPointsMap v₁).app _ (Spec.dgIdentityPoint (algebraVertex B))),
        (dgPoints.algebra _).app _ η.edge = (algebraEdge ψ₁).edge) ∧
      ∃ (w₀ : v₀ ≫ q = q₀₁ ≫ deRhamOfFunctor.map (LineCover.unitPoints k).ι)
        (w₁ : v₁ ≫ q = q₀₁ ≫ deRhamOfFunctor.map (LineCover.inverseCoordinate k)),
        IsPointwiseEquivalence (fibreProduct.lift v₀ q₀₁ w₀) ∧
          IsPointwiseEquivalence (fibreProduct.lift v₁ q₀₁ w₁) := by
  obtain ⟨B, ψ₀, ψ₁, t, ht, hf₀, hf₁, hl₀, hl₁, hmul⟩ := exists_laurent_model (k := k)
  obtain ⟨q, τ, hτ, hq, hbij⟩ := exists_lineToDeRham (k := k)
  obtain rfl : τ = t := Subtype.ext (hτ.trans ht.symm)
  obtain ⟨v₀, η₀, hη₀⟩ := exists_specMap_edge (R := polynomialDGAlgebra k 1) (S := B) ψ₀
  obtain ⟨v₁, η₁, hη₁⟩ := exists_specMap_edge (R := polynomialDGAlgebra k 1) (S := B) ψ₁
  let a₀ := LinePoints.residue B (zeroCyclesMap ψ₀ τ)
  let a₁ := LinePoints.residue B (zeroCyclesMap ψ₁ τ)
  have ha : a₀ * a₁ = 1 := residue_mul_residue hmul
  have hu : IsUnit a₀ := IsUnit.of_mul_eq_one _ ha
  obtain ⟨q₀₁, hq₀₁⟩ := exists_map_elementPoint (LineCover.unitPoints k).toFunctor B ⟨a₀, hu⟩
  have hpt : ∀ {ψ : (polynomialDGAlgebra k 1).1 ⟶ B.1}
      {v : Spec ((toAnimated k).app _ (algebraVertex B)) ⟶
        Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))}
      (η : SSet.Edge (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
        ((dgPointsMap v).app _ (Spec.dgIdentityPoint (algebraVertex B)))),
      (dgPoints.algebra _).app _ η.edge = (algebraEdge ψ).edge →
      (dgPointsMap (v ≫ q)).app _ (Spec.dgIdentityPoint (algebraVertex B)) =
        LinePoints.pointAt B (zeroCyclesMap ψ τ) := fun {ψ v} η hη => by
    rw [dgPointsMap_comp]
    exact LinePoints.eq_pointAt_of_edge ψ (η.map (dgPointsMap q)) hq
      ((app_app_eq_of_section (dgPointsMap_algebra q) η.edge).trans hη)
  have w₀ : v₀ ≫ q = q₀₁ ≫ deRhamOfFunctor.map (LineCover.unitPoints k).ι :=
    eq_comp_map_of_pointAt _ (hpt η₀ hη₀) hq₀₁ rfl
  have w₁ : v₁ ≫ q = q₀₁ ≫ deRhamOfFunctor.map (LineCover.inverseCoordinate k) :=
    eq_comp_map_of_pointAt _ (hpt η₁ hη₁) hq₀₁ (by
      change Ring.inverse a₀ = a₁
      rw [← hu.mul_right_inj, Ring.mul_inverse_cancel _ hu, ha])
  have : ∀ R, Mono ((LineCover.inverseCoordinate k).app R) := fun R =>
    (mono_iff_injective _).2 (LineCover.injective_inverseCoordinate k R)
  have : Mono (LineCover.inverseCoordinate k) := NatTrans.mono_of_mono_app _
  exact ⟨B, ψ₀, ψ₁, τ, q, v₀, v₁, q₀₁, hf₀, hf₁, hl₀, hl₁, ⟨hτ, hmul⟩, hq, hbij, ⟨η₀, hη₀⟩,
    ⟨η₁, hη₁⟩,
    w₀, w₁,
    isPointwiseEquivalence_lineOverlap (LineCover.unitPoints k).ι
      (fun R x => ⟨fun ⟨h, e⟩ => e ▸ h.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩) q τ hq ψ₀ hf₀ hl₀ v₀ q₀₁ w₀
      η₀ hη₀,
    isPointwiseEquivalence_lineOverlap (LineCover.inverseCoordinate k)
      exists_inverseCoordinate_eq_iff q τ hq ψ₁ hf₁ hl₁ v₁ q₀₁ w₁ η₁ hη₁⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
