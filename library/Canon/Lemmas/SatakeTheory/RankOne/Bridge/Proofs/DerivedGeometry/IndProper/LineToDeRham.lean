import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.IndProper.LineKoszulRetraction
import Canon.Lemmas.InfinityCat.CorepresentedPairEdges
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.LocusKoszulDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.LineDeRhamEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndProper.Proofs.AdjointableOfRightAdjoint

/-!
# The line over its de Rham prestack is universally left adjointable

For a point of the de Rham prestack of the line over an affine derived scheme `Spec A`, the fibre
product with `Spec k[x]` is the locus in the product where the difference `f` of the coordinate
and the point is nilpotent.  The product has a strongly initial dg point over `T = R ⊗ k[x]`, and
`R → T[e]/(de = f)` is bijective on homology, so the end of an edge over `T → T[e]/(de = f)` goes
to a strongly initial dg point of `Spec A`.  Hence pullback to the fibre product has a left adjoint.

## Main results

* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_lineToDeRham`, with
  `DerivedGeometry.Prestack.exists_lineToDeRham`: such a map exists.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory CommDGAlgCat CoherentNerve

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u}

section Product

variable [CommRing k]

/-- The dg points of a product are the pairs of dg points over the same algebra. -/
theorem isPullback_dgPoints_product (X U : Prestack k) :
    IsPullback (dgPointsMap (fibreProduct.fst (toPoint X) (toPoint U)))
      (dgPointsMap (fibreProduct.snd (toPoint X) (toPoint U)))
      (dgPoints.algebra X) (dgPoints.algebra U) := by
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k)))
  have : IsIso (dgPoints.algebra (Prestack.point k)) :=
    (isPullback_dgPoints (Prestack.point k)).isIso_snd_of_isIso
  have hd := fibreProduct.isPullback_of_discrete isDiscreteLeftFibration_point (toPoint X)
    (toPoint U)
  have h := isPullback_dgPointsMap_of_points hd
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hd.w))
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (dgPoints.algebra (Prestack.point k)))
    (by simp) (by simp) (by simp [dgPointsMap_algebra]) (by simp [dgPointsMap_algebra])

/-- **Affine products are corepresented by the tensor product**, with the two edges. -/
theorem exists_isStronglyInitial_dgPoints_product [Algebra ℚ k] (X U : Prestack k)
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) (hy : IsStronglyInitial y)
    {P R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hxP : (dgPoints.algebra X).app _ x = algebraVertex P)
    (hyR : (dgPoints.algebra U).app _ y = algebraVertex R) :
    ∃ z : (dgPoints (Prestack.fibreProduct (toPoint X) (toPoint U)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial z ∧
      (∃ η : SSet.Edge y ((dgPointsMap (fibreProduct.snd (toPoint X) (toPoint U))).app _ z),
        (dgPoints.algebra U).app _ η.edge = (algebraEdge (R := R) (S := tensorSemifree R P)
          (CommDGAlgCat.tensorLeft R.1 P.1)).edge) ∧
      ∃ η : SSet.Edge x ((dgPointsMap (fibreProduct.fst (toPoint X) (toPoint U))).app _ z),
        (dgPoints.algebra X).app _ η.edge = (algebraEdge (R := P) (S := tensorSemifree R P)
          (CommDGAlgCat.tensorRight R.1 P.1)).edge := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints X
  have := quasicategory_dgPoints U
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hl : ∀ Y : Prestack k, SSet.leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_isStronglyInitial_binaryCoproduct_edges
    (C := (semifreeAlgebras k).Obj)
    (algebraMapHom (R := R) (S := tensorSemifree R P) (CommDGAlgCat.tensorLeft R.1 P.1))
    (algebraMapHom (R := P) (S := tensorSemifree R P) (CommDGAlgCat.tensorRight R.1 P.1))
    fun T d => bijective_sComp_tensor (R := R) (S := P) T d
  obtain ⟨z₀, hz₀, ⟨η₁, hη₁⟩, η₂, hη₂⟩ := leftFibrations.exists_isStronglyInitial_pullback_edges
    (hl U) (hl X) hy hx (a₁ := algebraVertex R) (a₂ := algebraVertex P)
    (c := algebraVertex (tensorSemifree R P)) hyR hxP
    (algebraEdge (R := R) (S := tensorSemifree R P) (CommDGAlgCat.tensorLeft R.1 P.1))
    (algebraEdge (R := P) (S := tensorSemifree R P) (CommDGAlgCat.tensorRight R.1 P.1)) hw hw₁ hw₂
  let e := ((isPullback_dgPoints_product X U).flip).isoPullback
  have : Quasicategory (dgPoints (Prestack.fibreProduct (toPoint X) (toPoint U)) : SSet.{u + 1}) :=
    quasicategory_dgPoints _
  have : Quasicategory (Limits.pullback (dgPoints.algebra U) (dgPoints.algebra X)) :=
    quasicategory_of_iso e
  have h₁ : (dgPointsMap (fibreProduct.snd (toPoint X) (toPoint U))).app _ (e.inv.app _ z₀) =
      (pullback.fst (dgPoints.algebra U) (dgPoints.algebra X)).app _ z₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((isPullback_dgPoints_product X U).flip.isoPullback_inv_fst) (op ⦋0⦌)) z₀
  have h₂ : (dgPointsMap (fibreProduct.fst (toPoint X) (toPoint U))).app _ (e.inv.app _ z₀) =
      (pullback.snd (dgPoints.algebra U) (dgPoints.algebra X)).app _ z₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((isPullback_dgPoints_product X U).flip.isoPullback_inv_snd) (op ⦋0⦌)) z₀
  exact ⟨e.inv.app _ z₀, (isEquivalence_of_isIso e.inv).isStronglyInitial_app hz₀,
    ⟨η₁.ofEq rfl h₁.symm, hη₁⟩, η₂.ofEq rfl h₂.symm, hη₂⟩

/-- A difference is a unit exactly when it is one modulo nilpotents. -/
theorem isUnit_mk_nilradical_sub_iff {A : Type*} [CommRing A] (a b : A) :
    IsUnit (Ideal.Quotient.mk (nilradical A) a - Ideal.Quotient.mk (nilradical A) b) ↔
      IsUnit (a - b) := by
  rw [← map_sub]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective h.unit⁻¹.val
  have hn : IsNilpotent ((a - b) * c - 1) :=
    mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [map_sub, map_mul, hc, map_one, h.mul_val_inv, sub_self]))
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- The point of the line under a point of its de Rham prestack. -/
abbrev lineObject (c : (ClassicalPrestack.affineLine k).deRham.points _⦋0⦌) :
    (ClassicalPrestack.affineLine k).obj :=
  (c.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0

/-- The points at which two maps to the de Rham prestack of the line differ by a unit. -/
def unitDifference {W : Prestack k} (p₁ p₂ : W ⟶ (ClassicalPrestack.affineLine k).deRham) :
    Set (W.points _⦋0⦌) :=
  {p | ∀ (B : CommAlgCat.{u} k) (a b : B),
    lineObject ((Hom.points p₁).app _ p) = ClassicalPrestack.affineLine.point k B a →
    lineObject ((Hom.points p₂).app _ p) = ClassicalPrestack.affineLine.point k B b →
      IsUnit (a - b)}

/-- At a dg point with images the points of `a` and `b`, the difference is a unit exactly when
its class is one. -/
theorem mem_unitDifference_iff [Algebra ℚ k] {W : Prestack k}
    {p₁ p₂ : W ⟶ (ClassicalPrestack.affineLine k).deRham}
    {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {a b : S.1.zeroCycles} (h₁ : (dgPointsMap p₁).app _ y = LinePoints.pointAt S a)
    (h₂ : (dgPointsMap p₂).app _ y = LinePoints.pointAt S b) :
    y ∈ dgPointsIn (unitDifference p₁ p₂) ↔ IsUnit (CommDGAlgCat.toZeroHomology S.1 (a - b)) := by
  have e₁ : lineObject ((Hom.points p₁).app _ y.1.1) =
      ClassicalPrestack.affineLine.point k (LinePoints.residueRing S) (LinePoints.residue S a) :=
    congrArg (fun w : (dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ =>
      lineObject w.1.1) h₁
  have e₂ : lineObject ((Hom.points p₂).app _ y.1.1) =
      ClassicalPrestack.affineLine.point k (LinePoints.residueRing S) (LinePoints.residue S b) :=
    congrArg (fun w : (dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ =>
      lineObject w.1.1) h₂
  have key : IsUnit (CommDGAlgCat.toZeroHomology S.1 (a - b)) ↔
      IsUnit (LinePoints.residue S a - LinePoints.residue S b) := by
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (isUnit_mk_nilradical_sub_iff _ _).symm
    · exact (congrArg IsUnit (map_sub (piZeroClass (algebraVertex S) 0) a b)).mp
        (h.map (zeroHomologyEquiv (algebraVertex S) 0))
    · exact (congrArg IsUnit ((zeroHomologyEquiv (algebraVertex S) 0).symm_apply_apply
        (CommDGAlgCat.toZeroHomology S.1 (a - b)))).mp
          (((congrArg IsUnit (map_sub (piZeroClass (algebraVertex S) 0) a b)).mpr h).map
            (zeroHomologyEquiv (algebraVertex S) 0).symm)
  refine ⟨fun h => key.2 (h _ _ _ e₁ e₂), fun h B a' b' ha hb => ?_⟩
  have ha' := e₁.symm.trans ha
  have hb' := e₂.symm.trans hb
  obtain rfl : LinePoints.residueRing S = B := congrArg (fun o => o.1) ha'
  obtain rfl : LinePoints.residue S a = a' := eq_of_heq (Sigma.mk.inj ha').2
  obtain rfl : LinePoints.residue S b = b' := eq_of_heq (Sigma.mk.inj hb').2
  exact key.1 h

/-- The image in the line of a dg point reached by two edges, one of them under a map. -/
theorem dgPointsMap_comp_eq_pointAt {W X : Prestack k} (p : W ⟶ X)
    (m : X ⟶ (ClassicalPrestack.affineLine k).deRham)
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {z y : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {P T S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : P.1 ⟶ T.1} {χ : T.1 ⟶ S.1}
    {c : zeroCycles P.1} (hx : (dgPointsMap m).app _ x = LinePoints.pointAt P c)
    (η : SSet.Edge x ((dgPointsMap p).app _ z))
    (hη : (dgPoints.algebra X).app _ η.edge = (algebraEdge φ).edge) (g : SSet.Edge z y)
    (hg : (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge) :
    (dgPointsMap (p ≫ m)).app _ y = LinePoints.pointAt S (zeroCyclesMap χ (zeroCyclesMap φ c)) := by
  refine LinePoints.eq_pointAt_of_edge χ (g.map (dgPointsMap (p ≫ m))) ?_
    ((app_app_eq_of_section (dgPointsMap_algebra (p ≫ m)) g.edge).trans hg)
  rw [dgPointsMap_comp]
  exact LinePoints.eq_pointAt_of_edge φ (η.map (dgPointsMap m)) hx
    ((app_app_eq_of_section (dgPointsMap_algebra m) η.edge).trans hη)

/-- A dg point of the product lies in the pairs with the same image when its two images agree. -/
theorem mem_dgPointsIn_sameImage_iff {X U V : Prestack k} (q : X ⟶ V) (t : U ⟶ V)
    (y : (dgPoints (Prestack.fibreProduct (toPoint X) (toPoint U)) : SSet.{u + 1}) _⦋0⦌) :
    y ∈ dgPointsIn (sameImage q t) ↔
      (dgPointsMap (fibreProduct.fst (toPoint X) (toPoint U) ≫ q)).app _ y =
        (dgPointsMap (fibreProduct.snd (toPoint X) (toPoint U) ≫ t)).app _ y :=
  ⟨fun h => Subtype.ext (Prod.ext h rfl),
    fun h => congrArg (fun v : (dgPoints V : SSet.{u + 1}) _⦋0⦌ => v.1.1) h⟩

end Product

section

variable [Field k] [CharZero k]

/-- The end of an edge whose composite with an edge out of a strongly initial dg point is over a
map bijective on homology goes to a strongly initial dg point. -/
theorem isStronglyInitial_dgPointsMap_of_isHomologyBijective {W U : Prestack k} (p : W ⟶ U)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {z v : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {R T S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ T.1} {χ : T.1 ⟶ S.1}
    (η : SSet.Edge y ((dgPointsMap p).app _ z))
    (hη : (dgPoints.algebra U).app _ η.edge = (algebraEdge φ).edge) (g : SSet.Edge z v)
    (hg : (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge)
    (h : IsHomologyBijective (φ ≫ χ)) : IsStronglyInitial ((dgPointsMap p).app _ v) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints U
  have hl : SSet.leftFibrations (dgPoints.algebra U) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints U) U.2
  obtain ⟨g', hg'⟩ := exists_edge_algebraEdge_comp hl η hη (g.map (dgPointsMap p))
    ((app_app_eq_of_section (dgPointsMap_algebra p) g.edge).trans hg)
  have hinv : (DGAlgebra k).IsInvertibleEdge ((dgPoints.algebra U).app _ g'.edge) := by
    rw [hg']
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 h.isInvertibleEdge_algebraEdge
  obtain ⟨I⟩ := hl.isInvertibleEdge_of_map hinv
  exact hy.of_invStruct (e := g') (I.ofEq rfl)

/-- The line has a map to its de Rham prestack given by the coordinate. -/
theorem exists_lineToDeRham :
    ∃ (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
        (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles),
      τ.1 = MvPolynomial.X 0 ∧
      (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
          LinePoints.pointAt (polynomialDGAlgebra k 1) τ ∧
        Function.Bijective
          (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
            Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1)) := by
  let P := polynomialDGAlgebra k 1
  let τ : P.1.zeroCycles := ⟨MvPolynomial.X 0, mem_degreeZeroDeg_zero _, rfl⟩
  have := animatedAlgebras.quasicategory k
  obtain ⟨m, hm, hmx⟩ := leftFibrations.exists_map_of_isStronglyInitial
    (ClassicalPrestack.affineLine k).deRham.2 (Spec ((toAnimated k).app _ (algebraVertex P))).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) (LinePoints.pointAt P τ).1.1
    ((LinePoints.pointAt P τ).2.trans (Spec.proj_identityPoint _).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk m hm), τ, rfl, Subtype.ext (Prod.ext hmx rfl), ?_⟩
  let res : P.1.zeroCycles →ₐ[k] LinePoints.residueRing P :=
    (Ideal.Quotient.mkₐ k _).comp (piZeroClass (algebraVertex P) 0)
  have hres : Function.Bijective res := LinePoints.bijective_residue
  have hu : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) =
      ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm : _ →ₐ[k] _) :=
    Polynomial.algHom_ext (by simp [MvPolynomial.uniqueAlgEquiv])
  have hval : ∀ p : Polynomial k, (Polynomial.aeval τ p : P.1.zeroCycles).1 =
      ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm p : MvPolynomial (Fin 1) k) := fun p =>
    (Polynomial.aeval_algHom_apply (zeroCycles P.1).val τ p).symm.trans (DFunLike.congr_fun hu p :)
  have hτ : Function.Bijective (Polynomial.aeval τ : Polynomial k →ₐ[k] P.1.zeroCycles) :=
    ⟨fun a b h => (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.injective
      ((hval a).symm.trans ((congrArg Subtype.val h).trans (hval b))), fun c => by
      obtain ⟨p, hp⟩ := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective c.1
      exact ⟨p, Subtype.ext ((hval p).trans hp)⟩⟩
  exact (congrArg Function.Bijective (funext fun p => (Polynomial.aeval_algHom_apply res τ p) :
    (Polynomial.aeval (LinePoints.residue P τ) : Polynomial k → _) = res ∘ Polynomial.aeval τ)).mpr
      (hres.comp hτ)

end

variable [Field k] [CharZero k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]
  [∀ X : Prestack k, HasShift (qcohHo.obj (op X)) ℤ]
  [∀ X : Prestack k, Preadditive (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasZeroObject (qcohHo.obj (op X))]
  [∀ (X : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op X)) n).Additive]
  [∀ X : Prestack k, Pretriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasCoproducts.{u} (qcohHo.obj (op X))]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).CommShift ℤ]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).IsTriangulated]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y) (J : Type u),
    Limits.PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

/-- **The line over its de Rham prestack is universally left adjointable.**  The map is given by
a coordinate, the point to which it sends the identity point. -/
theorem isUniversallyLeftAdjointable_lineToDeRham
    (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
      (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
    (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
      LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
    (hτ : Function.Bijective
      (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
        Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1))) :
    IsUniversallyLeftAdjointable q := by
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hV : IsDiscreteLeftFibration (ClassicalPrestack.affineLine k).deRham.proj :=
    isDiscreteLeftFibration_functorDeRham (forget (CommAlgCat.{u} k))
  refine IsUniversallyLeftAdjointable.of_isRightAdjoint hT fun A t =>
    isRightAdjoint_sheafPullback_snd_of_discrete hV ?_
  let P := polynomialDGAlgebra k 1
  let X := Spec ((toAnimated k).app _ (algebraVertex P))
  let U := Spec A
  let W := Prestack.fibreProduct (toPoint X) (toPoint U)
  let p₁ := fibreProduct.fst (toPoint X) (toPoint U)
  let p₂ := fibreProduct.snd (toPoint X) (toPoint U)
  have hl : ∀ Y : Prestack k, SSet.leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  let x := Spec.dgIdentityPoint (algebraVertex P)
  have hx : IsStronglyInitial x :=
    isStronglyInitial_dgPoint_of_point hT X (InfinityCat.HomInitial.isStronglyInitial_identity _)
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_dgPoints_of_point hT
    (Y := U) ⟨_, InfinityCat.HomInitial.isStronglyInitial_identity A⟩
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra U).app _ y)
  obtain ⟨b, hb⟩ := LinePoints.exists_eq_pointAt (R := R) (y := (dgPointsMap t).app _ y)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra t) (op ⦋0⦌)) y).trans
      hR.symm)
  obtain ⟨z, hz, ⟨η₂, hη₂⟩, η₁, hη₁⟩ :=
    exists_isStronglyInitial_dgPoints_product X U hx hy (P := P) (R := R) rfl hR.symm
  let T := tensorSemifree R P
  let f : zeroCycles T.1 := LineKoszul.difference R.1 (τ.1 : MvPolynomial (Fin 1) k) b
  let c₁ : zeroCycles T.1 := zeroCyclesMap (CommDGAlgCat.tensorRight R.1 P.1) τ
  let c₂ : zeroCycles T.1 := zeroCyclesMap (CommDGAlgCat.tensorLeft R.1 P.1) b
  have hf : f = c₁ - c₂ := rfl
  have hzT : (dgPoints.algebra W).app _ z = algebraVertex T := by
    rw [← app_app_eq_of_section (dgPointsMap_algebra p₂) z]
    exact (η₂.map (dgPoints.algebra U)).tgt_eq.symm.trans ((congrArg _ hη₂).trans
      (algebraEdge (R := R) (S := T) (CommDGAlgCat.tensorLeft R.1 P.1)).tgt_eq)
  -- the images of a point of the product are the points of the two images of the cycles
  have himg : ∀ (y' : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y')
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
      (dgPointsMap (p₁ ≫ q)).app _ y' = LinePoints.pointAt S' (zeroCyclesMap χ c₁) ∧
        (dgPointsMap (p₂ ≫ t)).app _ y' = LinePoints.pointAt S' (zeroCyclesMap χ c₂) := by
    intro y' g S' χ hg
    exact ⟨dgPointsMap_comp_eq_pointAt p₁ q hq η₁ hη₁ g hg,
      dgPointsMap_comp_eq_pointAt p₂ t hb η₂ hη₂ g hg⟩
  have hdiff : ∀ {S' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (χ : T.1 ⟶ S'.1) (a : Fin 1),
      zeroCyclesMap χ (![f] a) = zeroCyclesMap χ c₁ - zeroCyclesMap χ c₂ := fun χ a => by
    rw [Matrix.cons_val_fin_one, hf, map_sub]
  refine isRightAdjoint_sheafPullback_koszulLocus (W := W) (T := T) (f := f) (w := z)
    (O := unitDifference (p₁ ≫ q) (p₂ ≫ t)) p₂ hz hzT (sameImage_closed hV) ?_ ?_ ?_
  · intro y' g S' χ hg
    obtain ⟨h₁, h₂⟩ := himg y' g S' χ hg
    rw [mem_dgPointsIn_sameImage_iff, h₁, h₂, LinePoints.pointAt_eq_iff, Fin.forall_fin_one, hdiff,
      ← neg_sub (zeroCyclesMap χ c₁), map_neg, isNilpotent_neg_iff]
  · intro y' g S' χ hg
    obtain ⟨h₁, h₂⟩ := himg y' g S' χ hg
    rw [mem_unitDifference_iff h₁ h₂, Set.range_unique, Ideal.span_singleton_eq_top, hdiff]
  · intro v g hg
    exact isStronglyInitial_dgPointsMap_of_isHomologyBijective p₂ hy η₂ hη₂ g hg
      (isHomologyBijective_tensorLeft_koszulIncl (R := R.1)
        (LinePoints.bijective_aeval_of_residue τ hτ) b)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
