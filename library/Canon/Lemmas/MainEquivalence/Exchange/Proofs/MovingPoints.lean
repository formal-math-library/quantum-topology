import Canon.Lemmas.MainEquivalence.Covectors.Proofs.TupleCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemePoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ShiftedValues

/-!
# Points of a prestack with a moving point of a curve

Let `w` be a point of a prestack `B`, over an affine scheme `Z`.  A point of a curve `X` and a point
of `Z` give a point of `B` with a point of `X`.  So crystals on `B × X` have restrictions to
`X × Z`.  Their integrals over `X`, restricted to `w`, are the direct images on `Z`.

## Main definition

* `SatakeTheory.MainEquivalence.movingPoints`: the map from `X × Z` to `B × X`.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalent_movingPoints`: restrictions to points.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_movingPoints`: integrals over the curve.
* `SatakeTheory.MainEquivalence.sheafClass_movingPoints`: products with crystals from the curve.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame
  SatakeTheory.CoarseFunctor.Joint
open CategoryTheory.Limits (BinaryFan)
open DerivedGeometry.Prestack (QCoh SheafClasses isStableCategory_qcoh pullbackClass schemeDeRham
  sheafClass sheafPullback underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap
  schemeDeRhamPrestackMap_id)

namespace SatakeTheory.MainEquivalence

section Restriction

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}

/-- **Restrictions of inverse images to points**, up to a map of points. -/
theorem areNaturallyEquivalent_pointFunctor_comp_of_hom
    (Φ : V.toBasedCategory ⥤ᵇ W.toBasedCategory) {a : V.obj} {z : W.obj} (m : Φ.obj a ⟶ z)
    {S : Over (Spec (CommRingCat.of k))}
    (e : (algSpec (CommRingCat.of k)).obj (op (V.p.obj a)) ⟶ S)
    (e' : (algSpec (CommRingCat.of k)).obj (op (W.p.obj z)) ⟶ S) [IsIso e] [IsIso e']
    (h : (algSpec (CommRingCat.of k)).map (W.p.map m).op ≫
      (algSpec (CommRingCat.of k)).map (eqToHom (Φ.w_obj a).symm).op ≫ e = e') :
    AreNaturallyEquivalent
      (underlyingPullback (deRhamMap Φ) ≫ underlyingPullback (deRhamMap (pointFunctor V e)))
      (underlyingPullback (deRhamMap (pointFunctor W e'))) := by
  have := (isStableCategory_qcoh (schemePointsPrestack S).deRham).quasicategory
  let i := (algSpec (CommRingCat.of k)).map (eqToHom (Φ.w_obj a).symm).op
  have hi : (algSpec (CommRingCat.of k)).map (eqToHom (Φ.w_obj a)).op ≫ i ≫ e = e := by
    rw [← Functor.map_comp_assoc, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₀ : underlyingPullback (schemeDeRhamPrestackMap (𝟙 S)) = 𝟙 _ :=
    (congrArg underlyingPullback (schemeDeRhamPrestackMap_id _)).trans
      (Prestack.underlyingPullback_id _)
  have h₁ : underlyingPullback (deRhamMap (pointFunctor W (i ≫ e))) ≫
      underlyingPullback (schemeDeRhamPrestackMap (𝟙 S)) =
        underlyingPullback (deRhamMap (pointFunctor W (i ≫ e))) :=
    (congrArg (underlyingPullback (deRhamMap (pointFunctor W (i ≫ e))) ≫ ·) h₀).trans
      (Category.comp_id _)
  exact (areNaturallyEquivalent_pointFunctor_comp Φ e (i ≫ e) hi).trans (h₁ ▸
    areNaturallyEquivalent_pointFunctor m (i ≫ e) e' (𝟙 S) ((Category.comp_id _).trans h.symm))

end Restriction

section Products

variable {k : Type u} [Field k] {Y V T Z W : Prestack k}

/-- The second factor of a product may be changed by an isomorphism. -/
theorem isIso_prodLift_comp {a : Z ⟶ V} {b : Z ⟶ W} (h : IsIso (Prestack.prod.lift a b))
    (κ : W ⟶ T) [IsIso κ] : IsIso (Prestack.prod.lift a (b ≫ κ)) := by
  have : IsIso (Prestack.prod.map (𝟙 V) κ) := by
    refine ⟨Prestack.prod.map (𝟙 _) (inv κ), ?_, ?_⟩
    · rw [Prestack.prod.map_id_comp, IsIso.hom_inv_id, Prestack.prod.map_id_id]
    · rw [Prestack.prod.map_id_comp, IsIso.inv_hom_id, Prestack.prod.map_id_id]
  have e : Prestack.prod.lift a (b ≫ κ) = Prestack.prod.lift a b ≫ Prestack.prod.map (𝟙 _) κ := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Prestack.prod.lift_fst, Category.assoc, Prestack.prod.map_fst, Category.comp_id,
        Prestack.prod.lift_fst]
    · rw [Prestack.prod.lift_snd, Category.assoc, Prestack.prod.map_snd,
        ← Category.assoc, Prestack.prod.lift_snd]
  rw [e]
  infer_instance

/-- Maps to a product that come from a map to one factor are pullbacks of it. -/
theorem isPullback_of_isIso_lift {μ : Z ⟶ W} {b : W ⟶ V} {t : W ⟶ T}
    (hW : IsIso (Prestack.prod.lift b t)) {q : Z ⟶ Y} {f : Y ⟶ V} (hq : μ ≫ b = q ≫ f)
    (hZ : IsIso (Prestack.prod.lift q (μ ≫ t))) :
    IsPullback (Prestack.Hom.points μ) (Prestack.Hom.points q) (Prestack.Hom.points b)
      (Prestack.Hom.points f) := by
  have h := isPullback_points_of_isIso hZ
  rw [← Prestack.Hom.points_proj f] at h
  exact IsPullback.of_right (h₁₂ := Prestack.Hom.points t) h (congrArg Prestack.Hom.points hq)
    (isPullback_points_of_isIso hW)

end Products

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (ι : Type u) [Unique ι]
  {B : ClassicalPrestack k}

/-- A point of a prestack with a tuple of one point of a scheme. -/
def pointWithTuple (w : B.obj) (x : testScheme (B.p.obj w) ⟶ X) :
    (B.prod (pointsStack X ι)).obj where
  fst := w
  snd := (⟨B.p.obj w, fun _ => x⟩ :
    ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι).Elements)
  iso := Iso.refl _
  isHomLift := IsHomLift.map (ClassicalPrestack.base k).p (𝟙 _)

variable (X) in
/-- The points of the product of a scheme with the affine scheme of a point of a prestack, as points
of the prestack with a tuple of one point. -/
def movingPoints (w : B.obj) :
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (X ⊗ pointSpec w))).toBasedCategory ⥤ᵇ
      (B.prod (pointsStack X ι)).toBasedCategory :=
  prodLift ((ofFunctorMap ((Scheme.schemePoints (.of k)).map (snd X (pointSpec w)))).comp
      (pointFunctor B (𝟙 (pointSpec w))))
    (ofFunctorMap ((Scheme.schemePoints (.of k)).map (fst X (pointSpec w)) ≫ (pointsIso X ι).hom))

section Points

variable {w w' : B.obj} (n : w ⟶ w') (x : testScheme (B.p.obj w') ⟶ X)

/-- A point of the scheme over a map of points. -/
abbrev movingPoint : (ofFunctor ((Scheme.schemePoints (.of k)).obj (X ⊗ pointSpec w))).obj :=
  (⟨B.p.obj w', lift x (testHom (B.p.map n))⟩ :
    ((Scheme.schemePoints (.of k)).obj (X ⊗ pointSpec w)).Elements)

/-- The moving points reach all points with a tuple of one point over the point `w`. -/
theorem exists_hom_pointWithTuple :
    ∃ m : (movingPoints X ι w).obj (movingPoint n x) ⟶ pointWithTuple ι w' x,
      (B.prod (pointsStack X ι)).p.map m =
        eqToHom ((movingPoints X ι w).w_obj (movingPoint n x)) := by
  obtain ⟨_, _, -⟩ := full_faithful_surjective_sliceToScheme B (𝟙 (pointSpec w))
  let v : (B.mapsFrom w).Elements := ⟨w', ULift.up n⟩
  let a : ((Scheme.schemePoints (.of k)).obj (pointSpec w)).Elements :=
    ⟨B.p.obj w', lift x (testHom (B.p.map n)) ≫ snd X (pointSpec w)⟩
  have ha : (sliceToScheme B (𝟙 (pointSpec w))).obj v = a :=
    Sigma.ext rfl (heq_of_eq ((Category.comp_id _).trans (lift_snd _ _).symm))
  have h := (Functor.congr_obj (sliceSection_comp B (𝟙 (pointSpec w))) a).trans ha.symm
  let φ : (sliceSection B (𝟙 (pointSpec w))).obj a ⟶ v :=
    (sliceToScheme B (𝟙 (pointSpec w))).preimage (eqToHom h)
  have hφ : B.p.map ((CategoryOfElements.π (B.mapsFrom w)).map φ) =
      eqToHom (congrArg Sigma.fst h) :=
    (congrArg Subtype.val ((sliceToScheme B (𝟙 (pointSpec w))).map_preimage (eqToHom h))).trans
      (val_eqToHom _)
  refine ⟨⟨(CategoryOfElements.π (B.mapsFrom w)).map φ, ⟨𝟙 _, ?_⟩, ?_⟩, hφ⟩
  · refine (Functor.map_id_apply _ _ _).trans (funext fun i => ?_)
    exact (@uniqueElim_const ι (testScheme (B.p.obj w') ⟶ X) inferInstance
      (lift x (testHom (B.p.map n)) ≫ fst X (pointSpec w)) i).trans (lift_fst _ _)
  · exact (Category.comp_id _).trans (hφ.trans (Category.comp_id _).symm)

/-- **Crystals at moving points** have the restrictions of the crystal to points with a tuple. -/
theorem areNaturallyEquivalent_movingPoints [CharZero k] : AreNaturallyEquivalent
    (underlyingPullback (deRhamMap (movingPoints X ι w)) ≫ pointRestriction _ (movingPoint n x))
    (pointRestriction _ (pointWithTuple ι w' x)) := by
  obtain ⟨m, hm⟩ := exists_hom_pointWithTuple ι n x
  let e : (algSpec (CommRingCat.of k)).obj (op ((B.prod (pointsStack X ι)).p.obj
    (pointWithTuple ι w' x))) ⟶ pointSpec (movingPoint n x) := 𝟙 (pointSpec (pointWithTuple ι w' x))
  have : IsIso e := inferInstanceAs (IsIso (𝟙 (pointSpec (pointWithTuple ι w' x))))
  have h {R S : CommAlgCat.{u} k} (h : R = S) : (algSpec (CommRingCat.of k)).map (eqToHom h).op ≫
      (algSpec (CommRingCat.of k)).map (eqToHom h.symm).op = 𝟙 _ := by
    subst h
    simp
  refine areNaturallyEquivalent_pointFunctor_comp_of_hom (movingPoints X ι w) m (𝟙 _) e ?_
  rw [hm]
  exact (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans (h _))

end Points

variable {ι} (w : B.obj)

/-- Moving points lie over the points of the affine scheme. -/
theorem movingPoints_bundlePart : deRhamMap (movingPoints X ι w) ≫ Tori.bundlePart X B ι =
    (schemeDeRham k).map (snd X (pointSpec w)) ≫ deRhamMap (pointFunctor B (𝟙 (pointSpec w))) :=
  (Tori.prodLift_bundlePart _ _).trans
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext d x; rfl)))

/-- The tuples of moving points. -/
theorem movingPoints_tuplePart : deRhamMap (movingPoints X ι w) ≫ Tori.tuplePart B ι =
    (schemeDeRham k).map (fst X (pointSpec w)) ≫
      deRhamMap (ofFunctorMap (pointsIso X ι).hom) ≫ stackTuples X ι :=
  (Tori.prodLift_tuplePart _ _).trans ((congrArg (· ≫ stackTuples X ι)
    ((functorDeRham k).map_comp _ _)).trans (Category.assoc _ _ _))

/-- Moving points are a base change of the points with a tuple of one point. -/
theorem isPullback_movingPoints :
    IsPullback (Prestack.Hom.points (deRhamMap (movingPoints X ι w)))
      (Prestack.Hom.points ((schemeDeRham k).map (snd X (pointSpec w))))
      (Prestack.Hom.points (Tori.bundlePart X B ι))
      (Prestack.Hom.points (deRhamMap (pointFunctor B (𝟙 (pointSpec w))))) := by
  have := isIso_stackTuples X ι
  have : IsIso (deRhamMap (ofFunctorMap (pointsIso X ι).hom)) :=
    inferInstanceAs (IsIso ((functorDeRham k).map (pointsIso X ι).hom))
  let κ := deRhamMap (ofFunctorMap (pointsIso X ι).hom) ≫ stackTuples X ι
  have hκ : IsIso κ := inferInstance
  have h₁ : IsIso (Prestack.prod.lift ((schemeDeRham k).map (snd X (pointSpec w)))
      ((schemeDeRham k).map (fst X (pointSpec w)))) :=
    isIso_prodLift_schemeDeRham (BinaryFan.isLimitFlip (tensorProductIsBinaryProduct X _))
  have h₂ := @isIso_prodLift_comp _ _ _ _ _ _ _ _ h₁ κ hκ
  refine isPullback_of_isIso_lift (Tori.isIso_lift_bundlePart X B ι) (movingPoints_bundlePart w) ?_
  exact (congrArg (fun t => IsIso (Prestack.prod.lift _ t)) (movingPoints_tuplePart w)).mpr h₂

/-- **Integrals over a curve, restricted to a point** of a prestack, are direct images. -/
theorem exists_isUniversalArrowTo_movingPoints [CharZero k] [IsProper X.hom]
    {M : StableHomotopy (isStableCategory_qcoh (B.prod (pointsStack X ι)).deRham)}
    {N : StableHomotopy (isStableCategory_qcoh B.deRham)}
    {η : M ⟶ (sheafPullback (Tori.bundlePart X B ι)).obj N}
    (hη : (sheafPullback (Tori.bundlePart X B ι)).IsUniversalArrowTo η) :
    ∃ η' : (hoPull (deRhamMap (movingPoints X ι w))).obj M ⟶
        (schemeInverse (snd X (pointSpec w))).obj ((chartRestriction w).obj N),
      (schemeInverse (snd X (pointSpec w))).IsUniversalArrowTo η' := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h := isPullback_points_of_isIso (Tori.isIso_lift_bundlePart X B ι)
  exact ⟨_, ((isUniversallyLeftAdjointable_bundlePart X ι B).isLeftAdjointableAt_field
    (𝟙 _)).isKeptUniversal_of_isPullback (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) h (tuplesDeRham X ι).property) (isPullback_movingPoints w)
        (movingPoints_bundlePart w) hη⟩

variable [CharZero k]

/-- The class of a product, restricted in two steps. -/
theorem sheafClass_restriction {U V W T Z : Prestack k} {μ : V ⟶ W} {ρ : U ⟶ V} {τ : W ⟶ T}
    {γ : U ⟶ Z} {β : Z ⟶ T} (h : ρ ≫ μ ≫ τ = γ ≫ β) {r : (QCoh V : SSet.{u + 1}) ⟶ QCoh U}
    (hr : r = underlyingPullback ρ) {r' : (QCoh W : SSet.{u + 1}) ⟶ QCoh U}
    (hr' : AreNaturallyEquivalent (underlyingPullback μ ≫ r) r')
    {E F : (QCoh W : SSet.{u + 1}) _⦋0⦌} {c : SheafClasses T}
    (hE : sheafClass E = pullbackClass τ c * sheafClass F) :
    sheafClass (r.app _ ((underlyingPullback μ).app _ E)) =
      pullbackClass γ (pullbackClass β c) * sheafClass (r'.app _ F) := by
  have := (isStableCategory_qcoh W).quasicategory
  have h₁ := sheafClass_app_eq hr' F
  subst hr
  have h₂ (G) : sheafClass ((underlyingPullback ρ).app _ ((underlyingPullback μ).app _ G)) =
      pullbackClass ρ (pullbackClass μ (sheafClass G)) := by
    rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass]
  rw [← h₁, h₂, hE, map_mul, map_mul]
  refine congrArg₂ (· * ·) ?_ (h₂ F).symm
  rw [Prestack.pullbackClass_pullbackClass μ, Prestack.pullbackClass_pullbackClass ρ, h,
    Prestack.pullbackClass_pullbackClass]

/-- The tuple of one point of a scheme that a map from an affine scheme gives. -/
abbrev pointTuple (ι : Type u) [Unique ι] {S : CommAlgCat.{u} k} (b : testScheme S ⟶ X) :
    (schemeDeRham k).obj (testScheme S) ⟶ tuplesDeRham X ι :=
  (schemeDeRham k).map b ≫ deRhamMap (ofFunctorMap (pointsIso X ι).hom) ≫ stackTuples X ι

variable {w} in
/-- **Products with crystals from the scheme, at moving points.** -/
theorem sheafClass_movingPoints {E F : (QCoh (B.prod (pointsStack X ι)).deRham : SSet.{u + 1}) _⦋0⦌}
    {c : SheafClasses (tuplesDeRham X ι)}
    (hE : sheafClass E = pullbackClass (Tori.tuplePart B ι) c * sheafClass F) {w' : B.obj}
    (n : w ⟶ w') {S : CommAlgCat.{u} k} {g : S ⟶ B.p.obj w'} {b : testScheme S ⟶ X}
    {x : testScheme (B.p.obj w') ⟶ X} (hx : testHom g ≫ b = x) :
    sheafClass (Y := (schemeDeRham k).obj (testScheme (B.p.obj w')))
        ((pointRestriction _ (movingPoint n x)).app _
          ((underlyingPullback (deRhamMap (movingPoints X ι w))).app _ E)) =
      pullbackClass ((schemeDeRham k).map (testHom g)) (pullbackClass (pointTuple ι b) c) *
        sheafClass (Y := (schemeDeRham k).obj (testScheme (B.p.obj w')))
          ((pointRestriction _ (pointWithTuple ι w' x)).app _ F) := by
  obtain ⟨p, hp, hp'⟩ : ∃ p : testScheme (B.p.obj w') ⟶ X ⊗ pointSpec w,
      p ≫ fst X (pointSpec w) = testHom g ≫ b ∧ p = lift x (testHom (B.p.map n)) :=
    ⟨_, (lift_fst _ _).trans hx.symm, rfl⟩
  let ρ := (schemeDeRham k).map p
  let μ : (schemeDeRham k).obj (X ⊗ pointSpec w) ⟶ (B.prod (pointsStack X ι)).deRham :=
    deRhamMap (movingPoints X ι w)
  have h₁ : pointRestriction _ (movingPoint n x) = underlyingPullback ρ := by
    subst hp'
    exact pointRestriction_schemePoint _
  have hμ : μ ≫ Tori.tuplePart B ι = (schemeDeRham k).map (fst X (pointSpec w)) ≫
      deRhamMap (ofFunctorMap (pointsIso X ι).hom) ≫ stackTuples X ι := movingPoints_tuplePart w
  have h' : ρ ≫ μ ≫ Tori.tuplePart B ι = (schemeDeRham k).map (testHom g) ≫ pointTuple ι b := by
    rw [hμ, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hp]
  exact sheafClass_restriction h' h₁ (areNaturallyEquivalent_movingPoints ι n x) hE

end SatakeTheory.MainEquivalence

end
