import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantPower
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TrivialPullback
import Canon.Lemmas.SatakeTheory.Existence.SplitProducts

/-!
# Actions of representations on the trivial bundles

A sheaf on the spectral space over one label acts on the sheaves on the middle space.  When the
sheaf is that of a representation, the pullback of the action along the trivial bundles only depends
on the pullback of the representation to the trivial torsor.

## Main definitions and results

* `SatakeTheory.trivialMiddle`: the trivial bundles over one label.
* `SatakeTheory.exists_sheafClass_spaceAction`: the class of a sheaf after the action.
* `SatakeTheory.exists_iso_toChains_actionFunctor`: the action on the trivial bundles.
-/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory InfinityFoundations ClassicalLanglands LanglandsSpectral.RankOne
  InfinityCat.Operators
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Constant

variable {N S A V T : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : V ⟶ A}

/-- The value of a constant section at every point of the exponent. -/
theorem variablePower.comp_ev_of_constant {v : A ⟶ V} {hv : v ≫ q = 𝟙 A} {t : T ⟶ S}
    {w : T ⟶ pullback (hom p a q) p} (hw : w ≫ pullback.fst _ _ = t ≫ constant p a v hv) :
    w ≫ ev p a q = t ≫ a ≫ v := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h : (pullback.fst (hom p a q) p).app n (w.app n x) = (constant p a v hv).app n (t.app n x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hw n) x
  have h₀ := app_snd_pullback (hom p a q) p (w.app n x)
  refine (value_congr h _ h₀ (h₀.trans (congrArg _ h))).trans ((value_lift _ _ _ _ _ _).trans ?_)
  exact congrArg (fun y => v.app n (a.app n y)) (fst_pullbackPoint (𝟙 S) p (t.app n x) _ _)

end Constant

section Colour

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ν : V ⟶ nerve FactorisationOperation.{u + 1}} {b : V ⟶ animatedAlgebras k}
  {hV : SSet.leftFibrations (lift ν b)} {c : FactorisationOperad.{u + 1}}
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj c).card} {hi : ∀ s, s = i}

/-- Objects over one colour with sheaves of one class are isomorphic. -/
theorem exists_colourIso
    {x y : (QCoh (operationPrestack ν b hV (Operation.identity c i)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x = sheafClass y) {u v : (sheafFamily ν b) _⦋0⦌}
    (hu : u = ((colourObjects hV hi).app _ x).1) (hv : v = ((colourObjects hV hi).app _ y).1) :
    ∃ e : HomotopyCategory.mk (V := (truncation 2).obj (sheafFamily ν b)) u ≅ HomotopyCategory.mk v,
      (indexFunctor (sheafFamily.proj ν b)).IsHomLift (𝟙 c) e.hom := by
  subst hu hv
  obtain ⟨j⟩ := sheafClass_eq_iff.1 h
  exact ⟨Functor.Fiber.fiberInclusion.mapIso ((colourFiber hV hi).mapIso j),
    ((colourFiber hV hi).map j.hom).2⟩

end Colour

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  (π : Prestack.point k ⟶ W)
  (hA : leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))))

/-- Chains over one label with the trivial bundle. -/
@[reducible] def trivialMiddle : operationPrestack (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) hA oneLabelOperation ⟶
    operationPrestack (middleSpace.toOperation k H (spectralSpace X W))
      (middleSpace.toAlgebras k H (spectralSpace X W)) hM oneLabelOperation :=
  operationPrestackMap (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
    (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _) hM hA
    oneLabelOperation

omit [CharZero k] in
/-- The bundle of a chain with the trivial bundle is the trivial one. -/
theorem trivialMiddle_oneLabelValue :
    trivialMiddle π hA hM ≫ oneLabelValue H W rfl hM = toPoint _ ≫ π := by
  let e := operationPointsMap
    (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π)
      (automorphicPoints.toOperation k H X)) oneLabelOperation
  let w : (oneClassPoints X W : SSet.{u + 1}) ⟶
      pullback (spectralSpace X W).hom (classesOver X).hom :=
    pullback.lift (oneClassPoints X W).ι (Subcomplex.fromPreimage _ _ ≫
      preimageSection (isDiscreteRightFibration_classesOver X)) (by
        rw [Category.assoc, preimageSection_comp]
        rfl)
  have hw : ((e ≫ oneClassPoint H X W rfl) ≫ w) ≫ pullback.fst _ _ =
      (pullback.snd _ _ ≫ automorphicPoints.toTuples k H X) ≫ spectralSpace.ofPoint X π := by
    rw [Category.assoc, pullback.lift_fst, Category.assoc, oneClassPoint, IsPullback.lift_fst,
      operationPointsMap_snd_assoc, middleSpace.ofSection, pullback.lift_fst, Category.assoc]
  have h : automorphicPoints.toTuples k H X ≫ operationTuples.toAlgebras X =
      automorphicPoints.toAlgebras k H X :=
    congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((variablePower.comp_ev_of_constant hw).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points π)
    ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) h)))

/-- Sheaves on the middle space over one label pulled back along the trivial bundles. -/
theorem toChains_colourObjects (u) :
    (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)).app _
        ((colourObjects hM eq_oneLabelPosition).app (op ⦋0⦌) u).1 =
      ((colourObjects hA eq_oneLabelPosition).app _ ((underlyingPullback
        (trivialMiddle π hA hM)).app _ u)).1 :=
  have h {Z : SSet.{u + 1}} (f : (automorphicPoints k H X).left ⟶ Z) :=
    middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) f
  pullback_colourObjects (h _) (h _) hM hA eq_oneLabelPosition
    (dgPointsOverMap_operation (h _) (h _)) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) u

variable (τ : PointwiseTensor (moduleFamilyProj k))

/-- The class of the product of a sheaf on the spectral spaces over one label with one on the middle
spaces. -/
theorem exists_sheafClass_spaceAction [InnerFibration (middleSheaves.proj k H (spectralSpace X W))]
    {E : (QCoh W : SSet.{u + 1}) _⦋0⦌} {O : (spaceSheaves (spectralSpace X W)) _⦋0⦌}
    (hO : O.1 = wholeVertex 0) (e : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) hO.symm) ≫ O.2.1)
      (onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ sectionMap W E))
    {z : (Limits.pullback (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))) _⦋0⦌}
    (i₁ : HomotopyCategory.mk (V := (truncation 2).obj (spaceSheaves (spectralSpace X W)))
        ((pullback.fst (spaceSheaves.proj (spectralSpace X W))
          (middleSheaves.proj k H (spectralSpace X W))).app _ z) ≅ HomotopyCategory.mk O)
    (h₁ : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) i₁.hom)
    {y} (hy : (pullback.snd (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))).app _ z =
        ((colourObjects hM eq_oneLabelPosition).app _ y).1) :
    ∃ t, (spaceAction (spectralSpace X W) H τ).app _ z =
        ((colourObjects hM eq_oneLabelPosition).app _ t).1 ∧
      sheafClass t = pullbackClass (oneLabelValue H W rfl hM) (sheafClass E) * sheafClass y := by
  let V := spectralSpace X W
  let Q := indexFunctor (middleSheaves.proj k H V)
  have hS : ∀ u, Q.obj (HomotopyCategory.mk ((middleSheaves.fromSpace k H V).app _ u)) =
      (indexFunctor (spaceSheaves.proj V)).obj (HomotopyCategory.mk u) := fun u =>
    congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
      (middleSheaves.fromSpace_proj k H V) _) u)
  obtain ⟨m, hm⟩ := exists_eq_colourObjects hM eq_oneLabelPosition
    ((hS O).trans (IsHomLift.codomain_eq _ (𝟙 _) i₁.hom))
  obtain ⟨m', hm'⟩ := exists_eq_colourObjects hM eq_oneLabelPosition
    ((hS _).trans (IsHomLift.domain_eq _ (𝟙 _) i₁.hom))
  have c₁ : sheafClass m = pullbackClass (oneLabelValue H W rfl hM) (sheafClass E) :=
    sheafClass_fromSpace H W hM hO e hm.symm
  have hlift : (mapHomotopyCategory ((truncation 2).map (middleSheaves.fromSpace k H V)) ⋙
      Q).IsHomLift (𝟙 (steps 1)) i₁.hom := by
    rw [(mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor (middleSheaves.fromSpace_proj k H V))]
    exact h₁
  have c₂ : sheafClass m' = sheafClass m := sheafClass_eq_of_colourIso hm' hm
    ((mapHomotopyCategory ((truncation 2).map (middleSheaves.fromSpace k H V))).mapIso i₁)
      (isHomLift_map_of_comp (mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromSpace k H V))) Q (𝟙 (steps 1)) i₁.hom)
  have p₁ : actionPair V H ≫ pullback.fst _ _ = pullback.fst _ _ ≫ middleSheaves.fromSpace k H V :=
    pullback.lift_fst _ _ _
  have p₂ : actionPair V H ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  obtain ⟨t, ht, htt⟩ := exists_sheafTensor_colourObjects hM eq_oneLabelPosition τ (x := m')
    (y := y) (z := (actionPair V H).app _ z)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app p₁ (op ⦋0⦌)) z).trans hm')
    ((ConcreteCategory.congr_hom (NatTrans.congr_app p₂ (op ⦋0⦌)) z).trans hy)
  refine ⟨t, ht, (sheafClass_eq_mul_iff.2 ((isTensorOf_pair_iff
    (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).1 htt)).trans ?_⟩
  rw [c₂, c₁]

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {A : Type u} [CommRing A] [HopfAlgebra k A]
  {η : classifyingPoints k A ⟶ W.obj}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {C' : Type u₁} [Category.{v₁} C']
  [MonoidalCategory C'] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  {F' : OneLabelFunctor C' (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (G : OneLabelFunctor D (indexFunctor (middleSheaves.proj k H (spectralSpace X W))))

/-- **The action of a representation on the trivial bundles** only depends on its restriction to the
trivial torsor. -/
theorem exists_iso_toChains_actionFunctor (hη : IsClassifyingStack k A η)
    {U U' : FDComod.{u, u} k A} (h : ∀ c c', IsRepresentationClass η (degreeZero U) c →
      IsRepresentationClass η (degreeZero U') c' → pullbackClass π c = pullbackClass π c')
    {O O' : (spaceSheaves (spectralSpace X W)) _⦋0⦌}
    (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule U) O)
    (hO' : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule U') O') {Z : C} {Z' : C'}
    (e : F.toFunctor.obj Z = HomotopyCategory.mk O)
    (e' : F'.toFunctor.obj Z' = HomotopyCategory.mk O') (V : D) :
    ∃ θ : (toChainsHo k H X π).obj ((actionFunctor hH W τ F G).toFunctor.obj (Z, V)) ≅
        (toChainsHo k H X π).obj ((actionFunctor hH W τ F' G).toFunctor.obj (Z', V)),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) θ.hom := by
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := leftFibrations_localPoints hL
  have hM := leftFibrations_middleSpace W hL
  have := innerFibration_sheafFamily_proj hM
  let P := indexFunctor (middleSheaves.proj k H (spectralSpace X W))
  let act := spaceAction (spectralSpace X W) H τ
  obtain ⟨y, hy⟩ := HomotopyCategory.mk_surjective (G.toFunctor.obj V)
  obtain ⟨y, rfl⟩ := exists_eq_colourObjects hM eq_oneLabelPosition
    ((congrArg P.obj hy).trans (G.obj_toFunctor V))
  -- the class of the value at a representation
  have key {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
      {F : OneLabelFunctor B (indexFunctor (spaceSheaves.proj (spectralSpace X W)))} {U O} {Z : B}
      (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule U) O)
      (e : F.toFunctor.obj Z = HomotopyCategory.mk O) :
      ∃ z t c, IsRepresentationClass η (degreeZero U) c ∧
        sheafClass t = pullbackClass (oneLabelValue H W rfl hM) c * sheafClass y ∧
        act.app _ z = ((colourObjects hM eq_oneLabelPosition).app _ t).1 ∧
        ∃ i : (actionFunctor hH W τ F G).toFunctor.obj (Z, V) ≅ HomotopyCategory.mk (act.app _ z),
          P.IsHomLift (𝟙 (steps 1)) i.hom := by
    obtain ⟨h₀, E, hE, hOE⟩ := hO.exists_isRepresentationClass hη
    obtain ⟨z, rfl, hz, i, hi⟩ := OneLabelFunctor.exists_iso_external (spaceAction_proj _ H τ)
      (isCoCartesianFibration_actionPairs hH W) (fun _ => isCoCartesianEdge_spaceAction hH W τ)
      (hasTuples_spectralSheaves X W) (hasTuples_middleSheaves hH W) (hasTuples_middleSheaves hH W)
      (F := F) (G := G) (V := (Z, V)) (eqToIso e)
      (IsHomLift.eqToHom_domain_lift_id e (F.obj_toFunctor Z)) (eqToIso hy.symm)
      (IsHomLift.eqToHom_domain_lift_id hy.symm (G.obj_toFunctor V))
    obtain ⟨t, ht, hc⟩ := exists_sheafClass_spaceAction hM τ h₀ hOE (Iso.refl _)
      (IsHomLift.id ((congrArg _ e).symm.trans (F.obj_toFunctor Z))) hz
    exact ⟨z, t, _, hE, hc, ht, i, hi⟩
  obtain ⟨z, t, c, hc, ht, hz, i, hi⟩ := key hO e
  obtain ⟨z', t', c', hc', ht', hz', i', hi'⟩ := key hO' e'
  have ec : sheafClass ((underlyingPullback (trivialMiddle π hA hM)).app _ t) =
      sheafClass ((underlyingPullback (trivialMiddle π hA hM)).app _ t') := by
    rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, ht, ht', map_mul, map_mul,
      pullbackClass_pullbackClass, pullbackClass_pullbackClass, trivialMiddle_oneLabelValue,
      ← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, h c c' hc hc']
  let T := middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)
  obtain ⟨j, hj⟩ := exists_colourIso ec
    ((congrArg (T.app _) hz).trans (toChains_colourObjects π hA hM t))
    ((congrArg (T.app _) hz').trans (toChains_colourObjects π hA hM t'))
  have hi'' : P.IsHomLift (𝟙 (steps 1)) i'.inv := inferInstance
  exact ⟨(toChainsHo k H X π).mapIso i ≪≫ j ≪≫ ((toChainsHo k H X π).mapIso i').symm,
    isHomLift_comp_id (isHomLift_toChainsHo π hi)
      (isHomLift_comp_id hj (isHomLift_toChainsHo π hi''))⟩

end SatakeTheory

end
