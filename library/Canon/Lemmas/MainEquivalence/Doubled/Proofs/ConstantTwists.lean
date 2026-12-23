import Canon.Lemmas.MainEquivalence.Doubled.Proofs.SystemExchange

/-!
# Twists by constant torsors

A central one-parameter group of an affine group `M` twists torsors of `M` by torsors of the
multiplicative group.  So local systems with values in `M` are twisted by those with values in the
multiplicative group.  Twists by constant ones do not change the colours of weight zero.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_pairwiseMap`: maps of pairs of local systems.
* `SatakeTheory.MainEquivalence.constantAt`: the constant local system with the value at a point.
* `SatakeTheory.MainEquivalence.IsWeightColour.nonempty_constantTwist_iso`: colours of weight zero.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsStatement HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Tori
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

section Twist

variable {k : Type u} [Field k] [CharZero k]
  {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A))
  {B : Type u} [CommRing B] [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- The map of a morphism of prestacks in groupoids, in the model `L`. -/
abbrev stackMap (L : Over (animatedAlgebras k) ⥤ Prestack k) {S T : ClassicalPrestack k}
    (F : S.toBasedCategory ⥤ᵇ T.toBasedCategory) :
    L.obj S.animatedPoints ⟶ L.obj T.animatedPoints :=
  L.map (animatedPointsMap F)

include hη in
/-- **The twist of trivial torsors**, in the model `L`. -/
theorem exists_twist (hζ : IsCentralCocharacter ζ) :
    ∃ a : prod (stackOf L (AddMonoidAlgebra k ℤ)) (stackOf L B) ⟶ stackOf L B,
      IsExtension (pairPoints (η.app _) (η.app _)
          (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k B))
          (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k B)))
        (η.app _) (centralTwistFunctor hζ) a ∧
      AreNaturallyEquivalentOver (stackOf L B).proj
        (Hom.points (stackMap L (centralTwistFunctor hζ)))
        (Hom.points (prod.lift (stackMap L (withFactorFst _ _)) (stackMap L (withFactorSnd _ _)) ≫
          a)) := by
  obtain ⟨a, ha⟩ := exists_isExtension (isLocalAlong_pairPoints (hη _) (hη _)
    (isPullback_withFactor (ActedFunctor.point _) (affineGroupFunctor k B)) (hη _).2.1)
    (η.app (classifyingPoints k B)) (centralTwistFunctor hζ)
  have h {S T : ClassicalPrestack k} (F : S.toBasedCategory ⥤ᵇ T.toBasedCategory) :
      IsExtension (η.app S.animatedPoints) (η.app T.animatedPoints) F (stackMap L F) :=
    isExtension_of_eq (η.naturality (animatedPointsMap F)).symm
  refine ⟨a, ha, ?_⟩
  let F₁ := withFactorFst (ActedFunctor.point (affineGroupFunctor k (AddMonoidAlgebra k ℤ)))
    (affineGroupFunctor k B)
  let F₂ := withFactorSnd (ActedFunctor.point (affineGroupFunctor k (AddMonoidAlgebra k ℤ)))
    (affineGroupFunctor k B)
  have h₁ : IsExtension (η.app (torsorPairs k B).animatedPoints) (pairPoints (η.app _) (η.app _)
      F₁ F₂) (BasedFunctor.id _) (prod.lift (stackMap L F₁) (stackMap L F₂)) :=
    IsExtension.lift (h F₁) (h F₂)
  have h₂ : IsExtension (η.app (torsorPairs k B).animatedPoints) (η.app _) (centralTwistFunctor hζ)
      (prod.lift (stackMap L F₁) (stackMap L F₂) ≫ a) := h₁.comp ha
  have h₃ : IsLocalAlong (η.app (torsorPairs k B).animatedPoints) (stackOf L B).obj :=
    (hη _).2.2 _ (hη _).1 (hη _).2.1
  exact (h (centralTwistFunctor hζ)).areNaturallyEquivalentOver h₃ h₂

end Twist

section Families

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z Z' Z'' W Y : Prestack k}

/-- **Pairs of local systems**: a map of pairs of values acts on pairs of local systems. -/
theorem exists_pairwiseMap (X : Over (Spec (CommRingCat.of k))) (a : prod Z Z' ⟶ Z'') :
    ∃ μ : prod (localSystems X Z) (localSystems X Z') ⟶ localSystems X Z'',
      ∀ (W : Prestack k) (f : W ⟶ localSystems X Z) (g : W ⟶ localSystems X Z'),
        familyOfMap (prod.lift f g ≫ μ) = prod.lift (familyOfMap f) (familyOfMap g) ≫ a := by
  obtain ⟨μ, hμ⟩ := exists_familyOfMap_eq (X := X) (prod.lift (familyOfMap (prod.fst
    (localSystems X Z) (localSystems X Z'))) (familyOfMap (prod.snd _ _)) ≫ a)
  refine ⟨μ, fun W f g => ?_⟩
  rw [familyOfMap_comp, hμ, ← Category.assoc]
  refine congrArg (· ≫ a) (prod.hom_ext ?_ ?_)
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← familyOfMap_comp, prod.lift_fst]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← familyOfMap_comp, prod.lift_snd]

variable {a : prod Z Z' ⟶ Z''}
  {μ : prod (localSystems X Z) (localSystems X Z') ⟶ localSystems X Z''}
  (hμ : ∀ (W : Prestack k) (f : W ⟶ localSystems X Z) (g : W ⟶ localSystems X Z'),
    familyOfMap (prod.lift f g ≫ μ) = prod.lift (familyOfMap f) (familyOfMap g) ≫ a)

include hμ

/-- A map of values that is a pair followed by `a` gives such a map of local systems. -/
theorem areNaturallyEquivalentOver_pairwise {t : Y ⟶ Z''} {f : Y ⟶ Z} {g : Y ⟶ Z'}
    (h : AreNaturallyEquivalentOver Z''.proj (Hom.points t) (Hom.points (prod.lift f g ≫ a))) :
    AreNaturallyEquivalentOver (localSystems X Z'').proj (Hom.points (localSystemsMap X t))
      (Hom.points (prod.lift (localSystemsMap X f) (localSystemsMap X g) ≫ μ)) := by
  have e {V V' : Prestack k} (u : V ⟶ V') :
      familyOfMap (localSystemsMap X u) = universalMap X V ≫ u := by
    rw [← Category.id_comp (localSystemsMap X u), familyOfMap_localSystemsMap, familyOfMap_id]
  have e' : familyOfMap (prod.lift (localSystemsMap X f) (localSystemsMap X g) ≫ μ) =
      universalMap X Y ≫ prod.lift f g ≫ a := by
    rw [hμ, e, e, ← Category.assoc]
    refine congrArg (· ≫ a) (prod.hom_ext ?_ ?_)
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
  refine areNaturallyEquivalentOver_of_familyOfMap ?_
  rw [e, e']
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points (universalMap X Y)) h

omit hμ

variable (x : point k ⟶ schemeDeRham X)

/-- The constant local system with the value at a point. -/
def constantAt (Z : Prestack k) : localSystems X Z ⟶ localSystems X Z :=
  ObjectProperty.homMk (mappingFibration.precomp (toPoint _ ≫ x).hom Z.obj)

theorem constantAt_localSystemsMap (f : Z ⟶ Z') :
    constantAt x Z ≫ localSystemsMap X f = localSystemsMap X f ≫ constantAt x Z' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => congrArg (MappingSimplex.mk _) (Category.assoc _ _ _))))

theorem familyOfMap_constantAt :
    familyOfMap (constantAt x Z) = prod.fst _ _ ≫ CoarseFunctor.evaluationAt x Z := by
  have e := lift_familyOfMap x (𝟙 (localSystems X Z))
  rw [familyOfMap_id, Category.id_comp] at e
  rw [← e, ← Category.assoc]
  refine ObjectProperty.hom_ext _ ((familyOfMap_hom _).trans (Over.OverMorphism.ext ?_))
  refine ((congrArg (fun f => (mappingFibration.uncurry f).left) (Category.id_comp _).symm).trans
    (mappingFibration.uncurry_precomp_left _ (𝟙 (localSystems X Z).obj))).trans ?_
  refine (congrArg (fun f => _ ≫ CommaMorphism.left f)
    LanglandsTheory.uncurry_id_eq_universalLocalSystem).trans ?_
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (Limits.pullback.hom_ext ?_ ?_)
  · refine (Limits.pullback.lift_fst _ _ _).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      (Category.comp_id _))
  · refine (Limits.pullback.lift_snd _ _ _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans ?_)
    exact congrArg (fun f => (f ≫ x).hom.left) (toPoint_ext
      (prod.fst (localSystems X Z) (schemeDeRham X) ≫ toPoint _) (prod.snd _ _ ≫ toPoint _))

variable [CharZero k]

/-- On the trivial group all local systems are constant. -/
theorem areNaturallyEquivalentOver_constantAt {L : Over (animatedAlgebras k) ⥤ Prestack k}
    {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _} (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A)) :
    AreNaturallyEquivalentOver (localSystems X (stackOf L k)).proj
      (Hom.points (constantAt x (stackOf L k))) (Hom.points (𝟙 _)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨η₀, h₀⟩ := exists_isClassifyingStack_trivial k
  obtain ⟨s, hs⟩ := exists_isExtension (h₀.2.2 _ (hη (classifyingPoints k k)).1 (hη _).2.1)
    (η.app (classifyingPoints k k)) (BasedFunctor.id _)
  have h₁ : IsExtension (η.app (classifyingPoints k k)) η₀ (BasedFunctor.id _)
      (toPoint (stackOf L k)) := isExtension_of_eq (Over.mkIdTerminal.hom_ext _ _)
  have h₂ : AreNaturallyEquivalentOver (stackOf L k).proj (Hom.points (𝟙 (stackOf L k)))
      (Hom.points (toPoint (stackOf L k) ≫ s)) :=
    IsExtension.areNaturallyEquivalentOver ((hη _).2.2 _ (hη _).1 (hη _).2.1) isExtension_id
      (h₁.comp hs)
  have key (f : prod (localSystems X (stackOf L k)) (schemeDeRham X) ⟶ stackOf L k) :
      AreNaturallyEquivalentOver (stackOf L k).proj (Hom.points f)
        (Hom.points (toPoint _ ≫ s)) := by
    have e : f ≫ toPoint _ ≫ s = toPoint _ ≫ s :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (toPoint_ext _ _))
    exact (congrArg₂ (AreNaturallyEquivalentOver _) (congrArg Hom.points (Category.comp_id f))
      (congrArg Hom.points e)).mp
        (CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points f) h₂)
  exact areNaturallyEquivalentOver_of_familyOfMap (CatTransfer.areNaturallyEquivalentOver_trans
    (stackOf L k).property.isCoCartesianFibration (key _)
    (CatTransfer.areNaturallyEquivalentOver_symm
      (stackOf L k).property.isCoCartesianFibration (key _)))

end Families

section Products

variable {k : Type u} [Field k] {V V' : Prestack k} {f f' : V ⟶ V'}

/-- Products of homotopic maps with a space. -/
theorem areNaturallyEquivalentOver_prodMap
    (h : AreNaturallyEquivalentOver V'.proj (Hom.points f) (Hom.points f')) (T : Prestack k) :
    AreNaturallyEquivalentOver (prod V' T).proj (Hom.points (prod.map f (𝟙 T)))
      (Hom.points (prod.map f' (𝟙 T))) := by
  have := animatedAlgebras.quasicategory k
  have := T.property.innerFibration
  have e (g : V ⟶ V') : Hom.points (prod.map g (𝟙 T)) ≫ Limits.pullback.fst V'.obj.hom T.obj.hom =
      Hom.points (prod.fst V T) ≫ Hom.points g := congrArg Hom.points (prod.map_fst g (𝟙 T))
  have e' (g : V ⟶ V') : Hom.points (prod.map g (𝟙 T)) ≫ Limits.pullback.snd V'.obj.hom T.obj.hom =
      Hom.points (prod.snd V T) :=
    congrArg Hom.points ((prod.map_snd g (𝟙 T)).trans (Category.comp_id _))
  exact areNaturallyEquivalentOver_pairs V'.property T.property
    ((congrArg₂ (AreNaturallyEquivalentOver V'.proj) (e f) (e f')).mpr
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ h))
    ((congrArg₂ (AreNaturallyEquivalentOver T.proj) (e' f) (e' f')).mpr
      (CatTransfer.areNaturallyEquivalentOver_rfl _))

end Products

section Weights

variable {k : Type u} [Field k] [CharZero k]
  {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {B : Type u} [CommRing B] [HopfAlgebra k B]
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {hζ : IsCentralCocharacter ζ}
  {a : prod (stackOf L (AddMonoidAlgebra k ℤ)) (stackOf L B) ⟶ stackOf L B}
  (ha : IsExtension (pairPoints (η.app _) (η.app _)
      (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k B))
      (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k B)))
    (η.app _) (centralTwistFunctor hζ) a)
  {μ : prod (localSystems X (stackOf L (AddMonoidAlgebra k ℤ))) (localSystems X (stackOf L B)) ⟶
    localSystems X (stackOf L B)}
  (hμ : ∀ (W : Prestack k) (f : W ⟶ localSystems X (stackOf L (AddMonoidAlgebra k ℤ)))
    (g : W ⟶ localSystems X (stackOf L B)),
    familyOfMap (prod.lift f g ≫ μ) = prod.lift (familyOfMap f) (familyOfMap g) ≫ a)
  (x : point k ⟶ schemeDeRham X)

include hη ha hμ

/-- **Twists by constant torsors** do not change colours of weight zero. -/
theorem IsWeightColour.nonempty_constantTwist_iso
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B)))}
    (hE : IsWeightColour X (η.app (classifyingPoints k B)) ζ 0 E) (j : ℤ) :
    Nonempty ((inverseImage (prod.map (constantAt x _) (𝟙 _) ≫ μ)).obj (E⟦j⟧) ≅
      (inverseImage (prod.snd _ _)).obj (E⟦j⟧)) := by
  obtain ⟨A, hA⟩ := exists_isPointwiseMap X a
  obtain ⟨χ, hχ⟩ := exists_weightClass (hη (classifyingPoints k (AddMonoidAlgebra k ℤ)))
  obtain ⟨e⟩ := hE.nonempty_centralTwist_iso (hη _) (hη _) ha hA hχ
  have h : familyOfMap (prod.map (constantAt x _) (𝟙 _) ≫ μ) =
      familyOfMap (prod.map (CoarseFunctor.evaluationAt x _) (𝟙 _) ≫ A) := by
    rw [prod.map, prod.map, hμ, hA.familyOfMap_lift, familyOfMap_comp, familyOfMap_constantAt,
      ← Category.assoc, prod.map_fst, Category.assoc]
  have h' : AreNaturallyEquivalentOver (localSystems X (stackOf L B)).proj
      (Hom.points (prod.map (constantAt x _) (𝟙 _) ≫ μ))
      (Hom.points (prod.map (CoarseFunctor.evaluationAt x _) (𝟙 _) ≫ A)) := by
    refine areNaturallyEquivalentOver_of_familyOfMap ?_
    rw [h]
    have := (stackOf L B).property.innerFibration
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  obtain ⟨i⟩ := nonempty_inverseImage_iso h'
  obtain ⟨t⟩ := nonempty_tensorClass_one_iso
    (Y := prod (stackOf L (AddMonoidAlgebra k ℤ)) (localSystems X (stackOf L B)))
  have hχ₁ : pullbackClass (prod.fst (stackOf L (AddMonoidAlgebra k ℤ))
      (localSystems X (stackOf L B))) (χ (.ofAdd 0)) = 1 :=
    (congrArg (pullbackClass _) (map_one χ)).trans (map_one _)
  let r := prod.map (CoarseFunctor.evaluationAt x (stackOf L (AddMonoidAlgebra k ℤ)))
    (𝟙 (localSystems X (stackOf L B)))
  have h₁ : inverseImage (r ≫ A) = inverseImage A ⋙ inverseImage r := sheafPullback_comp _ _
  have h₂ : inverseImage (prod.snd _ _) ⋙ inverseImage r = inverseImage (prod.snd _ _) :=
    (sheafPullback_comp _ _).symm.trans
      (congrArg inverseImage ((prod.map_snd _ _).trans (Category.comp_id _)))
  have e' : (inverseImage (prod.map (constantAt x _) (𝟙 _) ≫ μ)).obj E ≅
      (inverseImage (prod.snd _ _)).obj E :=
    i.app E ≪≫ (eqToIso h₁).app E ≪≫ (inverseImage r).mapIso
      (e ≪≫ (eqToIso (congrArg tensorClass hχ₁)).app _ ≪≫ t.app _) ≪≫ (eqToIso h₂).app E
  let f := prod.map (constantAt x _) (𝟙 _) ≫ μ
  let s := prod.snd (localSystems X (stackOf L (AddMonoidAlgebra k ℤ)))
    (localSystems X (stackOf L B))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field f)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field s)
  exact ⟨((inverseImage f).commShiftIso j).app E ≪≫ (shiftFunctor _ j).mapIso e' ≪≫
    (((inverseImage s).commShiftIso j).app E).symm⟩

end Weights

end SatakeTheory.MainEquivalence

end
