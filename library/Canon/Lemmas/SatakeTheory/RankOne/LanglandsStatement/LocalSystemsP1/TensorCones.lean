import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelUnits
import Canon.Lemmas.InfinityCat.LocalAlongTransformation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLocality

/-!
# Tensor products of Postnikov cones

Over a field, tensor product with the resolution of an algebra commutes, up to maps bijective on
homology, with the levels of the Postnikov tower and of the squares of its stages.  So a left
fibration that is local along these cones of all semifree algebras is local along their tensor
products with the algebras of finite type.

## Main results

* `DerivedGeometry.homologyZero_tensor_hom_ext`: `H₀` of a tensor product with a flat algebra.
* `DerivedGeometry.isHomologyBijective_tensorDesc`: the comparison at a level.
* `DerivedGeometry.isLocalAlong_tensorConeInclusion_of_natTrans`: the bridge for a cone.
* `DerivedGeometry.isLocalAlong_tensorConeInclusion_postnikovCone`,
  `DerivedGeometry.isLocalAlong_tensorConeInclusion_squareCone`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory InfinityCat CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

section Ground

variable {k : Type u} [CommRing k] (P : CommDGAlgCat.{u} k)

/-- An algebra is its tensor product with the ground ring. -/
theorem isHomologyBijective_tensorRight_ground :
    IsHomologyBijective (CommDGAlgCat.tensorRight (groundAlgebra k) P) :=
  isHomologyBijective_of_inverse (g := tensorDesc (fromGround P) (𝟙 P))
    (tensorRight_tensorDesc _ _)
    (tensor_hom_ext (groundAlgebra_hom_ext _ _)
      ((tensorRight_tensorDesc_assoc _ _ _).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)))

/-- The coordinate of a semifree algebra in a tensor product with a flat one is flat. -/
theorem isFlatMap_tensorRight_of_fromGround {R : CommDGAlgCat.{u} k} (hR : IsFlatMap (fromGround R))
    (hP : IsSemifree P) : IsFlatMap (CommDGAlgCat.tensorRight R P) := by
  have e : CommDGAlgCat.tensorRight (groundAlgebra k) P ≫ tensorMap (fromGround R) (𝟙 P) =
    CommDGAlgCat.tensorRight R P :=
    (tensorRight_tensorMap _ _).trans (Category.id_comp _)
  rw [← e]
  exact (isFlatMap_of_isHomologyBijective (isHomologyBijective_tensorRight_ground P)).comp
    (isFlatMap_tensor _ hP hR)

/-- Maps out of `H₀` of a tensor product with a flat algebra are known on the two factors. -/
theorem homologyZero_tensor_hom_ext {R : CommDGAlgCat.{u} k} {Z : Type u} [Ring Z]
    (hR : IsFlatMap (fromGround R)) (hP : IsSemifree P)
    (φ ψ : (CommDGAlgCat.tensor R P).homologyZero →+* Z)
    (h₁ : ∀ r, φ (homologyZeroMap (CommDGAlgCat.tensorLeft R P) r) =
      ψ (homologyZeroMap (CommDGAlgCat.tensorLeft R P) r))
    (h₂ : ∀ p, φ (homologyZeroMap (CommDGAlgCat.tensorRight R P) p) =
      ψ (homologyZeroMap (CommDGAlgCat.tensorRight R P) p)) :
    φ = ψ := by
  refine RingHom.ext fun y => ?_
  refine (AddSubgroup.closure_le (φ.eqLocus ψ).toAddSubgroup).2 ?_
    (mem_closure_homologyZero_tensor (Q := P) (fromGround R) hP hR y)
  rintro _ ⟨s, r, rfl⟩
  obtain ⟨p, rfl⟩ := (bijective_homologyZeroMap_of_isHomologyBijective
    (isHomologyBijective_tensorRight_ground P)).2 r
  refine (φ.eqLocus ψ).mul_mem ?_ ?_
  · exact h₁ _
  · rw [← RingHom.comp_apply, ← homologyZeroMap_comp, tensorRight_tensorMap, Category.id_comp]
    exact h₂ p

end Ground

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A tensor product with a flat algebra commutes with a level that keeps flat maps flat and
gives pushouts on `H₀`.** -/
theorem isHomologyBijective_tensorDesc {R A X Y : CommDGAlgCat.{u} k}
    (hR : IsFlatMap (fromGround R)) (hA : IsSemifree A) (hX : ∀ i < 0, X.obj.deg i = ⊥)
    (u₁ : A ⟶ X) (u₂ : CommDGAlgCat.tensor R A ⟶ Y) (q : X ⟶ Y) (w : CommDGAlgCat.tensorRight R A ≫
      u₂ = u₁ ≫ q)
    (hpush : IsPushout (zeroRingMap u₁) (zeroRingMap (CommDGAlgCat.tensorRight R A)) (zeroRingMap q)
      (zeroRingMap u₂)) (hq : IsFlatMap q) :
    IsHomologyBijective
      (tensorDesc (CommDGAlgCat.tensorLeft R A ≫ u₂) (DerivedGeometry.resolutionProj X ≫ q) :
        CommDGAlgCat.tensor R (semifreeResolution X) ⟶ Y) := by
  let P := semifreeResolution X
  let κ : CommDGAlgCat.tensor R P ⟶ Y := tensorDesc (CommDGAlgCat.tensorLeft R A ≫ u₂)
    (DerivedGeometry.resolutionProj X ≫ q)
  have hP : IsSemifree P := isSemifree_semifreeResolution X
  have hproj : IsHomologyBijective (DerivedGeometry.resolutionProj X) :=
    isHomologyBijective_resolutionProj hX
  refine isHomologyBijective_of_isFlatMap_comp (isFlatMap_tensorRight_of_fromGround P hR hP) ?_ ?_
  · rw [tensorRight_tensorDesc]
    exact (isFlatMap_of_isHomologyBijective hproj).comp hq
  -- the inverse on `H₀` is given by the pushout
  obtain ⟨v, hv⟩ := exists_map_over (X := ⟨A, hA⟩) (Y := resolvedAlgebra X)
    (q' := DerivedGeometry.resolutionProj X)
    (surjective_resolutionProj _ fun i hi a ha => (Submodule.mem_bot k).1 (hX i hi ▸ ha))
    (resolutionProj_exists_primitive _) u₁
  let t : CommDGAlgCat.tensor R A ⟶ CommDGAlgCat.tensor R P := tensorMap (𝟙 R) (v : A ⟶ P)
  have htκ : t ≫ κ = u₂ := by
    refine tensor_hom_ext ?_ ?_
    · rw [← Category.assoc, tensorLeft_tensorMap, Category.id_comp, tensorLeft_tensorDesc]
    · rw [← Category.assoc, tensorRight_tensorMap, Category.assoc, tensorRight_tensorDesc, w,
        ← Category.assoc, hv]
  let e : P.homologyZero ≃+* X.homologyZero :=
    RingEquiv.ofBijective _ (bijective_homologyZeroMap_of_isHomologyBijective hproj)
  let f : zeroRing X ⟶ zeroRing (CommDGAlgCat.tensor R P) := CommRingCat.ofHom
    ((homologyZeroMap (CommDGAlgCat.tensorRight R P)).comp e.symm.toRingHom)
  have hf : zeroRingMap u₁ ≫ f = zeroRingMap (CommDGAlgCat.tensorRight R A) ≫ zeroRingMap t := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change homologyZeroMap (CommDGAlgCat.tensorRight R P) (e.symm (homologyZeroMap u₁ a)) =
      homologyZeroMap t (homologyZeroMap (CommDGAlgCat.tensorRight R A) a)
    have ha : e.symm (homologyZeroMap u₁ a) = homologyZeroMap (v : A ⟶ P) a :=
      e.symm_apply_eq.2 (DFunLike.congr_fun
        ((congrArg homologyZeroMap hv).symm.trans (homologyZeroMap_comp _ _)) a)
    rw [ha]
    exact (DFunLike.congr_fun (homologyZeroMap_comp (v : A ⟶ P) (CommDGAlgCat.tensorRight R P))
      a).symm.trans
      ((DFunLike.congr_fun (congrArg homologyZeroMap
        (tensorRight_tensorMap (𝟙 R) (v : A ⟶ P)).symm) a).trans
        (DFunLike.congr_fun (homologyZeroMap_comp (CommDGAlgCat.tensorRight R A) t) a))
  let β : Y.homologyZero →+* (CommDGAlgCat.tensor R P).homologyZero :=
    (hpush.desc f (zeroRingMap t) hf).hom
  have hβf : ∀ x, β (homologyZeroMap q x) = f x := fun x =>
    congrArg (fun φ : zeroRing X ⟶ _ => φ x) (hpush.inl_desc f (zeroRingMap t) hf)
  have hβt : ∀ x, β (homologyZeroMap u₂ x) = homologyZeroMap t x := fun x =>
    congrArg (fun φ : zeroRing (CommDGAlgCat.tensor R A) ⟶ _ => φ x)
      (hpush.inr_desc f (zeroRingMap t) hf)
  have hκR : ∀ p, homologyZeroMap κ (homologyZeroMap (CommDGAlgCat.tensorRight R P) p) =
      homologyZeroMap q (e p) := fun p => by
    refine (DFunLike.congr_fun (homologyZeroMap_comp _ _) p).symm.trans ?_
    rw [tensorRight_tensorDesc]
    exact DFunLike.congr_fun (homologyZeroMap_comp _ _) p
  have hκt : ∀ x, homologyZeroMap κ (homologyZeroMap t x) = homologyZeroMap u₂ x := fun x =>
    (DFunLike.congr_fun (homologyZeroMap_comp t κ) x).symm.trans
      (DFunLike.congr_fun (congrArg homologyZeroMap htκ) x)
  have hleft : β.comp (homologyZeroMap κ) = RingHom.id _ := by
    refine homologyZero_tensor_hom_ext P hR hP _ _ (fun r => ?_) fun p => ?_
    · have hr : homologyZeroMap (CommDGAlgCat.tensorLeft R P) r =
          homologyZeroMap t (homologyZeroMap (CommDGAlgCat.tensorLeft R A) r) := by
        rw [← RingHom.comp_apply, ← homologyZeroMap_comp, tensorLeft_tensorMap, Category.id_comp]
      rw [hr]
      exact (congrArg β (hκt _)).trans (hβt _)
    · refine (congrArg β (hκR p)).trans ?_
      exact (hβf _).trans (congrArg (homologyZeroMap (CommDGAlgCat.tensorRight R P))
        (e.symm_apply_apply p))
  have hright : hpush.desc f (zeroRingMap t) hf ≫ zeroRingMap κ = 𝟙 _ := by
    refine hpush.hom_ext ?_ ?_ <;> refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    · change homologyZeroMap κ (β (homologyZeroMap q x)) = homologyZeroMap q x
      exact (congrArg (homologyZeroMap κ) (hβf x)).trans
        ((hκR _).trans (congrArg (homologyZeroMap q) (e.apply_symm_apply x)))
    · change homologyZeroMap κ (β (homologyZeroMap u₂ x)) = homologyZeroMap u₂ x
      exact (congrArg (homologyZeroMap κ) (hβt x)).trans (hκt x)
  exact ⟨Function.LeftInverse.injective (g := β) fun y => DFunLike.congr_fun hleft y,
    Function.RightInverse.surjective (g := β) fun y =>
      congrArg (fun φ : zeroRing Y ⟶ _ => φ y) hright⟩

/-- The resolution of a discrete algebra over a field is flat. -/
theorem isFlatMap_fromGround_resolution {k : Type u} [Field k] [CharZero k]
    (B : RanContractible.Algebras k) :
    IsFlatMap (fromGround ((resolutionAlgebras k).obj B)) := by
  let A₀ := CommAlgCat.of k k
  let f : A₀ ⟶ B.obj := CommAlgCat.ofHom (Algebra.ofId k B.obj)
  have hflat : f.hom.toRingHom.Flat :=
    RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat k B.obj)
  have hb : IsHomologyBijective (fromGround (resolvedObj k A₀).1) := by
    refine (isHomologyBijective_resolutionProj fun i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
      eq_zero_of_mem_degreeZeroDeg (k := k) (A := A₀) hi.ne ha).of_trans ?_
    refine isHomologyBijective_of_surjective _ (fun x => ⟨x, ?_⟩) fun a ha _ => ⟨0, map_zero _, ?_⟩
    · exact AlgHom.commutes (R := k) _ (x : k)
    · exact (map_zero _).trans ((AlgHom.commutes (R := k) _ (a : k)).symm.trans ha).symm
  have e : fromGround ((resolutionAlgebras k).obj B) =
      fromGround (resolvedObj k A₀).1 ≫ resolutionMap ((degreeZeroAlgebras k).map f) :=
    groundAlgebra_hom_ext _ _
  rw [e]
  exact (isFlatMap_of_isHomologyBijective hb).comp (isFlatMap_resolvedObj f hflat)

section Family

variable {J : Type} [SmallCategory J] {R A : CommDGAlgCat.{u} k}
  {X Y : WithInitial J ⥤ CommDGAlgCat.{u} k} (φ : X ⟶ Y)
  (u₂ : CommDGAlgCat.tensor R A ⟶ Y.obj WithInitial.star)

/-- The comparison of a tensor product of a cone with the cone of a tensor product. -/
def tensorConeComparison (l : WithInitial J) :
    CommDGAlgCat.tensor R (semifreeResolution (X.obj l)) ⟶ Y.obj l :=
  tensorDesc (CommDGAlgCat.tensorLeft R A ≫ u₂ ≫ Y.map (WithInitial.starInitial.to l))
    (DerivedGeometry.resolutionProj _ ≫ φ.app l)

/-- The comparisons are natural in the level. -/
theorem tensorConeComparison_natural {l l' : WithInitial J} (f : l ⟶ l') :
    tensorMap (𝟙 R) (resolutionMap (X.map f)) ≫ tensorConeComparison φ u₂ l' =
      tensorConeComparison φ u₂ l ≫ Y.map f := by
  refine tensor_hom_ext ?_ ?_
  · rw [← Category.assoc, tensorLeft_tensorMap, Category.id_comp, tensorConeComparison,
      tensorLeft_tensorDesc, tensorConeComparison, tensorLeft_tensorDesc_assoc, Category.assoc,
      Category.assoc, ← Y.map_comp, WithInitial.starInitial.to_comp]
  · rw [← Category.assoc, tensorRight_tensorMap, Category.assoc, tensorConeComparison,
      tensorRight_tensorDesc, tensorConeComparison, tensorRight_tensorDesc_assoc, ← Category.assoc,
      resolutionMap_proj, Category.assoc, Category.assoc, φ.naturality]

/-- **Locality moves from the cone of a tensor product to the tensor product of a cone.**  Let a
semifree `A` map to a cone `c`, its tensor product with the resolution `R` of an algebra to a cone
`Y`, and `φ` the first cone to the second, compatibly.  If at every level the square is a pushout on
`H₀` and `φ` is flat, a left fibration local along `Y` is local along `R ⊗ c`. -/
theorem isLocalAlong_tensorConeInclusion_of_natTrans {k : Type u} [Field k] [CharZero k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {A : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    {F : J ⥤ CommDGAlgCat.{u} k} (c : Cone F) (B : RanContractible.Algebras k)
    {X Y : WithInitial J ⥤ CommDGAlgCat.{u} k} (hc : X = coneFunctor c) (φ : X ⟶ Y)
    (u₁ : A ⟶ X.obj WithInitial.star)
    (u₂ : CommDGAlgCat.tensor ((resolutionAlgebras k).obj B) A ⟶ Y.obj WithInitial.star)
    (w : CommDGAlgCat.tensorRight _ A ≫ u₂ = u₁ ≫ φ.app WithInitial.star)
    (hX : ∀ l, ∀ i < 0, (X.obj l).obj.deg i = ⊥)
    (hY : ∀ l, ∀ i < 0, (Y.obj l).obj.deg i = ⊥)
    (hpush : ∀ l, IsPushout (zeroRingMap (u₁ ≫ X.map (WithInitial.starInitial.to l)))
      (zeroRingMap (CommDGAlgCat.tensorRight ((resolutionAlgebras k).obj B) A))
      (zeroRingMap (φ.app l))
      (zeroRingMap (u₂ ≫ Y.map (WithInitial.starInitial.to l))))
    (hflat : ∀ l, IsFlatMap (φ.app l))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (hloc : SSet.IsLocalAlong
      (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram Y) ⟶
          Over.mk (resolvedDiagram Y)) W) :
    SSet.IsLocalAlong (tensorConeInclusion c B) W := by
  subst hc
  obtain ⟨hD, hA', -⟩ := id hT
  have := animatedAlgebras.quasicategory k
  let R : CommDGAlgCat.{u} k := (resolutionAlgebras k).obj B
  have hR : IsFlatMap (fromGround R) := isFlatMap_fromGround_resolution B
  let G : WithInitial J ⥤ CommDGAlgCat.{u} k :=
    coneShapeLift.{u} J ⋙ Functor.prod' (𝟭 _) ((Functor.const _).obj B) ⋙
      tensorModels (resolvedCone c)
  have hG : ∀ l, IsSemifree (G.obj l) := fun l =>
    isSemifree_tensor (isSemifree_semifreeResolution _) (isSemifree_semifreeResolution _)
  have hG' : ∀ l, ∀ i < 0, (G.obj l).obj.deg i = ⊥ := fun l i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_isSemifree_of_neg (hG l) i hi a ha
  let κ : G ⟶ Y :=
    { app := fun l => tensorConeComparison φ u₂ l
      naturality := fun l l' f => by
        change tensorMap ((resolutionAlgebras k).map (𝟙 B))
          (resolutionMap ((coneFunctor c).map f)) ≫ _ = _
        rw [CategoryTheory.Functor.map_id]
        exact tensorConeComparison_natural φ u₂ f }
  have hκ : ∀ l, IsHomologyBijective (κ.app l) := fun l =>
    isHomologyBijective_tensorDesc hR hA (hX l)
      (u₁ ≫ (coneFunctor c).map (WithInitial.starInitial.to l))
      (u₂ ≫ Y.map (WithInitial.starInitial.to l)) (φ.app l)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans ((Category.assoc _ _ _).trans
        ((congrArg (u₁ ≫ ·) (φ.naturality (WithInitial.starInitial.to l)).symm).trans
          (Category.assoc _ _ _).symm))))
      (hpush l) (hflat l)
  let A := AsSmall.down.{0, 0, u + 1} (C := WithInitial J)
  let G₁ : AsSmall.{u + 1} (WithInitial J) ⥤ (semifreeAlgebras k).Obj :=
    A ⋙ coneShapeLift.{u} J ⋙ Functor.prod' (𝟭 _) ((Functor.const _).obj B) ⋙
      RanContractible.semifreeFamily (tensorModels (resolvedCone c))
        (isSemifree_tensorModels (resolvedCone c) (isSemifree_resolvedCone c))
  let G₀ := A ⋙ G ⋙ resolveFunctor
  let G₂ := A ⋙ Y ⋙ resolveFunctor
  let η₁ : G₀ ⟶ G₁ :=
    { app := fun l => homOfMap (DerivedGeometry.resolutionProj (G.obj (A.obj l)))
      naturality := fun l l' f => (homOfMap_comp _ _).symm.trans
        ((congrArg homOfMap (resolutionMap_proj _)).trans (homOfMap_comp _ _)) }
  let η₂ : G₀ ⟶ G₂ := Functor.whiskerLeft A (Functor.whiskerRight κ resolveFunctor)
  have h₁ := CoherentNerve.areNaturallyEquivalent_nerveFunctor η₁ fun l =>
    exists_invertibleEdge_homOfMap (isHomologyBijective_resolutionProj (hG' _))
  have h₂ := CoherentNerve.areNaturallyEquivalent_nerveFunctor η₂ fun l =>
    exists_invertibleEdge_homOfMap
      (isHomologyBijective_resolutionMap (hG' _) (hY _) (hκ _))
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  obtain ⟨H, H₀, H₁, hH⟩ := (h₁.symm.trans h₂).comp_right (toAnimated k)
  have e₁ : CoherentNerve.nerveFunctor G₁ ≫ toAnimated k = tensorConeDiagram c B := rfl
  have e₂ : CoherentNerve.nerveFunctor G₂ ≫ toAnimated k = resolvedDiagram Y := rfl
  exact (show ∀ a b, SSet.ι₀ ≫ H = a → SSet.ι₁ ≫ H = b →
      SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ b) ⟶ Over.mk b) W →
      SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ a) ⟶ Over.mk a) W from
    fun a b ha hb h => by
      subst ha hb
      exact (SSet.isLocalAlong_iff_of_isInvertibleTransformation hW _ H hH).2 h)
    _ _ (H₀.trans e₁) (H₁.trans e₂) hloc

end Family

variable {k : Type u} [Field k] [CharZero k]

variable {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (hs : IsSemifree A)
  (B : RanContractible.Algebras k)

include hW hT hs in
/-- **Locality along Postnikov towers passes to their tensor products.** -/
theorem isLocalAlong_tensorConeInclusion_postnikovCone
    (hloc : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) W) :
    SSet.IsLocalAlong (tensorConeInclusion (postnikovCone hA) B) W := by
  let S : StrictSemifree k := ⟨A, hs⟩
  let S' : StrictSemifree k := ⟨CommDGAlgCat.tensor ((resolutionAlgebras k).obj B) A,
    isSemifree_tensor (isSemifree_semifreeResolution _) hs⟩
  let g : S ⟶ S' := ObjectProperty.homMk (CommDGAlgCat.tensorRight _ A)
  let f : Under.mk (𝟙 S) ⟶ Under.mk g := Under.homMk g (Category.id_comp g)
  have hg : IsFlatMap f.right.hom :=
    isFlatMap_tensorRight_of_fromGround A (isFlatMap_fromGround_resolution B) hs
  refine isLocalAlong_tensorConeInclusion_of_natTrans hT hs (postnikovCone hA) B
    (X := (towerFamily S).obj (Under.mk (𝟙 S))) (Y := (towerFamily S).obj (Under.mk g)) rfl
    ((towerFamily S).map f) ((towerUnit S).app (Under.mk (𝟙 S))) ((towerUnit S).app (Under.mk g))
    ((towerUnit S).naturality f) (fun l => towerFamily_connective S l _)
    (fun l => towerFamily_connective S l _) (fun l => isPushout_towerUnit S l f)
    (fun l => isFlatMap_towerCones S l f hg) hW
    (hloc S'.obj S'.deg_eq_bot S'.property)

include hW hT hs in
/-- **Locality along the squares of Postnikov stages passes to their tensor products.** -/
theorem isLocalAlong_tensorConeInclusion_squareCone (n : ℕ)
    (hloc : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) W) :
    SSet.IsLocalAlong (tensorConeInclusion (postnikovSquareZero hA n).squareCone B) W := by
  let S : StrictSemifree k := ⟨A, hs⟩
  let S' : StrictSemifree k := ⟨CommDGAlgCat.tensor ((resolutionAlgebras k).obj B) A,
    isSemifree_tensor (isSemifree_semifreeResolution _) hs⟩
  let g : S ⟶ S' := ObjectProperty.homMk (CommDGAlgCat.tensorRight _ A)
  let f : Under.mk (𝟙 S) ⟶ Under.mk g := Under.homMk g (Category.id_comp g)
  have hg : IsFlatMap f.right.hom :=
    isFlatMap_tensorRight_of_fromGround A (isFlatMap_fromGround_resolution B) hs
  refine isLocalAlong_tensorConeInclusion_of_natTrans hT hs
    (postnikovSquareZero hA n).squareCone B (X := (squareFamily S n).obj (Under.mk (𝟙 S)))
    (Y := (squareFamily S n).obj (Under.mk g)) rfl
    ((squareFamily S n).map f) ((squareUnit S n).app (Under.mk (𝟙 S)))
    ((squareUnit S n).app (Under.mk g)) ((squareUnit S n).naturality f)
    (fun l => squareFamily_connective S n l _) (fun l => squareFamily_connective S n l _)
    (fun l => isPushout_squareUnit S n l f) (fun l => isFlatMap_squareCones S n l f hg) hW
    (hloc S'.obj S'.deg_eq_bot S'.property)

end SatakeTheory.RankOne.DerivedGeometry

end
