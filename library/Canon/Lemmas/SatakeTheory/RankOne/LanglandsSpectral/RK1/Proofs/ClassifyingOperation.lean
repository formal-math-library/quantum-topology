import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative

/-!
# The operation of `pt/𝔾ₘ` that multiplies the points and its line bundles

The stack `pt/𝔾ₘ` has an operation that on pairs of trivial torsors is the multiplication of the
group.  The trivial torsor is a unit for it on both sides, so the pullback of a line bundle along
it is the product of the pullbacks along the projections.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.exists_operation_groupMul_pullbackClass_eq_mul`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
open InfinityCat.pathFibreProduct
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Z : Over (animatedAlgebras k : SSet.{u + 1})} {η : (classifying G).animatedPoints ⟶ Z}
  {m : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶ Z}

/-- A map into the square that on the trivial torsors is given by a pair of homomorphisms with
product the identity is a section of an operation that is multiplication there. -/
theorem areNaturallyEquivalentOver_comp_operation
    (hη : IsUniversalMapTo IsDerivedStack η) {φ : groupSquare G ⟶ G}
    (hm : AreNaturallyEquivalentOver Z.hom ((pairsToSquare η).left ≫ m.left)
      ((animatedPointsMap (classifyingHom φ)).left ≫ η.left))
    (j : Z ⟶ Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom)) (α β : G ⟶ G)
    (hd : groupPair α β ≫ φ = 𝟙 G)
    (h₁ : AreNaturallyEquivalentOver Z.hom (η.left ≫ j.left ≫ pullback.fst Z.hom Z.hom)
      ((animatedPointsMap (classifyingHom α)).left ≫ η.left))
    (h₂ : AreNaturallyEquivalentOver Z.hom (η.left ≫ j.left ≫ pullback.snd Z.hom Z.hom)
      ((animatedPointsMap (classifyingHom β)).left ≫ η.left)) :
    AreNaturallyEquivalentOver Z.hom (j ≫ m).left (𝟙 Z.left) := by
  have := animatedAlgebras.quasicategory k
  have hZ := hη.1
  have := hZ.innerFibration
  have hq := hZ.isCoCartesianFibration
  let d := (animatedPointsMap (classifyingHom (groupPair α β))).left
  have hgraph : AreNaturallyEquivalentOver (pullback.snd Z.hom Z.hom ≫ Z.hom)
      (η.left ≫ j.left) (d ≫ (pairsToSquare η).left) := by
    refine areNaturallyEquivalentOver_pairs hZ hZ ?_ ?_
    · rw [Category.assoc, Category.assoc, pairsToSquare_fst]
      exact h₁
    · rw [Category.assoc, Category.assoc, pairsToSquare_snd]
      exact h₂
  refine (hη.2.2 Z hZ hη.2.1).areNaturallyEquivalentOver hZ (f := j ≫ m) (f' := 𝟙 Z) ?_
  have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.hom) m.left (Over.w m)
    hgraph
  have e₂ := CatTransfer.areNaturallyEquivalentOver_comp_left d hm
  rw [Category.assoc, Category.assoc] at e₁
  refine CatTransfer.areNaturallyEquivalentOver_trans hq e₁
    ((congrArg (AreNaturallyEquivalentOver Z.hom _) ?_).mp e₂)
  refine (Category.assoc d (ClassicalPrestack.pointsMap (classifyingHom φ)) η.left).symm.trans ?_
  change ClassicalPrestack.pointsMap (classifyingHom (groupPair α β ≫ φ)) ≫ η.left = _
  rw [hd]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The multiplication of `pt/𝔾ₘ` and its line bundles.** -/
theorem exists_operation_groupMul_pullbackClass_eq_mul
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hG : ∀ (R) (g h : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R), g * h = h * g) :
    ∃ m : Over.mk (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) ⟶ Z.obj,
      AreNaturallyEquivalentOver Z.obj.hom ((pairsToSquare η).left ≫ m.left)
        ((animatedPointsMap (classifyingHom (groupMul _ hG))).left ≫ η.left) ∧
      ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z L →
        pullbackClass (ObjectProperty.homMk m : Prestack.prod Z Z ⟶ Z) (sheafClass L) =
          pullbackClass (Prestack.prod.fst Z Z) (sheafClass L) *
            pullbackClass (Prestack.prod.snd Z Z) (sheafClass L) := by
  let G := affineGroupFunctor k (AddMonoidAlgebra k ℤ)
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  have hZ := Z.property
  have hq := hZ.isCoCartesianFibration
  have := hZ.innerFibration
  have hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y Z.obj) :=
    fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hη.2.1
  obtain ⟨-, e, -, -, -, hv⟩ := exists_shearMap_translation_classifying hT
    (fun R => inferInstance) hG hη hMaps
  have hloc : IsLocalAlong (pairsToSquare η) Z.obj :=
    (classifying G).isLocalAlong_pairs_of_isUniversalMapTo hT (fun x => inferInstance)
      (T := (classifying (groupSquare G)).animatedPoints) (isPullback_classifyingPairs G) hη hη hZ
      hMaps (pairsToSquare η) (pairsToSquare_fst η) (pairsToSquare_snd η)
  obtain ⟨m, hm⟩ := hloc.exists_comp_areNaturallyEquivalentOver hZ
    (animatedPointsMap (classifyingHom (groupMul G hG)) ≫ η)
  refine ⟨m, hm, fun L hL => ?_⟩
  -- the point and the trivial torsors
  let π : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  have hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π := by
    have h := isStronglyInitial_ofAlgebraFunctor_self (k := k) hT
    obtain ⟨d⟩ := h.nonempty_edge ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
    exact ⟨(d.map e.left).ofEq ((congrArg (fun o => e.left.app (op ⦋0⦌)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) o)) (ComposableArrows.ext₀ rfl)).trans hv)
        rfl⟩
  let a : nerve (CommAlgCat.{u} k) _⦋0⦌ := nerveEquiv.symm (CommAlgCat.of k k)
  have ha : IsStronglyInitial a :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial CommAlgCat.isInitialSelf n σ hσ
  have hsec : AreNaturallyEquivalentOver Z.obj.hom
      ((animatedPointsMap (classifyingHom (groupOne G : G ⟶ G))).left ≫ η.left)
      (η.left ≫ Z.obj.hom ≫ e.left) := by
    have hw : (classifyingSection G ≫ η.left) ≫ Z.obj.hom =
        animatedAlgebras.ofAlgebraFunctor k :=
      (Category.assoc _ _ _).trans ((congrArg (classifyingSection G ≫ ·) (Over.w η)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          classifyingSection_pointsProjection).trans (Category.id_comp _))))
    obtain ⟨H, h₀, h₁, hH⟩ := leftFibrations.exists_homotopy_of_isStronglyInitial hZ ha
      (classifyingSection G ≫ η.left) (animatedAlgebras.ofAlgebraFunctor k ≫ e.left)
      (hw.trans ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) (Over.w e).symm).trans (Category.assoc _ _ _).symm))) hv.symm
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (classifying G).pointsProjection
      (areNaturallyEquivalentOver_of_overHomotopy
        (T := Over.mk ((classifyingSection G ≫ η.left) ≫ Z.obj.hom)) hZ H h₀ h₁ hH)
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp h
    · exact (Category.assoc _ _ _).symm
    · exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ e.left) (Over.w η).symm)).trans (Category.assoc _ _ _)
  have hid : AreNaturallyEquivalentOver Z.obj.hom (η.left ≫ 𝟙 Z.obj.left)
      ((animatedPointsMap (classifyingHom (𝟙 G))).left ≫ η.left) := by
    rw [show (animatedPointsMap (classifyingHom (𝟙 G))).left ≫ η.left = η.left ≫ 𝟙 Z.obj.left from
      (Category.id_comp _).trans (Category.comp_id _).symm]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have hone : AreNaturallyEquivalentOver Z.obj.hom (η.left ≫ Z.obj.hom ≫ e.left)
      ((animatedPointsMap (classifyingHom (groupOne G : G ⟶ G))).left ≫ η.left) :=
    CatTransfer.areNaturallyEquivalentOver_symm hq hsec
  let μ : Prestack.prod Z Z ⟶ Z := ObjectProperty.homMk m
  refine LanglandsStatement.RankOne.pullbackClass_operation_eq_mul hη hπ
    (μ := μ) (pullbackClass_eq_of_areNaturallyEquivalentOver ?_)
    (pullbackClass_eq_of_areNaturallyEquivalentOver ?_) hL
  · refine areNaturallyEquivalentOver_comp_operation hη hm
      (Prestack.prod.lift (𝟙 Z) (toPoint Z ≫ π)).hom (𝟙 G) (groupOne G) ?_ ?_ ?_
    · ext R x
      exact mul_one x
    · exact (congrArg (fun t => AreNaturallyEquivalentOver Z.obj.hom (η.left ≫ t) _)
        (pullback.lift_fst _ _ _)).mpr hid
    · exact (congrArg (fun t => AreNaturallyEquivalentOver Z.obj.hom (η.left ≫ t) _)
        (pullback.lift_snd _ _ _)).mpr hone
  · refine areNaturallyEquivalentOver_comp_operation hη hm
      (Prestack.prod.lift (toPoint Z ≫ π) (𝟙 Z)).hom (groupOne G) (𝟙 G) ?_ ?_ ?_
    · ext R x
      exact one_mul x
    · exact (congrArg (fun t => AreNaturallyEquivalentOver Z.obj.hom (η.left ≫ t) _)
        (pullback.lift_fst _ _ _)).mpr hone
    · exact (congrArg (fun t => AreNaturallyEquivalentOver Z.obj.hom (η.left ≫ t) _)
        (pullback.lift_snd _ _ _)).mpr hid

end SatakeTheory.RankOne.LanglandsSpectral

end
