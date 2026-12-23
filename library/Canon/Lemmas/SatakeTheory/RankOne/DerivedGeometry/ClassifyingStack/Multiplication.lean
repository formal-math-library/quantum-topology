import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.PairsLocality

/-!
# The multiplication of a classifying stack of a commutative group

The stackification of the classifying prestack of a functor of commutative groups inherits the
multiplication: derived stacks into which maps form derived stacks do not distinguish the pairs
of points from the product of the stack with itself.  The shear of the multiplication is an
equivalence, with inverse the shear of division, and translation at the point of the trivial
torsor is homotopic to the identity.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_shearMap_translation_classifying`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.pathFibreProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Z : Over (animatedAlgebras k : SSet.{u + 1})} (η : (classifying G).animatedPoints ⟶ Z)

/-- The pairs of trivial torsors in the product of the stack with itself. -/
def pairsToSquare : (classifying (groupSquare G)).animatedPoints ⟶
    Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) :=
  Over.homMk (U := (classifying (groupSquare G)).animatedPoints)
    (pullback.lift ((animatedPointsMap (classifyingHom (groupFst G))) ≫ η).left
      ((animatedPointsMap (classifyingHom (groupSnd G))) ≫ η).left
      ((Over.w (animatedPointsMap (classifyingHom (groupFst G)) ≫ η)).trans
        (Over.w (animatedPointsMap (classifyingHom (groupSnd G)) ≫ η)).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans
      (Over.w (animatedPointsMap (classifyingHom (groupSnd G)) ≫ η)))

theorem pairsToSquare_fst : (pairsToSquare η).left ≫ pullback.fst Z.hom Z.hom =
    (animatedPointsMap (classifyingHom (groupFst G))).left ≫ η.left :=
  pullback.lift_fst _ _ _

theorem pairsToSquare_snd : (pairsToSquare η).left ≫ pullback.snd Z.hom Z.hom =
    (animatedPointsMap (classifyingHom (groupSnd G))).left ≫ η.left :=
  pullback.lift_snd _ _ _

variable {η}

/-- The product of a left fibration with itself is a left fibration over the base. -/
theorem leftFibrations_square (hZ : leftFibrations Z.hom) :
    leftFibrations (pullback.snd Z.hom Z.hom ≫ Z.hom) :=
  SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _ hZ) hZ

/-- Shears of the operations of homomorphisms compose as the homomorphisms do. -/
theorem areNaturallyEquivalentOver_shearMap_of_hom (hη : IsUniversalMapTo IsDerivedStack η)
    (hloc : IsLocalAlong (pairsToSquare η) Z) {φ ψ : groupSquare G ⟶ G}
    (hψφ : groupPair φ (groupSnd G) ≫ ψ = groupFst G)
    {m m' : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶ Z}
    (hm : AreNaturallyEquivalentOver Z.hom ((pairsToSquare η).left ≫ m.left)
      ((animatedPointsMap (classifyingHom φ)).left ≫ η.left))
    (hm' : AreNaturallyEquivalentOver Z.hom ((pairsToSquare η).left ≫ m'.left)
      ((animatedPointsMap (classifyingHom ψ)).left ≫ η.left)) :
    AreNaturallyEquivalentOver (pullback.snd Z.hom Z.hom ≫ Z.hom)
      (𝟙 (pullback Z.hom Z.hom)) ((shearMap m).left ≫ (shearMap m').left) := by
  have := animatedAlgebras.quasicategory k
  have hZ := hη.1
  have := hZ.innerFibration
  have hq := hZ.isCoCartesianFibration
  let s := (animatedPointsMap (classifyingHom (groupPair φ (groupSnd G)))).left
  -- the shear on pairs of trivial torsors
  have hs : AreNaturallyEquivalentOver (pullback.snd Z.hom Z.hom ≫ Z.hom)
      ((pairsToSquare η).left ≫ (shearMap m).left) (s ≫ (pairsToSquare η).left) := by
    refine areNaturallyEquivalentOver_pairs hZ hZ ?_ ?_
    · rw [Category.assoc, Category.assoc, shearMap_left_fst, pairsToSquare_fst]
      exact hm
    · rw [Category.assoc, Category.assoc, shearMap_left_snd, pairsToSquare_snd]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  let t : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶
      Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) :=
    Over.homMk (shearMap m).left ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Z.hom) (shearMap_left_snd m)))
  let p : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶ Z :=
    Over.homMk (pullback.fst Z.hom Z.hom) pullback.condition
  have key : AreNaturallyEquivalentOver Z.hom (t ≫ m').left p.left := by
    refine hloc.areNaturallyEquivalentOver hZ (f := t ≫ m') (f' := p) ?_
    have h₁ :=
      CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.hom) m'.left (Over.w m') hs
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left s hm'
    rw [Category.assoc, Category.assoc] at h₁
    have h := CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₂
    rw [show s ≫ (animatedPointsMap (classifyingHom ψ)).left ≫ η.left =
      (animatedPointsMap (classifyingHom (groupFst G))).left ≫ η.left by
        rw [← hψφ]; rfl] at h
    rw [← pairsToSquare_fst η] at h
    exact h
  refine areNaturallyEquivalentOver_pairs hZ hZ ?_ ?_
  · rw [Category.id_comp, Category.assoc, shearMap_left_fst]
    exact CatTransfer.areNaturallyEquivalentOver_symm hq key
  · rw [Category.id_comp, Category.assoc, shearMap_left_snd, shearMap_left_snd]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

variable [Algebra ℚ k]

/-- **The multiplication of a classifying stack.** For a functor of commutative groups the
stack has an operation, commutative up to homotopy, whose shear is an equivalence and a point at
which translation is homotopic to the identity, and the point is the trivial torsor at the ground
ring. -/
theorem exists_shearMap_translation_classifying
    (hE : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ R : CommAlgCat.{u} k, Module.Flat k R)
    (hG : ∀ (R) (g h : G.obj R), g * h = h * g) (hη : IsUniversalMapTo IsDerivedStack η)
    (hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y Z)) :
    ∃ (m : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶ Z)
      (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z),
      IsEquivalenceOver (pullback.snd Z.hom Z.hom ≫ Z.hom) (pullback.snd Z.hom Z.hom ≫ Z.hom)
          (shearMap m).left ∧
        AreNaturallyEquivalentOver Z.hom (pathFibreProduct.translation m e).left (𝟙 Z.left) ∧
        AreNaturallyEquivalentOver Z.hom (baseProd.swap Z Z ≫ m).left m.left ∧
        e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            (nerveEquiv.symm (CommAlgCat.of k k))) =
          η.left.app (op ⦋0⦌)
            ((classifyingSection G).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k k))) := by
  have := animatedAlgebras.quasicategory k
  have hZ := hη.1
  have := hZ.innerFibration
  have hq := hZ.isCoCartesianFibration
  have hloc : IsLocalAlong (pairsToSquare η) Z :=
    (classifying G).isLocalAlong_pairs_of_isUniversalMapTo hE (fun x => hflat _)
      (T := (classifying (groupSquare G)).animatedPoints) (isPullback_classifyingPairs G) hη hη hZ
      hMaps (pairsToSquare η) (pairsToSquare_fst η) (pairsToSquare_snd η)
  obtain ⟨m, hm⟩ := hloc.exists_comp_areNaturallyEquivalentOver hZ
    (animatedPointsMap (classifyingHom (groupMul G hG)) ≫ η)
  obtain ⟨m', hm'⟩ := hloc.exists_comp_areNaturallyEquivalentOver hZ
    (animatedPointsMap (classifyingHom (groupDiv G hG)) ≫ η)
  -- the point of the trivial torsor
  let a : nerve (CommAlgCat.{u} k) _⦋0⦌ := nerveEquiv.symm (CommAlgCat.of k k)
  have ha : IsStronglyInitial a :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial CommAlgCat.isInitialSelf n σ hσ
  have hb : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) a) :=
    isStronglyInitial_ofAlgebraFunctor_self hE
  obtain ⟨σ, hσ, hσa⟩ := leftFibrations.exists_map_of_isStronglyInitial hZ (𝟙 _) hb
    (η.left.app _ ((classifyingSection G).app _ a))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (classifyingSection_pointsProjection (G := G)) (op ⦋0⦌)) a)))
  refine ⟨m, Over.homMk σ hσ, ⟨(Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Z.hom) (shearMap_left_snd m)), (shearMap m').left,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.hom) (shearMap_left_snd m')),
    areNaturallyEquivalentOver_shearMap_of_hom hη hloc ?_ hm hm',
    CatTransfer.areNaturallyEquivalentOver_symm ?_
      (areNaturallyEquivalentOver_shearMap_of_hom hη hloc ?_ hm' hm)⟩, ?_, ?_, hσa⟩
  · ext R x
    exact mul_inv_cancel_right x.1 x.2
  · exact (leftFibrations_square hZ).isCoCartesianFibration
  · ext R x
    exact inv_mul_cancel_right x.1 x.2
  -- the point is the trivial torsor over ordinary algebras
  have hsec : AreNaturallyEquivalentOver Z.hom (classifyingSection G ≫ η.left)
      (animatedAlgebras.ofAlgebraFunctor k ≫ σ) := by
    have hw : (classifyingSection G ≫ η.left) ≫ Z.hom = animatedAlgebras.ofAlgebraFunctor k :=
      (Category.assoc _ _ _).trans ((congrArg (classifyingSection G ≫ ·) (Over.w η)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          classifyingSection_pointsProjection).trans (Category.id_comp _))))
    obtain ⟨H, h₀, h₁, hH⟩ := leftFibrations.exists_homotopy_of_isStronglyInitial hZ ha
      (classifyingSection G ≫ η.left) (animatedAlgebras.ofAlgebraFunctor k ≫ σ)
      (hw.trans ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) hσ.symm).trans (Category.assoc _ _ _).symm))) hσa.symm
    exact areNaturallyEquivalentOver_of_overHomotopy
      (T := Over.mk ((classifyingSection G ≫ η.left) ≫ Z.hom)) hZ H h₀ h₁ hH
  let d := (animatedPointsMap (classifyingHom (groupPair (groupOne G : G ⟶ G) (𝟙 G)))).left
  have hgraph : AreNaturallyEquivalentOver (pullback.snd Z.hom Z.hom ≫ Z.hom)
      (d ≫ (pairsToSquare η).left)
      (η.left ≫ (graphSection (toBase Z ≫ (Over.homMk σ hσ : Over.mk (𝟙 _) ⟶ Z))).left) := by
    refine areNaturallyEquivalentOver_pairs hZ hZ ?_ ?_
    · rw [Category.assoc, Category.assoc, pairsToSquare_fst, graphSection_left_fst]
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left (classifying G).pointsProjection
        hsec
      have e₂ : η.left ≫ (toBase Z ≫ (Over.homMk σ hσ : Over.mk (𝟙 _) ⟶ Z)).left =
          (classifying G).pointsProjection ≫ animatedAlgebras.ofAlgebraFunctor k ≫ σ :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ σ) (Over.w η)).trans (Category.assoc _ _ _))
      rw [e₂]
      exact h
    · rw [Category.assoc, Category.assoc, pairsToSquare_snd, graphSection_left_snd,
        Category.comp_id]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  refine (hη.2.2 Z hZ hη.2.1).areNaturallyEquivalentOver hZ
    (f := pathFibreProduct.translation m (Over.homMk σ hσ)) (f' := 𝟙 Z) ?_
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.hom) m.left (Over.w m)
    (CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations_square hZ).isCoCartesianFibration hgraph)
  rw [Category.assoc, Category.assoc] at h₁
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left d hm
  have hd : groupPair (groupOne G) (𝟙 G) ≫ groupMul G hG = 𝟙 G := by
    ext R x
    exact one_mul x
  have h := CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₂
  have e₁ : d ≫ (animatedPointsMap (classifyingHom (groupMul G hG)) ≫ η).left =
      (η ≫ 𝟙 Z).left := by
    rw [Category.comp_id]
    refine (Category.assoc d (ClassicalPrestack.pointsMap (classifyingHom (groupMul G hG)))
      η.left).symm.trans ?_
    change ClassicalPrestack.pointsMap (classifyingHom (groupPair (groupOne G) (𝟙 G) ≫
      groupMul G hG)) ≫ η.left = _
    rw [hd]
    exact Category.id_comp _
  rw [e₁] at h
  exact h
  -- commutativity, seen on pairs of trivial torsors
  let τ := groupPair (groupSnd G) (groupFst G)
  let s := (animatedPointsMap (classifyingHom τ)).left
  have hτ : τ ≫ groupMul G hG = groupMul G hG := by
    ext R x
    exact hG R _ _
  refine hloc.areNaturallyEquivalentOver hZ (f := baseProd.swap Z Z ≫ m) (f' := m) ?_
  have hs : (pairsToSquare η).left ≫ (baseProd.swap Z Z).left =
      s ≫ (pairsToSquare η).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pairsToSquare_snd η).trans ?_))
      rw [Category.assoc, pairsToSquare_fst]
      rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pairsToSquare_fst η).trans ?_))
      rw [Category.assoc, pairsToSquare_snd]
      rfl
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left s hm
  rw [show s ≫ (pairsToSquare η ≫ m).left = (pairsToSquare η ≫ baseProd.swap Z Z ≫ m).left from
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m.left) hs.symm).trans (Category.assoc _ _ _))] at h
  rw [show s ≫ (animatedPointsMap (classifyingHom (groupMul G hG)) ≫ η).left =
    (animatedPointsMap (classifyingHom (groupMul G hG)) ≫ η).left by
      conv_rhs => rw [← hτ]
      rfl] at h
  exact CatTransfer.areNaturallyEquivalentOver_trans hq h
    (CatTransfer.areNaturallyEquivalentOver_symm hq hm)

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

end
