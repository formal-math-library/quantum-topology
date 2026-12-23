import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedLifts
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.TorsorPairs

/-!
# Self-intersection of the arrows out of the trivial torsor

Let `v` be the image of the trivial torsor in a left fibration `S` over animated algebras.  When
the universal pair over the ground ring is initial over its source, the pairs of arrows out of `v`
with a common end have a strongly initial point over the tensor product of the ground ring with
`H`, so they are corepresented by a smooth algebra.  Hence they are Postnikov local, and their
points lift backwards along maps bijective on `H₀`.

## Main results

* `SSet.IsLocalAlong.of_isStronglyInitial`: left fibrations corepresented over the same vertex are
  local along the same maps.
* `DerivedGeometry.isPostnikovLocal_of_isStronglyInitial`: corepresented left fibrations are
  Postnikov local.
* `DerivedGeometry.exists_isStronglyInitial_torsorIntersection`: the strongly initial point.
* `DerivedGeometry.isPostnikovLocal_torsorIntersection`,
  `DerivedGeometry.exists_edge_over_torsorIntersection`: locality and backward lifts.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.SSet

variable {B : SSet.{u}} {T T' W W' : Over B}

/-- Left fibrations with strongly initial points over the same vertex are local along the same
maps. -/
theorem IsLocalAlong.of_isStronglyInitial (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) {w : W.left _⦋0⦌} (hw : IsStronglyInitial w)
    {w' : W'.left _⦋0⦌} (hw' : IsStronglyInitial w') (e : W'.hom.app _ w' = W.hom.app _ w)
    {j : T ⟶ T'} (h : IsLocalAlong j W') : IsLocalAlong j W := by
  obtain ⟨f, hf, hfw⟩ := hW'.exists_map_of_isStronglyInitial W.hom hw w' e
  obtain ⟨g, hg, hgw⟩ := hW.exists_map_of_isStronglyInitial W'.hom hw' w e.symm
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := hW.exists_homotopy_of_isStronglyInitial hw (f ≫ g) (𝟙 _)
    (by rw [Category.assoc, hg, hf, Category.id_comp])
    ((congrArg (g.app _) hfw).trans hgw)
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := hW'.exists_homotopy_of_isStronglyInitial hw' (𝟙 _) (g ≫ f)
    (by rw [Category.assoc, hf, hg, Category.id_comp])
    ((congrArg (f.app _) hgw).trans hfw).symm
  have hpost : ∀ {K : SSet.{u}} (q : K ⟶ B),
      HigherCat.IsWeakEquivalence (mapOver.postcomp q f hf) := fun q =>
    mapOver.isWeakEquivalence_postcomp q f hf g hg Φ hΦ₀ hΦ₁
      (hΦ.trans (by rw [Category.assoc, hg, hf])) Ψ hΨ₀ hΨ₁ (hΨ.trans (by rw [Category.id_comp]))
  have := hW.kanComplex_mapOver T.hom
  have := hW.kanComplex_mapOver T'.hom
  have := hW'.kanComplex_mapOver T.hom
  have := hW'.kanComplex_mapOver T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at h ⊢
  refine HigherCat.IsWeakEquivalence.of_comp_right (hpost T.hom) ?_
  rw [← mapOver.postcomp_precomp]
  exact (hpost T'.hom).comp h

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Corepresented left fibrations over animated algebras are Postnikov local.** -/
theorem isPostnikovLocal_of_isStronglyInitial (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    {w : W.left _⦋0⦌} (hw : IsStronglyInitial w) : IsPostnikovLocal W :=
  have := animatedAlgebras.quasicategory k
  have he : (Prestack.Spec (W.hom.app _ w)).proj.app _ (Prestack.Spec.identityPoint _) =
      W.hom.app _ w := Prestack.Spec.proj_identityPoint _
  have hi : IsStronglyInitial (Prestack.Spec.identityPoint (W.hom.app _ w)) :=
    HomInitial.isStronglyInitial_identity _
  have hl := isPostnikovLocal_spec hT (W.hom.app _ w)
  have hS := (Prestack.Spec (W.hom.app _ w)).2
  { tower := fun A hA hs =>
      ⟨SSet.IsLocalAlong.of_isStronglyInitial hW hS hw hi he (hl.tower A hA hs).1, fun n =>
        SSet.IsLocalAlong.of_isStronglyInitial hW hS hw hi he ((hl.tower A hA hs).2 n)⟩
    split := fun T _ _ N _ _ _ _ _ _ m =>
      SSet.IsLocalAlong.of_isStronglyInitial hW hS hw hi he (hl.split T N m) }

section

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)

/-- The pairs of arrows out of the trivial torsor with a common end form a left fibration. -/
theorem leftFibrations_torsorIntersection (hS : leftFibrations S.hom) :
    leftFibrations (pullback.snd (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ≫
      sliceEnd (torsorVertex H η) ≫ S.hom) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have hz := leftFibrations_sliceEnd (torsorVertex H η)
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) hz)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hz hS)

/-- **The pairs of arrows out of the trivial torsor have a strongly initial point over `k ⊗ H`**,
when the universal pair over the ground ring is initial over its source. -/
theorem exists_isStronglyInitial_torsorIntersection (hS : leftFibrations S.hom)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k))))) :
    ∃ w : (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) _⦋0⦌,
      IsStronglyInitial w ∧
        (pullback.snd (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ≫
            sliceEnd (torsorVertex H η) ≫ S.hom).app _ w =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            (nerveEquiv.symm (CommAlgCat.of k (k ⊗[k] H))) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let R : TrivialTorsors k H := Translation.torsor (CommAlgCat.of k k)
  refine ⟨(torsorPairs η R).app _ (universalArrow R),
    (isInitialOver_torsorArrows_iff η R).1 hloop, ?_⟩
  have h₁ : torsorPairs η R ≫ pullback.fst _ _ =
      nerveMap (structuredToComma R) ≫ nerveMap (Comma.snd _ _) ≫ torsorSlice H η := by
    rw [← pullback.lift_fst (f := sliceEnd (torsorVertex H η)) (g := arrowTarget S.left)
      (pullback.fst (sliceEnd (torsorVertex H η)) (sliceEnd (torsorImage η R)))
      (pullback.snd _ _ ≫ pullback.snd _ _) (pullback.condition.trans (Category.assoc _ _ _).symm)]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ pullback.fst _ _) (torsorPairs_pairsToArrows η R)).trans ?_
    rw [Category.assoc, torsorArrows, pullback.lift_fst]
  have h : torsorPairs η R ≫ pullback.snd _ _ ≫ sliceEnd (torsorVertex H η) ≫ S.hom =
      nerveMap (structuredToComma R) ≫ nerveMap (Comma.snd _ _) ≫
        nerveMap (Translation.forgetPoint k H) ≫ (classifyingPoints k H).hom := by
    refine (congrArg (torsorPairs η R ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ S.hom) pullback.condition.symm).trans (Category.assoc _ _ _)))).trans ?_
    rw [reassoc_of% h₁]
    refine congrArg (fun f => nerveMap (structuredToComma R) ≫ nerveMap (Comma.snd _ _) ≫ f) ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ S.hom) (torsorSlice_sliceEnd H η))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w η)))
  refine (congrArg (fun f => f.app _ (universalArrow R)) h).trans ?_
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable [Algebra ℚ k]

/-- **The self-intersection of the trivial torsor is Postnikov local.** -/
theorem isPostnikovLocal_torsorIntersection [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hS : leftFibrations S.hom)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k))))) :
    IsPostnikovLocal (Over.mk (pullback.snd (sliceEnd (torsorVertex H η))
      (sliceEnd (torsorVertex H η)) ≫ sliceEnd (torsorVertex H η) ≫ S.hom)) := by
  obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_torsorIntersection η hS hloop
  exact isPostnikovLocal_of_isStronglyInitial hT (leftFibrations_torsorIntersection η hS) hw

end

/-- **Backward lifts in the self-intersection of the trivial torsor.** -/
theorem exists_edge_over_torsorIntersection {k : Type u} [Field k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {S : Over (animatedAlgebras k)}
    (η : classifyingPoints k H ⟶ S) (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : leftFibrations S.hom)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    {P P' : CommDGAlgCat.{u} k} (hP : ∀ i < 0, P.obj.deg i = ⊥)
    (hP' : ∀ i < 0, P'.obj.deg i = ⊥) {f : P ⟶ P'} (hf : Function.Bijective (homologyZeroMap f))
    (y : (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) _⦋0⦌)
    (hy : (pullback.snd (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ S.hom).app _ y =
      (toAnimated k).app _ (algebraVertex (resolvedAlgebra P'))) :
    ∃ (x : (pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) _⦋0⦌)
      (e : SSet.Edge x y),
      (pullback.snd (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ≫
          sliceEnd (torsorVertex H η) ≫ S.hom).app _ e.edge =
        ((algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P')
          (resolutionMap f)).map (toAnimated k)).edge := by
  obtain ⟨w, hw, he⟩ := exists_isStronglyInitial_torsorIntersection η hS hloop
  let A := CommAlgCat.of k (k ⊗[k] H)
  have : Algebra.Smooth k A := inferInstanceAs (Algebra.Smooth k (k ⊗[k] H))
  exact exists_edge_over_of_isStronglyInitial A hT (leftFibrations_torsorIntersection η hS) hw he
    hP hP' hf y hy

end SatakeTheory.RankOne.DerivedGeometry

end
