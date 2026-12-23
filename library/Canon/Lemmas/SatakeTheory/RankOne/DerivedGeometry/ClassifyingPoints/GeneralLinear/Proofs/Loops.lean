import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.PointValue
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AnimatedDG.ResolvedLifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameStack
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.GeneralLinear.Proofs.TorsorFamilyLoops
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.Proofs

/-!
# Derived stacks with loops a general linear group

Modules satisfy flat descent, so the families of single modules form a derived stack.  The family
of free modules of the trivial torsors of `GL_n` lies, up to natural equivalence, over their
algebras, so it gives a map of the classifying prestack of `GL_n` to that stack, and its universal
loops say that the loops at the trivial torsor are `GL_n`.

## Main results

* `DerivedGeometry.Frame.exists_eq_hom_of_areNaturallyEquivalent`: moving a map to a left
  fibration over a naturally equivalent base.
* `DerivedGeometry.Frame.exists_stack_loops`: for a group whose points are the invertible matrices.
* `DerivedGeometry.exists_generalLinear_loops`: for `GL_n`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.LeftLocalization
  InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

namespace Frame

open _root_.DerivedGeometry.Frame

/-- **A map to a left fibration moves over a natural equivalence of its base map.** -/
theorem exists_eq_hom_of_areNaturallyEquivalent {P Y B : SSet.{u}} [Quasicategory B] {q : Y ⟶ B}
    (hq : leftFibrations q) (w : P ⟶ Y) {f : P ⟶ B} (h : AreNaturallyEquivalent f (w ≫ q)) :
    ∃ w' : P ⟶ Y, w' ≫ q = f ∧ AreNaturallyEquivalent w' w := by
  obtain ⟨G, hG₀, hG₁, hG⟩ := h
  obtain ⟨L, hL₁, hL⟩ := hq.exists_lift_from_one G hG w hG₁.symm
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, hG₀], L, rfl, hL₁, fun x => ?_⟩
  refine (InfinityCat.isInvertibleEdge_iff_edge _).2 (hq.isInvertibleEdge_of_map ?_)
  have e : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G) =
      q.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ L)) := by
    rw [← hL, ← Category.assoc, SSet.yonedaEquiv_comp]
  exact (congrArg B.IsInvertibleEdge e).mp ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hG x))

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The resolved ground ring is strongly initial, when semifree algebras model animated ones. -/
theorem isStronglyInitial_resolvedGround (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    IsStronglyInitial (dgVertex (resolvedObj k (CommAlgCat.of k k))) := by
  have := animatedAlgebras.quasicategory k
  refine hT.isStronglyInitial_of_app ?_
  obtain ⟨Θ, h₀, h₁, hΘ⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  let c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (CommAlgCat.of k k)
  have hi : InfinityCat.IsInvertibleEdge (InfinityCat.MapEdge.component Θ h₀ h₁ c) :=
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) rfl (hΘ c)
  obtain ⟨I⟩ := hi.nonempty_invStruct
  have hc : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c) :=
    isStronglyInitial_ofAlgebraFunctor_ground k
  refine (congrArg IsStronglyInitial ?_).mp (IsStronglyInitial.of_invStruct hc I)
  exact congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

variable {k} {ι : Type u} [Fintype ι] [DecidableEq ι] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)

omit [Algebra ℚ k] [Fintype ι] [DecidableEq ι] in
/-- The algebra of the homology of a free module is that of its semifree algebra. -/
theorem toAlgebras_dgAlgebraPiZero [Fintype ι] [DecidableEq ι] [Algebra ℚ k] :
    CoherentNerve.mapOfEnriched (toAlgebras k ι) ≫ dgAlgebraPiZero k =
      toMatrices k ι ≫ nerveMap (MatrixAlgebra.forget k ι) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_)
  refine Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg (semifreeZeroHomology k).map
    (CoherentNerve.underlying_comp_map _ (toAlgebras k ι) _)

/-- The algebra of the resolved homology of a trivial torsor is its algebra. -/
def torsorMatricesForgetIso :
    torsorMatrices ρ hρ ⋙ inducedFunctor (resolvedMatrices k ι).obj ⋙ MatrixAlgebra.forget k ι ≅
      ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H)) :=
  NatIso.ofComponents (fun a => zeroClassIso a.base) fun {a b} f =>
    (Category.assoc _ _ _).trans (congrArg ((zeroClassIso a.base).hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (f.base ≫ ·)
        (zeroClassIso b.base).inv_hom_id).trans (Category.comp_id _))))

include hρ in
/-- **A group whose points are the invertible matrices has a derived stack with loops itself.** -/
theorem exists_stack_loops (hbij : ∀ R, Function.Bijective (ρ R))
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) augmentationIndex = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) cosimplicialInclusion)) :
    ∃ (S : Over (animatedAlgebras k)) (η : classifyingPoints k H ⟶ S), IsDerivedStack S ∧
      ∀ R : TrivialTorsors k H, IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
        ((torsorArrows η).app _ (universalPair R)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L, F, hL, hF⟩ := exists_torsorFamily ρ hρ
  obtain ⟨S, hS, Φ, hΦ, hΦp⟩ := exists_singleModuleStack hT hflat
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have : Quasicategory (singleModuleFamilies k) := quasicategory_singleModuleFamilies
  let p := markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]
  let G := F ≫ p
  -- the algebras of the family
  have hG : G = (L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι)) ≫
      CoherentNerve.mapOfEnriched (toAlgebras k ι) := by
    refine ((lift_fst (F ≫ p) (SSet.const (NFin.pt.{u + 1} 1))).symm.trans
      (congrArg (· ≫ fst _ _) (comp_moduleValue_proj F).symm)).trans ?_
    refine (congrArg (· ≫ fst _ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ moduleFamilyProj k) hF))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Category.assoc _ _ _))
  have hres : ∀ v, ∃ R, simplexAlgebra (G.app (op ⦋0⦌) v) (0 : Fin 1) = resolvedObj k R := fun v =>
    by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    refine ⟨a.base, ?_⟩
    rw [show G.app (op ⦋0⦌) (nerveEquiv.symm a) = dgVertex (resolvedObj k a.base) from
      (congrArg (p.app _) (app_torsor_eq_freeVertex ρ hρ hL hF a)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (freeFamilies_proj (k := k) (ι := ι)) (op ⦋0⦌))
        (dgVertex (resolvedObj k a.base)))]
    rfl
  have hzero : AreNaturallyEquivalent (G ≫ dgAlgebraPiZero k)
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).pointsProjection := by
    let L' := CoherentNerve.mapOfEnriched (resolvedInclusion k ι)
    refine ((congrArg (· ≫ dgAlgebraPiZero k) hG).trans ((Category.assoc (L ≫ L') _ _).trans
      ((congrArg ((L ≫ L') ≫ ·) toAlgebras_dgAlgebraPiZero).trans
        ((Category.assoc (L ≫ L') _ _).symm.trans
          (congrArg (· ≫ nerveMap (MatrixAlgebra.forget k ι)) ((Category.assoc L L' _).trans
            ((congrArg (L ≫ ·) resolvedInclusion_toMatrices).trans
              ((Category.assoc L _ _).symm.trans (congrArg (· ≫ nerveMap _) hL))))))))) ▸ ?_
    exact CoherentNerve.areNaturallyEquivalent_nerveMap (torsorMatricesForgetIso ρ hρ)
  have hbase : AreNaturallyEquivalent (classifyingPoints k H).hom ((F ≫ Φ) ≫ S.hom) :=
    ((Category.assoc F Φ S.hom).trans ((congrArg (F ≫ ·) hΦp).trans
      (Category.assoc F p (toAnimated k)).symm)).symm ▸
        (areNaturallyEquivalent_toAnimated_of_resolved hres hzero).symm
  obtain ⟨η₀, hη₀, hηF⟩ := exists_eq_hom_of_areNaturallyEquivalent hS.1 (F ≫ Φ) hbase
  refine ⟨S, Over.homMk η₀ hη₀, hS, fun R => ?_⟩
  exact isInitialOver_torsorArrows_of_hasUniversalLoops (Over.homMk η₀ hη₀)
    (((hasUniversalLoops_comp_iff F hΦ).2 (hasUniversalLoops_torsorFamily ρ hρ hL hF hbij
      (isStronglyInitial_resolvedGround k hT))).of_areNaturallyEquivalent _ hηF.symm) R

end Frame

/-- **For each `n` some derived stack under the points of `pt/GL_n` has loops `GL_n`.** -/
theorem exists_generalLinear_loops {k : Type u} [Field k] [CharZero k] (n : ℕ) :
    ∃ (S : Over (animatedAlgebras k))
      (η : classifyingPoints k (Module.GeneralLinearBasis.CoordRing k n) ⟶ S), IsDerivedStack S ∧
      ∀ R : TrivialTorsors k (Module.GeneralLinearBasis.CoordRing k n), IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex (Module.GeneralLinearBasis.CoordRing k n) η))
          (arrowTarget S.left) ≫ arrowSource S.left)
        ((torsorArrows η).app _ (universalPair R)) := by
  classical
  let e : ∀ R : CommAlgCat.{u} k, Matrix (Fin n) (Fin n) R ≃+* Matrix (ULift.{u} (Fin n))
      (ULift.{u} (Fin n)) R := fun R =>
    (Matrix.reindexAlgEquiv R R Equiv.ulift.symm).toRingEquiv
  let ρ : ∀ R : CommAlgCat.{u} k,
      (affineGroupFunctor k (Module.GeneralLinearBasis.CoordRing k n)).obj R →*
        (Matrix (ULift.{u} (Fin n)) (ULift.{u} (Fin n)) R)ˣ := fun R =>
    ((Module.GeneralLinearBasis.groupPointsEquiv k n R).trans
      (Units.mapEquiv (e R).toMulEquiv)).toMonoidHom
  exact Frame.exists_stack_loops ρ (fun f g => Matrix.ext fun i j => rfl)
    (fun R => ((Module.GeneralLinearBasis.groupPointsEquiv k n R).trans
      (Units.mapEquiv (e R).toMulEquiv)).bijective)
    (isEquivalence_toAnimated k)
    fun R S φ hφ X hX hR => (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1

end SatakeTheory.RankOne.DerivedGeometry

end
