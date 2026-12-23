import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.UnitsAction
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.GeneralLinear.Proofs.Loops

/-!
# The stack of single modules under the trivial torsors of the multiplicative group

The families of single modules over semifree algebras form a derived stack, and the free modules
of rank one of the trivial torsors of `𝔾ₘ` map the points of `pt/𝔾ₘ` to it with universal loops,
the trivial torsor over the ground field going to the free module.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `LanglandsSpectral.LineBundleMaps.exists_singleModuleStack_loops`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.LeftLocalization DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Frame SatakeTheory.RankOne.DerivedGeometry.Frame

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

open _root_.LanglandsSpectral.LineBundleMaps

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The free module of rank one over the resolved ground field. -/
abbrev freePoint : (singleModuleFamilies k) _⦋0⦌ :=
  freeVertex (frameObj PUnit.{u + 1} (resolvedObj k (CommAlgCat.of k k)))

/-- **The stack of single modules receives the classifying prestack with universal loops.** -/
theorem exists_singleModuleStack_loops :
    ∃ (S : Over (animatedAlgebras k : SSet.{u + 1}))
      (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ S)
      (Φ : singleModuleFamilies k ⟶ S.left),
      IsDerivedStack S ∧ InfinityCat.IsEquivalence Φ ∧
        Φ ≫ S.hom =
          markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0] ≫ toAnimated k ∧
        HasUniversalLoops (C := S.left) η.left ∧
        ∃ e : Edge (η.left.app _ (trivialTorsor k (AddMonoidAlgebra k ℤ)))
            (Φ.app _ (freePoint k)), InfinityCat.IsInvertibleEdge e := by
  classical
  have := animatedAlgebras.quasicategory k
  let ρ := unitsAction k
  have hρ : IsNaturalAction ρ := isNaturalAction_unitsAction k
  have hT := isEquivalence_toAnimated k
  obtain ⟨L, F, hL, hF⟩ := exists_torsorFamily ρ hρ
  obtain ⟨S, hS, Φ, hΦ, hΦp⟩ := exists_singleModuleStack hT
    fun R S φ hφ X hX hR => (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have : Quasicategory (singleModuleFamilies k) := quasicategory_singleModuleFamilies
  let p := markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]
  let G := F ≫ p
  -- the algebras of the family are the resolutions
  have hG : G = (L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k PUnit.{u + 1})) ≫
      CoherentNerve.mapOfEnriched (toAlgebras k PUnit.{u + 1}) := by
    refine ((lift_fst (F ≫ p) (SSet.const (NFin.pt.{u + 1} 1))).symm.trans
      (congrArg (· ≫ fst _ _) (comp_moduleValue_proj F).symm)).trans ?_
    refine (congrArg (· ≫ fst _ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ moduleFamilyProj k) hF))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Category.assoc _ _ _))
  have hres : ∀ v, ∃ R, simplexAlgebra (G.app (op ⦋0⦌) v) (0 : Fin 1) = resolvedObj k R := by
    intro v
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    refine ⟨a.base, ?_⟩
    rw [show G.app (op ⦋0⦌) (nerveEquiv.symm a) = dgVertex (resolvedObj k a.base) from
      (congrArg (p.app _) (app_torsor_eq_freeVertex ρ hρ hL hF a)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (freeFamilies_proj (k := k) (ι := PUnit.{u + 1})) (op ⦋0⦌))
        (dgVertex (resolvedObj k a.base)))]
    rfl
  have hzero : AreNaturallyEquivalent (G ≫ dgAlgebraPiZero k) (ClassicalPrestack.classifying
      (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).pointsProjection := by
    let L' := CoherentNerve.mapOfEnriched (resolvedInclusion k PUnit.{u + 1})
    refine ((congrArg (· ≫ dgAlgebraPiZero k) hG).trans ((Category.assoc (L ≫ L') _ _).trans
      ((congrArg ((L ≫ L') ≫ ·) toAlgebras_dgAlgebraPiZero).trans
        ((Category.assoc (L ≫ L') _ _).symm.trans
          (congrArg (· ≫ nerveMap (MatrixAlgebra.forget k PUnit.{u + 1}))
            ((Category.assoc L L' _).trans ((congrArg (L ≫ ·) resolvedInclusion_toMatrices).trans
              ((Category.assoc L _ _).symm.trans (congrArg (· ≫ nerveMap _) hL))))))))) ▸ ?_
    exact CoherentNerve.areNaturallyEquivalent_nerveMap (torsorMatricesForgetIso ρ hρ)
  have hbase : AreNaturallyEquivalent (classifyingPoints k (AddMonoidAlgebra k ℤ)).hom
      ((F ≫ Φ) ≫ S.hom) :=
    ((Category.assoc F Φ S.hom).trans ((congrArg (F ≫ ·) hΦp).trans
      (Category.assoc F p (toAnimated k)).symm)).symm ▸
        (areNaturallyEquivalent_toAnimated_of_resolved hres hzero).symm
  obtain ⟨η₀, hη₀, hηF⟩ := exists_eq_hom_of_areNaturallyEquivalent hS.1 (F ≫ Φ) hbase
  refine ⟨S, Over.homMk η₀ hη₀, Φ, hS, hΦ, hΦp, ((hasUniversalLoops_comp_iff F hΦ).2
    (hasUniversalLoops_torsorFamily ρ hρ hL hF (bijective_unitsAction k)
      (isStronglyInitial_resolvedGround k hT))).of_areNaturallyEquivalent _ hηF.symm, ?_⟩
  -- the trivial torsor goes to the free module
  let a := Translation.torsor (H := AddMonoidAlgebra k ℤ) (CommAlgCat.of k k)
  obtain ⟨e, he⟩ := hηF.exists_edge (nerveEquiv.symm a)
  exact ⟨e.ofEq (congrArg (η₀.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (congrArg (Φ.app (op ⦋0⦌)) (app_torsor_eq_freeVertex ρ hρ hL hF a)),
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e) rfl he⟩

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
