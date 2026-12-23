import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairAction
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairSigns

/-!
# Products with the sheaf of a Hecke colour do not see the first sign

Over an affine scheme a Hecke colour acts by a kernel on the pairs of bundles with roots that agree
off the labelled points. The product of the kernel with the inverse image of a crystal at the first
bundle does not see the sign of the root of this bundle.

## Main results

* `SatakeTheory.MainEquivalence.map_pairSign`: the sign of the first root of a pair on its chain.
* `SatakeTheory.MainEquivalence.exists_fixed_pairValue`: the products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral Limits Simplicial
open LanglandsTheory LanglandsTheory.Hecke DerivedGeometry InfinityCat SSet
open DerivedGeometry.ClassicalPrestack LanglandsStatement.HeckeActionOperad
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

/-- Maps commute with endomorphisms that are identities. -/
theorem comp_eq_comp_of_eq_id {C : Type*} [Category* C] {a b : C} {f : a ⟶ a} {g : b ⟶ b}
    (hf : f = 𝟙 a) (hg : g = 𝟙 b) (m : a ⟶ b) : f ≫ m = m ≫ g := by
  rw [hf, hg, Category.id_comp, Category.comp_id]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [IsAlgClosed k]

/-- The sign of the root of the first bundle of a pair changes the first root of its chain. -/
theorem map_pairSign {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}}
    {l : ι → Fin ρ.tgt.size} {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op S) ⟶ X)}
    {d : graphsComplement (fun i => z (l i)) ⟶ U}
    {hd : d ≫ lift v p = graphsComplementι fun i => z (l i)} {h : IsStep l}
    {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
    (α : labelledPairs L d hd ⟶ c.comp (chainRoots L h)) (y : (rootedPairsOff L p v).obj) :
    c.map ((pairSign L p v).1.app y) = (startCentre L ρ).1.app (c.obj y) := by
  have := faithful_chainRoots L h
  refine (chainRoots L h).toFunctor.map_injective ?_
  let a : (labelledPairs L d hd).obj y ⟶ (chainRoots L h).obj (c.obj y) := α.toNatTrans.app y
  have : IsIso a := CoarseFunctor.isIso_transformation_app α y
  have ha : (labelledPairs L d hd).map ((pairSign L p v).1.app y) ≫ a =
      a ≫ (chainRoots L h).map (c.map ((pairSign L p v).1.app y)) := α.toNatTrans.naturality _
  refine (cancel_epi a).1 (ha.symm.trans ?_)
  have hf : (finish ρ).1.inputs ≠ ∅ := by
    obtain ⟨i, hi, -⟩ := h.exists_actingInputs
    exact hi.trans_ne (Set.singleton_ne_empty i)
  refine FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext
    ?_ ?_) ?_) ?_
  · exact comp_eq_comp_of_eq_id (((forgetRoots L p v).comp
      (partModifications (hopfGroup k H) d hd)).map_id y)
        (((forgetCurveRoots L ρ).comp (stepFunctor X H h)).map_id (c.obj y)) a.fst.fst.fst
  · exact comp_eq_comp_of_eq_id ((rootOver L).map_id y.snd)
      (rootHom_startCentre_of_nonempty (c.obj y) hf) a.fst.fst.snd
  · have h₁ : (rootOver L).map ((gerbeNeg (lineOver L S)).hom.app y.fst) =
        (gerbeNeg L).hom.app ((rootOver L).obj y.fst) :=
      SquareRootPoint.Hom.ext ((fiberProductFst _ _).map_id _) (AddMonoidHom.ext fun _ => rfl)
    exact (congrArg (· ≫ a.fst.snd) h₁).trans (((gerbeNeg L).hom.naturality a.fst.snd).symm.trans
      (congrArg (a.fst.snd ≫ ·) (rootHom_startCentre_start (c.obj y)).symm))
  · exact comp_eq_comp_of_eq_id (((squareRootGerbeProj (lineOver L S)).comp
      ((fiberProductSnd _ _).comp (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) =>
        z i.down))).map_id y.fst) (((forgetCurveRoots L ρ).comp
          (tupleFunctor X (hopfGroup k H) ρ)).map_id (c.obj y)) a.snd

variable [CharZero k] [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {z : Fin s → ((algSpec (.of k)).obj (op S) ⟶ X)}

/-- **Products with the sheaf of a colour do not see the sign** of the root of the first bundle. -/
theorem exists_fixed_pairValue
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    {M N : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : HasProductArrow (startCentre L _) (labelsFirst L e) (labelsLast L e)
      (labelsChainSheaf hG e hv₀) M N)
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U}
    (hd : d.hom ≫ lift v p = graphsComplementι fun i => z (actionLabels.{u} e i))
    {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction.{u} e))) :
    ∃ P : Prestack.qcohHo.obj (op (rootedPairsOff L p v).deRham),
      (have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham;
        ((rootedPairsOff L p v).hoCentre (pairSign L p v)).app P = 𝟙 P) ∧
      Nonempty ((toSheafColours _).obj P ≅ (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙
        tensorRight ((colourPullback (deRhamMap c)).obj
          ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀))))).obj
            ((colourPullback (deRhamMap (overTuples L z))).obj
              ((toSheafColours _).obj (hoObj M)))) := by
  have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham
  have := Prestack.quasicategory_qcoh (labelsActionFibre L e).deRham
  obtain ⟨P, -, -, hP, hc⟩ := h
  have h₁ := (sheafPullback_map_hoCentre_app c _ _ (map_pairSign α) (hoObj P)).symm.trans
    ((congrArg (Prestack.sheafPullback (deRhamMap c)).map hP).trans
      (CategoryTheory.Functor.map_id _ _))
  have h₂ : Prestack.sheafClass ((Prestack.underlyingPullback (deRhamMap c)).app _ P) =
      Prestack.sheafClass ((Prestack.underlyingPullback (deRhamMap (fiberProductFst _ _))).app _
        ((Prestack.underlyingPullback (deRhamMap (overTuples L z))).app _ M)) *
      Prestack.sheafClass ((Prestack.underlyingPullback (deRhamMap c)).app _
        (labelsChainSheaf hG e hv₀)) := by
    have h₃ : Prestack.pullbackClass (deRhamMap (c.comp (labelsFirst L e))) =
        Prestack.pullbackClass (deRhamMap ((fiberProductFst _ _).comp (overTuples L z))) :=
      pullbackClass_eq_of_natTrans (chainStart d.hom hd _ α)
    rw [← Prestack.pullbackClass_sheafClass, hc, map_mul, ← pullbackClass_deRhamMap_comp, h₃,
      pullbackClass_deRhamMap_comp, Prestack.pullbackClass_sheafClass,
      Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass, mul_comm]
  refine ⟨_, h₁, CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h₂.trans ?_)⟩
  exact (Skeleton.toSkeleton_tensorObj _ _).symm

end SatakeTheory.MainEquivalence

end
