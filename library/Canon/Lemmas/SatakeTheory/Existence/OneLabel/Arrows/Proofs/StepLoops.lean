import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TransportedCrystals

/-!
# Crystals on loops and test chains of one step

The loops of test chains of one step are those of chains with a chart with spinors.  So the
half-twisted crystal of a crystal on pairs of loops has the pullback of the crystal to test chains
as its pullback.

## Main results

* `SatakeTheory.nonempty_testLoops_hom`: the loops.
* `SatakeTheory.nonempty_rootedCrystals_testRoots_iso`: half-twisted crystals.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsLift)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (toOperad PlacedOperation joinReading joinPlaced)

namespace SatakeTheory

/-- The join of one step is its identity. -/
theorem joinPlaced_refl : joinPlaced.{w} (OrderIso.refl (Fin 2)).toOrderEmbedding =
    Operation.identity (π := toOperad 1 ⋙ FactorisationOperad.toFinPtd)
      ⟨1, (OrderIso.refl (Fin 2)).toOrderEmbedding⟩ (0 : Fin 1) := by
  let c : PlacedSteps.{w} 1 := ⟨1, (OrderIso.refl (Fin 2)).toOrderEmbedding⟩
  have key : ∀ {t : PlacedSteps.{w} 1} {f : c ⟶ t} {r : Fin t.size}, t = c →
      (⟨c, t, f, r⟩ : PlacedOperation 1) =
        Operation.identity (π := toOperad 1 ⋙ FactorisationOperad.toFinPtd) c (0 : Fin 1) := by
    rintro _ f r rfl
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : f = 𝟙 c := Subtype.ext (hom_ext_of_before
      (funext fun (a : Fin 1) => (f.2.index_iff a a).2 (by
        obtain rfl := Subsingleton.elim a 0
        exact ⟨le_rfl, le_rfl⟩))
      (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
      fun b j (a a' : Fin 1) h => (f.1.before_irrefl b j a (Subsingleton.elim a' a ▸ h)).elim)
    rfl
  refine key (congrArg (PlacedSteps.mk 1) (RelEmbedding.ext fun i => ?_))
  match i with
  | 0 => rfl
  | 1 => rfl

/-- The places before and after one step are its ends. -/
theorem placeNode_eq : placeNode.{u + 1} (n := 0) = endNodes rfl := by
  funext i
  match i with
  | 0 => exact ChainNode.ext rfl rfl (Set.eq_empty_of_forall_notMem fun _ h => Fin.not_lt_zero _ h)
  | 1 => exact ChainNode.ext rfl rfl (Set.ext fun b =>
      iff_of_true (Fin.castSucc_lt_last (n := 1) b) ⟨rfl, rfl⟩)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The loops of test chains** are those of chains with a chart with spinors. -/
theorem nonempty_testLoops_hom {G : (testChains hH 𝒜 F 0).toBasedCategory ⥤ᵇ
      (chainsOver k H X (joinedSteps.{u + 1} 0)).toBasedCategory} (hG : testChainsι hH 𝒜 F 0 = G)
    (hP : ∀ A, hasSpinorChart 𝒜 F (G.obj A).1) :
    Nonempty (testLoops hH 𝒜 F 0 ⟶
      (restrictPointsLift (X := chainsOver k H X (joinedSteps.{u + 1} 0))
        (P := fun c => hasSpinorChart 𝒜 F c.1) (hP := fun {_ b} φ =>
          hasSpinorChart_of_hom hH (hasOneLabel_joinedSteps 0) φ.1 (.inl b.2)) G hP).comp
            (spinorLoops hH 𝒜 F (hasOneLabel_joinedSteps 0) (endNodes rfl))) := by
  subst hG
  let hρ := hasOneLabel_joinedSteps.{u} 0
  let T := restrictPointsLift (X := chainsOver k H X (joinedSteps.{u + 1} 0))
    (P := fun c => hasSpinorChart 𝒜 F c.1) (hP := fun {_ b} φ =>
      hasSpinorChart_of_hom hH hρ φ.1 (.inl b.2)) (testChainsι hH 𝒜 F 0) hP
  let τ : chartedTestChains hH 𝒜 F 0 ⟶ T.toFunctor ⋙ spinorCharted hH 𝒜 F hρ (endNodes rfl) :=
    { app := fun (A : TestChain 𝒜 F 0) =>
        { chain := 𝟙 A.toChain
          cut_le := fun i => (congrArg (aroundAll · ∅) (congrFun placeNode_eq i)).le.trans
            (ChainNode.lift_id _).ge
          top_le := (ChainNode.lift_id _).ge }
      naturality := fun A B f => ChartedChain.Hom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  have hT : (spinorLoops hH 𝒜 F hρ (endNodes rfl)).toFunctor =
    spinorCharted hH 𝒜 F hρ (endNodes rfl) ⋙ ChartedChain.toLoops := rfl
  have key : ∀ {L L' : (testChains hH 𝒜 F 0).toBasedCategory ⥤ᵇ
      LoopChain.overAlgebras k H (Fin 2)} {P Q : _ ⥤ ChartedChain.{u, 0, u + 1} X H (Fin 2)}
      (τ : P ⟶ Q), L.toFunctor = P ⋙ ChartedChain.toLoops →
        L'.toFunctor = Q ⋙ ChartedChain.toLoops →
          (∀ A, (LoopChain.overAlgebras k H (Fin 2)).p.IsHomLift
            (𝟙 ((testChains hH 𝒜 F 0).toBasedCategory.p.obj A))
              (ChartedChain.toLoops.map (τ.app A))) → Nonempty (L ⟶ L') := by
    rintro ⟨_, _⟩ ⟨_, _⟩ P Q τ rfl rfl h
    exact ⟨⟨Functor.whiskerRight τ _, h⟩⟩
  exact key τ rfl ((congrArg (T.toFunctor ⋙ ·) hT).trans (Functor.assoc _ _ _).symm)
    fun A => isHomLift_toLoops (τ.app A) rfl rfl rfl

/-- **The half-twisted crystal of a crystal on loops** has the pullback of the crystal to test
chains. -/
theorem nonempty_rootedCrystals_testRoots_iso {o : PlacedOperation.{u + 1} 1}
    (ho : joinPlaced (OrderIso.refl (Fin 2)).toOrderEmbedding = o) :
    Nonempty (rootedCrystals hH 𝒜 F (hasOneLabel_toSteps o) hL (endNodes rfl) ⋙
      crystalPullback (testRoots hH 𝒜 F hL 0 o) ≅ crystalPullback (testLoops hH 𝒜 F 0)) := by
  subst ho
  let hρ := hasOneLabel_joinedSteps.{u} 0
  let S := testSpinors hH 𝒜 F 0
  have key : ∀ {G G' : (testChains hH 𝒜 F 0).toBasedCategory ⥤ᵇ
      (chainsOver k H X (joinedSteps.{u + 1} 0)).toBasedCategory},
        G'.toFunctor = G.toFunctor → G = G' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  obtain ⟨β⟩ := nonempty_testLoops_hom hH 𝒜 F (G := ⟨rejoinTestChains hH 𝒜 F
      (joinReading (OrderIso.refl (Fin 2)).toOrderEmbedding), rfl⟩)
    (key (rejoinTestChains_refl hH 𝒜 F 0)) fun (A : TestChain 𝒜 F 0) =>
      A.hasSpinorChart (joinPlaced (OrderIso.refl (Fin 2)).toOrderEmbedding)
  obtain ⟨j⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap β).nonempty_iso_hoFunctor
  have e := (congrArg (crystalPullback ·) (testSpinors_comp_spinorRoots hH 𝒜 F hL 0)).symm.trans
    (crystalPullback_comp S (spinorRoots hH 𝒜 F hρ hL))
  exact ⟨Functor.isoWhiskerLeft _ (eqToIso e) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rootedCrystalsIso hH 𝒜 F hρ hL (endNodes rfl)) _ ≪≫
      eqToIso (crystalPullback_comp S (spinorLoops hH 𝒜 F hρ (endNodes rfl))).symm ≪≫ j.symm⟩

end SatakeTheory

end
