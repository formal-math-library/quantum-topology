import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestFaces

/-!
# Test chains with their canonical roots

Test chains, read over an operation between placed steps and with their canonical roots, are points
of the chains with roots over this operation.  Half-twisted crystals over the join of all steps have
the maps of their pullbacks to test chains.

## Main definitions and results

* `SatakeTheory.testRoots`: the points.
* `SatakeTheory.bijective_map_testRoots`: maps of half-twisted crystals.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsι restrictPointsLift)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.PlacedSteps (PlacedOperation joinReading joinPlaced toSteps)

namespace SatakeTheory

/-- The nodes over the join of steps read as themselves. -/
def StepReading.self (n : ℕ) : StepReading.{w} n (convolveSteps.{w} n) 0 where
  inputs m := m.inputs
  mem_of_lt m a b h := m.mem_of_precedes a b ⟨0, rfl, rfl, h⟩
  mem_punctured _ _ h a ha j := h.2.2 a ha j ⟨rfl, 0, Subsingleton.elim (α := Fin 1) _ _⟩

/-- Nodes over the join of all steps are read as themselves. -/
theorem joinReading_refl (n : ℕ) :
    joinReading (OrderIso.refl (Fin (n + 2))).toOrderEmbedding = StepReading.self.{w} n := by
  refine StepReading.ext (funext fun m => Set.ext fun b => ?_)
  change (b.castSucc < (0 : Fin (n + 2)) ∨ ∃ a ∈ m.inputs, b.castSucc < a.succ) ↔ b ∈ m.inputs
  refine ⟨?_, fun h => Or.inr ⟨b, h, b.castSucc_lt_succ⟩⟩
  rintro (h | ⟨a, ha, h⟩)
  · exact absurd h (Fin.not_lt_zero _)
  · obtain rfl | h := (Fin.castSucc_lt_succ_iff.1 h).eq_or_lt
    · exact ha
    · exact (StepReading.self n).mem_of_lt m b a h ha

/-- A map read over the join of steps is the map. -/
theorem JoinedChain.readMap_self {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {n : ℕ}
    {A B : JoinedChain.{u, w} X G n} (g : ChainPoint.Hom A.toChain B.toChain)
    (hg : g.operation = 𝟙 _)
    (ho : ∀ m, (StepReading.self n).node (m.lift (𝟙 (joinedSteps.{w} n))) ≤
      ((StepReading.self n).node m).lift g.operation) :
    readMap (R₁ := .self n) (R₂ := .self n) (o := 𝟙 (joinedSteps n)) g ho = g :=
  ChainPoint.Hom.ext' (A := A.toChain) (B := B.toChain) hg.symm rfl fun m =>
    (ChainPoint.comp_restrict (A := A.toChain) (g.torsor m).hom _ _).trans
      (ChainPoint.comp_restrict_self (A := A.toChain) _ _)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (n : ℕ)

/-- Test chains with the canonical roots of their readings over an operation lie over it. -/
theorem testRoots_operation (o : PlacedOperation.{u + 1} (n + 1)) :
    (Functor.prod' (𝟭 _) ((Functor.const _).obj o) ⋙ readTestChains hH 𝒜 F n ⋙
      spinorRoot hH 𝒜 F) ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _ =
        (Functor.const _).obj ((toSteps (n + 1)).obj o) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((toSteps (n + 1)).map_id o).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Test chains read over an operation between placed steps, with their canonical roots. -/
def testRoots (o : PlacedOperation.{u + 1} (n + 1)) :
    (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
      (localFibre hL ((toSteps (n + 1)).obj o)).toBasedCategory where
  toFunctor := Functor.Fiber.inducedFunctor (testRoots_operation hH 𝒜 F n o)
  w := rfl

section Join

/-- The join of steps has one label. -/
theorem hasOneLabel_joinedSteps : HasOneLabel (joinedSteps.{u + 1} n) :=
  hasOneLabel_toSteps (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding)

/-- Test chains as chains with a chart with spinors over the join of all steps. -/
def testSpinors : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
    (spinorChains hH 𝒜 F (hasOneLabel_joinedSteps n)).toBasedCategory :=
  restrictPointsLift (X := chainsOver k H X (joinedSteps.{u + 1} n))
    (P := fun c => hasSpinorChart 𝒜 F c.1) (hP := fun {_ b} φ => hasSpinorChart_of_hom hH (hasOneLabel_joinedSteps n) φ.1 (.inl b.2))
    { toFunctor :=
        rejoinTestChains hH 𝒜 F (joinReading (OrderIso.refl (Fin (n + 2))).toOrderEmbedding)
      w := rfl } fun A =>
        TestChain.hasSpinorChart A (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding)

/-- Test chains read over the join of all steps are themselves. -/
theorem rejoinTestChains_refl :
    rejoinTestChains hH 𝒜 F (joinReading (OrderIso.refl (Fin (n + 2))).toOrderEmbedding) =
      (testChainsι hH 𝒜 F n).toFunctor := by
  rw [joinReading_refl]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun A B g =>
    Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Functor.Fiber.hom_ext (JoinedChain.readMap_self g.hom.1 (chainFibre_hom_operation g.hom) _)

/-- **Crystals on test chains** are those on chains with a chart with spinors. -/
theorem isEquivalence_hoPullback_testSpinors :
    (hoPullback (testSpinors hH 𝒜 F n)).IsEquivalence := by
  have hρ := hasOneLabel_joinedSteps.{u} n
  let j := restrictPointsι (chainsOver k H X (joinedSteps.{u + 1} n))
    (fun c => hasSpinorChart 𝒜 F c.1) fun {_ b} φ => hasSpinorChart_of_hom hH hρ φ.1 (.inl b.2)
  have hj : (hoPullback j).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_dmodPullback_restrictPointsι _
      (holdsSmoothLocally_isSpinorChart hH F hρ.isHecke))
  have h : (testSpinors hH 𝒜 F n).comp j = testChainsι hH 𝒜 F n := by
    have key : ∀ {G G' : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
        (chainsOver k H X (joinedSteps n)).toBasedCategory}, G.toFunctor = G'.toFunctor →
          G = G' := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl
      rfl
    exact key (rejoinTestChains_refl hH 𝒜 F n)
  have : (hoPullback j ⋙ hoPullback (testSpinors hH 𝒜 F n)).IsEquivalence := by
    rw [hoPullback_comp (testSpinors hH 𝒜 F n) j, h]
    exact InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_testChainsι hH 𝒜 F n)
  exact Functor.isEquivalence_of_comp_left (hoPullback j) _

/-- Functors to a fibre that agree in the category are equal. -/
theorem comp_inducedFunctor_eq {𝒳 𝒮 J D : Type*} [Category* 𝒳] [Category* 𝒮] [Category* J]
    [Category* D] {p : 𝒳 ⥤ 𝒮} {S : 𝒮} {P : J ⥤ D} {G : D ⥤ 𝒳} {G' : J ⥤ 𝒳}
    (hG : G ⋙ p = (Functor.const D).obj S) (hG' : G' ⋙ p = (Functor.const J).obj S)
    (h : P ⋙ G = G') : P ⋙ Functor.Fiber.inducedFunctor hG = Functor.Fiber.inducedFunctor hG' := by
  subst h
  rfl

/-- **The canonical roots** of chains with a chart with spinors are those of test chains. -/
theorem testSpinors_comp_spinorRoots :
    (testSpinors hH 𝒜 F n).comp (spinorRoots hH 𝒜 F (hasOneLabel_joinedSteps n) hL) =
      testRoots hH 𝒜 F hL n (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding) := by
  let o : PlacedOperation.{u + 1} (n + 1) :=
    joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding
  have hG {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} : (A ⟶ B) →
      IsInputPart (joinedSteps.{u + 1} n) B.operation → hasSpinorChart 𝒜 F A →
        hasSpinorChart 𝒜 F B := hasSpinorChart_of_hom hH (hasOneLabel_joinedSteps n)
  let P : (testChains hH 𝒜 F n).obj ⥤ (chainsWith hG).obj := (testSpinors hH 𝒜 F n).toFunctor
  have h₀ : P ⋙ chainWith hG =
      Functor.prod' (𝟭 _) ((Functor.const _).obj o) ⋙ readTestChains hH 𝒜 F n :=
    eq_of_comp_ι (CategoryTheory.Functor.ext (fun _ => rfl) fun A B g =>
      Eq.trans (by rfl) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₁ : (Functor.prod' (𝟭 _) ((Functor.const _).obj o) ⋙ readTestChains hH 𝒜 F n ⋙
      spinorRoot hH 𝒜 F) ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _ =
        (Functor.const _).obj (joinedSteps.{u + 1} n) := testRoots_operation hH 𝒜 F n o
  have h₂ := comp_inducedFunctor_eq (chainWith_comp_operation hG (κ := spinorRoot hH 𝒜 F) rfl) h₁
    ((Functor.assoc _ _ _).symm.trans ((congrArg (· ⋙ spinorRoot hH 𝒜 F) h₀).trans
      (Functor.assoc _ _ _)))
  have key : ∀ {G G' : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
      (localFibre hL (joinedSteps n)).toBasedCategory}, G.toFunctor = G'.toFunctor → G = G' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  exact key h₂

end Join

/-- **Half-twisted crystals over the join of all steps** have the maps of their pullbacks to test
chains. -/
theorem bijective_map_testRoots
    {M N : HoCrystals (localFibre (k := k) (H := H) (X := X) hL (joinedSteps.{u + 1} n))}
    (hM : negatedAtInputs hL (joinedSteps.{u + 1} n) M)
    (hN : negatedAtInputs hL (joinedSteps.{u + 1} n) N) :
    Function.Bijective ((hoPullback (testRoots hH 𝒜 F hL n
      (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding))).map : (M ⟶ N) → (_ ⟶ _)) := by
  have hρ := hasOneLabel_joinedSteps.{u} n
  have h₁ := isEquivalence_hoPullback_spinorRoots hH 𝒜 F hρ hL
  have h₂ := isEquivalence_hoPullback_testSpinors hH 𝒜 F n
  let J := (negatedAtInputs hL (joinedSteps.{u + 1} n)).ι
  have h := (Functor.FullyFaithful.ofFullyFaithful ((J ⋙ hoPullback
    (spinorRoots hH 𝒜 F hρ hL)) ⋙ hoPullback (testSpinors hH 𝒜 F n))).map_bijective
      ⟨M, hM⟩ ⟨N, hN⟩
  have h' := h.comp ((negatedAtInputs hL (joinedSteps.{u + 1} n)).fullyFaithfulι.homEquiv
    (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩)).symm.bijective
  have key : ∀ {R : _ ⥤ _}, hoPullback (spinorRoots hH 𝒜 F hρ hL) ⋙
      hoPullback (testSpinors hH 𝒜 F n) = R → Function.Bijective (R.map : (M ⟶ N) → _) := by
    rintro _ rfl
    exact h'
  exact key ((hoPullback_comp _ _).trans (congrArg hoPullback
    (testSpinors_comp_spinorRoots hH 𝒜 F hL n)))

end SatakeTheory

end
