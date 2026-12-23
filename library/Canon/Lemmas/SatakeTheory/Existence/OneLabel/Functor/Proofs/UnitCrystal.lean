import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingCuts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.IdleSections
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SpinorCover
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SpinorIdle
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.IdleLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue

/-!
# The half-twisted crystal of the unit

The crystal of the unit on chains of loops vanishes off the arcs and is the structure sheaf there.
So its half-twisted crystal vanishes off the chains whose bundles agree, and is the structure sheaf
on families of these with natural roots of square one.

## Main definitions and results

* `SatakeTheory.IsUnitCrystal`: the crystal on chains of loops.
* `SatakeTheory.nonempty_rootedCrystals_idle_iso`: half-twisted crystals at idle chains.
* `SatakeTheory.IsUnitCrystal.zeroOver_rootedCrystals`,
  `SatakeTheory.IsUnitCrystal.nonempty_pullback_iso`: the half-twisted crystal of the unit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.LocalHecke (localFibre agreeing)
open SatakeTheory.OneLabel

namespace SatakeTheory

section Loops

universe w x y

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {I : Type}
  (σ : MatrixRealisation k H) (i j : I)

/-- The crystal on chains of loops vanishes off the arcs and is the structure sheaf there. -/
structure IsUnitCrystal (N : Crystals (loopPrestack k H I)) : Prop where
  supportedAt : supportedAt σ (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j 0 N
  nonempty_iso {Z : ClassicalPrestack k}
    (G : Z.toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory)
    (hG : ∀ z, LoopChain.hasLevel σ 0 i j (G.obj z)) :
    Nonempty ((crystalPullback G).obj N ≅ SSet.hoObj (Prestack.structureSheaf Z.deRham))

variable {σ} {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)}
  (L : LatticeCrystals σ hP) {R : Type y} [CommRing R] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {M : C 0} (hM : P 0 M)
  {A : (eventually R F P).FullSubcategory} {n : ℕ} (h : LevelFunctors.start A ≤ n)
  (e : StableSystem.obj A.obj n ≅ imageAt F M n)

include h e in
/-- **The crystal of the unit.** -/
theorem OneLabel.LatticeCrystals.isUnitCrystal (hO : Nonempty ((L.crystal 0).obj ⟨M, hM⟩ ≅
      SSet.hoObj (Prestack.structureSheaf (windowPoints σ 0).deRham))) :
    IsUnitCrystal σ i j
      ((L.toCrystals (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j R).obj A) where
  supportedAt := L.supportedAt_toCrystals _ i j hM h e
  nonempty_iso G hG := L.nonempty_pullback_toCrystals_iso _ i j hM h e hO G hG

end Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) (σ : MatrixRealisation k H) {i j : I}

/-- The loops of a chain are an arc when its bundles agree. -/
theorem hasLevel_spinorLoops_iff (b : (spinorChains hH 𝒜 F hρ).obj) :
    LoopChain.hasLevel σ 0 i j ((spinorLoops hH 𝒜 F hρ c).obj b) ↔
      (spinorRoots hH 𝒜 F hρ hL).obj b ∈ agreeing hL {(c i, c j)} := by
  have := hρ.subsingleton
  refine (ChartedChain.hasLevel_zero_iff_nodesAgree ((toCharted c hρ.isHecke).obj
    ⟨b.obj, isCharted_of_hasSpinorChart c b.property⟩) i j σ).trans ⟨fun h p hp => ?_, fun h => ?_⟩
  · obtain rfl := Set.mem_singleton_iff.1 hp
    exact ⟨_, rfl, h⟩
  · obtain ⟨d, hd, h⟩ := h _ rfl
    exact (PuncturedDiscData.Hom.ext hd : d = 𝟙 _) ▸ h

/-- Crystals on loops that vanish off the arcs give half-twisted crystals that vanish off the chains
whose bundles agree. -/
theorem zeroOver_rootedCrystals {N : Crystals (loopPrestack k H I)}
    (hN : supportedAt σ (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j 0 N) :
    ZeroOver (avoiding _ (agreeing hL {(c i, c j)}))
      ((rootedCrystals hH 𝒜 F hρ hL c).obj N) := by
  let S : Set (loopPrestack k H I).obj := {P | LoopChain.hasLevel σ 0 i j P}
  have hS {a b : (loopPrestack k H I).obj} (f : a ⟶ b) (h : a ∈ S) : b ∈ S :=
    ofLevel_of_hom (ℓ := BasedFunctor.id (loopPrestack k H I).toBasedCategory) f h
  have h : ZeroOver (avoiding _ {b | (spinorLoops hH 𝒜 F hρ c).obj b ∈ S})
      ((crystalPullback (spinorLoops hH 𝒜 F hρ c)).obj N) :=
    ZeroOver.pullback (spinorLoops hH 𝒜 F hρ c) hS (mem_zeroCrystals_iff.1 hN)
  exact ZeroOver.of_coversLocus (coversLocus_spinorRoots hH 𝒜 F hρ hL)
    (fun b hb => (hasLevel_spinorLoops_iff hH 𝒜 F hρ hL c σ b).1 hb)
    (h.of_iso ((rootedCrystalsIso hH 𝒜 F hρ hL c).app N).symm)

section Idle

variable [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)] {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)

/-- The points of a family of chains with roots whose chain has a chart with spinors. -/
@[reducible] def spinorPoints : ClassicalPrestack k :=
  pointsWith hL (hasSpinorChart_of_hom hH (𝒜 := 𝒜) (F := F) hρ) K

/-- They are points. -/
@[reducible]
def spinorPointsι : (spinorPoints hH 𝒜 F hρ hL K).toBasedCategory ⥤ᵇ Z.toBasedCategory :=
  pointsWithι hL (hasSpinorChart_of_hom hH hρ) K

/-- Their loops. -/
@[reducible] def pointLoops : (spinorPoints hH 𝒜 F hρ hL K).toBasedCategory ⥤ᵇ
    (loopPrestack k H I).toBasedCategory :=
  (pointChains hL (hasSpinorChart_of_hom hH hρ) K).comp (spinorLoops hH 𝒜 F hρ c)

/-- **The half-twisted crystal at idle chains** with roots of square one is the pullback of the
crystal on loops. -/
theorem nonempty_rootedCrystals_idle_iso
    (a : IdleRoots (K.toFunctor ⋙ Functor.Fiber.fiberInclusion)) :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ⋙ crystalPullback K ⋙
        crystalPullback (spinorPointsι hH 𝒜 F hρ hL K) ≅
      crystalPullback (pointLoops hH 𝒜 F hρ hL c K)) := by
  obtain ⟨β⟩ := nonempty_pointChains hL (hasSpinorChart_of_hom hH hρ) K hH (κ := spinorRoot hH 𝒜 F)
    rfl a (spinorIdleRoots hH 𝒜 F _ fun z D => (a.generators z.obj).isIdleRun D)
  let Φ := spinorPointsι hH 𝒜 F hρ hL K
  let L := pointChains hL (hasSpinorChart_of_hom hH (𝒜 := 𝒜) (F := F) hρ) K
  obtain ⟨e⟩ : Nonempty (crystalPullback (Φ.comp K) ≅
      crystalPullback (L.comp (spinorRoots hH 𝒜 F hρ hL))) :=
    have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
    (areNaturallyEquivalent_underlyingPullback_deRhamMap β).nonempty_iso_hoFunctor
  let R := rootedCrystals hH 𝒜 F hρ hL c
  exact ⟨Functor.isoWhiskerLeft R (eqToIso (crystalPullback_comp Φ K).symm ≪≫ e ≪≫
    eqToIso (crystalPullback_comp L _)) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (rootedCrystalsIso hH 𝒜 F hρ hL c) _ ≪≫
        eqToIso (crystalPullback_comp L _).symm⟩

omit [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)] in
/-- The loops of idle chains are arcs. -/
theorem hasLevel_pointLoops (hK : ∀ z, K.obj z ∈ agreeing hL {(c i, c j)})
    (z : (spinorPoints hH 𝒜 F hρ hL K).obj) :
    LoopChain.hasLevel σ 0 i j ((pointLoops hH 𝒜 F hρ hL c K).obj z) :=
  (hasLevel_spinorLoops_iff hH 𝒜 F hρ hL c σ _).2 (hK z.obj)

omit [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)] in
/-- Crystals are those on the points with a chart with spinors. -/
theorem isEquivalence_pullback_spinorPointsι :
    (crystalPullback (spinorPointsι hH 𝒜 F hρ hL K)).IsEquivalence := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  exact InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_restrictPointsι
    (fun f => chain_of_hom hL (hasSpinorChart_of_hom hH hρ) (K.map f))
      (holdsSmoothLocally_hasSpinorChart hH hρ hL K))

end Idle

namespace IsUnitCrystal

variable {σ} {N : Crystals (loopPrestack k H I)} (hN : IsUnitCrystal σ i j N)

include hN

/-- **The half-twisted crystal of the unit** vanishes off the chains whose bundles agree. -/
theorem zeroOver_rootedCrystals : ZeroOver (avoiding _ (agreeing hL {(c i, c j)}))
    ((rootedCrystals hH 𝒜 F hρ hL c).obj N) :=
  SatakeTheory.zeroOver_rootedCrystals hH 𝒜 F hρ hL c σ hN.supportedAt

variable [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)]

/-- **At idle chains** with roots of square one it is the structure sheaf. -/
theorem nonempty_pullback_iso {Z : ClassicalPrestack k}
    {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}
    (hK : ∀ z, K.obj z ∈ agreeing hL {(c i, c j)})
    (a : IdleRoots (K.toFunctor ⋙ Functor.Fiber.fiberInclusion)) :
    Nonempty ((crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N) ≅
      SSet.hoObj (Prestack.structureSheaf Z.deRham)) := by
  let Φ := spinorPointsι hH 𝒜 F hρ hL K
  have := isEquivalence_pullback_spinorPointsι hH 𝒜 F hρ hL K
  obtain ⟨e⟩ := nonempty_rootedCrystals_idle_iso hH 𝒜 F hρ hL c K a
  obtain ⟨e'⟩ := hN.nonempty_iso _ (hasLevel_pointLoops hH 𝒜 F hρ hL c σ K hK)
  have h : (crystalPullback Φ).obj (SSet.hoObj (Prestack.structureSheaf Z.deRham)) =
      SSet.hoObj (Prestack.structureSheaf (spinorPoints hH 𝒜 F hρ hL K).deRham) :=
    Prestack.mapHomotopyCategory_structureSheaf (ClassicalPrestack.deRhamMap Φ)
  exact ⟨(crystalPullback Φ).preimageIso (e.app N ≪≫ e' ≪≫ eqToIso h.symm)⟩

end IsUnitCrystal

end SatakeTheory

end
