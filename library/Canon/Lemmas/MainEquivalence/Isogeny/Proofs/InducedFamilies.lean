import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TransportedCrystals
import Canon.Lemmas.MainEquivalence.Isogeny.InducedCharts

/-!
# Loops of families of induced chains

The chains induced from a family of chains with roots along a map of groups are a family of chains.
When both have charts with spinors, the loops of the induced chains are the images of those of the
given ones.

## Main definitions and results

* `SatakeTheory.MainEquivalence.inducedFamily`: the induced chains of a family.
* `SatakeTheory.MainEquivalence.nonempty_inducedFamily_hom`: their loops.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (restrictPointsLift)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence (chainFunctor)

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Maps from charts to induced charts give maps from loops to the images of loops. -/
theorem nonempty_hom_induce {I : Type} {𝒵 : BasedCategory (CommAlgCat.{u} k)}
    {L : 𝒵 ⥤ᵇ LoopChain.overAlgebras k H I} {L' : 𝒵 ⥤ᵇ LoopChain.overAlgebras k H' I}
    {P : 𝒵.obj ⥤ ChartedChain.{u, 0, w} X H I} {Q : 𝒵.obj ⥤ ChartedChain.{u, 0, w} X H' I}
    (τ : P ⟶ Q ⋙ inducedCharts π) (hP : L.toFunctor = P ⋙ ChartedChain.toLoops)
    (hQ : L'.toFunctor = Q ⋙ ChartedChain.toLoops)
    (h : ∀ z, (LoopChain.overAlgebras k H I).p.IsHomLift (𝟙 (𝒵.p.obj z))
      (ChartedChain.toLoops.map (τ.app z))) : Nonempty (L ⟶ L'.comp (LoopChain.induce π I)) := by
  obtain ⟨η, hη⟩ := exists_inducedCharts_hom π (X := X) I
  obtain ⟨_, w⟩ := L
  obtain ⟨_, w'⟩ := L'
  subst hP hQ
  refine ⟨⟨Functor.whiskerRight τ ChartedChain.toLoops ≫ Functor.whiskerLeft Q η, fun z => ?_⟩⟩
  have key {R : CommAlgCat.{u} k} (hz : (Q.obj z).chain.algebra = R) :
      (LoopChain.overAlgebras k H I).p.IsHomLift (𝟙 R) (η.app (Q.obj z)) := by
    subst hz
    exact IsHomLift.of_fac' _ _ _ rfl rfl ((congrArg DiscChange.base (hη (Q.obj z))).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm)
  exact @IsHomLift.comp_lift_id_right _ _ _ _ _ _ _ _ _ _ _ _ (h z) _
    (key (Functor.congr_obj w' z))

variable (X) in
/-- The induced chains over an operation. -/
def inducedChainsOver (ρ : FactorisationOperation.{u + 1}) :
    (chainsOver k H' X ρ).toBasedCategory ⥤ᵇ (chainsOver k H X ρ).toBasedCategory where
  toFunctor := Functor.Fiber.inducedFunctor (p := chainBase k H X ⋙ CategoryTheory.Prod.fst _ _)
    (F := Functor.Fiber.fiberInclusion ⋙ chainFunctor π X) (S := ρ)
      (Functor.Fiber.fiberInclusion_comp_eq_const
        (p := chainBase k H' X ⋙ CategoryTheory.Prod.fst _ _) (S := ρ))
  w := rfl

variable [CharZero k] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H)]
  [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H) (hH' : IsReductive k H')
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (F' : AdjointForm k H')
  {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL' : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) {Z : ClassicalPrestack k}
  (K' : Z.toBasedCategory ⥤ᵇ (localFibre hL' ρ).toBasedCategory)
  (hK' : ∀ z, hasSpinorChart 𝒜 F' (K'.obj z).1.chain)
  (hW : ∀ z, hasSpinorChart 𝒜 F ((chainFunctor π X).obj (K'.obj z).1.chain))

/-- The induced chains of a family of chains with roots. -/
def inducedFamily : Z.toBasedCategory ⥤ᵇ (spinorChains hH 𝒜 F hρ).toBasedCategory :=
  restrictPointsLift (X := chainsOver k H X ρ)
    (hP := fun {_ b} φ => hasSpinorChart_of_hom hH hρ φ.1 (.inl b.2))
    ((K'.comp (forgetRoots (exists_isHomLift_of_leftFibrations hL')
      (existsUnique_factor_of_leftFibrations hL') chainBase_exists_lift
        chainBase_existsUnique_factor ρ)).comp (inducedChainsOver π X ρ)) hW

/-- **The loops of induced chains** are the images of the loops of the chains. -/
theorem nonempty_inducedFamily_hom :
    Nonempty ((inducedFamily π hH 𝒜 F hρ hL' K' hW).comp (spinorLoops hH 𝒜 F hρ c) ⟶
      (loopsOf hH' 𝒜 F' hρ hL' c K' hK').comp (LoopChain.induce π I)) := by
  let C := chainsOf hL' (hasSpinorChart_of_hom hH' hρ) K' hK'
  let W := inducedFamily π hH 𝒜 F hρ hL' K' hW
  let τ : W.toFunctor ⋙ spinorCharted hH 𝒜 F hρ c ⟶
      (C.toFunctor ⋙ spinorCharted hH' 𝒜 F' hρ c) ⋙ inducedCharts π :=
    { app z := ⟨𝟙 _, fun _ => (ChainNode.lift_id _).ge, (ChainNode.lift_id _).ge⟩
      naturality a b f := ChartedChain.Hom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  have hP : (W.comp (spinorLoops hH 𝒜 F hρ c)).toFunctor =
    (W.toFunctor ⋙ spinorCharted hH 𝒜 F hρ c) ⋙ ChartedChain.toLoops := rfl
  have hQ : (C.comp (spinorLoops hH' 𝒜 F' hρ c)).toFunctor =
    (C.toFunctor ⋙ spinorCharted hH' 𝒜 F' hρ c) ⋙ ChartedChain.toLoops := rfl
  have h (z) := isHomLift_toLoops (τ.app z) (W.w_obj z) (C.w_obj z) rfl
  exact nonempty_hom_induce π τ hP hQ h

end SatakeTheory.MainEquivalence

end
