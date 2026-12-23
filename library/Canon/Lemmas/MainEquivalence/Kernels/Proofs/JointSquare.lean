import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscChains
import Canon.Lemmas.MainEquivalence.Isogeny.MappedSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibrewiseEquivalences
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JoinSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport

/-!
# Chains by which colours act in turn, from chains on discs

Let the colours of a join act on the module in turn.  Over reduced algebras such a chain is a chain
by which the join acts, with a chain of the colours on the disc of its label that has the same first
and last bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.joinTransport`: the first and the last bundle on discs.
* `SatakeTheory.MainEquivalence.exists_joinPair`: the fibre product.
* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_toJoinAction`: homology along the chains
  by which the join acts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq fiberProductFst
  fiberProductSnd)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.LocalHecke (isUniversallyLeftAdjointable_toOutputIdentity localTransport
  toOutputIdentity)
open _root_.MainEquivalence (mapFiberProduct isPointEquivalence_mapFiberProduct)

namespace SatakeTheory.MainEquivalence

/-- **Homology along the second map of a fibre product** exists when it does along the map whose
base change it is. -/
theorem isUniversallyLeftAdjointable_of_pairLift {k : Type u} [Field k] [CharZero k]
    {V P Q S : ClassicalPrestack k} {A : V.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {B : V.toBasedCategory ⥤ᵇ Q.toBasedCategory} {p : P.toBasedCategory ⥤ᵇ S.toBasedCategory}
    {q : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} {θ : A.comp p ⟶ B.comp q}
    (hθ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (pairLift A B θ) R)).IsEquivalence)
    (hp : IsUniversallyLeftAdjointable (deRhamMap p)) :
    IsUniversallyLeftAdjointable (deRhamMap B) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have h : deRhamMap B = deRhamMap (pairLift A B θ) ≫ deRhamMap (fiberProductSnd p q) :=
    deRhamMap_comp' (pairLift A B θ) (fiberProductSnd p q)
  exact h ▸ Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ hθ)
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hp q)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y : FactorisationOperad.{u + 1}} {t s : ℕ} (f : Y ⟶ (heckeObject.{u + 1} t).points)
  (e : Fin (t + 1) → Fin s)

/-- The first and the last bundle of a chain on discs over a join. -/
abbrev joinTransport : (joinDisc hL f).toBasedCategory ⥤ᵇ (labelsDisc hL t).toBasedCategory :=
  localTransport hL (toOutputIdentity (Z := (heckeObject t).points) (0 : Fin 1) f)

include hH in
/-- **The chains by which the colours of a join act in turn** are those by which the join acts, with
a chain of the colours on discs. -/
theorem exists_joinPair
    (hk : ¬ HeckeSteps.IsKeptPosition (joinBeside f s) (colourPosition.{u} t s))
    {ψ : (rootedCurveFibre L (jointAction f e)).toBasedCategory ⥤ᵇ (joinDisc hL f).toBasedCategory}
    (hψ : IsJointDisc hG hL f e ψ) : ∃ θ : ψ.comp (joinTransport hL f) ⟶
        (rootedCurveTransport L (toJoinAction f e)).comp (actionDisc hG hL e),
      ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
        (fiberInclusion_comp_eq (pairLift ψ _ θ) R)).IsEquivalence := by
  have hc (τ : ColourOperation.{u + 1}) : IsPointEquivalence (discChains hG hL τ) :=
    .of_isEquivalence_fibre fun R => isEquivalence_fiber_colourChains χ hχ _ _ _ _ τ R
  have hi (ρ : ModuleOperation.{u + 1}) : IsPointEquivalence (chainInclusion hG ρ) :=
    .of_isEquivalence_fibre fun R => isEquivalence_fiber_curveInclusion χ hχ _
      (existsUnique_factor_of_leftFibrations hG) ρ R
  obtain ⟨α⟩ := nonempty_discChains_transport hG hL (toJoin f s)
  obtain ⟨β⟩ := (natOver_labelsDiscChain hG hL t s).symm.nonempty_hom
  let β' : (actionDisc hG hL e).comp (discChains hG hL (labelsColour t s)) ⟶
      (chainInclusion hG (mapOperation (colourAction t e))).comp (labelsTransport hG e) :=
    BasedCategory.whiskerLeft (labelsChainColour hG e) β
  have hM := isPointEquivalence_mapFiberProduct (p := joinTransport hL f) (α := invTransformation α)
    (β := β') (hc _) (hi _) (hc _)
  obtain ⟨Φ, ⟨γ⟩⟩ := hM.exists_lift ((chainInclusion hG (jointAction f e)).comp
    (squareFunctor (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (actedJoin_comp f e)))
  obtain ⟨δ⟩ := ((NatOver.transport (chainInclusion hG (jointAction f e)) (actedJoin f e)).factor hψ
    (Category.comp_id _)).nonempty_hom
  obtain ⟨a⟩ : Nonempty (Φ.comp (fiberProductFst _ _) ⟶ ψ) :=
    (hc _).nonempty_hom_of_comp (BasedCategory.whiskerRight γ (fiberProductFst _ _) ≫ δ)
  obtain ⟨b⟩ : Nonempty (Φ.comp (fiberProductSnd _ _) ⟶
      rootedCurveTransport L (toJoinAction f e)) :=
    (hi _).nonempty_hom_of_comp (BasedCategory.whiskerRight γ (fiberProductSnd _ _) ≫
      invTransformation (inclusionTransport hG (toJoinAction f e)))
  obtain ⟨θ, ⟨κ⟩⟩ := exists_hom_pairLift a b
  refine ⟨θ, fun R hR => isEquivalence_fibre_of_hom κ (hM.isEquivalence_fibre_of_comp_hom γ ?_)⟩
  have h₁ := isEquivalence_fiber_curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (jointAction f e) R
  have h₂ := isEquivalence_fiber_squareFunctor (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (actedJoin_comp f e)
      (isObjectPullback_join hH χ hχ f e hk) R hR
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

include hH hG in
/-- **Homology along the chains by which the join acts** exists after all base changes. -/
theorem isUniversallyLeftAdjointable_toJoinAction
    (hk : ¬ HeckeSteps.IsKeptPosition (joinBeside f s) (colourPosition.{u} t s)) :
    IsUniversallyLeftAdjointable (deRhamMap (rootedCurveTransport L (toJoinAction f e))) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  obtain ⟨ψ, hψ⟩ := exists_isJointDisc hG hL f e
  obtain ⟨θ, hθ⟩ := exists_joinPair hH hG hL f e hk hψ
  exact isUniversallyLeftAdjointable_of_pairLift hθ
    (isUniversallyLeftAdjointable_toOutputIdentity hL hH f (0 : Fin 1))

include hH hG in
/-- It exists for two colours that act in turn. -/
theorem isUniversallyLeftAdjointable_joinOfPair {n r : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1))
    (hq : Function.Surjective q) :
    IsUniversallyLeftAdjointable (deRhamMap (joinOfPair L q hq e)) :=
  isUniversallyLeftAdjointable_toJoinAction hH hG (pairJoin q hq) e
    (not_isKeptPosition_join (fun _ => rfl) (zero_ne_one (α := Fin 2)))

end SatakeTheory.MainEquivalence

end
