import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PullPush
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.TargetAdjointable
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.HeckeRestriction
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.EquivalentTransforms
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.KernelColour

/-!
# The values of Hecke colours are those of Hecke functors

A colour of Hecke kind acts on half-twisted D-modules on bundles through the automorphic family.
Let its chains on discs be the square roots of a line on a local Hecke stack.  Then the values of
the action are those of the Hecke functor: pull back, take the tensor product with the kernel and
push forward.

## Main results

* `SatakeTheory.HeckeTransport.isAction_iff_exists_isHeckeTransform`
* `SatakeTheory.HeckeTransport.carries_heckeMap_iff_exists_isHeckeTransform`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace SatakeTheory.HeckeTransport

/-- Pointwise tensor products of two families are those of the exchanged families. -/
theorem exists_isPointwiseTensorOf_swap {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
    {P Q b : K ⟶ (underlying C.proj : SSet.{u})} {x : K ⟶ C.total}
    {r : Fin 2 → (K ⊗ Δ[1] ⟶ C.total)} {t : K ⊗ Δ[1] ⟶ C.total}
    (h : IsPointwiseTensorOf C.proj ![P, Q] x r b t) :
    ∃ x r t, IsPointwiseTensorOf C.proj ![Q, P] x r b t := by
  have := C.isSymmetricMonoidal
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨x', r', t', h'⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (lift P Q ≫ T))
  exact exists_isPointwiseTensorOf_pair hT
    ((Operators.areNaturallyEquivalent_tensor_comm hT _ _).trans
      (h'.areNaturallyEquivalent h fun i => areNaturallyEquivalent_refl _))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {n : ℕ}
  {Hl : ClassicalPrestack k} {Λ : StackLine Hl}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {Ψ : (labelsDisc hL n).toBasedCategory ⥤ᵇ (squareRootGerbe Λ).toBasedCategory}
  (hΨ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence)
  (hneg : ∀ P, Ψ.map ((colourCentre hL (Y := FactorisationOperad.single.{u + 1} (heckeColour n))
    (r := (0 : Fin 1)) rfl).1.app P) = negHom (Ψ.obj P))
  {r : (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).toBasedCategory ⥤ᵇ
    Hl.toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X (hopfGroup k H) _)).tensor (Λ.pullback r))
    (L.pullback (heckeModified X (hopfGroup k H) _))}
  {K : SSet.{u + 1}} {M : K ⟶ (halfTwisted Λ : SSet.{u + 1})}

section Action

variable {s : ℕ} {e : Fin (n + 1) → Fin s}
  {Φ : (labelsActionFibre L e).toBasedCategory ⥤ᵇ
    (heckeGerbe L Λ r (stepTuple X (actionLabels e))).toBasedCategory}
  (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
  (τ : Φ.comp (gerbeEnds (actionLabels e) φ) ⟶ chainRoots L (isStep_colourAction e))
  (σ : Φ.comp (heckeGerbeLocal L Λ r (stepTuple X (actionLabels e))) ⟶
    (labelsChainDisc hL hG e).comp Ψ)
  {F N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  {x : K ⟶ (Prestack.QCohTensor (heckeGerbe L Λ r (stepTuple X (actionLabels e))).deRham :
    SSet.{u + 1})}
  {pr : Fin 2 → (K ⊗ Δ[1] ⟶
    (Prestack.QCohTensor (heckeGerbe L Λ r (stepTuple X (actionLabels e))).deRham : SSet.{u + 1}))}
  {u : K ⊗ Δ[1] ⟶
    (Prestack.QCohTensor (heckeGerbe L Λ r (stepTuple X (actionLabels e))).deRham : SSet.{u + 1})}

include τ σ hΦ hH in
/-- **Values of Hecke functors are values of the action** of their kernels. -/
theorem isAction_of_isHeckeTransform
    (h : IsHeckeTransform L Λ r (stepTuple X (actionLabels e)) φ M F N x pr u) :
    IsAction χ hχ e (M ≫ kernelToFibre hL hΨ hneg) (F ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s) := by
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have := hA.1
  have hU := Hecke.isUniversallyLeftAdjointable_deRhamMap_heckeGerbeTarget hH L Λ r
    (stepTuple X (actionLabels e)) φ
  obtain ⟨hV, hQ, hf, ⟨l₀, ⟨adj₀⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hU
  obtain ⟨hC, hB, l, adj, P, t, γ, η, ht, hγ₀, hγ₁, hγ, -, -⟩ := h
  obtain ⟨_, _, -, hl⟩ := leftAdjointRestricts_heckeGerbeTarget L Λ r
    (stepTuple X (actionLabels e)) φ hU
  have e₁ := areNaturallyEquivalent_of_restricted_adjunction adj₀ rfl rfl (hl l₀ adj₀)
    (Subcomplex.lift_ι _ _) adj
  obtain ⟨x', pr', t', ht'⟩ := exists_isPointwiseTensorOf_swap
    (C := ⟨_, Prestack.qcohProj (heckeGerbe L Λ r (stepTuple X (actionLabels e))).deRham, hQ⟩) ht
  obtain ⟨w, hw⟩ := exists_isUniversalTransformation_push hf adj₀ ht'
  obtain ⟨N', hN', h'⟩ := exists_isAction_of_isUniversalTransformation hL hG τ σ hΦ hΨ hneg hA M hw
  have e : AreNaturallyEquivalent (P ≫ l.hom) N := ⟨γ, hγ₀, hγ₁, hγ⟩
  have e₂ : AreNaturallyEquivalent (N' ≫ (halfTwistedProd L _).ι)
      (N ≫ (halfTwistedProd L _).ι) := by
    rw [hN']
    exact (e₁.comp_left P).symm.trans ((congrArg (AreNaturallyEquivalent · _)
      (Category.assoc _ _ _)).mp (e.comp_right _))
  exact h'.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) ((areNaturallyEquivalent_of_comp_ι e₂).comp_right _)

include τ σ hΦ hH in
/-- **The values of the action of a colour are those of the Hecke functor** of its kernel: the
pull-push `h'_!(h^*F ⊗ r^*M)` of half-twisted D-modules. -/
theorem isAction_iff_exists_isHeckeTransform :
    IsAction χ hχ e (M ≫ kernelToFibre hL hΨ hneg) (F ≫ crystalsToFibre hG s)
        (N ≫ crystalsToFibre hG s) ↔
      ∃ x pr u, IsHeckeTransform L Λ r (stepTuple X (actionLabels e)) φ M F N x pr u := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, h⟩ =>
    isAction_of_isHeckeTransform hH hL hG hΨ hneg hΦ τ σ h⟩
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  obtain ⟨N', x, pr, u, h'⟩ := exists_isHeckeTransform hH L Λ r (stepTuple X (actionLabels e)) φ M F
  have e₁ := (isAction_of_isHeckeTransform hH hL hG hΨ hneg hΦ τ σ h').unique hG hL hA h
  have := (isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s).1
  exact ⟨x, pr, exists_isHeckeTransform_of_areNaturallyEquivalent h'
    ((isEquivalence_crystalsToFibre hG s).cancel_right e₁)⟩

end Action

section Operation

variable {Φ : (labelsActionFibre.{u} L (id : Fin (n + 1) → _)).toBasedCategory ⥤ᵇ
    (heckeGerbe L Λ r (stepTuple X (actionLabels (id : Fin (n + 1) → _)))).toBasedCategory}
  (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
  (τ : Φ.comp (gerbeEnds (actionLabels id) φ) ⟶ chainRoots L (isStep_colourAction id))
  (σ : Φ.comp (heckeGerbeLocal L Λ r (stepTuple X (actionLabels id))) ⟶
    (labelsChainDisc hL hG id).comp Ψ)
  {F : K ⟶ (halfTwisted L : SSet.{u + 1})}
  {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (heckeObject n)) :
    SSet.{u + 1})}

include τ σ hΦ hH in
/-- **The Hecke functors of the automorphic family are those of the kernels.**  Let `g` be the
objects with the colours of some kernels `M` and some half-twisted D-modules `F` on bundles.  The
half-twisted D-modules `N` on bundles with `n + 1` points are the transports of `g` along the
operation by which the colours act exactly if they are the pull-push `h'_!(h^*F ⊗ r^*M)`. -/
theorem carries_heckeMap_iff_exists_isHeckeTransform
    (hg : IsColoured χ hχ (M ≫ kernelToFibre hL hΨ hneg)
      (F ≫ globalAutomorphicFamily.fromBunSheaves χ hχ) g)
    (N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1})) :
    Carries (globalAutomorphicFamily.proj χ hχ) (heckeMap n) g (N ≫ crystalsToFibre hG (n + 1)) ↔
      ∃ x pr u, IsHeckeTransform L Λ r (stepTuple X (actionLabels id)) φ M
        (F ≫ halfTwistedFst L _) N x pr u := by
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have hm := globalAutomorphicFamily.carries_bunSheaves hH hG F (n + 1)
  refine Iff.trans ⟨fun h => ?_, fun h => h.carries_heckeMap hG hL hA hg hm⟩
    (isAction_iff_exists_isHeckeTransform hH hL hG hΨ hneg hΦ τ σ)
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (M ≫ kernelToFibre hL hΨ hneg)
    ((F ≫ halfTwistedFst L _) ≫ crystalsToFibre hG (n + 1))
  exact ha.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) ((ha.carries_heckeMap hG hL hA hg hm).unique hA h)

end Operation

end SatakeTheory.HeckeTransport

end
