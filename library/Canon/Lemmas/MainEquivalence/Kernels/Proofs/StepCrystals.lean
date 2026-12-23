import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TransportedCrystals

/-!
# Half-twisted crystals on families with canonical roots

On a family of chains whose roots are canonical a half-twisted crystal is the crystal on the loops
of its bundles, and it is the same one for a part of the family with the same colour.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_rootedCrystals_iso_of_isCanonical`
* `SatakeTheory.MainEquivalence.nonempty_rootedCrystals_iso_of_natOver`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsProj elementsPrestack)
open SatakeTheory.LocalHecke (localFibre localTransport)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow labelMap)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}}
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)
  (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain)

/-- **A section of the isomorphisms from the canonical root** is a map to the points with such an
isomorphism. -/
theorem exists_canonicalSection (h : IsCanonical (spinorRootChain hH 𝒜 F)
    (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) hK) :
    ∃ s : Z.toBasedCategory ⥤ᵇ
        (elementsPrestack Z (spinorFamilyRoots hH 𝒜 F hL K hK)).toBasedCategory,
      s.comp (elementsProj Z (spinorFamilyRoots hH 𝒜 F hL K hK)) =
        BasedFunctor.id Z.toBasedCategory := by
  obtain ⟨θ, hθ⟩ := h
  let e (z : Z.obj) : (spinorFamilyRoots hH 𝒜 F hL K hK).obj z := ⟨θ.app z, hθ z⟩
  exact ⟨{
    toFunctor :=
      { obj z := ⟨z, e z⟩
        map {a b} f := CategoryOfElements.homMk _ _ f
          ((e a).eq_map (factorsUniquely_toChain hH) f (t := e b) (θ.naturality f)).symm
        map_id z := CategoryOfElements.ext _ _ _ rfl
        map_comp f g := CategoryOfElements.ext _ _ _ rfl }
    w := rfl }, rfl⟩

variable (hρ : HasOneLabel ρ) {I : Type} [Nonempty I] (c : I → ChainNode ρ)

/-- **Half-twisted crystals on families with canonical roots** are crystals on their loops. -/
theorem nonempty_rootedCrystals_iso_of_isCanonical (h : IsCanonical (spinorRootChain hH 𝒜 F)
    (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) hK) :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ⋙ crystalPullback K ≅
      crystalPullback (loopsOf hH 𝒜 F hρ hL c K hK)) := by
  obtain ⟨s, hs⟩ := exists_canonicalSection hH 𝒜 F hL K hK h
  obtain ⟨e⟩ := nonempty_rootedCrystals_elements_iso hH 𝒜 F hρ hL c K hK
  have hc {Y : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
      crystalPullback ((elementsProj Z (spinorFamilyRoots hH 𝒜 F hL K hK)).comp G) ⋙
        crystalPullback s = crystalPullback G := by
    rw [← crystalPullback_comp, ← BasedFunctor.comp_assoc, hs]
    rfl
  exact ⟨Functor.isoWhiskerLeft _ (eqToIso (hc K).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e (crystalPullback s) ≪≫ eqToIso (hc _)⟩

omit K hK in
/-- **The crystal of a family is that of its transport** along a map with the same inputs. -/
theorem nonempty_rootedCrystals_iso_of_natOver {σ : FactorisationOperation.{u + 1}}
    (hσ : HasOneLabel σ) {o : ρ ⟶ σ} (hb : inputsBelow o = heckeInputs ρ) {c' : I → ChainNode σ}
    (hc : ∀ i, (aroundAll (c' i) ∅).lift o = aroundAll (c i) ∅)
    {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}
    {K' : Z.toBasedCategory ⥤ᵇ (localFibre hL σ).toBasedCategory}
    (h : NatOver (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) o K K')
    (N : Crystals (loopPrestack k H I)) :
    Nonempty ((crystalPullback K').obj ((rootedCrystals hH 𝒜 F hσ hL c').obj N) ≅
      (crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N)) := by
  let M := (rootedCrystals hH 𝒜 F hσ hL c').obj N
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  obtain ⟨α⟩ := ((NatOver.transport K o).factor h (Category.comp_id o)).nonempty_hom
  obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  obtain ⟨j⟩ := nonempty_rootedCrystals_transport_iso hH 𝒜 F hρ hσ hb hc hL N
  have e := congrArg (fun G => G.obj M) (crystalPullback_comp K (localTransport hL o))
  exact ⟨(i.app M).symm ≪≫ eqToIso e ≪≫ (crystalPullback K).mapIso j⟩

end SatakeTheory.MainEquivalence
