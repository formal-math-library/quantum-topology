import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# Kernels that depend only on their transport

In the setting of transport between two colours, which is pullback of crystals along a morphism of
prestacks, let a further prestack map to the second one.  The pullback to it of a half-twisted sheaf
over the first colour then depends only on the transport of this sheaf to the second colour.

## Main results

* `SatakeTheory.LocalHecke.exists_kernel_of_transport`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.LocalHecke

/-- The pullback of negated crystals along a morphism that takes one involution to the other. -/
def negatedPullback {k : Type u} [CommRing k] [Algebra ℚ k] {A B : ClassicalPrestack k}
    (F : B.toBasedCategory ⥤ᵇ A.toBasedCategory) {γ : A.baseCenter} {δ : B.baseCenter}
    (h : ∀ P, F.map (δ.1.app P) = γ.1.app (F.obj P)) :
    (Prestack.negatedSheaves A.deRham (automorphismLoops γ.1.app) : SSet.{u + 1}) ⟶
      Prestack.negatedSheaves B.deRham (automorphismLoops δ.1.app) :=
  Subcomplex.lift ((Prestack.negatedSheaves _ _).ι ≫ ClassicalPrestack.dmodPullback F)
    (range_dmodPullback_negatedSheaves_le F fun _ he => automorphismLoops_image F h he)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y Z : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} {s : Fin Z.index.card}
  (hY : ∀ i, r = i) (hZ : ∀ i, s = i) {f : Y ⟶ Z}
  (hf : positionMap FactorisationOperad.toFinPtd f r = some s) {A B C : ClassicalPrestack k}
  {Φ : (localFibre hL (colourIdentity Y r)).toBasedCategory ⥤ᵇ A.toBasedCategory}
  (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
  {Φ' : (localFibre hL (colourIdentity Z s)).toBasedCategory ⥤ᵇ B.toBasedCategory}
  (hΦ' : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ' R)).IsEquivalence)
  {Ψ : (localFibre hL ⟨Y, Z, f, s⟩).toBasedCategory ⥤ᵇ B.toBasedCategory}
  (hΨ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence)
  {F : B.toBasedCategory ⥤ᵇ A.toBasedCategory}
  (α : Ψ.comp F ⟶ (localTransport hL (toInputIdentity hf)).comp Φ)
  (β : Ψ ⟶ (localTransport hL (toOutputIdentity s f)).comp Φ')
  (hr : (Y.colour r).isHecke = true) (γ : A.baseCenter) (hγ : γ * γ = 1)
  (h : ∀ P, Φ.map ((colourCentre hL hr).1.app P) = γ.1.app (Φ.obj P))
  (hs : (Z.colour s).isHecke = true) (δ : B.baseCenter) (hδ : δ * δ = 1)
  (h' : ∀ P, Φ'.map ((colourCentre hL hs).1.app P) = δ.1.app (Φ'.obj P))
  (hF : ∀ P, F.map (δ.1.app P) = γ.1.app (F.obj P))
  (G : C.toBasedCategory ⥤ᵇ B.toBasedCategory)

include hY hZ hf hΦ hΦ' hΨ α β hr hγ h hs hδ h' hF

/-- **The pullback of a half-twisted sheaf depends only on its transport** when it is one along a
morphism through the second prestack. -/
theorem exists_kernel_of_transport
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) :
    ∃ ε : (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ Z) : SSet.{u + 1}) ⟶
        Prestack.QCoh C.deRham,
      ∀ {K : SSet.{u + 1}}
        {M : K ⟶ (Prestack.negatedSheaves A.deRham (automorphismLoops γ.1.app) : SSet.{u + 1})}
        {N : K ⟶ (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ Z) : SSet.{u + 1})},
        Carries (automorphicFamily.proj k H X) f (M ≫ colourToFibre hL hY hΦ hr γ hγ h) N →
          AreNaturallyEquivalent (N ≫ ε) (M ≫ (Prestack.negatedSheaves _ _).ι ≫
            ClassicalPrestack.dmodPullback (G.comp F)) := by
  obtain ⟨hB, -, i, hi, -⟩ := isEquivalence_colourToFibre hL hZ hΦ' hs δ hδ h'
  refine ⟨i ≫ (Prestack.negatedSheaves _ _).ι ≫ ClassicalPrestack.dmodPullback G,
    fun {K M N} hN => ?_⟩
  have hc := carries_colourToFibre hL hY hZ hf hΦ hΦ' hΨ α β hr γ hγ h hs δ hδ h' hA
    (M := M) (N := M ≫ negatedPullback F hF) (areNaturallyEquivalent_refl _)
  have := hB.1
  have e := ((hN.unique hA hc).comp_right i).trans (hi.symm.comp_left (M ≫ negatedPullback F hF))
  rw [show ClassicalPrestack.dmodPullback (G.comp F) = ClassicalPrestack.dmodPullback F ≫
    ClassicalPrestack.dmodPullback G from Prestack.underlyingPullback_comp
      (ClassicalPrestack.deRhamMap G) (ClassicalPrestack.deRhamMap F)]
  exact e.comp_right ((Prestack.negatedSheaves _ _).ι ≫ ClassicalPrestack.dmodPullback G)

end SatakeTheory.LocalHecke

end
