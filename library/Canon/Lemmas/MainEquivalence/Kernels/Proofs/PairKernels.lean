import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BaseValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedSteps
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.LineProduct

/-!
# Kernels on pairs of points

Let the points of a prestack `A` have loops, so that crystals on `A × S` are those on loops, and
crystals on `A × A × S` those on pairs of loops.  An endofunctor of a category of crystals on loops
is the functor with a given kernel if on `A` its values have natural universal arrows from the
products with the kernel.

## Main results

* `CategoryTheory.KernelFunctor.nonempty_comp_iso`: families of values of a kernel.
* `SatakeTheory.MainEquivalence.exists_hasKernel_of_pairs`: kernels on pairs of loops.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel
open Functor.IsUniversalArrowTo (exists_natIso)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd prodLift)

/-- **Families of values of a kernel**, read on equivalent categories. -/
theorem CategoryTheory.KernelFunctor.nonempty_comp_iso {D X Y H H' : Type*} [Category* D]
    [Category* X] [Category* Y] [Category* H] [Category* H'] [MonoidalCategory H]
    [MonoidalCategory H'] {a b : X ⥤ H} {a' b' : Y ⥤ H'} {h : H ⥤ H'} [h.Monoidal]
    [h.IsEquivalence] {y : X ⥤ Y} [y.IsEquivalence] (v : a ⋙ h ≅ y ⋙ a') (w : b ⋙ h ≅ y ⋙ b')
    {K : H} {K' : H'} (e : h.obj K ≅ K') {Φ : X ⥤ X} {ζ : a ⋙ tensorRight K ⟶ Φ ⋙ b}
    (hζ : ∀ A, b.IsUniversalArrowTo (ζ.app A)) {P : D ⥤ X} {T : D ⥤ D} {R : D ⥤ Y} (l : P ⋙ y ≅ R)
    {η : R ⋙ a' ⋙ tensorRight K' ⟶ (T ⋙ R) ⋙ b'} (hη : ∀ d, b'.IsUniversalArrowTo (η.app d)) :
    Nonempty (T ⋙ P ≅ P ⋙ Φ) := by
  let s : (P ⋙ a ⋙ tensorRight K) ⋙ h ≅ R ⋙ a' ⋙ tensorRight K' :=
    Functor.isoWhiskerLeft (P ⋙ a) (Functor.Monoidal.commTensorRight h K).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft P v ≪≫ Functor.isoWhiskerRight l a')
        (tensorRight _) ≪≫ Functor.isoWhiskerLeft (R ⋙ a') ((tensoringRight _).mapIso e)
  let θ : (P ⋙ a ⋙ tensorRight K) ⋙ h ⟶ ((P ⋙ Φ) ⋙ y) ⋙ b' :=
    Functor.whiskerLeft P (Functor.whiskerRight ζ h ≫ Functor.whiskerLeft Φ w.hom)
  obtain ⟨r, -⟩ := exists_natIso s (η := θ)
    (fun d => (Functor.IsUniversalArrowTo.map_equivalence_iff w _).2 (hζ (P.obj d))) hη
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful y).whiskeringRight D).preimageIso
    ((Functor.isoWhiskerLeft T l : _) ≪≫ r.symm)⟩

namespace SatakeTheory.MainEquivalence

/-- Squares of maps of prestacks that commute up to an isomorphism. -/
theorem nonempty_colourPullback_iso_of_hom {k : Type u} [Field k] [CharZero k]
    {U V V' W : ClassicalPrestack k} {f : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {g : V.toBasedCategory ⥤ᵇ W.toBasedCategory} {f' : U.toBasedCategory ⥤ᵇ V'.toBasedCategory}
    {g' : V'.toBasedCategory ⥤ᵇ W.toBasedCategory} (α : f.comp g ⟶ f'.comp g') :
    Nonempty (colourPullback (deRhamMap g) ⋙ colourPullback (deRhamMap f) ≅
      colourPullback (deRhamMap g') ⋙ colourPullback (deRhamMap f')) :=
  have ⟨i⟩ := nonempty_colourPullback_iso α
  ⟨eqToIso (colourPullback_deRhamMap_comp f g).symm ≪≫ i ≪≫
    eqToIso (colourPullback_deRhamMap_comp f' g')⟩

/-- **Natural universal arrows on pairs of points** make a functor one with a kernel on loops. -/
theorem exists_hasKernel_of_pairs {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {A S : ClassicalPrestack k}
    {κ : A.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory}
    {G : (A.prod (A.prod S)).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory}
    (θ₀ : G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶ (fiberProductFst _ _).comp κ)
    (θ₁ : G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶
      ((fiberProductSnd _ _).comp (fiberProductFst _ _)).comp κ)
    (h₁ : (colourPullback (deRhamMap (timesMap κ S))).IsEquivalence)
    (h₂ : (colourPullback (deRhamMap (prodLift G ((fiberProductSnd A.toFinal
      (A.prod S).toFinal).comp (fiberProductSnd A.toFinal S.toFinal))))).IsEquivalence)
    {K : sheafColours (framedChains k H 2).deRham} {D : Type*} [Category* D] {T : D ⥤ D}
    {P : D ⥤ sheafColours ((framedChains k H 1).prod S).deRham}
    {R : D ⥤ sheafColours (A.prod S).deRham} (l : P ⋙ colourPullback (deRhamMap (timesMap κ S)) ≅ R)
    {η : R ⋙ colourPullback (deRhamMap (firstPointOfPair A S)) ⋙
        tensorRight ((colourPullback (deRhamMap G)).obj K) ⟶
      (T ⋙ R) ⋙ colourPullback (deRhamMap (fiberProductSnd A.toFinal (A.prod S).toFinal))}
    (hη : ∀ M, (colourPullback _).IsUniversalArrowTo (η.app M)) :
    ∃ Φ, HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) S))
        (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) S))
        ((colourPullback (deRhamMap (prodFst _ S))).obj K) Φ ∧ Nonempty (T ⋙ P ≅ P ⋙ Φ) := by
  let s₂ : (A.prod (A.prod S)).toBasedCategory ⥤ᵇ S.toBasedCategory :=
    (fiberProductSnd _ _).comp (fiberProductSnd _ _)
  obtain ⟨v⟩ := nonempty_colourPullback_iso_of_hom (f := prodLift G s₂)
    (g := timesMap (framedRestrict k H ![(0 : Fin 2)]) S) (f' := firstPointOfPair A S)
    (g' := timesMap κ S) (prodLiftMap θ₀ (𝟙 s₂))
  obtain ⟨w⟩ := nonempty_colourPullback_iso_of_hom (f := prodLift G s₂)
    (g := timesMap (framedRestrict k H ![(1 : Fin 2)]) S) (f' := fiberProductSnd _ _)
    (g' := timesMap κ S) (prodLiftMap θ₁ (𝟙 s₂))
  obtain ⟨Φ, hΦ⟩ := exists_hasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) S))
    (isUniversallyLeftAdjointable_timesMap_last hH S)
    ((colourPullback (deRhamMap (prodFst _ S))).obj K)
  refine ⟨Φ, hΦ, ?_⟩
  obtain ⟨ζ, hζ⟩ := hΦ
  exact KernelFunctor.nonempty_comp_iso v w (eqToIso (colourPullback_deRhamMap_comp_obj
    (prodLift G s₂) (prodFst _ S) K).symm) hζ l hη

end SatakeTheory.MainEquivalence

end
