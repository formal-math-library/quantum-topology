import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PulledUniversal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.AddedAdjoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.AddedTestChains

/-!
# Universal arrows on test chains

Universal arrows from crystals on chains of three bundles to the outer ones stay universal on test
chains of two steps.

## Main results

* `SatakeTheory.isKeptUniversal_of_isEquivalence`: equivalences of sheaves keep universal arrows.
* `SatakeTheory.isKeptUniversal_testLoops`: test chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory DerivedGeometry Opposite SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap

namespace SatakeTheory

/-- **Equivalences of sheaves** keep universal arrows. -/
theorem isKeptUniversal_of_isEquivalence {k : Type u} [Field k] [CharZero k]
    {S S' S₁ T T' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T} {a' : S' ⟶ T'} {w : T' ⟶ T}
    {h : v ≫ a = a' ≫ w} (κ : S₁ ⟶ S') [(sheafPullback κ).IsEquivalence] {v₁ : S₁ ⟶ S}
    (hv : κ ≫ v = v₁) {a₁ : S₁ ⟶ T'} (ha : κ ≫ a' = a₁) (h₁ : v₁ ≫ a = a₁ ≫ w)
    {M : qcohHo.obj (op S)} {N : qcohHo.obj (op T)} {η : M ⟶ (sheafPullback a).obj N}
    (hη : IsKeptUniversal h η) : IsKeptUniversal h₁ η := by
  have : (sheafPullback (𝟙 T')).IsEquivalence := by
    rw [sheafPullback_id]
    infer_instance
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 S) (ι := 𝟙 T) (κ' := κ) (ι' := 𝟙 T') h h₁
    ((Category.id_comp _).trans (Category.comp_id _).symm) (ha.trans (Category.comp_id _).symm)
    (hv.trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) η).2 hη
  rw [IsKeptUniversal] at key ⊢
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_id S) η
  simp only [hn, Functor.map_comp, eqToHom_map, Functor.id_map, Category.assoc,
    eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H)

/-- The loops of a test chain of two steps are those of its outer bundles with the middle one. -/
theorem toAdded_addedChain : (toAdded hH 𝒜 F).comp ((addedChain (testLoops hH 𝒜 F 0)).comp
    (LoopChain.restrict threePlaces.symm)) = testLoops hH 𝒜 F 1 := by
  have key : ∀ {G G' : (testChains hH 𝒜 F 1).toBasedCategory ⥤ᵇ
      LoopChain.overAlgebras k H (Fin 3)}, G.toFunctor = G'.toFunctor → G = G' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  have h (A : TestChain 𝒜 F 1) (i : Fin 3) : (AddedBundle.chain ((toAdded hH 𝒜 F).obj A)).loop
      (threePlaces.symm i) = ChartedChain.loop ((chartedTestChains hH 𝒜 F 1).obj A) i := by
    fin_cases i
    · exact A.loop_face hH outerPlaces 0
    · rfl
    · exact A.loop_face hH outerPlaces 1
  refine key (Functor.hext (fun (A : TestChain 𝒜 F 1) => ?_)
    fun (A B : TestChain 𝒜 F 1) g => ?_)
  · exact congrArg (LoopChain.mk A.algebra) (funext (h A))
  · exact LoopChain.hom_heq (funext (h A)) (funext (h B))
      (TestChain.change_face hH outerPlaces g) (TestChain.shift_face hH outerPlaces g)

/-- **Universal arrows on chains of three bundles** stay universal on test chains. -/
theorem isKeptUniversal_testLoops {M : qcohHo.obj (op (loopPrestack k H (Fin 3)).deRham)}
    {N : qcohHo.obj (op (loopPrestack k H (Fin 2)).deRham)}
    {η : M ⟶ (sheafPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj N}
    (hη : (sheafPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo η) :
    IsKeptUniversal (testLoops_bundlePair hH 𝒜 F (by decide : (0 : Fin 3) < 2)) η := by
  let ℓ := testLoops hH 𝒜 F 0
  let a : (addedBundle ℓ).toBasedCategory ⥤ᵇ (loopPrestack k H (Fin 3)).toBasedCategory :=
    (addedChain ℓ).comp (LoopChain.restrict threePlaces.symm)
  have hr : LoopChain.restrict (threePlaces ∘ some) = bundlePair k H (0 : Fin 3) 2 :=
    congrArg LoopChain.restrict threePlaces_comp_some
  have w : deRhamMap a ≫ deRhamMap (bundlePair k H (0 : Fin 3) 2) =
      deRhamMap (addedPoint ℓ) ≫ deRhamMap ℓ :=
    deRhamMap_square (addedChain_comp_restrict ℓ id threePlaces threePlaces_comp_some
      (threePlaces.symm_comp_self.trans Option.map_id.symm))
  have : (sheafPullback (deRhamMap (toAdded hH 𝒜 F))).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_toAdded hH 𝒜 F)
  have h := isKeptUniversal_addedPoint hH threePlaces hr 0 ℓ rfl w hη
  have h₁ : deRhamMap (toAdded hH 𝒜 F) ≫ deRhamMap a = deRhamMap (testLoops hH 𝒜 F 1) :=
    (deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (toAdded_addedChain hH 𝒜 F))
  have h₂ : deRhamMap (toAdded hH 𝒜 F) ≫ deRhamMap (addedPoint ℓ) =
      deRhamMap (outerFace hH 𝒜 F) := deRhamMap_comp_eq _ _
  exact isKeptUniversal_of_isEquivalence (h := w) (deRhamMap (toAdded hH 𝒜 F)) h₁ h₂
    (testLoops_bundlePair hH 𝒜 F (by decide : (0 : Fin 3) < 2)) h

end SatakeTheory
end
