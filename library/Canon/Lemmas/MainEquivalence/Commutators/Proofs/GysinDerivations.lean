import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorDerivations
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelMaps
import Canon.Lemmas.MainEquivalence.Local.Proofs.LabelCommutators

/-!
# The natural derivation of a map of Hecke colours

A map `κ` of Hecke colours for one label is given, from the unit to the sheaf of a representation
`Q` with a shift.  The commutators of `κ` with the sheaves of representations come from one natural
derivation with coefficients in `Q`, up to an endomorphism of `Q`.

## Main results

* `SatakeTheory.MainEquivalence.exists_gysinDerivation`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  SatakeTheory.Tori SatakeTheory.CoarseFunctor Simplicial
open Functor.LaxMonoidal Functor.OplaxMonoidal
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [Algebra.FiniteType k Hd]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The natural derivation of a map of Hecke colours** `κ` from the unit. -/
theorem exists_gysinDerivation (θ : CanonicalSquareRoot X.hom)
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
    [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] [V.Full]
    (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U)))
    {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ L : sheafColours (point k)}
    {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
    {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj L} {c : ℓ ⟶ L}
    (hτ : IsDiagonalClass τ χ h₀ c)
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
    (h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1)
    {Q : FDComod.{u, u} k Hd} (κ : (colourImage (spreadReading X BG) hΦ 0).obj (𝟙_ _) ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj
        ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ)) :
    ∃ (p : Q ⟶ Q) (w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q)
      (d : ∀ U, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
        (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
          (atLabel (⟨0⟩ : Labels.{u} 1)).obj
            ((labelValues X V).obj Q ⊗ (constantColour _).obj ℓ)),
      (∀ U, IsGysinOperator τ χ ((labelValues X V).map (w.app U) ≫ δ (labelValues X V) U Q)
        (d U)) ∧
      (∀ U, IsCommutator hΦ ((labelValues X V).obj U) h (κ ≫ (colourImage _ hΦ 0).map
        ((labelValues X V).map p ▷ (constantColour _).obj ℓ)) (atUnit (fun _ => 0) (d U))) ∧
      ∀ U, w.app U = 0 → IsCommutator hΦ ((labelValues X V).obj U) h κ 0 := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have (n : ℕ) : HasFiniteCoproducts
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n)) :=
    have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
    hasFiniteCoproducts_fiber (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))
  have (n : ℕ) : (colourImage (spreadReading X BG) hΦ n).Additive := additive_colourImage hG hS.1 hΦ
  have : TensorCat.IsSemisimple (FDComod.{u, u} k Hd) :=
    have := hGd.1
    ⟨fun N => (hGd.isActSemisimple N).isSemisimpleObject⟩
  have : (colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))).Additive :=
    additive_colourPullback _
  exact exists_naturalDerivation_of_isCommutator (hasTuples_representationFamily X BG)
    (hasTuples_automorphicFamily hG hA) (hasAdditiveJoins_automorphicFamily hG) hτ
    (isUniversallyLeftAdjointable_diagonal X) (exists_map_whiskerRight_eq hGd hη hV hℓ)
    (exists_isCommutator_atUnit θ hG hGd hdual hη hS hΦ hV hτ hℓ h κ)

end SatakeTheory.MainEquivalence
