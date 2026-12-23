import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColours

/-!
# The action of Hecke colours is additive

The value of a Hecke colour on a fixed half-twisted crystal preserves small colimits in the colour.
So on homotopy categories it is additive in the colour.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.IsHeckeValue.preservesSmallColimits`
* `SatakeTheory.MainEquivalence.additive_hoHeckeValue`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels wholeObj)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n : ℕ}
  {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a)

include hG ha

/-- **The values of Hecke colours preserve small colimits** in the colour. -/
theorem IsHeckeValue.preservesSmallColimits (y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (lift (𝟙 _) (SSet.const y) ≫ a) := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have := hA.1
  have hQ : Quasicategory (heckeColours k H X n) :=
    (isStableCategory_fibre_automorphicFamily hG _).quasicategory
  have : Quasicategory (fibre (automorphicFamily.proj k H X)
    (nerveEquiv.symm (heckeObject n).points) : SSet.{u + 1}) := hQ
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))).quasicategory
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
    (ModuleFibre.moduleTuple (n + 1)) : SSet.{u + 1}) := quasicategory_fibre _ _
  have h := ha.precomp (lift (𝟙 _) (SSet.const y))
  rw [lift_fst, lift_snd_assoc, SSet.const_comp] at h
  obtain ⟨g, hg, hN⟩ := (congrArg (IsAction χ hχ _ _ _) (Category.assoc _ _ _).symm).mp h
  refine preservesSmallColimits_of_comp_isEquivalence (isEquivalence_crystalsToFibre hC (n + 1)) ?_
  exact preservesSmallColimits_of_isColoured hL hC hA (r := (0 : Fin 1))
    (fun r => Subsingleton.elim (α := Fin 1) _ r) rfl rfl
    (isUniversallyLeftAdjointable_push_of_reductive hG χ hχ hC
      (ComposableArrows.mk₁ (colourAction n id)) (tuplePosition.{u} (n + 1)))
    (c := 𝟙 _) (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) hg hN

/-- **The action of Hecke colours is additive in the colour.** -/
theorem additive_hoHeckeValue (y : HoHalfTwisted L) :
    ((hoHeckeValue hG a).flip.obj y).Additive := by
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))
    (hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n)))
    (ha.preservesSmallColimits hG y)
  have h := StableHomotopy.map₂_flip_obj
    (hA := isStableCategory_fibre_automorphicFamily (X := X) hG (nerveEquiv.symm (wholeObj.{u} n)))
    (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))) a y
  exact h ▸ inferInstance

end SatakeTheory.MainEquivalence

end
