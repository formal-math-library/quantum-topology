import Canon.Lemmas.Supplements.TheorySpaces.ReflectionPullback

/-!
# The right square of the diagram of reflection positive theories

The map (8.6) of Freed–Hopkins from the theories with reflection structure to the Hermitian theories
exists and is unique up to homotopy, and the space of reflection positive theories is the homotopy
pullback of it and of the map (8.4).

## Main statements

* `Supplements.TheorySpaces.exists_reflectionPositiveTheories_square`
-/

open CategoryTheory HigherCat FurtherNotions.TheorySpaces SymmetryType.Stabilization

noncomputable section

namespace Supplements.TheorySpaces

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- **The right square of (8.9).**  Up to homotopy exactly one map from the theories with reflection
structure to the Hermitian theories is, on `Σ^{n-1} MTH_{n-1}`, composition with the first map of
(8.1), as (8.6) is.  The space of reflection positive theories is the homotopy pullback of this map
and of (8.4). -/
theorem exists_reflectionPositiveTheories_square :
    ∃ f : reflectionTheories T ⟶ hermitianTheories (m + 1) (T.lowerRep 0),
      (∀ g, HomotopyClass.mk (g ≫ equivariantMaps.map
          ((GSpectrum.trivial ℤˣ).map (lowerToLoopShift T)) (𝟙 _)) =
            reflectionToHermitian T (theoryTarget m andersonDual) ↔
          HomotopyClass.mk g = HomotopyClass.mk f) ∧
      ∃ φ : reflectionPositiveTheories T ⟶ hoPullback (f ≫ hermitianFamily _ _)
          (positiveDefiniteTheories.toHermitian (m + 1) (T.lowerRep 0)),
        IsWeakEquivalence φ ∧
          HomotopyClass.mk (φ ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) ∧
          HomotopyClass.mk (φ ≫ hoPullback.snd _ _) = HomotopyClass.mk (hoPullback.snd _ _) := by
  let D := deltaSpan.obj (T.reflectionLift.span 0)
  let Q := GSpectrum.toBorelHomotopyCategory.{0} ℤˣ
  let Y := barStarTwist (theoryTarget m andersonDual)
  let w := (GSpectrum.trivial ℤˣ).map (lowerToLoopShift T)
  have hD := borelWeakEquivalences_deltaSpan_proj T
  have h₁ : spanClass D (lowerToLoopShift T) hD = Q.map w ≫ spanClass D (𝟙 D.positive) hD :=
    congrArg (Q.map w ≫ ·) ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (Q.map_id _).symm))
  have h₂ : HoSSet.comp (restrictClass Y (spanClass D (𝟙 D.positive) hD))
      (HomotopyClass.mk (equivariantMaps.map w (𝟙 Y))) =
        reflectionToHermitian T (theoryTarget m andersonDual) :=
    ((restrictClass_comp Y _ _).trans (congrArg (HoSSet.comp _) (restrictClass_map Y _))).symm.trans
      (congrArg (restrictClass Y) (h₁.symm.trans (spanClass_eq T)))
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (restrictClass Y (spanClass D (𝟙 D.positive) hD))
  have h₃ := (congrArg (HoSSet.comp · (HomotopyClass.mk (equivariantMaps.map w (𝟙 Y)))) hf).trans h₂
  exact ⟨f, fun g => ⟨fun hg => HoSSet.eq_of_comp_mk_eq (isWeakEquivalence_equivariantMaps_map w
      (𝟙 Y) (weakEquivalences_lowerToLoopShift T) (MorphismProperty.id_mem _ _))
        (hg.trans h₃.symm),
    fun hg => (congrArg (HoSSet.comp · (HomotopyClass.mk (equivariantMaps.map w (𝟙 Y)))) hg).trans
      h₃⟩, exists_isWeakEquivalence_reflectionPositiveTheories T h₃⟩

end Supplements.TheorySpaces
