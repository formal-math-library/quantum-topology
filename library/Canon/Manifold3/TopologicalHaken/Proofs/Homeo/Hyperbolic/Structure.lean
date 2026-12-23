/-
Lattice representations from structures of finite volume.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspTranslations
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity

/-!
# Lattice representations of structures

Every Möbius isometry is the square of one, as a matrix of determinant one or its negative has a
square root.  So the group of an orientation preserving structure of finite volume, read in the
half-space model, is a torsion-free lattice with translations at the cusps.

## Main results

* `LowDimensionalTopology.exists_mul_self_eq_moebius`: Möbius isometries are squares.
* `LowDimensionalTopology.exists_latticeRep`: the representation of a group read through the holonomy.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Matrix
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology

/-- Every Möbius isometry is the square of a Möbius isometry. -/
theorem exists_mul_self_eq_moebius (A : SL(2, ℂ)) : ∃ B : SL(2, ℂ), moebius B * moebius B =
    moebius A := by
  obtain ⟨A', hA', htr⟩ : ∃ A' : SL(2, ℂ), moebius A' = moebius A ∧
      A' 0 0 + A' 1 1 + 2 ≠ 0 := by
    by_cases h : A 0 0 + A 1 1 + 2 = 0
    · refine ⟨-A, ?_, ?_⟩
      · have h1 : moebius (-A * A⁻¹) = 1 := (moebius_eq_one_iff _).2 (Or.inr (by simp))
        rw [map_mul, map_inv, mul_inv_eq_one] at h1
        exact h1
      · have e : -A 0 0 + -A 1 1 + 2 = 4 := by linear_combination -h
        simpa only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, e] using
          (show (4 : ℂ) ≠ 0 by norm_num)
    · exact ⟨A, rfl, h⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (A' 0 0 + A' 1 1 + 2)
  have hc0 : c ≠ 0 := fun h => htr (by rw [hc, h, mul_zero])
  have hdet : A' 0 0 * A' 1 1 - A' 0 1 * A' 1 0 = 1 := by
    rw [← det_fin_two]
    exact A'.2
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(A' 0 0 + 1) / c, A' 0 1 / c; A' 1 0 / c, (A' 1 1 + 1) / c] with hM
  have hMdet : M.det = 1 := by
    rw [hM, det_fin_two_of]
    field_simp
    linear_combination hdet + hc
  let B : SL(2, ℂ) := ⟨M, hMdet⟩
  have hsq : B * B = A' := by
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, hM] <;> field_simp
    · linear_combination (-1 : ℂ) * hdet + A' 0 0 * hc
    · linear_combination A' 0 1 * hc
    · linear_combination A' 1 0 * hc
    · linear_combination (-1 : ℂ) * hdet + A' 1 1 * hc
  exact ⟨B, by rw [← map_mul, hsq, hA']⟩

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The cusps of an orientation preserving structure of finite volume have translations. -/
theorem exists_translation_of_completeStructure (hS : S.volume ≠ ⊤)
    (hor : S.Γ ≤ orientationPreserving) (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)
    {g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} (hg : g ∈ cuspStab (S.Γ.map conjUpperHalfSpace) a)
    (hh : ∀ x, (a (g x)).height = (a x).height) :
    ∃ v, ∀ x, a (g x) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (a x) := by
  refine exists_translation_of_mem_cuspStab
    (VolumeConjecture.Expansion.SmallKnots.isTorsionFreeLattice_map S hS).free ?_ a hg hh
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨A, rfl⟩ := hor hγ
  obtain ⟨B, hB⟩ := exists_mul_self_eq_moebius A
  exact ⟨conjUpperHalfSpace (moebius B), by rw [← map_mul, hB]⟩

/-- A faithful holonomy onto the group of an orientation preserving structure of finite volume
gives a faithful representation onto a torsion-free lattice with translations at the cusps. -/
theorem exists_latticeRep {G : Type*} [Group G] (hS : S.volume ≠ ⊤)
    (hor : S.Γ ≤ orientationPreserving) {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : Function.Injective r) (hmem : ∀ g, pslIsometry (r g) ∈ S.Γ)
    (hsurj : ∀ g ∈ S.Γ, ∃ h, pslIsometry (r h) = g) :
    ∃ ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), Function.Injective ρ ∧
      (∀ g, ρ g = conjUpperHalfSpace (pslIsometry (r g))) ∧
      ρ.range = S.Γ.map conjUpperHalfSpace ∧ IsTorsionFreeLattice ρ.range ∧
      ∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (a x) := by
  have hrange : ((conjUpperHalfSpace.comp pslIsometry).comp r).range =
      S.Γ.map conjUpperHalfSpace := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, hmem g, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨h, rfl⟩ := hsurj γ hγ
      exact ⟨h, rfl⟩
  refine ⟨(conjUpperHalfSpace.comp pslIsometry).comp r,
    fun g h e => hr (pslIsometry_injective_of_moebius (CompleteStructure.conjUpperHalfSpace_inj e)),
    fun g => rfl, hrange, ?_, ?_⟩
  · rw [hrange]
    exact VolumeConjecture.Expansion.SmallKnots.isTorsionFreeLattice_map S hS
  · rw [hrange]
    exact fun a g hg => exists_translation_of_completeStructure S hS hor a hg

end LowDimensionalTopology
