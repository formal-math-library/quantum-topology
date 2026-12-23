import Canon.Lemmas.WittenVolume.CommutatorLaw
import Canon.Lemmas.WittenVolume.WittenZetaSum
import Mathlib.RepresentationTheory.Character

/-!
# The irreducible characters of a compact group

A complete system of irreducible matrix representations of a compact group has every irreducible
character exactly once.

## Main results

* `Published3.IrreducibleCharacter.range_charMap`: the characters of the system are the traces of
  the continuous irreducible representations.
* `Published3.IrreducibleCharacter.injective_charMap`: they are distinct.
-/

open ComplexConjugate Matrix MeasureTheory WittenVolume

namespace Published3.IrreducibleCharacter

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every irreducible matrix representation consists of the matrices of a representation. -/
theorem exists_character_eq_trace {d : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}
    (h : MatrixIrrep π) : ∃ σ : ContinuousIrrep G, ∀ x, σ.rep.character x = (π x).trace := by
  refine ⟨{ n := d
            rep := Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp π
            continuous_apply := fun v =>
              (h.continuous.matrix_mulVec continuous_const).congr fun g => rfl
            isIrreducible :=
              { exists_pair_ne := ⟨⊥, ⊤, fun hbt => ?_⟩
                eq_bot_or_eq_top := fun S =>
                  (h.irreducible S.toSubmodule fun g w hw => S.apply_mem_toSubmodule g hw).imp
                    (fun hS => Subrepresentation.toSubmodule_injective hS)
                    fun hS => Subrepresentation.toSubmodule_injective hS } }, fun x => ?_⟩
  · have : Nonempty (Fin d) := ⟨⟨0, h.pos⟩⟩
    exact bot_ne_top (α := Submodule ℂ (Fin d → ℂ)) (congrArg Subrepresentation.toSubmodule hbt)
  · exact Matrix.trace_toLin'_eq _

/-- The character of a representation is the trace of its matrices. -/
theorem character_eq_trace_irrepMatrix (σ : ContinuousIrrep G) (x : G) :
    σ.rep.character x = (irrepMatrix σ x).trace :=
  (LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin σ.n)) (σ.rep x)).trans <| by
    rw [LinearMap.toMatrix_eq_toMatrix']
    rfl

section System

variable {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
  (hπ : IsIrrepSystem π)

/-- The characters of a complete system are the traces of the irreducible representations. -/
theorem range_charMap : Set.range (fun j => charMap (hπ.irrep j).continuous) =
    {χ : C(G, ℂ) | ∃ σ : ContinuousIrrep G, ∀ x, χ x = σ.rep.character x} := by
  ext χ
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_character_eq_trace (hπ.irrep j)
    exact ⟨σ, fun x => (hσ x).symm⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨j, hj⟩ := hπ.exists_areEquivalent _ _ (matrixIrrep_irrepMatrix σ)
    exact ⟨j, ContinuousMap.ext fun x =>
      (hj.trace_eq x).trans ((character_eq_trace_irrepMatrix σ x).symm.trans (hσ x).symm)⟩

/-- The characters of a complete system are distinct. -/
theorem injective_charMap [IsTopologicalGroup G] [CompactSpace G] :
    Function.Injective fun j => charMap (hπ.irrep j).continuous := by
  borelize G
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  exact .of_comp (f := ContinuousMap.toLp (E := ℂ) 2 μ ℂ)
    (orthonormal_charLp μ hπ).linearIndependent.injective

/-- A sum over the irreducible characters is a sum over any complete system. -/
theorem tsum_characters [IsTopologicalGroup G] [CompactSpace G] {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] (F : C(G, ℂ) → E) :
    ∑' χ : {χ : C(G, ℂ) | ∃ σ : ContinuousIrrep G, ∀ x, χ x = σ.rep.character x}, F χ =
      ∑' j, F (charMap (hπ.irrep j).continuous) := by
  rw [← range_charMap hπ]
  exact tsum_range F (injective_charMap hπ)

include hπ in
/-- A complete system of a finite group is finite. -/
theorem finite_irrepSystem [IsTopologicalGroup G] [Finite G] : Finite J := by
  borelize G
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have h : LinearIndependent ℂ fun j => charMap (hπ.irrep j).continuous :=
    .of_comp (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap
      (orthonormal_charLp μ hπ).linearIndependent
  have : FiniteDimensional ℂ C(G, ℂ) := .of_injective (ContinuousMap.coeFnLinearMap ℂ)
    DFunLike.coe_injective
  exact h.finite

end System

/-- For a finite group the law of a product of commutators determines the coefficients of the
irreducible characters in its density. -/
theorem eq_div_pow_of_integral_commutatorMap [IsTopologicalGroup G] [T2Space G] [Finite G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (c : ℂ → ℂ) (g : ℕ)
    (h : ∀ t : C(G, ℂ), ∫ x, t (commutatorMap g x) ∂pairMeasure μ g =
      ∫ z, (∑' χ : {χ : C(G, ℂ) | ∃ σ : ContinuousIrrep G, ∀ x, χ x = σ.rep.character x},
        c (χ.1 1) • ContinuousMap.toLp (E := ℂ) 2 μ ℂ χ.1) z * t z ∂μ) (σ : ContinuousIrrep G) :
    c σ.n = σ.n / (σ.n : ℂ) ^ (2 * g) := by
  classical
  obtain ⟨J, d, π, hπ⟩ := exists_irrepSystem G
  have := finite_irrepSystem hπ
  have := Fintype.ofFinite J
  obtain ⟨j, hj⟩ := hπ.exists_areEquivalent _ _ (matrixIrrep_irrepMatrix σ)
  have hd : ∀ i, charMap (hπ.irrep i).continuous 1 = d i := fun i => by
    simp [charMap]
  have hf := h (star (charMap (hπ.irrep j).continuous))
  rw [tsum_characters hπ fun χ => c (χ 1) • ContinuousMap.toLp (E := ℂ) 2 μ ℂ χ] at hf
  simp only [tsum_fintype, hd] at hf
  rw [← hj.degree_eq, ← (orthonormal_charLp μ hπ).inner_right_fintype (fun i => c (d i)) j,
    L2.inner_def]
  refine (integral_congr_ae ?_).trans (hf.symm.trans ?_)
  · filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ
      (charMap (hπ.irrep j).continuous)] with z hz
    exact congrArg (_ * conj ·) hz
  · show ∫ x, conj (π j (commutatorMap g x)).trace ∂pairMeasure μ g = _
    rw [integral_conj, (hπ.irrep j).integral_trace_commutatorMap μ g]
    simp

end Published3.IrreducibleCharacter
