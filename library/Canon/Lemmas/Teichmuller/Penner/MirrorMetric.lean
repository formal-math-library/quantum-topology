/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.MetricClass
import Canon.Lemmas.Teichmuller.Penner.PointModel

/-!
# The mirrored projection of a metric

Composing a projection with the reflection in the imaginary axis gives the same point of the
Teichmüller space, read in the opposite orientation.

## Main statements

* `Teichmuller.IsFiniteAreaUniformization.comp_mirror`, `FiniteAreaSpace.mk_comp_mirror`.
-/

open UpperHalfPlane Topology MeasureTheory
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- Conjugation by the reflection is multiplicative. -/
theorem mirrorConj_mul (a b : SL(2, ℝ)) : mirrorConj (a * b) = mirrorConj a * mirrorConj b :=
  Subtype.ext (by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [mirrorConj, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring)

/-- The reflection is multiplication by `-1` in the full linear group. -/
theorem mirror_eq_J (z : ℍ) : mirror z = J • z :=
  UpperHalfPlane.ext ((Complex.ext (by simp [mirror]) (by simp [mirror]) :
    (mirror z : ℂ) = -(starRingEnd ℂ) (z : ℂ)).trans (coe_J_smul z).symm)

/-- The mirrored projection uniformises with finite area. -/
theorem IsFiniteAreaUniformization.comp_mirror (hp : IsFiniteAreaUniformization p) :
    IsFiniteAreaUniformization (p ∘ mirror) := by
  obtain ⟨⟨Δ, hd, hq, hloc, hf⟩, D, hD, hvol⟩ := hp
  let φ : SL(2, ℝ) →* SL(2, ℝ) := MonoidHom.mk' mirrorConj mirrorConj_mul
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | exact continuous_subtype_val.matrix_elem _ _
        | exact (continuous_subtype_val.matrix_elem _ _).neg
  have hd' : DiscreteTopology (Δ.comap φ) :=
    DiscreteTopology.of_continuous_injective (f := fun k : Δ.comap φ => (⟨φ k, k.2⟩ : Δ))
      ((hφc.comp continuous_subtype_val).subtype_mk _) fun a b h => Subtype.ext (by
        have := congrArg (fun k : Δ => mirrorConj k) h
        simpa [φ, mirrorConj_mirrorConj] using this)
  refine ⟨⟨Δ.comap φ, hd', hq.comp mirrorHomeomorph.isQuotientMap,
    hloc.comp mirrorHomeomorph.isLocalHomeomorph, fun z w => (hf _ _).trans ⟨?_, ?_⟩⟩,
    mirror '' D, ?_, ?_⟩
  · rintro ⟨k, hk, e⟩
    refine ⟨mirrorConj k, show φ (mirrorConj k) ∈ Δ by simpa [φ, mirrorConj_mirrorConj] using hk, ?_⟩
    rw [← mirror_mirror (mirrorConj k • z), mirror_smul, mirrorConj_mirrorConj, e, mirror_mirror]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨mirrorConj k, hk, (mirror_smul k z).symm⟩
  · simpa [Set.image_image, mirror_mirror] using hD
  · show (volume : Measure ℍ) _ < ⊤
    simp only [mirror_eq_J]
    rw [Set.image_smul, measure_smul]
    exact hvol

/-- It gives the same point. -/
theorem FiniteAreaSpace.mk_comp_mirror (hp : IsFiniteAreaUniformization p) :
    FiniteAreaSpace.mk _ hp.comp_mirror = FiniteAreaSpace.mk p hp :=
  Quot.sound ⟨Homeomorph.refl S, mirrorIsometry, isotopicB_refl, funext fun _ => rfl⟩

end Teichmuller
