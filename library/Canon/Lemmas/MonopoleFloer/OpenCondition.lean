/-
Open conditions on tame perturbations of the Chern-Simons-Dirac functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum

/-!
# Open conditions on tame perturbations

Tame perturbations have no norm, but there are families of them with parameters in Banach spaces.  A
condition is open if it survives small members of all families.  So perturbations can be improved
one after the other without losing what has been reached.

## Main definitions

* `MonopoleFloer.IsOpenCondition he u P`: the condition `P` on perturbations is open.

## Main results

* `MonopoleFloer.isOpenCondition_fieldNorm_le`: to be near a given perturbation in square mean is an
  open condition.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The condition `P` on tame perturbations is *open*: if it holds at `q`, then it holds at `q` plus
the small members of every family of tame perturbations. -/
def IsOpenCondition (P : (Field Y → Field Y) → Prop) : Prop :=
  ∀ q, IsTame he u q → P q → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : TameFamily he u E), ∃ r > 0, ∀ ε, ‖ε‖ < r → P (q + Q.map ε)

variable {he u} {P P' : (Field Y → Field Y) → Prop}

/-- Two open conditions together are open. -/
theorem IsOpenCondition.and (h : IsOpenCondition he u P) (h' : IsOpenCondition he u P') :
    IsOpenCondition he u fun q => P q ∧ P' q := fun q hq hP E _ _ _ Q => by
  obtain ⟨r, hr, h1⟩ := h q hq hP.1 E Q
  obtain ⟨r', hr', h2⟩ := h' q hq hP.2 E Q
  exact ⟨min r r', lt_min hr hr', fun ε hε =>
    ⟨h1 ε (hε.trans_le (min_le_left _ _)), h2 ε (hε.trans_le (min_le_right _ _))⟩⟩

/-- **To be near a given perturbation in square mean** is an open condition. -/
theorem isOpenCondition_fieldNorm_le {q₀ : Field Y → Field Y} (hq₀ : IsTame he u q₀) (δ : ℝ) :
    IsOpenCondition he u fun q => ∃ c < δ, ∀ x, IsSmoothField x →
      fieldNorm e 0 (q x - q₀ x) ≤ c * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) := by
  rintro q hq ⟨c, hc, h⟩ E _ _ _ Q
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  refine ⟨(δ - c) / (|C| + 1), div_pos (sub_pos.2 hc) (by positivity), fun ε hε =>
    ⟨c + C * ‖ε‖, ?_, fun x hx => ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)] at hε
    nlinarith [le_abs_self C, norm_nonneg ε]
  · rw [Pi.add_apply, add_sub_right_comm, add_mul]
    exact (fieldNorm_add_le he 0 (isSmoothField_sub (isSmoothField_apply hq.smooth hx)
      (isSmoothField_apply hq₀.smooth hx)) (Q.isSmoothField ε hx)).trans
        (add_le_add (h x hx) (hC ε x hx))

end MonopoleFloer
