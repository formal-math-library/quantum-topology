/-
The curvature of a gauge field is affine in the gauge field.
-/
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# Affine combinations of gauge fields

In the frame model the gauge fields are the connections `A₀ + i a` for the one-forms `a` of
class `L²_1`, and the curvature `F_A = F_{A₀} + i d a` is affine in `a`.

* `SeibergWitten.curvature_affine`: at a point, the curvature of an affine combination of four
  jets is the combination of the curvatures.
* `SeibergWitten.exists_frameSobolevJets_mul_curvature_eq`: for four gauge fields of class
  `L²_1` and coefficients whose sum `γ` is not zero there is a gauge field of class `L²_1`
  whose curvature, multiplied by `γ`, is the combination of the four curvatures almost
  everywhere.  So a combination of curvature forms with a non-zero sum of coefficients is a
  multiple of a curvature form.
* `SeibergWitten.exists_frameSobolevJets_curvature_eq_zero`: if such a combination vanishes
  almost everywhere, some gauge field of class `L²_1` is flat.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The curvature of the gauge field `A₀ + i a` is affine in the jet of the one-form `a`: for
coefficients of sum one, the curvature of the combination of four jets is the combination of
their curvatures. -/
theorem curvature_affine (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) {c₁ c₂ c₃ c₄ : ℝ} (h : c₁ + c₂ + c₃ + c₄ = 1)
    (J₁ J₂ J₃ J₄ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i j : Fin 3) :
    curvature he u x (c₁ • J₁ + c₂ • J₂ + c₃ • J₃ + c₄ • J₄).1
        (c₁ • J₁ + c₂ • J₂ + c₃ • J₃ + c₄ • J₄).2 i j =
      c₁ * curvature he u x J₁.1 J₁.2 i j + c₂ * curvature he u x J₂.1 J₂.2 i j +
        c₃ * curvature he u x J₃.1 J₃.2 i j + c₄ * curvature he u x J₄.1 J₄.2 i j := by
  unfold curvature
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  linear_combination (direction he u x ⬝ᵥ
    crossProduct (frameDeriv e i (direction he u) x) (frameDeriv e j (direction he u) x)) * h

/-- **Combinations of curvature forms.**  For four gauge fields `A₀ + i a₁`, …, `A₀ + i a₄` of
class `L²_1` and real coefficients whose sum `γ` is not zero there is a gauge field
`A₀ + i a` of class `L²_1`, the one of the combination of the `aₘ` with the coefficients
`cₘ / γ`, such that `γ F_A` is the combination of the four curvature forms almost everywhere. -/
theorem exists_frameSobolevJets_mul_curvature_eq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (a₁ a₂ a₃ a₄ : ↥(frameSobolevJets (Fin 3 → ℝ) he))
    {c₁ c₂ c₃ c₄ : ℝ} (h : c₁ + c₂ + c₃ + c₄ ≠ 0) :
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i j : Fin 3,
      (c₁ + c₂ + c₃ + c₄) * curvature he u x (a.1 x).1 (a.1 x).2 i j =
        c₁ * curvature he u x (a₁.1 x).1 (a₁.1 x).2 i j +
          c₂ * curvature he u x (a₂.1 x).1 (a₂.1 x).2 i j +
          c₃ * curvature he u x (a₃.1 x).1 (a₃.1 x).2 i j +
          c₄ * curvature he u x (a₄.1 x).1 (a₄.1 x).2 i j := by
  set γ : ℝ := c₁ + c₂ + c₃ + c₄ with hγ
  refine ⟨(c₁ / γ) • a₁ + (c₂ / γ) • a₂ + (c₃ / γ) • a₃ + (c₄ / γ) • a₄, ?_⟩
  have hco : (((c₁ / γ) • a₁ + (c₂ / γ) • a₂ + (c₃ / γ) • a₃ + (c₄ / γ) • a₄ :
      ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
      Lp ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2 (frameVolume e)) =
      (c₁ / γ) • a₁.1 + (c₂ / γ) • a₂.1 + (c₃ / γ) • a₃.1 + (c₄ / γ) • a₄.1 := rfl
  have hsum : c₁ / γ + c₂ / γ + c₃ / γ + c₄ / γ = 1 := by
    field_simp
    exact hγ.symm
  filter_upwards [Lp.coeFn_add ((c₁ / γ) • a₁.1 + (c₂ / γ) • a₂.1 + (c₃ / γ) • a₃.1)
      ((c₄ / γ) • a₄.1),
    Lp.coeFn_add ((c₁ / γ) • a₁.1 + (c₂ / γ) • a₂.1) ((c₃ / γ) • a₃.1),
    Lp.coeFn_add ((c₁ / γ) • a₁.1) ((c₂ / γ) • a₂.1), Lp.coeFn_smul (c₁ / γ) a₁.1,
    Lp.coeFn_smul (c₂ / γ) a₂.1, Lp.coeFn_smul (c₃ / γ) a₃.1, Lp.coeFn_smul (c₄ / γ) a₄.1]
    with x h4 h3 h2 k₁ k₂ k₃ k₄ i j
  have hval : ((c₁ / γ) • a₁ + (c₂ / γ) • a₂ + (c₃ / γ) • a₃ + (c₄ / γ) • a₄ :
      ↥(frameSobolevJets (Fin 3 → ℝ) he)).1 x =
      (c₁ / γ) • a₁.1 x + (c₂ / γ) • a₂.1 x + (c₃ / γ) • a₃.1 x + (c₄ / γ) • a₄.1 x := by
    rw [hco, h4, Pi.add_apply, h3, Pi.add_apply, h2, Pi.add_apply, k₁, k₂, k₃, k₄]
    rfl
  rw [hval, curvature_affine he u x hsum]
  field_simp

/-- **A flat gauge field from a vanishing combination.**  If a combination of the curvature
forms of four gauge fields of class `L²_1`, with coefficients whose sum is not zero, vanishes
almost everywhere, then some gauge field of class `L²_1` has curvature zero almost everywhere:
the class of the curvature forms is zero. -/
theorem exists_frameSobolevJets_curvature_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (a₁ a₂ a₃ a₄ : ↥(frameSobolevJets (Fin 3 → ℝ) he))
    {c₁ c₂ c₃ c₄ : ℝ} (h : c₁ + c₂ + c₃ + c₄ ≠ 0)
    (h0 : ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      c₁ * curvature he u x (a₁.1 x).1 (a₁.1 x).2 (i + 1) (i + 2) +
        c₂ * curvature he u x (a₂.1 x).1 (a₂.1 x).2 (i + 1) (i + 2) +
        c₃ * curvature he u x (a₃.1 x).1 (a₃.1 x).2 (i + 1) (i + 2) +
        c₄ * curvature he u x (a₄.1 x).1 (a₄.1 x).2 (i + 1) (i + 2) = 0) :
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2) = 0 := by
  obtain ⟨a, ha⟩ := exists_frameSobolevJets_mul_curvature_eq he u a₁ a₂ a₃ a₄ h
  refine ⟨a, ?_⟩
  filter_upwards [ha, h0] with x hx hx0 i
  have h1 := hx (i + 1) (i + 2)
  rw [hx0 i] at h1
  exact (mul_eq_zero.1 h1).resolve_left h

end SeibergWitten
