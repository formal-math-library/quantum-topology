/-
The configurations of Seiberg-Witten theory as an affine space.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDiracOperator
import Canon.Lemmas.Manifold.SpincFour.Operator.Connection

/-!
# The configuration space in dimension four

Any configuration may be moved by a smooth real one-form and a smooth positive spinor, and any two
configurations differ so.  On the flat torus, where the bundles are trivial, a configuration is a
smooth one-form with a smooth map to `ℂ²`.
-/

open Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour.Configuration

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- A configuration may be moved by any smooth real one-form, the same in all frames, and any
smooth positive spinor. -/
theorem exists_add (c : Configuration S) {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (φ : S.plusSections) :
    ∃ c' : Configuration S, (∀ i x, c'.connection.form i x = c.connection.form i x + a x) ∧
      c'.spinor = c.spinor + φ :=
  ⟨⟨c.connection.addForm a ha, c.spinor + φ⟩, fun _ _ => rfl, rfl⟩

/-- Two configurations differ by a smooth real one-form, the same in all frames, and a smooth
positive spinor. -/
theorem exists_eq_add (c c' : Configuration S) :
    ∃ (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (φ : S.plusSections),
      IsSmoothForm (𝓡 4) a ∧ c'.spinor = c.spinor + φ ∧
        ∀ i, ∀ x ∈ S.baseSet i, c'.connection.form i x = c.connection.form i x + a x := by
  obtain ⟨a, ha, h⟩ := c.connection.exists_eq_addForm c'.connection
  exact ⟨a, c'.spinor - c.spinor, ha, (add_sub_cancel _ _).symm, h⟩

/-- On the flat torus a configuration is a smooth real one-form with a smooth map to `ℂ²`. -/
theorem exists_flatTorus_iff {θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ}
    {ψ : FlatTorus 4 → Fin 2 → ℂ} :
    (∃ c : Configuration flatTorus, c.connection.form () = θ ∧ c.spinor.1 = ψ) ↔
      IsSmoothForm (𝓡 4) θ ∧ ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ ψ := by
  constructor
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨fun x₀ => ?_, contMDiff_of_mem_plusSections_flatTorus c.spinor.2⟩
    have h := c.connection.contDiffOn_form () x₀
    exact h.mono fun z hz => ⟨hz, mem_univ _⟩
  · rintro ⟨hθ, hψ⟩
    exact ⟨⟨flatTorusConnection θ hθ, ψ, mem_plusSections_flatTorus hψ⟩, rfl, rfl⟩

end Manifold.SpincStructureFour.Configuration
