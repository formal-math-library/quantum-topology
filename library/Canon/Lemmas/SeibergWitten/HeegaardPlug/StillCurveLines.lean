/-
Curves of lines at rest with the same lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves

/-!
# The lines of curves at rest

What a curve of lines at rest says about its lines and about the scales of their frames concerns the
necks of the handles only. So two curves with the same lines there have the same equations.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.congr`
-/

open Complex Filter HeegaardFloer SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The wall at a place depends only on the lines and their frames near the place. -/
private theorem edgeMass_congr (c d μ D : ℝ) (ν : ℂ × ℝ → ℂ) {y y₁ f f₁ : ℝ → ℝ} {z : ℂ}
    (hy : y (-c * z.re) = y₁ (-c * z.re)) (hf : f =ᶠ[𝓝 (-c * z.re)] f₁) :
    edgeMass c d μ D ν (fun q => y q.2) (fun q => (0, f q.2.2)) z =
      edgeMass c d μ D ν (fun q => y₁ q.2) (fun q => (0, f₁ q.2.2)) z := by
  have h1 : (fun z : ℂ => f (-c * z.re)) =ᶠ[𝓝 z] fun z => f₁ (-c * z.re) :=
    ((continuous_const.mul continuous_re).tendsto z).eventually hf
  simp only [edgeMass, guideField, edgeTime, hy, h1.fderiv_eq, hf.eq_of_nhds]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G G₁ : ExactField o} {x : SymmetricProductSpace S g}
  {W W₁ : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h ξ₁ h₁ : Fin g ⊕ Fin g → ℝ → ℝ}
  {X X₁ : WideCurve M g}

/-- **Curves with the same lines** satisfy the same equations. -/
theorem AlignedField.IsStillCurve.congr (hε : ε < 1 / 2) (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G₁ x W₁ ξ₁ h₁ X₁)
    (hξ : ∀ j, ∀ t ∈ Ioo 0 (N.delay j), ξ j t = ξ₁ j t ∧ h j t = h₁ j t) :
    N.IsStillCurve s G₁ x W₁ ξ h X₁ := by
  have hc : 0 < 1 - 2 * ε := by linarith
  have key {j : Fin g ⊕ Fin g} {y : ℝ} (hy : y ∈ Ioo (N.axisPlace 0 j) 0) :
      -(1 - 2 * ε) * y ∈ Ioo 0 (N.delay j) := by
    have h1 := hy.1
    rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub, div_lt_iff₀ hc] at h1
    constructor <;> nlinarith [hy.2]
  exact { hX₁ with
    contDiffOn := hX.contDiffOn
    mem_points := hX.mem_points
    eventually_eq_zero := hX.eventually_eq_zero
    pos := hX.pos
    line := fun j z hz => by
      have h1 := key hz
      have h2 := hX₁.line j z hz
      simp only [← (hξ j _ h1).1, ← (hξ j _ h1).2] at h2
      refine ⟨h2.1, h2.2.1, fun t => ⟨(h2.2.2.1 t).1.trans (congrArg _ (edgeMass_congr _ _ _ _ _
        (by exact_mod_cast (hξ j _ h1).1.symm) ?_)), (h2.2.2.1 t).2.trans ?_⟩, h2.2.2.2⟩
      · filter_upwards [isOpen_Ioo.mem_nhds h1] with t ht using (hξ j t ht).2.symm
      · simp only [edgeShear, edgeTime, (hξ j _ h1).1]
    cases := fun h0 hL => by
      refine (hX₁.cases h0 hL).imp_right ?_
      rintro ⟨j, z, ⟨hz, h1⟩ | h1⟩
      · exact ⟨j, z, .inl ⟨hz, by rwa [(hξ j _ (key hz)).1]⟩⟩
      · exact ⟨j, z, .inr h1⟩ }

end SeibergWitten.HeegaardPlug
