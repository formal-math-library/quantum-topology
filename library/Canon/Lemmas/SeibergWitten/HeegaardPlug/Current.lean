/-
Currents along an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# Currents along a field

For a large perturbation the curvature of a solution of the Seiberg-Witten equations is nearly a
current along the field of the perturbation: a functional on one-forms that sees only their values
on the field. Its boundary lies in the zeros of the field, so it is carried along by the flow.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField.IsCurrent`: currents with a given boundary.
* `SeibergWitten.HeegaardPlug.ExactField.IsInvariant`: functionals that are carried along.
* `SeibergWitten.HeegaardPlug.ExactField.HasMultiplicity`: a current near a trajectory.
* `SeibergWitten.HeegaardPlug.ExactField.IsSimpleZero`: zeros near which the field is one-to-one.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.frameDeriv_field_eq`: the derivatives of the field in flat
  coordinates.
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (G : ExactField o)

/-- The components of the differential of `f`. -/
def gradient (f : M → ℝ) (x : M) (k : Fin 3) : ℝ := frameDeriv G.frame k f x

/-- The components of a smooth one-form that vanishes near the zeros of the field. -/
structure IsTestForm (η : M → Fin 3 → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η
  eventuallyEq (x : M) (hx : G.field x = 0) : η =ᶠ[𝓝 x] 0

/-- The functional `Λ` on one-forms depends on their values on the field only, and it vanishes on
the differentials of functions that vanish near the zeros. -/
structure IsInvariant (Λ : (M → Fin 3 → ℝ) → ℝ) : Prop where
  map_add {η ζ : M → Fin 3 → ℝ} (hη : G.IsTestForm η) (hζ : G.IsTestForm ζ) :
    Λ (η + ζ) = Λ η + Λ ζ
  eq_zero_of_dotProduct {η : M → Fin 3 → ℝ} (hη : G.IsTestForm η)
    (h : ∀ x, η x ⬝ᵥ G.field x = 0) : Λ η = 0
  map_gradient {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ x, G.field x = 0 → f =ᶠ[𝓝 x] 0) : Λ (G.gradient f) = 0

/-- The functional `Λ` vanishes on one-forms with support near `x`. -/
def VanishesAt (Λ : (M → Fin 3 → ℝ) → ℝ) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ η, G.IsTestForm η → tsupport η ⊆ U → Λ η = 0

/-- Near the point `x` the functional `Λ` is `m` times the integral along a short piece of the
trajectory through `x`. -/
def HasMultiplicity (Λ : (M → Fin 3 → ℝ) → ℝ) (m : ℕ) (x : M) : Prop :=
  ∀ γ, G.IsTrajectory γ → γ 0 = x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ U ∈ 𝓝 x, ∀ η, G.IsTestForm η →
    tsupport η ⊆ U → Λ η = m * ∫ t in (-δ)..δ, η (γ t) ⬝ᵥ G.field (γ t)

/-- The functional `Λ` on one-forms is a current along the field: it is positive if the form is
positive on the field and vanishes at the zeros, and it is bounded by the largest value of the form.
It runs from the points `x j` to the points `y j`. -/
structure IsCurrent {J : Type*} [Fintype J] (x y : J → M) (Λ : (M → Fin 3 → ℝ) → ℝ) : Prop where
  map_add {η ζ : M → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ζ) : Λ (η + ζ) = Λ η + Λ ζ
  nonneg {η : M → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (h : ∀ z, 0 ≤ η z ⬝ᵥ G.field z) (h0 : ∀ z, G.field z = 0 → η z = 0) : 0 ≤ Λ η
  exists_abs_le : ∃ C, ∀ (η : M → Fin 3 → ℝ) (B : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η →
    (∀ z, ‖η z‖ ≤ B) → |Λ η| ≤ C * B
  map_gradient {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ z, G.field z = 0 → ∀ᶠ w in 𝓝 z, f w = f z) :
    Λ (G.gradient f) = ∑ j, (f (y j) - f (x j))

/-- The point `z` is a zero of the field, and near it the metric is flat. The field takes each small
value exactly once there, and the determinant of its derivatives has the sign `s` or is zero. -/
def IsSimpleZero (s : SignType) (z : M) : Prop :=
  G.field z = 0 ∧ 𝓝 0 ≤ map G.field (𝓝 z) ∧
    ∃ (f : OpenPartialHomeomorph (ℂ × ℝ) M) (ρ : ℝ), IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f ∧
      0 ∈ f.source ∧ f 0 = z ∧ 0 < ρ ∧ InjOn G.field f.target ∧ ∀ p ∈ f.source,
        0 ≤ s * (Matrix.of fun i => frameDeriv G.frame i G.field (f p)).det ∧
        ∀ v, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v =
          G.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f p)

variable {G}

/-- The derivatives of the field in flat coordinates. -/
theorem frameDeriv_field_eq {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) {ρ : ℝ} (hρ : ρ ≠ 0) {p : ℂ × ℝ} (hp : p ∈ f.source)
    (hfp : ∀ v, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v =
      G.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f p)) {D : ℂ × ℝ →L[ℝ] Fin 3 → ℝ}
    (hD : HasFDerivAt (fun p => G.field (f p)) D p) (i : Fin 3) :
    frameDeriv G.frame i G.field (f p) =
      ρ⁻¹ • D (![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] i) := by
  set b : ℂ × ℝ := ρ⁻¹ • ![(1, 0), (Complex.I, 0), (0, 1)] i with hb
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p b = G.frame i (f p) := by
    have h2 : G.vector (Pi.single i 1) (f p) = G.frame i (f p) := by
      simp [vector, Pi.single_apply, ite_smul]
    refine (hfp b).trans (Eq.trans ?_ h2)
    refine congrArg (G.vector · (f p)) (funext fun k => ?_)
    fin_cases i <;> fin_cases k <;> simp [hb, hρ]
  have h2 := mfderiv_comp p (G.contMDiff.mdifferentiableAt (x := f p) (by simp))
    ((hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
  have h3 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, Fin 3 → ℝ) (G.field ∘ f) p = D :=
    (hasMFDerivAt_iff_hasFDerivAt.2 hD).mfderiv
  rw [h3] at h2
  rw [← map_smul, ← hb, frameDeriv, ← h1]
  exact (congrArg (fun A : ℂ × ℝ →L[ℝ] Fin 3 → ℝ => A b) h2).symm

end SeibergWitten.HeegaardPlug.ExactField
