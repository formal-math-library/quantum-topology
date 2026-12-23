/-
Coordinates along the lines of an exact field, and metrics in which they have length one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle

/-!
# Strips of lines

Coordinates along the lines of an exact field and a function `ν` with positive imaginary part give
a metric: the lines have length one, and the quarter turn about them takes the direction `1` to `ν`.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField.IsLineStrip`: coordinates along the lines.
* `SeibergWitten.HeegaardPlug.IsLineFrame`: an orthonormal frame of the metric.
-/

open Complex Manifold
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- On the open set `D` the map `n` gives coordinates `(x + i y, t)` along the lines of the field,
forwards for `τ = 1` and backwards for `τ = -1`. The two-form is `dx dy`, and `x` is given up to
multiples of `w`. -/
structure ExactField.IsLineStrip (F : ExactField o) (τ w : ℝ) (D : Set (ℂ × ℝ)) (n : ℂ × ℝ → M) :
    Prop where
  isOpen : IsOpen D
  contMDiffAt (p : ℂ × ℝ) (hp : p ∈ D) : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p
  exists_smul (p : ℂ × ℝ) (hp : p ∈ D) : ∃ c : ℝ, 0 < c ∧
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((0 : ℂ), (1 : ℝ)) = (τ * c) • F.vector (F.field (n p)) (n p)
  extDeriv_apply (p : ℂ × ℝ) (hp : p ∈ D) : extDeriv (𝓡 3) F.form (n p)
    ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((1 : ℂ), (0 : ℝ)),
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (Complex.I, (0 : ℝ))] = 1
  eq_iff (p q : ℂ × ℝ) (hp : p ∈ D) (hq : q ∈ D) : n p = n q ↔ ∃ k : ℤ, q = (p.1 + k * w, p.2)

/-- A smaller open set of coordinates. -/
theorem ExactField.IsLineStrip.mono {F : ExactField o} {τ w : ℝ} {D D' : Set (ℂ × ℝ)}
    {n : ℂ × ℝ → M} (h : F.IsLineStrip τ w D n) (hD' : IsOpen D') (hD : D' ⊆ D) :
    F.IsLineStrip τ w D' n :=
  ⟨hD', fun p hp => h.contMDiffAt p (hD hp), fun p hp => h.exists_smul p (hD hp),
    fun p hp => h.extDeriv_apply p (hD hp), fun p q hp hq => h.eq_iff p q (hD hp) (hD hq)⟩

/-- At the point `n p` the vectors `ℓ` are orthonormal in the metric in which the lines of `n` have
length one, and the quarter turn about them takes `1` to `ν`. -/
def IsLineFrame (τ : ℝ) (ν : ℂ) (n : ℂ × ℝ → M) (ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (p : ℂ × ℝ) : Prop :=
  ℓ 0 (n p) = τ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((0 : ℂ), (1 : ℝ)) ∧
    ℓ 1 (n p) = (√ν.im)⁻¹ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((1 : ℂ), (0 : ℝ)) ∧
      ℓ 2 (n p) = (√ν.im)⁻¹ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (ν, (0 : ℝ))

end SeibergWitten.HeegaardPlug
