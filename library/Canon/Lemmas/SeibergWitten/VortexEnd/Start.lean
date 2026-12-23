/-
Approximate solutions of the Seiberg-Witten equations near holomorphic curves with cylindrical ends.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Tube
import Canon.Lemmas.SeibergWitten.VortexSurface.Field
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Approximate solutions near currents

Consider a holomorphic curve in the product of the line with a three-manifold, together with
cylinders over closed orbits with multiplicities. Where its sheets are simple, an approximate
solution of the Seiberg-Witten equations is the explicit field of `VortexSurface.Field`. Where
sheets come together, at the ends and along multiple cylinders, it is a field `P exp g` in a linear
tube, up to a change of gauge.

## Main definitions

* `SeibergWitten.VortexEnd.IsEndVortex`: the curvature equation for `P exp g`.
* `SeibergWitten.VortexEnd.IsNearTubeField`: fields close to `P exp g` in a tube, up to gauge.
* `SeibergWitten.VortexEnd.HasSheets`: the sheets at an end of a current.
* `SeibergWitten.VortexEnd.IsTubeSection`, `SeibergWitten.VortexEnd.IsFitted`: normal sections that
  are given by polynomials in the tubes.
* `SeibergWitten.VortexEnd.IsTubeStart`, `SeibergWitten.VortexEnd.IsStart`: the approximate
  solutions, in the tubes and everywhere.
-/

open Complex InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The curvature equation for the section `P exp g` over `{S < re b}`, in lengths `ρ⁻¹` along the
fibres. -/
def IsEndVortex (κ ρ S : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ) : Prop :=
  ∀ b w : ℂ, S < b.re → Δ (fun c => g c w) b + ρ ^ 2 * Δ (g b) w =
    κ * ρ ^ 2 * (‖endSection P g b w‖ ^ 2 - 1)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ)

/-- On the part `R` of the tube `T` the connection with the one-form `A` and the spinor `φ` differ
by at most `δ` from a gauge transform of `P exp g`. The change of gauge and its derivatives are
bounded by `K`. -/
def IsNearTubeField (T : LinearTube e) (κ ν ρ δ K : ℝ) (R : Set (ℝ × ℝ × ℂ)) (P : ℂ → ℂ[X])
    (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ (k : ℝ) (θ : ℝ → Y → ℝ), |k| ≤ K ∧
    (∀ b, exp (k * T.period * I) = exp ((P b).natDegree * ν * T.period * I)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Y => θ q.1 q.2) ∧
    (∀ l : List (Fin 4), l.length ≤ 2 → ∀ s y, |pathDerivs e θ l s y| ≤ K) ∧
    ∀ s p, (s, p) ∈ R →
      ‖A s (T p) - (tubeForm ν k ρ g s p - 2 * pathGradient e θ s (T p))‖ ≤ δ ∧
      ‖φ s (T p) - spinorSMul (direction he u (T p)) (exp (θ s (T p) * I))
        (tubeSpinor κ ν k ρ P g s p)‖ ≤ δ

/-- At the end `ς` of the product the sheets `a` are the roots of the polynomials in the tube with
the lower coefficients `c`. -/
structure HasSheets (T : LinearTube e) (ν ς S : ℝ) {m : ℕ} (c : Fin m → ℝ × ℝ → ℂ)
    (a : Fin m → ℂ → ℂ) : Prop where
  isSheets : IsSheets T.period (ς * ν * T.period) S a
  eval_eq (s t : ℝ) (z : ℂ) (hs : S < s) :
    (sheetPolynomial 1 a ⟨s, ς * t⟩).eval (exp (-(ν * t * I)) * z) =
      exp (-(m * ν * t * I)) * (z ^ m + ∑ j, c j (s, t) * z ^ (j : ℕ))

/-- On the part `R` of the tube the section `σ` is given by the polynomials with the roots `a`, up
to the phase `θ` and the factor `h`. -/
structure IsTubeSection (T : LinearTube e) (ν ς k : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ)
    (R : Set (ℝ × ℝ × ℂ)) (σ : ℝ → Y → ℍ[ℝ]) (θ h : ℝ → Y → ℝ) : Prop where
  contMDiff_phase : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2
  contMDiff_factor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => h p.1 p.2
  exists_le (l : List (Fin 4)) :
    ∃ C, ∀ t y, |pathDerivs e θ l t y| ≤ C ∧ |pathDerivs e h l t y| ≤ C
  exists_pos : ∃ c > 0, ∀ t y, c ≤ h t y
  exp_eq : exp (k * T.period * I) = exp (m * ν * T.period * I)
  eq_smul (s : ℝ) (p : ℝ × ℂ) (hp : (s, p) ∈ R) :
    σ s (T p) = spinorSMul (direction he u (T p)) (exp (θ s (T p) * I))
      (h s (T p) • orbitSpinor (exp (k * p.1 * I) *
        (sheetPolynomial 1 a ⟨ς * s, ς * p.1⟩).eval (exp (-(ν * p.1 * I)) * p.2)))

/-- The normal section `σ` is given by the polynomials with the roots `a`, `a'` at the ends with
many sheets, and by powers near the multiple cores. Where the ends begin it is large or
holomorphic. -/
structure IsFitted {ι : Type*} (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ) (S l r : ℝ)
    (a : (i : ι) → Fin (m i) → ℂ → ℂ) (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (σ P B : ℝ → Y → ℍ[ℝ]) :
    Prop where
  exists_large : ∃ c > 0, ∀ i s p, 1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s →
    ‖p.2‖ ≤ 3 / 4 * (T i).radius → (s, T i p) ∈ simpleRegion T k m m' (S + l) r (2 / 5) →
      c ≤ ‖σ s (T i p)‖ ∨ pathDirac he u P σ s (T i p) = 0 ∧ B s (T i p) = 0
  exists_section : ∃ σ₀ : ℝ → Y → ℍ[ℝ],
    (∀ p ∈ simpleRegion T k m m' (S + l) r (2 / 5), σ₀ p.1 p.2 = σ p.1 p.2) ∧ ∀ i,
      (1 < m i → ∃ j θ h, IsTubeSection he u (T i) (ν i) (-1) j (a i) {q | q.1 ≤ -S ∧
        ‖q.2.2‖ ≤ 3 / 4 * (T i).radius ∧ (-S - l ≤ q.1 ∨ 2 / 5 * (T i).radius ≤ ‖q.2.2‖)} σ₀ θ h) ∧
      (1 < m' i → ∃ j θ h, IsTubeSection he u (T i) (ν i) 1 j (a' i) {q | S ≤ q.1 ∧
        ‖q.2.2‖ ≤ 3 / 4 * (T i).radius ∧ (q.1 ≤ S + l ∨ 2 / 5 * (T i).radius ≤ ‖q.2.2‖)} σ₀ θ h) ∧
      (1 < k i → ∃ j θ h, IsTubeSection he u (T i) (ν i) 1 j (fun _ : Fin (k i) => 0)
        {q | |q.1| ≤ S + l ∧ ‖q.2.2‖ ≤ 4 * r} σ₀ θ h)

/-- Approximate solutions in the tubes `T`, with the multiplicities `k` along the cores and the
sheets `a`, `a'` at the ends. -/
structure IsTubeStart {ι : Type*} (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ)
    (κ ρ S l r δ ε K : ℝ) (a : (i : ι) → Fin (m i) → ℂ → ℂ) (a' : (i : ι) → Fin (m' i) → ℂ → ℂ)
    (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  exists_left (i : ι) (hi : 1 < m i) : ∃ g,
    IsNearPotential κ ρ (T i).period (-ν i * (T i).period) S ε (sheetPolynomial ρ (a i)) g ∧
      IsEndVortex κ ρ S (sheetPolynomial ρ (a i)) g ∧
      IsNearTubeField he u (T i) κ (ν i) ρ δ K {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}
        (fun b => sheetPolynomial ρ (a i) (-b)) (fun b => g (-b)) A φ
  exists_right (i : ι) (hi : 1 < m' i) : ∃ g,
    IsNearPotential κ ρ (T i).period (ν i * (T i).period) S ε (sheetPolynomial ρ (a' i)) g ∧
      IsEndVortex κ ρ S (sheetPolynomial ρ (a' i)) g ∧
      IsNearTubeField he u (T i) κ (ν i) ρ δ K {q | S < q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}
        (sheetPolynomial ρ (a' i)) g A φ
  isNearTubeField_core (i : ι) (hi : 1 < k i) :
    IsNearTubeField he u (T i) κ (ν i) ρ δ K {q | |q.1| < S + l ∧ ‖q.2.2‖ < 2 * r}
      (fun _ => X ^ k i) (fun _ => potential κ (X ^ k i)) A φ

/-- Approximate solutions for a current with the multiplicities `k` along the cores of the tubes
`T`, with the sheets `a`, `a'` at the ends and the normal section `σ` where it is simple. -/
structure IsStart {ι : Type*} (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ)
    (κ ρ S l r δ ε K : ℝ) (f : ℂ → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (a : (i : ι) → Fin (m i) → ℂ → ℂ)
    (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop
    extends IsTubeStart he u T k m m' ν κ ρ S l r δ ε K a a' A φ where
  norm_sub_le (p : ℝ × Y) (hp : p ∈ simpleRegion T k m m' (S + l) r (1 / 2)) :
    ‖A p.1 p.2 - vortexForm he u (fun _ => v) f ρ P σ p.1 p.2‖ ≤ δ ∧
      ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ δ

end SeibergWitten.VortexEnd
