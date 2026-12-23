/-
Sections of the spinor line bundle over the product with the line whose zeros are a current.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection

/-!
# Sections with zeros along currents

Let `v` be a unit field on a three-manifold `Y` and `n` the direction of the field of a spin-c
structure. We describe the sections of the line bundle `v σ = σ n` over `ℝ × Y` with simple zeros
on a surface `C` whose tangent planes are complex lines, and with zeros of higher order on cylinders
over closed orbits of `v`. Near the ends of `ℝ × Y` the zeros are the roots of monic polynomials in
the tubes about closed orbits.

## Main definitions

* `SeibergWitten.VortexSurface.IsMovingSectionAt`: these sections near a point, for a field `v` that
  may change in time.
* `SeibergWitten.VortexSurface.IsSectionAt`: these sections for a fixed field.
* `SeibergWitten.VortexSurface.IsComparableAt`: two sections have a continuous quotient without
  zeros.
* `SeibergWitten.VortexSurface.endPolynomial`: the polynomials, cut off in the tube.
* `SeibergWitten.VortexSurface.IsPolynomialEnd`: ends of currents that are given by polynomials.
* `SeibergWitten.VortexSurface.HasPolynomialEnd`: sections that are given by them for large times.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) {ι : Type*} (T : ι → LinearTube e)
  (k : ι → ℕ) (C : Set (ℝ × Y))

/-- Near `p` the zeros of the section `σ` are the surface `C`, where they are simple and the
derivative is complex linear, and the cylinders over the cores of the tubes `T`, with the
multiplicities `k`. The field `v` may change in time. -/
structure IsMovingSectionAt (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : Prop where
  eventually_contMDiffAt : ∀ᶠ p' in 𝓝 p,
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) p'
  eventually_imQ_mul : ∀ᶠ q in 𝓝 p,
    imQ (v q.1 q.2) * σ q.1 q.2 = σ q.1 q.2 * imQ (direction he u q.2)
  eventually_eq_zero_iff : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 ↔ q ∈ C ∨ ∃ i t, k i ≠ 0 ∧ q.2 = T i (t, 0)
  eventually_defect : ∀ᶠ q in 𝓝 p, q ∈ C → ∀ h, defect e (v q.1) σ q.1 q.2 h = 0
  exists_ne_zero : p ∈ C → ∃ h, pathDeriv e σ p.1 p.2 h ≠ 0
  exists_eq (i : ι) (t : ℝ) : k i ≠ 0 → p.2 = T i (t, 0) → ∃ f : ℝ × ℝ × ℂ → ℂ,
    f (p.1, t, 0) ≠ 0 ∧ ∀ᶠ q in 𝓝 (p.1, t, (0 : ℂ)),
      ContDiffAt ℝ ∞ f q ∧ σ q.1 (T i q.2) = orbitSpinor (f q * q.2.2 ^ k i)

/-- These sections for a field that does not change. -/
abbrev IsSectionAt (σ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : Prop :=
  IsMovingSectionAt he u T k C (fun _ => v) σ p

/-- Near `p` the quotient of the sections `σ` and `τ` is continuous and has no zeros. -/
def IsComparableAt (σ τ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : Prop :=
  ∃ g : ℝ × Y → ℂ, ∀ᶠ q in 𝓝 p, ContinuousAt g q ∧ g q ≠ 0 ∧
    σ q.1 q.2 = spinorSMul (direction he u q.2) (g q) (τ q.1 q.2)

/-- The monic polynomial in `z` with the lower coefficients `c (s, t)`, cut off in the tube. -/
def endPolynomial (T : LinearTube e) {m : ℕ} (c : Fin m → ℝ × ℝ → ℂ) (s : ℝ) (p : ℝ × ℂ) : ℂ :=
  p.2 ^ m + T.cutoff (2 * p.2) • ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ)

/-- For large times `s` the surface `C` and the cylinders over the cores, with the multiplicities
`k`, are at the time `ε s` the roots of polynomials that tend to `z ^ m i` exponentially. -/
structure IsPolynomialEnd (ε : ℝ) {m : ι → ℕ} (c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ) : Prop where
  exists_hasDecay (i : ι) (j : Fin (m i)) : ∃ δ > 0, EmbeddedContact.Ends.HasDecay δ (c i j)
  periodic (i : ι) (j : Fin (m i)) (s t : ℝ) : c i j (s, t + (T i).period) = c i j (s, t)
  eventually_notMem : ∀ᶠ s in atTop, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) →
    (ε * s, y) ∉ C
  eventually_isSectionAt (i : ι) : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
    IsSectionAt he u v T k C (fun s' => (T i).extend fun q =>
      orbitSpinor (endPolynomial (T i) (c i) (ε * s') q)) (ε * s, T i p)

/-- For large times the section `σ` is `x` off the tubes and given by the polynomials with the
coefficients `c` in the tubes, up to phases that turn `d i` times along the orbits. -/
structure HasPolynomialEnd {m : ι → ℕ} (c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ) (d : ι → ℤ)
    (x : Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) : Prop where
  eventually_eq : ∀ᶠ s in atTop, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) → σ s y = x y
  eventually_eq_tube (i : ι) : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 →
    σ s (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * endPolynomial (T i) (c i) s p)

end SeibergWitten.VortexSurface
