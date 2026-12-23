/-
Sequences of solutions that leave a generator of the Floer complex of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Crossings
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLabel
import Mathlib.NumberTheory.Real.Irrational

/-!
# Sequences near a generator

The solutions on a manifold with a plug are near a generator `[x, k]` on long intervals of time, of
which we see the lower ends. Their zeros tend to holomorphic curves in the product of a strip and
the Heegaard surface.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsPlugDiagram a b c T`: the curves, the chart at the basepoint and the
  length of the long orbit.
* `SeibergWitten.HeegaardPlug.IsLevelSequence F A D P ε x k`: sequences of solutions that leave
  `[x, k]`.
* `SeibergWitten.HeegaardPlug.HasLimit P F N B E`: their limits.
* `SeibergWitten.HeegaardPlug.HasPolynomials F B E k δ η k₀ h`: the limits near the short orbit.
* `SeibergWitten.HeegaardPlug.IsStripLimit F N f`: limits as curves over the strip.
-/

open Complex Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}

/-- The curves `a` and `b` of a Heegaard diagram, a chart `c` at the basepoint and an irrational
number `T`. -/
structure IsPlugDiagram (a b : Fin g → Circle → S) (c : OpenPartialHomeomorph S ℂ) (T : ℝ) :
    Prop where
  isCurveFamily_lower : IsCurveFamily a
  isCurveFamily_upper : IsCurveFamily b
  crosses : Crosses a b
  contMDiff_lower (i : Fin g) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ)
  contMDiff_upper (i : Fin g) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)
  isConnected_lower : IsConnected (Manifold3.circleSet a)ᶜ
  isConnected_upper : IsConnected (Manifold3.circleSet b)ᶜ
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  closedBall_subset : closedBall 0 2 ⊆ c.target
  disjoint_lower (i : Fin g) : Disjoint (range (a i)) (c.symm '' closedBall 0 2)
  disjoint_upper (i : Fin g) : Disjoint (range (b i)) (c.symm '' closedBall 0 2)
  lt : 6 < T
  irrational : Irrational T

variable [MeasurableSpace M] [BorelSpace M] {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}

/-- The paths of the sequence `P` for the fields `F n` of the plug are near the generator `[x, k]`
at all times between zero and numbers that tend to infinity. -/
structure IsLevelSequence (F : ∀ n, PlugField o ι a b c (thin n) T L) (A : ℕ → Set M) (D : ℝ)
    (P : PathSequence o) (ε : ℝ) (x : SymmetricProductSpace S g) (k : ℕ) : Prop
    extends IsPlugSequence F A D P where
  isFine : (F 0).IsFine ε
  mem_torus : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)
  lt : k < T
  exists_isNearLabel : ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧
    ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 (ρ n), IsNearLabel P (F 0) ε x k n s

/-- The zeros of the spinors tend to the holomorphic curves `N` over the pages, `B` outside the
plug, and `E` near the short orbit. -/
structure HasLimit (P : PathSequence o) {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞) : Prop where
  page (q : ℂ × S) (hq : (q.2, 2 - q.1.re) ∈ F.page.source) : P.TendstoAt F.pageMap N q
  back (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ F.back.source) : P.TendstoAt F.backMap B q
  short (q : ℂ × ℂ) (hq : ‖q.2‖ < F.short.radius) : P.TendstoAt F.tubeMap E q

/-- Near the short orbit the curves `B` and `E` are given by monic polynomials `h X` of degree `k`
with holomorphic coefficients. Their zeros are the values of `exp (2 π σ / T)`, where `σ` is the
complex time, at the points with `X = exp (-2 π Z) = exp (-2 π σ) * η q`. Here `(σ, q⁻¹)` are the
coordinates outside the plug and `(Z, w)` those in the tube about the orbit, where the value is
`exp (2 π Z / T) * w / k₀`. -/
structure HasPolynomials {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (B E : ℂ → ℂ → ℕ∞) (k : ℕ) (δ : ℝ) (η : ℂ → ℂ) (k₀ : ℂ) (h : ℂ → Polynomial ℂ) : Prop where
  pos : 0 < δ
  ne_zero : k₀ ≠ 0
  analyticOnNhd : AnalyticOnNhd ℂ η (ball 0 δ)
  map_zero : η 0 = 0
  deriv_ne_zero : deriv η 0 ≠ 0
  monic (X : ℂ) (hX : X ∈ ball 0 1) : (h X).Monic ∧ (h X).natDegree = k
  analyticOnNhd_coeff (j : ℕ) : AnalyticOnNhd ℂ (fun X => (h X).coeff j) (ball 0 1)
  back_eq (σ q : ℂ) (hσ : σ.im ∈ Ioo (1 / 2) (T + 1 / 2)) (h0 : q ≠ 0) (hq : ‖q‖ < δ)
    (hX : ‖exp (-(2 * π * σ)) * η q‖ < 1) : B (2 + I * σ) q⁻¹ =
      analyticOrderAt (fun q => (h (exp (-(2 * π * σ)) * η q)).eval (exp (2 * π * σ / T))) q
  short_eq (Z w : ℂ) (hZ : 0 < Z.re) (hw : ‖w‖ < F.short.radius / 2) : E (I * Z) w =
    analyticOrderAt (fun w => (h (exp (-(2 * π * Z)))).eval (exp (2 * π * Z / T) * w / k₀)) w
  short_eq_zero_iff (σ Z q : ℂ) (hσ : σ.im ∈ Ioo (1 / 2) (T + 1 / 2)) (h0 : q ≠ 0) (hq : ‖q‖ < δ)
    (h : exp (-(2 * π * Z)) = exp (-(2 * π * σ)) * η q) :
      E (I * Z) (k₀ * exp (2 * π * (σ - Z) / T)) = 0 ↔ B (2 + I * σ) q⁻¹ = 0
  winding_tubeMap (Z w : ℂ) (hw : ‖w‖ < F.short.radius) :
    exp (2 * π * Z.re / T) * F.winding (F.tubeMap (I * Z, w)).2 = exp (2 * π * Z / T) * w / k₀

/-- The limit `N` over the pages is a curve in the product of the strip with the closed surface.
Over the basepoint it has as many points as the polynomial `f` has zeros, far up it has `g` points
over each parameter, and outside the strip only whole pages. -/
structure IsStripLimit [IsManifold 𝓘(ℂ) ω S] {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (N : ℂ → S → ℕ∞) (f : Polynomial ℂ) : Prop where
  meetsPlaneAt (ζ : ℂ) (hζ : ζ.re ∈ Ioo (-1 / 4) (5 / 4)) : MeetsPlaneAt N (ζ, c.symm 0)
    (f.rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T)))
  eventually_finsum_eq : ∀ᶠ s : ℝ in atTop, (∀ p, N (1 / 2 + s * I) p ≠ ⊤) ∧
    ∑ᶠ p, (N (1 / 2 + s * I) p).toNat = g
  eq_zero_or_eq_top (ζ : ℂ) (p : S) (hp : (p, 2 - ζ.re) ∈ F.page.source)
    (hζ : ζ.re < 0 ∨ 1 < ζ.re) : N ζ p = 0 ∨ N ζ p = ⊤

end SeibergWitten.HeegaardPlug
