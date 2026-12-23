/-
The places at which handles are put into a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame

/-!
# Places for handles

To put a handle in the place of a zero of a field of the plug one needs coordinates in a small ball
about the zero and along the lines from the pages to this ball, such that the lengths that the
handle gives to the ball and those that the squeezed collar gives to the lines agree.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.IsFront`: the time at which the pages end.
* `SeibergWitten.HeegaardPlug.PlugField.IsHandlePlace`: these coordinates.
-/

open Complex Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- The lines of the collar `P` cross the page at the time `t₀` inside the flat ball `f`, and behind
this page they run in the set `A`. -/
structure PlugField.IsFront (F : PlugField o ι a b c thin T L) (A : Set M) (σ w δ R₀ δ₁ t₀ : ℝ)
    (f : OpenPartialHomeomorph (ℂ × ℝ) M) (P : ℂ → S) : Prop where
  exists_page_eq (z : ℂ) (t : ℝ) (hz : |z.im| < δ₁) (ht : t ∈ Icc (-δ₁) δ₁) : ∃ R ∈ Ioc 0 R₀,
    16 * δ₁ < δ * R ^ 2 ∧ (P z, t₀ - σ * t) ∈ F.page.source ∧
      F.page (P z, t₀ - σ * t) = f (flatPoint σ F.scale w R z)
  mem_interior (z : ℂ) (R t : ℝ) (hR : R ∈ Ioc 0 R₀) (hz : |z.im| < δ * R ^ 2)
    (ht : (P z, t) ∈ F.page.source) (h : F.page (P z, t) = f (flatPoint σ F.scale w R z))
    (h0 : 0 < -σ * (t - t₀)) : F.page (P z, t) ∈ interior A

/-- Coordinates `φ` on a ball about a zero of the field `F`, and `n` along the lines from the pages
to this ball, which arrive at the time `D` and fill the collar until the time `D - μ b`. The lengths
given by the handle `H`, by the squeezed collar and by `F` agree wherever two of them are given.
Everything new lies in the set `A`. -/
structure PlugField.IsHandlePlace (F : PlugField o ι a b c thin T L) (A₀ A : Set M)
    (H : Handle w d) (σ : ℝ) (P : ℂ → S) (ν : ℂ × ℝ → ℂ) (ε δ μ B b D : ℝ)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) (n : ℂ × ℝ → M) : Prop where
  isSmoothChart : IsSmoothChart (𝓡 3) (𝓡 3) φ
  source_eq : φ.source = ball 0 (B + 1)
  target_subset : φ.target ⊆ A₀
  det_pos (x : M) (hx : x ∈ φ.target) :
    0 < (frameMatrix F.isFrame (pushedFrame (𝓡 3) (𝓡 3) φ H.frame) x).det
  exists_page_eq_axis (r : ℝ) (hr : r ∈ Ioo 0 B) :
    ∃ t, (P 0, t) ∈ F.page.source ∧ F.page (P 0, t) = φ (spacePoint (r, 0))
  lt_delay : μ * (d + 2) < D
  turn_eq (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ∈ Icc μ (D - μ * (d + 1))) :
    ν (z, t / μ) = μ ^ 2 * H.stretch ((D - t) / μ) ^ 2 * I
  exp_le (t : ℝ) (ht : t ∈ Icc 0 D) :
    δ * Real.exp (-2 * t / μ) ≤ μ ^ 2 * H.stretch ((D - t) / μ) ^ 2
  height_eq_zero (z : ℂ) (hz : |z.im| < δ) : F.height (P z) = 0
  page_mem (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ∈ Ioo (-δ) (μ / 16)) :
    (P z, 3 / 2 - σ * (1 / 2 - ε + t)) ∈ F.page.source
  line_eq_page (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ∈ Ioo (-δ) (μ / 16)) :
    n (z, t) = F.page (P z, 3 / 2 - σ * (1 / 2 - ε + t))
  line_eq_handle (z : ℂ) (t : ℝ) (ht : 0 < t) (hz : |z.im| < H.stretch t ^ 2)
    (hB : neckPoint w H.radius (z, t) ∈ ball 0 B) :
    n (z.re + σ * μ ^ 2 * z.im * I, D - μ * t) = φ (neckPoint w H.radius (z, t))
  isLineStrip : F.IsLineStrip (-σ) w (wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) D) n
  exists_page_eq_line (p : ℂ × ℝ) (hp : p ∈ wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) D) :
    ∃ t, (P p.1, t) ∈ F.page.source ∧ F.page (P p.1, t) = n p
  line_mem (p : ℂ × ℝ) (hp : p ∈ wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) D) (ht : 0 < p.2) :
    n p ∈ A
  line_notMem (p : ℂ × ℝ) (hp : p ∈ wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) D) :
    n p ∉ φ '' closedBall 0 (H.radius 0)
  isLineMap (p : ℂ × ℝ)
    (hp : p ∈ wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) (D - μ * (d + 1))) (ht : p.2 < μ / 16) :
    F.IsLineMap (-σ) (ν (p.1, p.2 / μ)) n p
  hasSameLengths (p : ℂ × ℝ)
    (hp : p ∈ wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) (D - μ * (d + 1))) (hφ : n p ∈ φ.target)
    (ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (hℓ : IsLineFrame (-σ) (ν (p.1, p.2 / μ)) n ℓ p) :
    HasSameLengths (fun k x => μ⁻¹ • pushedFrame (𝓡 3) (𝓡 3) φ H.frame k x) ℓ (n p)
  closure_subset :
    closure (n '' wideDomain δ μ (D - μ * (b + 1)) (-δ) (D - μ * (d + 1))) ⊆
      n '' wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) (D - μ * (d + 1)) ∪ φ.target
  closure_subset_interior :
    closure (n '' (wideDomain (2 * δ) μ (D - μ * b) (-2 * δ) (D - μ * (d + 1)) ∩
      {p | μ / 16 ≤ p.2})) ⊆ interior A

end SeibergWitten.HeegaardPlug
