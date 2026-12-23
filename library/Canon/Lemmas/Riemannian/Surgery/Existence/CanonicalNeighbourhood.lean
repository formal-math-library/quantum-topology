/-
Canonical neighbourhoods in three-manifolds.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Cap
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.Surgery.Existence.DerivativeControl
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.Riemannian.Ball

/-!
# Canonical neighbourhoods

Where the scalar curvature is large, a metric of a bubbling-off solution looks like a kappa
solution or the standard solution: the point is the centre of a neck, or lies in a cap (a ball or
a punctured projective space closed off by the middle sphere of a neck) or in a small component of
positive curvature, and the scalar curvature obeys `|∇R|² ≤ C R³` and `|ΔR + 2|Ric|²| ≤ C R²`. The
second left side is `|∂R/∂t|` along a Ricci flow, so the whole condition is one on a single metric.

* `Riemannian.Surgery.IsNeckCentre`, `IsCapPoint`, `IsPositiveComponentPoint`,
  `IsCanonicalAt`, `HasCanonicalNeighbourhoods`.
* `Riemannian.Surgery.IsCanonicalAt.mono`, `HasCanonicalNeighbourhoods.mono`: monotonicity in
  the parameters.
* `Riemannian.Surgery.scal_le_of_hasCanonicalNeighbourhoods`: along a flow with canonical
  neighbourhoods a bound on the scalar curvature at one time holds for a definite time.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

/-- The point `x` is on the middle sphere of a neck of quality `ε`. -/
def IsNeckCentre (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)) (ε : ℝ) (x : M) : Prop :=
  ∃ (Q : ℝ) (φ : Space 3 → M), IsNeck g ε Q φ ∧ ∃ y, ‖y‖ = 1 ∧ φ y = x

/-- The point `x` is inside a cap: a ball or a punctured projective space `K` bounded by the middle
sphere of a neck of scale `Q`, lying on the inner side of the neck, with scalar curvature within
the factor `C` of `Q` and of size `C / √Q` about `x`. -/
def IsCapPoint (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)) (ε C : ℝ) (x : M) : Prop :=
  ∃ (K : Set M) (Q : ℝ) (φ : Space 3 → M), IsNeck g ε Q φ ∧ x ∈ interior K ∧
    (NecksCaps.IsBallWith (Space 3) K (φ '' sphere 0 1) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) K (φ '' sphere 0 1)) ∧
    φ '' {y ∈ shell 3 ε⁻¹ | ‖y‖ ≤ 1} ⊆ K ∧ Disjoint (φ '' {y ∈ shell 3 ε⁻¹ | 1 < ‖y‖}) K ∧
    ∀ z ∈ K, Q ≤ C * Global.scal g z ∧ Global.scal g z ≤ C * Q ∧ z ∈ ball g x (C / √Q)

/-- The component of `x` has positive Ricci curvature, scalar curvature within the factor `C` of
that at `x`, and size `C / √(R x)`. -/
def IsPositiveComponentPoint (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)) (C : ℝ) (x : M) : Prop :=
  ∀ z ∈ connectedComponent x, (∀ v : TangentSpace (𝓡 3) z, v ≠ 0 → 0 < ricciTensor g z v v) ∧
    Global.scal g x ≤ C * Global.scal g z ∧ Global.scal g z ≤ C * Global.scal g x ∧
    z ∈ ball g x (C / √(Global.scal g x))

/-- The point `x` has a canonical neighbourhood with parameters `ε`, `C`. -/
def IsCanonicalAt (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)) (ε C : ℝ) (x : M) : Prop :=
  (IsNeckCentre g ε x ∨ IsCapPoint g ε C x ∨ IsPositiveComponentPoint g C x) ∧
    Global.gradInner g (Global.scal g) (Global.scal g) x ≤ C * Global.scal g x ^ 3 ∧
    |Global.lap g (Global.scal g) x + 2 * Global.ricNormSq g x| ≤ C * Global.scal g x ^ 2

/-- Every point with `R ≥ r⁻²` has a canonical neighbourhood. -/
def HasCanonicalNeighbourhoods (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)) (ε C r : ℝ) : Prop :=
  ∀ x, (r ^ 2)⁻¹ ≤ Global.scal g x → IsCanonicalAt g ε C x

variable {ε ε' C C' r r' : ℝ} {x : M}

/-- Balls grow with the radius. -/
theorem ball_subset_ball {s s' : ℝ} (h : s ≤ s') : ball g x s ⊆ ball g x s' := fun _ hz =>
  lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal h)

/-- A canonical neighbourhood of a point of positive curvature persists when `ε` and `C` grow. -/
theorem IsCanonicalAt.mono (h : IsCanonicalAt g ε C x) (hR : 0 < Global.scal g x) (hε : ε ≤ ε')
    (hC : C ≤ C') : IsCanonicalAt g ε' C' x := by
  obtain ⟨hshape, hgrad, htime⟩ := h
  refine ⟨?_, hgrad.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hR.le 3)),
    htime.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩
  rcases hshape with ⟨Q, φ, hφ, hy⟩ | ⟨K, Q, φ, hφ, hxK, htop, hin, hout, hK⟩ | hpos
  · exact Or.inl ⟨Q, φ, hφ.mono hε, hy⟩
  · have hsub : shell 3 ε'⁻¹ ⊆ shell 3 ε⁻¹ := shell_mono (inv_anti₀ hφ.quality_pos hε)
    refine Or.inr (Or.inl ⟨K, Q, φ, hφ.mono hε, hxK, htop,
      (image_mono (fun _ hy => And.intro (hsub hy.1) hy.2)).trans hin,
      hout.mono_left (image_mono (fun _ hy => And.intro (hsub hy.1) hy.2)), fun z hz => ?_⟩)
    obtain ⟨h1, h2, h3⟩ := hK z hz
    have hQ := hφ.scale_pos
    have hz0 : 0 ≤ Global.scal g z := by
      by_contra hneg
      push Not at hneg
      have hC0 : C < 0 := by nlinarith
      nlinarith [hK x (interior_subset hxK), mul_neg_of_neg_of_pos hC0 hR]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hC hz0),
      h2.trans (mul_le_mul_of_nonneg_right hC hQ.le),
      ball_subset_ball (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) h3⟩
  · refine Or.inr (Or.inr fun z hz => ?_)
    obtain ⟨h0, h1, h2, h3⟩ := hpos z hz
    have hC0 : 0 < C := by
      obtain ⟨-, hxx, -, -⟩ := hpos x mem_connectedComponent
      by_contra hneg
      push Not at hneg
      nlinarith
    have hz0 : 0 ≤ Global.scal g z := by
      by_contra hneg
      push Not at hneg
      nlinarith
    exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right hC hz0),
      h2.trans (mul_le_mul_of_nonneg_right hC hR.le),
      ball_subset_ball (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) h3⟩

/-- Canonical neighbourhoods persist when `ε` and `C` grow and `r` shrinks. -/
theorem HasCanonicalNeighbourhoods.mono (h : HasCanonicalNeighbourhoods g ε C r) (hε : ε ≤ ε')
    (hC : C ≤ C') (hr' : 0 < r') (hr : r' ≤ r) : HasCanonicalNeighbourhoods g ε' C' r' := by
  intro x hx
  have hsq : (r ^ 2)⁻¹ ≤ (r' ^ 2)⁻¹ := inv_anti₀ (pow_pos hr' 2) (pow_le_pow_left₀ hr'.le hr 2)
  exact (h x (hsq.trans hx)).mono ((inv_pos.2 (pow_pos hr' 2)).trans_le hx) hε hC

/-- **Bound for a definite time.** Along a flow with canonical neighbourhoods at scale `r` at the
interior times, from `R ≤ Q` at `(x, s)`, `Q ≥ r⁻²`, follows `R ≤ Q / (1 - C Q |t - s|)` at
`(x, t)`. -/
theorem scal_le_of_hasCanonicalNeighbourhoods
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {I : Set ℝ} (hg : IsRicciFlowOn g I)
    (hcn : ∀ t ∈ interior I, HasCanonicalNeighbourhoods (g t) ε C r) (hC : 0 ≤ C) {Q s t : ℝ} (hQ : 0 < Q)
    (hQr : (r ^ 2)⁻¹ ≤ Q) (hs : s ∈ I) (ht : t ∈ I) (hsx : Global.scal (g s) x ≤ Q)
    (hsmall : C * Q * |t - s| < 1) :
    Global.scal (g t) x ≤ Q / (1 - C * Q * |t - s|) := by
  refine le_div_of_abs_deriv_le_sq hg.ordConnected hC hQ (f' := fun u =>
      Global.lap (g u) (Global.scal (g u)) x + 2 * Global.ricNormSq (g u) x)
    (fun u hu => (hg.hasDerivWithinAt_scal hu x).continuousWithinAt)
    (fun u hu hQu => ⟨(hg.hasDerivWithinAt_scal (interior_subset hu) x).hasDerivAt
      (mem_interior_iff_mem_nhds.1 hu), ?_⟩) hs ht hsx hsmall
  exact (hcn u hu x (hQr.trans hQu.le)).2.2

end Riemannian.Surgery
