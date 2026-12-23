/-
Families over the triangle whose equations in a chart family converge.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.RigidTriangle
import Canon.Lemmas.Supplements.TriangleRatio.Vertices

/-!
# Families whose equations converge

Let families over the triangle have, in one chart family, coefficients that converge uniformly with
one derivative.  Where the linearised equation of the limit is invertible, those of the families are
so in the end at sections that converge, and the sections of triangles that converge do converge.

## Main definitions

* `RefinedNotions.IsChartLimit`: families whose coefficients converge.

## Main results

* `RefinedNotions.IsChartLimit.eventually_bijective`: the linearised equations.
* `RefinedNotions.IsChartLimit.exists_tendsto_section`: the sections of triangles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.Signs (triangleEquation)
open FurtherTheory.FloerNaturality (exists_section_of_near)
open Supplements.TriangleRatio (Settles)

noncomputable section

namespace RefinedNotions

/-- The segments from the limit to the points of a convergent family converge. -/
theorem tendsto_segment {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Filter ι}
    {a : E} {u : ι → E} (hu : Tendsto u f (𝓝 a)) :
    Tendsto (fun k : ι × ℝ => (1 - k.2) • a + k.2 • u k.1) (f ×ˢ 𝓟 (Icc 0 1)) (𝓝 a) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (eventually_prod_principal_iff.2 (Eventually.of_forall fun n t ht => ?_))
      ((tendsto_iff_norm_sub_tendsto_zero.1 hu).comp tendsto_fst))
  have e : (1 - t) • a + t • u n - a = t • (u n - a) := by module
  show ‖(1 - t) • a + t • u n - a‖ ≤ ‖u n - a‖
  rw [e, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- In the chart family `Φ` of radius `ρ` the families have coefficients with common bounds, which
converge on the smaller balls, uniformly with one derivative in the fibre. -/
structure IsChartLimit {ι : Type*} (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ : ℝ)
    (K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (f : Filter ι)
    (K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  exists_isPuncturedCoeff : ∃ R, Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K₀) ∧
    ∀ n, Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K n)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K n)
  close : ∀ r < ρ, ∀ ε > 0, ∀ᶠ n in f, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
    ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
    ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K n) q (0, w) -
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K₀) q (0, w)‖ ≤ ε ∧
    ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K n) q (0, w)) w -
      fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K₀) q (0, w))
        w‖ ≤ ε ∧
    ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K n) q (0, w) -
      Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K₀) q
        (0, w)‖ ≤ ε ∧
    ‖Punctured.scale {0} q •
        fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K n) q (0, w)) w -
      Punctured.scale {0} q •
        fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K₀) q (0, w)) w‖ ≤ ε

namespace IsChartLimit

variable {ι κ : Type*} {f : Filter ι} {g : Filter κ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ r : ℝ}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (h : IsChartLimit Φ ρ K f K₀)
include h

/-- Families chosen among the families. -/
theorem comp {m : κ → ι} (hm : Tendsto m g f) : IsChartLimit Φ ρ (fun n => K (m n)) g K₀ :=
  ⟨let ⟨R, h₀, hn⟩ := h.exists_isPuncturedCoeff; ⟨R, h₀, fun n => hn (m n)⟩,
    fun r hr ε hε => hm.eventually (h.close r hr ε hε)⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
  (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K₀) ξ₀))
include hp hp' hb

/-- **The linearised equations** are invertible at sections that converge. -/
theorem eventually_bijective (hr : r < ρ) (hξ₀ : ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r)
    {ξ : ι → Punctured.PuncturedSections d isSpaced_zero p} (hξ : Tendsto ξ f (𝓝 ξ₀)) :
    ∀ᶠ n in f, Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ (K n)) (ξ n)) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨R, hab₀, hab⟩ := h.exists_isPuncturedCoeff
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hr
  have hlim := Punctured.tendsto_fderiv_puncturedMap_slice hp hp' hab₀ hab (mem_univ 0) hr₁ρ
    (sub_pos.2 hr₁) (fun q => by linarith [hξ₀ q]) (fun ε hε => (h.close _ hr₁ρ ε hε).mono
      fun k hk q hq w hw => ⟨(hk q hq w hw).1, (hk q hq w hw).2.1, (hk q hq w hw).2.2.2⟩) hξ
  let E := ContinuousLinearEquiv.ofBijective (fderiv ℝ (triangleEquation (p := p) Φ K₀) ξ₀)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  filter_upwards [hlim.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds ⟨E, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
    with n ⟨E', hE'⟩
  exact hE' ▸ E'.bijective

/-- **The sections of triangles that converge** to one without kernel converge. -/
theorem exists_tendsto_section [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {R : ℝ}
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : X → E}
    {T₀ T₁ : Set X} (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    {u₀ : C(closedBall (0 : ℂ) 1, X)} (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀)
    (h0 : triangleEquation (p := p) Φ K₀ ξ₀ = 0)
    (hsq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K n z q (K n z q t) = -t)
    {u : ι → C(closedBall (0 : ℂ) 1, X)} (hu : Tendsto u f (𝓝 u₀))
    (hmem : ∀ᶠ n in f, IsSmoothTriangle Tα Tβ Tγ (K n) x y v (u n) ∧
      Settles (E := Fin d → ℂ) x y v (u n)) :
    ∃ ζ : ι → Punctured.PuncturedSections d isSpaced_zero p, Tendsto ζ f (𝓝 ξ₀) ∧
      ∀ᶠ n in f, IsTriangleSection Φ ρ (Punctured.rep (ζ n)) (u n) ∧
        triangleEquation Φ (K n) (ζ n) = 0 := by
  obtain ⟨U, hU, hUread⟩ := exists_section_of_near (p := p) hc he hp' hξ₀
  have hread : ∀ᶠ n in f, ∃ ζ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ζ) (u n) ∧ triangleEquation Φ (K n) ζ = 0 := by
    filter_upwards [hu.eventually_mem hU, hmem] with n hnU ⟨hn, hsm, hex, hey, hev⟩
    rw [← stripForm_eq_cornerForm] at hex hev
    exact hUread (K n) (hsq n) (u n) hnU hn (exists_isPieceTriangle he.contMDiff hsm hex hey hev)
  choose! ζ hζ using fun (n : ι) (hn : ∃ ζ : Punctured.PuncturedSections d isSpaced_zero p,
    IsTriangleSection Φ ρ (Punctured.rep ζ) (u n) ∧ triangleEquation Φ (K n) ζ = 0) => hn
  have hζ' := hread.mono hζ
  obtain ⟨R', hab₀, hab⟩ := h.exists_isPuncturedCoeff
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ₀
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hr
  have : FiniteDimensional ℝ (LinearMap.ker
      (fderiv ℝ (triangleEquation (p := p) Φ K₀) ξ₀).toLinearMap) := by
    rw [LinearMap.ker_eq_bot.2 hb.1]; infer_instance
  exact ⟨ζ, Punctured.tendsto_section_of_puncturedMap_eq_zero hp hp' hab₀ hab (mem_univ 0) hr₁ρ
    (sub_pos.2 hr₁) (fun q => by linarith [hle q]) h0 (by rw [hb.2.range_eq]; exact isClosed_univ)
    (fun ε hε => (h.close _ hr₁ρ ε hε).mono fun n hn q hq w hw =>
      ⟨(hn q hq w hw).1, (hn q hq w hw).2.2.1, (hn q hq w hw).2.2.2⟩)
    (fun m hm => ((eventually_norm_rep_sub_le hc hξ₀ hu hm).and hζ').mono
      fun n hn => hn.1 _ hn.2.1) (hζ'.mono fun n hn => hn.2), hζ'⟩

end IsChartLimit

end RefinedNotions

end
