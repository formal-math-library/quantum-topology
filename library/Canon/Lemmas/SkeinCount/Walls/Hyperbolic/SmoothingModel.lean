/-
Lemmas only: the boundary of the smoothing in the chart of a hyperbolic crossing.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SkeinCount.Bands.Reparam
import Canon.Lemmas.SkeinCount.Stability.IsomorphismHits
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Chart
import Canon.Lemmas.SkeinStructure.CrossingWindow.Chart

/-!
# The boundary lines of the smoothing

In the coordinates `(X, θ, h)` of a hyperbolic crossing the boundary of the smoothing of radius
`r` is the two graphs `X = ± √(θ² + r²)` at height `0`, both run by increasing `θ`
(`SkeinsOnBranes.HyperbolicData.exists_isSmoothingLines`).  A biholomorphism keeps the
orientation up to the boundary (`SkeinsOnBranes.NodalMap.preservesAt_biholomorphism`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein Manifold SkeinStructure.CrossingWindow
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- A biholomorphism keeps the orientation, at boundary points too. -/
theorem NodalMap.preservesAt_biholomorphism [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    {u v : NodalMap E X} {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (he : BorderedRiemannSurface.IsBiholomorphism e) (p : u.carrier) :
    u.orientation.PreservesAt v.orientation e p := by
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (e.isLocalDiffeomorph p) (mem_closure_iff_frequently.2 ?_)
  exact ((BorderedRiemannSurface.frequently_mem_interior p).filter_mono
    nhdsWithin_le_nhds).mono fun q hq => u.preservesAt_of_isBiholomorphism v he hq

open Hyperbolic

namespace Hyperbolic

/-- The line `Im z = 0` for `X > 0` and the line `Im z = π` for `X < 0` of the strip, by `θ`. -/
def stripLine (r : ℝ) (w : Fin 2) (θ : ℝ) : ℂ :=
  ![(Real.arsinh (θ / r) : ℂ), (Real.pi : ℂ) * Complex.I - (Real.arsinh (θ / r) : ℂ)] w

/-- The lines are smooth. -/
theorem contDiff_stripLine (r : ℝ) (w : Fin 2) : ContDiff ℝ ∞ (stripLine r w) := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => (Real.arsinh (θ / r) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_arsinh.comp (contDiff_id.div_const r))
  fin_cases w
  · exact h
  · exact contDiff_const.sub h

/-- The lines are the boundary of the strip. -/
theorem stripLine_mem (r : ℝ) (w : Fin 2) (θ : ℝ) :
    stripLine r w θ ∈ hyperbolicDomain ∧ stripLine r w θ ∉ interior hyperbolicDomain := by
  rw [interior_hyperbolicDomain]
  fin_cases w <;> simp [stripLine, hyperbolicDomain, Real.pi_nonneg]

/-- On the lines the smoothing is the two graphs. -/
theorem hyperbolicSmoothing_stripLine {r : ℝ} (hr : 0 < r) (w : Fin 2) (θ : ℝ) :
    hyperbolicSmoothing r (stripLine r w θ) = realIncl
      (modelEquiv (point (strandSign w * Real.sqrt (θ * θ + r * r)) θ 0)) := by
  set a := Real.arsinh (θ / r)
  have hs : r * Real.sqrt (1 + (θ / r) ^ 2) = Real.sqrt (θ * θ + r * r) := by
    rw [show θ * θ + r * r = r ^ 2 * (1 + (θ / r) ^ 2) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have h1 : r * Real.exp a = θ + Real.sqrt (θ * θ + r * r) := by
    rw [Real.exp_arsinh, mul_add, hs, mul_div_cancel₀ _ hr.ne']
  have h2 : r * Real.exp (-a) = -θ + Real.sqrt (θ * θ + r * r) := by
    rw [← Real.arsinh_neg, Real.exp_arsinh, mul_add, neg_sq, hs, mul_neg,
      mul_div_cancel₀ _ hr.ne']
  funext k
  fin_cases w
  · fin_cases k <;>
      simp [stripLine, hyperbolicSmoothing, realIncl, modelEquiv_apply, point, strandSign,
        ← Complex.ofReal_exp, ← Complex.ofReal_neg]
    · rw [← Complex.ofReal_mul, h1]; push_cast; ring
    · rw [← Complex.ofReal_mul, h2]; push_cast; ring
  · have e1 : Complex.exp ((Real.pi : ℂ) * Complex.I - (a : ℂ)) =
        -((Real.exp (-a) : ℝ) : ℂ) := by
      rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, neg_one_mul]
    have e2 : Complex.exp (-((Real.pi : ℂ) * Complex.I - (a : ℂ))) =
        -((Real.exp a : ℝ) : ℂ) := by
      rw [neg_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg ((Real.pi : ℂ) * Complex.I),
        Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
      ring
    fin_cases k <;>
      simp [stripLine, hyperbolicSmoothing, realIncl, modelEquiv_apply, point, strandSign]
    · rw [e1, mul_neg, ← Complex.ofReal_mul, h2]; push_cast; ring
    · rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
      erw [h1]
      push_cast
      ring

/-- Every point of the boundary of the strip is on one of the lines. -/
theorem exists_stripLine_eq {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ∈ hyperbolicDomain)
    (hzi : z ∉ interior hyperbolicDomain) : ∃ w θ, stripLine r w θ = z := by
  rw [interior_hyperbolicDomain] at hzi
  rcases eq_or_lt_of_le (hz.1 : 0 ≤ z.im) with h | h
  · exact ⟨0, r * Real.sinh z.re,
      Complex.ext (by simp [stripLine, mul_div_cancel_left₀ _ hr]) (by simp [stripLine, ← h])⟩
  · rcases eq_or_lt_of_le (hz.2 : z.im ≤ Real.pi) with h' | h'
    · exact ⟨1, -(r * Real.sinh z.re),
        Complex.ext (by simp [stripLine, neg_div, mul_div_cancel_left₀ _ hr])
          (by simp [stripLine, h'])⟩
    · exact absurd ⟨h, h'⟩ hzi

/-- Both lines are run with the strip on the left. -/
theorem exists_hasDerivAt_stripLine {r : ℝ} (hr : 0 < r) (w : Fin 2) (θ : ℝ) :
    ∃ τ : ℂ, τ ≠ 0 ∧ HasDerivAt (stripLine r w) τ θ ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), stripLine r w θ + a • (Complex.I * τ) ∈ hyperbolicDomain := by
  set δ : ℝ := (Real.sqrt (1 + (θ / r) ^ 2))⁻¹ * (1 / r)
  have hδ : 0 < δ := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (one_div_pos.2 hr)
  have hd : HasDerivAt (fun θ : ℝ => (Real.arsinh (θ / r) : ℂ)) (δ : ℂ) θ :=
    HasDerivAt.ofReal_comp (f := fun θ => Real.arsinh (θ / r))
      (HasDerivAt.comp (h₂ := Real.arsinh) θ (Real.hasDerivAt_arsinh (θ / r))
        ((hasDerivAt_id' θ).div_const r))
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ a * δ ∧ a * δ ≤ Real.pi := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos Real.pi_pos hδ))] with a ha ha'
    exact ⟨(mul_pos ha hδ).le, ((lt_div_iff₀ hδ).1 ha').le⟩
  fin_cases w
  · refine ⟨δ, Complex.ofReal_ne_zero.2 hδ.ne', hd, ?_⟩
    filter_upwards [hsmall] with a ha
    simp [stripLine, hyperbolicDomain, ha.1, ha.2]
  · refine ⟨-(δ : ℂ), neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hδ.ne'), hd.const_sub _, ?_⟩
    filter_upwards [hsmall] with a ha
    simp [stripLine, hyperbolicDomain]
    constructor <;> linarith [ha.1, ha.2]

end Hyperbolic

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {S : WeightedScheme B}
  {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

/-- The curves `ℓ` run along the boundary of the smoothed curve of the time `t` in the chart: the
graph with `X > 0` and that with `X < 0`, parametrised by `θ`, and they are all of it there. -/
structure IsSmoothingLines (d : HyperbolicData S γ t₀ c) (t : ℝ)
    (ℓ : Fin 2 → ℝ → (S.curve (d.smoothAt t)).carrier) : Prop where
  contMDiff : ∀ w, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (ℓ w)
  mem_boundary : ∀ w θ, ℓ w θ ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier
  speed_pos : ∀ w θ, 0 < BorderedRiemannSurface.boundarySpeed (ℓ w) univ θ
  toFun_eq : ∀ w θ, (S.curve (d.smoothAt t)).toFun (ℓ w θ) = B.map (S.time (γ t))
    (d.chart t (point
      (strandSign w * Real.sqrt (θ * θ + d.smoothingRadius t * d.smoothingRadius t)) θ 0))
  exists_eq : ∀ y ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier,
    (S.curve (d.smoothAt t)).toFun y ∈ d.dom t → ∃ w θ, ℓ w θ = y

/-- The boundary lines of the smoothed curves exist. -/
theorem exists_isSmoothingLines (d : HyperbolicData S γ t₀ c) {t : ℝ} (ht : t ∈ d.times)
    (hg : 0 < d.smoothParam t) : ∃ ℓ, d.IsSmoothingLines t ℓ := by
  set r := d.smoothingRadius t with hr
  have hr0 : 0 < r := d.smoothingRadius_pos t
  obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 (d.isModelPiece_smooth t ht hg)
  have hch := d.isAdaptedChart t ht
  have hD : ∀ _ : Unit, IsModelDomain hyperbolicDomain (hyperbolicSmoothing r) := fun _ =>
    isModelDomain_hyperbolicSmoothing hr0
  refine ⟨fun w θ => ψ () (stripLine r w θ), fun w => ?_, fun w θ => ?_, fun w θ => ?_,
    fun w θ => ?_, fun y hy hyd => ?_⟩
  · exact (hψ.contMDiffOn ()).comp_contMDiff (contDiff_stripLine r w).contMDiff
      fun θ => (stripLine_mem r w θ).1
  · exact (hψ.mem_boundary_iff hD hch.1 hch.2.2.1.continuousOn (stripLine_mem r w θ).1).2
      (stripLine_mem r w θ).2
  · obtain ⟨τ, hτ, hd, hin⟩ := exists_hasDerivAt_stripLine hr0 w θ
    exact hψ.boundarySpeed_pos hD hch.1 hch.2.2.1 (i := ()) hd hτ
      (Eventually.of_forall (stripLine_mem r w)) hin
  · have hmem := stripLine_mem r w θ
    have him := hψ.mem_range_of_notMem_interior hD hch.2.2.2.2.1 hmem.1 hmem.2 (i := ())
    obtain ⟨m, hm⟩ := him
    rw [← hm, eq_chart ht (m := m) (hm ▸ hψ.toFun_mem hmem.1)]
    rw [hm, hψ.eq_model () _ hmem.1, ← hr]
    exact hyperbolicSmoothing_stripLine hr0 w θ
  · have : y ∈ ⋃ i, ψ i '' hyperbolicDomain := by rwa [hψ.iUnion_image]
    obtain ⟨⟨⟩, z, hz, rfl⟩ := mem_iUnion.1 this
    obtain ⟨w, θ, rfl⟩ := exists_stripLine_eq hr0.ne' hz
      ((hψ.mem_boundary_iff hD hch.1 hch.2.2.1.continuousOn hz).1 hy)
    exact ⟨w, θ, rfl⟩

end HyperbolicData

end SkeinsOnBranes

end
