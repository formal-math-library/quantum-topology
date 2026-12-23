/-
Crossing charts of the Clifford torus of the three-sphere from angle coordinates.
-/
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.Manifold3.PointedCliffordSphere
import Canon.Lemmas.Manifold3.TrefoilDiagram.Defs

/-!
# Crossing charts of the Clifford torus from angle coordinates

Around any point of the Clifford torus of the unit sphere of `ℝ⁴` the two angles, followed by a
homeomorphism of the plane, give a chart onto the unit disc.  If in this chart two sets are the
two axes, it is a crossing chart.

## Main results

* `Manifold3.TrefoilDiagram.exists_isCrossingChart_cliffordAngles`: the crossing chart around
  the point with the angles `θ₁`, `θ₂`.
-/

open Real Metric Set Topology

namespace Manifold3

namespace TrefoilDiagram

/-- Crossing charts are carried along embeddings. -/
private theorem exists_isCrossingChart_image {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] {f : X → M} (hf : IsEmbedding f) {S A B : Set X} {p : X}
    {c : OpenPartialHomeomorph S ℂ} (hc : IsCrossingChart S A B p c) :
    ∃ c' : OpenPartialHomeomorph (f '' S) ℂ,
      IsCrossingChart (f '' S) (f '' A) (f '' B) (f p) c' := by
  refine ⟨(hf.homeomorphImage S).symm.transOpenPartialHomeomorph c, hc.1, ?_, fun z hz => ?_⟩
  · change f (c.symm 0 : X) = f p
    rw [hc.2.1]
  · have h := hc.2.2 z hz
    change (f (c.symm z : X) ∈ f '' A ↔ z.im = 0) ∧ (f (c.symm z : X) ∈ f '' B ↔ z.re = 0)
    rw [hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact h

/-- The complex number with modulus `1 / √2` and argument `a` is `e^{i a} / √2`. -/
private theorem mk_cos_sin_eq (a : ℝ) :
    (⟨1 / √2 * cos a, 1 / √2 * sin a⟩ : ℂ) =
      Complex.exp (a * Complex.I) / ((√2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
    ring
  · rw [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
    ring

/-- The unit sphere of `ℝ⁴` is the unit sphere of `ℂ × ℂ` in the complex coordinates
`u = x 0 + x 1 * I`, `v = x 2 + x 3 * I` turned back by the angles `θ₁` and `θ₂`. -/
private theorem exists_homeomorph_sphere_turned (θ₁ θ₂ : ℝ) :
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (G x : ℂ × ℂ) =
        (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
            (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ),
          Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
            (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_sphere_complexSphere
  -- the rotation of the two complex lines
  let R : ℂ × ℂ ≃ₜ ℂ × ℂ :=
    (Homeomorph.mulLeft₀ (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I))
      (Complex.exp_ne_zero _)).prodCongr
      (Homeomorph.mulLeft₀ (Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _))
  have hR : ∀ p : ℂ × ℂ, R p = (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * p.1,
      Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) * p.2) := fun p => rfl
  have hiff : ∀ p : ℂ × ℂ, p ∈ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ↔
      R p ∈ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := by
    intro p
    show ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ↔ ‖(R p).1‖ ^ 2 + ‖(R p).2‖ ^ 2 = 1
    rw [hR, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul]
  refine ⟨e.trans (R.subtype hiff), fun x => ?_⟩
  show R (e x : ℂ × ℂ) = _
  rw [hR, he]

/-- **A crossing chart from angle coordinates.**  Let `ψ` be a homeomorphism of the plane that
fixes the origin and maps the open unit disc into itself.  If, for `z` in the unit disc, the
point of the Clifford torus with the angles `θ₁ + Re (ψ z)` and `θ₂ + Im (ψ z)` lies in `A`
exactly when `z` is real and in `B` exactly when `z` is imaginary, then the point with the
angles `θ₁`, `θ₂` has a crossing chart for `A` and `B`. -/
theorem exists_isCrossingChart_cliffordAngles
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (θ₁ θ₂ : ℝ) (ψ : ℂ ≃ₜ ℂ)
    (h0 : ψ 0 = 0) (hball : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ ball (0 : ℂ) 1)
    (hA : ∀ z ∈ ball (0 : ℂ) 1,
      cliffordAngles (θ₁ + (ψ z).re) (θ₂ + (ψ z).im) ∈ A ↔ z.im = 0)
    (hB : ∀ z ∈ ball (0 : ℂ) 1,
      cliffordAngles (θ₁ + (ψ z).re) (θ₂ + (ψ z).im) ∈ B ↔ z.re = 0) :
    ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      A B (cliffordAngles θ₁ θ₂) c := by
  obtain ⟨G, hG⟩ := exists_homeomorph_sphere_turned θ₁ θ₂
  -- the points of the torus in the turned complex coordinates
  have key : ∀ w : ℂ, G (cliffordAngles (θ₁ + w.re) (θ₂ + w.im)) =
      HeegaardFloer.cliffordPoint w := by
    intro w
    refine Subtype.ext ?_
    rw [hG]
    have h1 : ∀ θ a : ℝ, Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
        (⟨1 / √2 * cos (θ + a), 1 / √2 * sin (θ + a)⟩ : ℂ) =
        Complex.exp (a * Complex.I) / ((√2 : ℝ) : ℂ) := by
      intro θ a
      rw [mk_cos_sin_eq, ← mul_div_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    exact Prod.ext (h1 θ₁ w.re) (h1 θ₂ w.im)
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  -- the chart in the complex sphere
  have hc : IsCrossingChart
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (G '' A) (G '' B) (HeegaardFloer.cliffordPoint 0) (HeegaardFloer.cliffordChartComp ψ) := by
    refine ⟨HeegaardFloer.cliffordChartComp_target hball, ?_, fun z hz => ⟨?_, ?_⟩⟩
    · rw [HeegaardFloer.cliffordChartComp_symm_apply, h0]
    · rw [HeegaardFloer.cliffordChartComp_symm_apply, ← key, G.injective.mem_set_image]
      exact hA z hz
    · rw [HeegaardFloer.cliffordChartComp_symm_apply, ← key, G.injective.mem_set_image]
      exact hB z hz
  have hc' := exists_isCrossingChart_image G.symm.isEmbedding hc
  -- the sets carried back to the sphere
  have hS : G.symm '' ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
    rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, hG x]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← pow_le_pow_iff_left₀ (norm_nonneg (⟨_, _⟩ : ℂ)) (norm_nonneg _) two_ne_zero, hn, hn]
  have hp : G.symm (HeegaardFloer.cliffordPoint 0) = cliffordAngles θ₁ θ₂ := by
    rw [← key 0, G.symm_apply_apply, Complex.zero_re, Complex.zero_im, add_zero, add_zero]
  have himage : ∀ C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), G.symm '' (G '' C) = C :=
    fun C => by rw [Homeomorph.image_symm, preimage_image_eq _ G.injective]
  rwa [himage, himage, hS, hp] at hc'

end TrefoilDiagram

end Manifold3
