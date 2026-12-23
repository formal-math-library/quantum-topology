/-
The isotopy of the closed half-plane that stretches it away from its boundary, and the arches of
different heights over one segment of the boundary line.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurveExamples

/-!
# Stretching the half-plane away from its boundary

The closed half-plane `EuclideanHalfSpace 2` has the points `(x₀, x₁)` with `0 ≤ x₀`.  The maps
`(x₀, x₁) ↦ (exp (t c) x₀, x₁)` form an isotopy of the half-plane which fixes every boundary
point at all times.  Its time-one map carries the arch `x₀ = h (x₁ - a) (b - x₁)` onto the arch
of height coefficient `exp c * h` over the same segment, so two arches with positive height
coefficients over one segment are smoothly isotopic relative to the boundary.

## Main results

* `Surface.HalfPlaneArcs.stretch`: the stretching isotopy, a diffeomorphism of
  `ℝ × EuclideanHalfSpace 2`.
* `Surface.HalfPlaneArcs.stretch_one_image_arch`: the image of an arch under its time-one map.
* `Surface.HalfPlaneArcs.smoothIsotopicRelBoundary_arch_of_pos`: arches with positive height
  coefficients over one segment are smoothly isotopic relative to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace HalfPlaneArcs

open Skein.SurfaceDiagram

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- The map of `ℝ × EuclideanHalfSpace 2` that at time `t` stretches the half-plane away from its
boundary: the point `(x₀, x₁)` goes to `(exp (t c) x₀, x₁)`.  The points of the boundary do not
move. -/
def stretchMap (c : ℝ) (q : ℝ × EuclideanHalfSpace 2) : ℝ × EuclideanHalfSpace 2 :=
  (q.1, ⟨!₂[Real.exp (q.1 * c) * q.2.1 0, q.2.1 1], by
    simpa using mul_nonneg (Real.exp_pos (q.1 * c)).le q.2.2⟩)

/-- Stretching the half-plane away from its boundary is smooth in time and position together. -/
theorem contMDiff_stretchMap (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (stretchMap c) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2)))) :=
    contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (!₂[Real.exp (r.1 * c) * r.2 0, r.2 1] : EuclideanSpace ℝ (Fin 2))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => Real.exp (r.1 * c) * r.2 0
      fun_prop
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => r.2 1
      fun_prop
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 =>
        (!₂[Real.exp (q.1 * c) * q.2.1 0, q.2.1 1] : EuclideanSpace ℝ (Fin 2))) :=
    h2.contMDiff.comp h1
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (stretchMap c q).2) := by
    refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h3 fun q => ?_).congr
      fun q => ?_
    · exact ⟨(stretchMap c q).2, rfl⟩
    · exact ((𝓡∂ 2).left_inv (stretchMap c q).2).symm
  exact contMDiff_fst.prodMk h4

/-- The first coordinate of the image of a point under the stretching map. -/
theorem stretchMap_snd_val_zero (c t : ℝ) (p : EuclideanHalfSpace 2) :
    (stretchMap c (t, p)).2.1 0 = Real.exp (t * c) * p.1 0 :=
  rfl

/-- The second coordinate of the image of a point under the stretching map. -/
theorem stretchMap_snd_val_one (c t : ℝ) (p : EuclideanHalfSpace 2) :
    (stretchMap c (t, p)).2.1 1 = p.1 1 :=
  rfl

/-- Stretching by `-c` undoes stretching by `c`. -/
theorem stretchMap_neg_stretchMap (c : ℝ) (q : ℝ × EuclideanHalfSpace 2) :
    stretchMap (-c) (stretchMap c q) = q := by
  refine Prod.ext rfl (ext_val ?_ rfl)
  rw [stretchMap_snd_val_zero]
  show Real.exp (q.1 * -c) * (Real.exp (q.1 * c) * q.2.1 0) = q.2.1 0
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- The isotopy of the closed half-plane that stretches it away from its boundary: the
diffeomorphism of `ℝ × EuclideanHalfSpace 2` that at time `t` sends `(x₀, x₁)` to
`(exp (t c) x₀, x₁)`.  It fixes every point of the boundary at all times. -/
def stretch (c : ℝ) :
    (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × EuclideanHalfSpace 2) where
  toFun := stretchMap c
  invFun := stretchMap (-c)
  left_inv q := stretchMap_neg_stretchMap c q
  right_inv q := by simpa using stretchMap_neg_stretchMap (-c) q
  contMDiff_toFun := contMDiff_stretchMap c
  contMDiff_invFun := contMDiff_stretchMap (-c)

/-- The first coordinate of the image of a point under the stretching isotopy. -/
theorem stretch_snd_val_zero (c t : ℝ) (p : EuclideanHalfSpace 2) :
    (stretch c (t, p)).2.1 0 = Real.exp (t * c) * p.1 0 :=
  rfl

/-- The second coordinate of the image of a point under the stretching isotopy. -/
theorem stretch_snd_val_one (c t : ℝ) (p : EuclideanHalfSpace 2) :
    (stretch c (t, p)).2.1 1 = p.1 1 :=
  rfl

/-- The stretching isotopy starts at the identity. -/
theorem stretch_zero (c : ℝ) (p : EuclideanHalfSpace 2) : stretch c (0, p) = (0, p) :=
  Prod.ext rfl (ext_val (by rw [stretch_snd_val_zero]; simp) rfl)

/-- The stretching isotopy fixes every point of the boundary of the half-plane at all times. -/
theorem stretch_apply_of_mem_boundary (c t : ℝ) {p : EuclideanHalfSpace 2}
    (hp : p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : stretch c (t, p) = (t, p) := by
  have h0 : p.1 0 = 0 := (Manifold.mem_boundary_euclideanHalfSpace_iff p).1 hp
  exact Prod.ext rfl (ext_val (by rw [stretch_snd_val_zero, h0, mul_zero]) rfl)

/-- The time-one map of the stretching isotopy, `(x₀, x₁) ↦ (exp c x₀, x₁)`, carries the arch
`x₀ = h (x₁ - a) (b - x₁)` onto the arch `x₀ = exp c h (x₁ - a) (b - x₁)` over the same
segment. -/
theorem stretch_one_image_arch (a b h c : ℝ) :
    (fun p => (stretch c (1, p)).2) '' arch a b h = arch a b (Real.exp c * h) := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp0⟩, rfl⟩
    rw [mem_arch_iff, stretch_snd_val_one, stretch_snd_val_zero, hp0, one_mul]
    exact ⟨hp1, by ring⟩
  · rintro ⟨h1, h0⟩
    refine ⟨⟨!₂[Real.exp (-c) * x.1 0, x.1 1], by
      simpa using mul_nonneg (Real.exp_pos (-c)).le x.2⟩, ⟨h1, ?_⟩, ext_val ?_ rfl⟩
    · show Real.exp (-c) * x.1 0 = h * ((x.1 1 - a) * (b - x.1 1))
      have e : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-c) * x.1 0
          = Real.exp (-c) * (Real.exp c * h * ((x.1 1 - a) * (b - x.1 1))) := by rw [h0]
        _ = Real.exp (-c) * Real.exp c * (h * ((x.1 1 - a) * (b - x.1 1))) := by ring
        _ = h * ((x.1 1 - a) * (b - x.1 1)) := by rw [e, one_mul]
    · rw [stretch_snd_val_zero]
      show Real.exp (1 * c) * (Real.exp (-c) * x.1 0) = x.1 0
      rw [← mul_assoc, ← Real.exp_add]
      simp

/-- Two arches with positive height coefficients over one segment of the boundary line are
smoothly isotopic relative to the boundary: stretching the half-plane away from its boundary
carries one onto the other. -/
theorem smoothIsotopicRelBoundary_arch_of_pos (a b : ℝ) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') :
    SmoothIsotopicRelBoundary (arch a b h) (arch a b h') := by
  refine ⟨stretch (Real.log (h' / h)), fun _ => rfl, stretch_zero _,
    fun t p hp => stretch_apply_of_mem_boundary _ t hp, ?_⟩
  rw [stretch_one_image_arch, Real.exp_log (div_pos hh' hh), div_mul_cancel₀ _ hh.ne']

end HalfPlaneArcs

end Surface
