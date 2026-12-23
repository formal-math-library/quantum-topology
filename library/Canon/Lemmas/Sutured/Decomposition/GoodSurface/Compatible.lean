/-
The boundary condition and the positive normals read in a window.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Reading

/-!
# Boundary condition and normals in coordinates

In a window the boundary condition of a field says that its depth is negative above the annulus,
positive below it and that it is a positive multiple of a unit horizontal vector, at the angle `θ`
from the vertical, on the annulus.  Next to the boundary the surface is a graph `v = c + G u`, and
an explicit positive normal is never opposite to any field with the boundary condition, nor to any
of the rotations of the model field which carry the angle `θ` to zero.

## Main definitions

* `Sutured.GoodSurface.NonOpposite`: two vectors which do not point in opposite directions.
* `Sutured.GoodSurface.Window.IsAngle W θ`: `θ` is the angle of the annulus in the window.
* `Sutured.GoodSurface.modelField`, `Sutured.GoodSurface.graphNormal`: the model field and normal.
* `Sutured.GoodSurface.Window.Graph W S₁ G`: near the boundary `S₁` is the graph of `G`.

## Main results

* `Sutured.GoodSurface.nonOpposite_of_boundary`
* `Sutured.GoodSurface.nonOpposite_modelField`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

/-- The vectors `a` and `b` do not point in opposite directions, and neither is zero. -/
def NonOpposite (a b : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖a‖ • b + ‖b‖ • a ≠ 0

/-- For nonzero vectors this says that the first is no negative multiple of the second. -/
theorem nonOpposite_iff {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) (hb : b ≠ 0) :
    NonOpposite a b ↔ ¬ SuturedManifold.IsPositiveMultiple a (-b) := by
  refine not_congr ⟨fun h => ⟨‖a‖ / ‖b‖, by positivity, ?_⟩, fun ⟨c, hc, h⟩ => ?_⟩
  · have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
    have h' : ‖b‖ • a = -(‖a‖ • b) := eq_neg_of_add_eq_zero_right h
    rw [div_eq_inv_mul, mul_smul, smul_neg, ← h', inv_smul_smul₀ hb']
  · subst h
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hc]
    module

/-- A vector which crosses a covector positively is not opposite to one that does so weakly. -/
theorem nonOpposite_of_pos {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0)
    {L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hLb : 0 < L b) (hLa : 0 ≤ L a) : NonOpposite a b := by
  intro h
  have h' := congrArg L h
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at h'
  nlinarith [mul_pos (norm_pos_iff.2 ha) hLb, mul_nonneg (norm_nonneg b) hLa]

/-- In opposite directions the coordinates have opposite signs. -/
theorem sign_of_not_nonOpposite {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ¬ NonOpposite a b) : ∃ c : ℝ, 0 < c ∧ ∀ i, a i = -(c * b i) := by
  obtain ⟨c, hc, he⟩ := not_not.1 (mt (nonOpposite_iff ha hb).2 h)
  exact ⟨c, hc, fun i => by rw [he]; simp⟩

/-- The depth of the model field at the height `v`: negative above the annulus, positive below. -/
def modelDepth (v : ℝ) : ℝ :=
  max (-1 - v) 0 - max (v - 1) 0

theorem modelDepth_of_abs_le {v : ℝ} (h : |v| ≤ 1) : modelDepth v = 0 := by
  rw [abs_le] at h
  rw [modelDepth, max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

theorem modelDepth_neg {v : ℝ} (h : 1 < v) : modelDepth v < 0 := by
  rw [modelDepth, max_eq_right (by linarith), max_eq_left (by linarith)]
  linarith

theorem modelDepth_pos {v : ℝ} (h : v < -1) : 0 < modelDepth v := by
  rw [modelDepth, max_eq_left (by linarith), max_eq_right (by linarith)]
  linarith

/-- The model field at the height `v`, turned by the angle `φ` from the vertical. -/
def modelField (φ v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[modelDepth v, Real.sin φ, Real.cos φ]

theorem modelField_ne_zero (φ v : ℝ) : modelField φ v ≠ 0 := fun h => by
  have h1 : Real.sin φ = 0 := by
    simpa [modelField] using congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 1) h
  have h2 : Real.cos φ = 0 := by
    simpa [modelField] using congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) h
  simpa [h1, h2] using Real.sin_sq_add_cos_sq φ

theorem continuous_modelField : Continuous fun p : ℝ × ℝ => modelField p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp [modelDepth] <;> fun_prop)

/-- The normal of the graph of `G` at position `u` and height `v`. -/
def graphNormal (G : ℝ → ℝ) (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[max 0 (1 - v ^ 2), -deriv G u, (v ^ 2 - 1) ^ 2]

theorem continuous_graphNormal {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    Continuous fun p : ℝ × ℝ => graphNormal G p.1 p.2 := by
  have hd : Continuous (deriv G) := hG.continuous_deriv (by simp)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The boundary condition of a vector at height `v`, the annulus having the angle `φ` there. -/
def IsModelBoundary (φ v : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (1 < v → a 0 < 0) ∧ (v < -1 → 0 < a 0) ∧ (|v| ≤ 1 → ∃ c : ℝ, 0 < c ∧ a = c • modelField φ v)

theorem isModelBoundary_modelField (φ v : ℝ) : IsModelBoundary φ v (modelField φ v) :=
  ⟨fun h => by simpa [modelField] using modelDepth_neg h,
    fun h => by simpa [modelField] using modelDepth_pos h,
    fun _ => ⟨1, one_pos, (one_smul _ _).symm⟩⟩

theorem IsModelBoundary.ne_zero {φ v : ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (h : IsModelBoundary φ v a) : a ≠ 0 := by
  rintro rfl
  rcases lt_or_ge 1 v with hv | hv
  · exact lt_irrefl (0 : ℝ) (h.1 hv)
  rcases lt_or_ge v (-1) with hv' | hv'
  · exact lt_irrefl (0 : ℝ) (h.2.1 hv')
  obtain ⟨c, hc, he⟩ := h.2.2 (abs_le.2 ⟨hv', hv⟩)
  exact modelField_ne_zero φ v ((smul_eq_zero.1 he.symm).resolve_left hc.ne')

theorem IsModelBoundary.segment {φ v : ℝ} {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : IsModelBoundary φ v a) (hb : IsModelBoundary φ v b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsModelBoundary φ v ((1 - t) • a + t • b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact convex_Iio (0 : ℝ) (ha.1 h) (hb.1 h) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · exact convex_Ioi (0 : ℝ) (ha.2.1 h) (hb.2.1 h) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · obtain ⟨c, hc, rfl⟩ := ha.2.2 h
    obtain ⟨d, hd, rfl⟩ := hb.2.2 h
    exact ⟨(1 - t) * c + t * d,
      convex_Ioi (0 : ℝ) hc hd (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), by module⟩

/-- The conditions on a positive normal at the position `u` and height `v` of the boundary. -/
def IsModelNormal (G : ℝ → ℝ) (u v : ℝ) (b : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < b 2 - deriv G u * b 1 ∧ (1 < |v| → b 0 = 0) ∧ (|v| ≤ 1 → 0 ≤ b 0) ∧
    (|v| = 1 → b 0 = 0 ∧ b 2 = 0)

theorem isModelNormal_graphNormal {G : ℝ → ℝ} {u v : ℝ} (hG : |v| = 1 → deriv G u ≠ 0) :
    IsModelNormal G u v (graphNormal G u v) := by
  refine ⟨?_, fun h => ?_, fun _ => by simp [graphNormal], fun h => ?_⟩
  · by_cases h : |v| = 1
    · have := hG h
      simp [graphNormal]
      nlinarith [sq_pos_of_ne_zero this, sq_nonneg (v ^ 2 - 1)]
    · have : v ^ 2 - 1 ≠ 0 := fun h0 => h (by
        rw [← Real.sqrt_sq_eq_abs, show v ^ 2 = 1 by linarith, Real.sqrt_one])
      simp [graphNormal]
      nlinarith [sq_pos_of_ne_zero this, sq_nonneg (deriv G u)]
  · simp [graphNormal]
    nlinarith [sq_abs v]
  · have hv : v ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    simp [graphNormal, hv]

theorem IsModelNormal.segment {G : ℝ → ℝ} {u v : ℝ} {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : IsModelNormal G u v a) (hb : IsModelNormal G u v b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsModelNormal G u v ((1 - t) • a + t • b) := by
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := convex_Ioi (0 : ℝ) ha.1 hb.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [mem_Ioi, smul_eq_mul] at this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp [ha.2.1 h, hb.2.1 h]
  · have h1 := ha.2.2.1 h
    have h2 := hb.2.2.1 h
    have := ht.1
    have := sub_nonneg.2 ht.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  · simp [(ha.2.2.2 h).1, (hb.2.2.2 h).1, (ha.2.2.2 h).2, (hb.2.2.2 h).2]

theorem IsModelNormal.ne_zero {G : ℝ → ℝ} {u v : ℝ} {b : EuclideanSpace ℝ (Fin 3)}
    (h : IsModelNormal G u v b) : b ≠ 0 := by
  rintro rfl
  simpa using h.1

/-- A field with the boundary condition is not opposite to a segment from a positive normal to
which it is not opposite to the model normal. -/
theorem nonOpposite_of_boundary {G : ℝ → ℝ} {φ u v : ℝ} {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : IsModelBoundary φ v a) (hφ : |v| = 1 → 0 < Real.cos φ)
    (hb : IsModelNormal G u v b) (hG : |v| = 1 → deriv G u ≠ 0) (hab : NonOpposite a b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : NonOpposite a ((1 - t) • b + t • graphNormal G u v) := by
  have hm := hb.segment (isModelNormal_graphNormal hG) ht
  by_contra h
  obtain ⟨c, hc, he⟩ := sign_of_not_nonOpposite ha.ne_zero hm.ne_zero h
  rcases lt_trichotomy |v| 1 with hv | hv | hv
  · rcases ht.1.eq_or_lt with rfl | ht0
    · simp at h
      exact h hab
    obtain ⟨d, hd, rfl⟩ := ha.2.2 hv.le
    have h0 := he 0
    have hv2 : v ^ 2 < 1 := by nlinarith [sq_abs v, abs_nonneg v]
    simp [modelField, modelDepth_of_abs_le hv.le, graphNormal, max_eq_right
      (by linarith : (0 : ℝ) ≤ 1 - v ^ 2)] at h0
    rcases h0 with h0 | h0
    · exact hc.ne' h0
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (hb.2.2.1 hv.le),
        mul_pos ht0 (by linarith : (0 : ℝ) < 1 - v ^ 2)]
  · obtain ⟨d, hd, rfl⟩ := ha.2.2 hv.le
    have h2 := he 2
    rw [(hm.2.2.2 hv).2] at h2
    simp [modelField] at h2
    rcases h2 with h2 | h2
    · exact hd.ne' h2
    · exact (hφ hv).ne' h2
  · have h0 := he 0
    rw [hm.2.1 hv, mul_zero, neg_zero] at h0
    rcases lt_abs.1 hv with h' | h'
    · exact (ha.1 h').ne h0
    · exact (ha.2.1 (by linarith)).ne' h0

/-- A field with the boundary condition is not opposite to the model normal. -/
theorem nonOpposite_graphNormal {G : ℝ → ℝ} {φ u v : ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (ha : IsModelBoundary φ v a) (hφ : |v| = 1 → 0 < Real.cos φ) (hG : |v| = 1 → deriv G u ≠ 0) :
    NonOpposite a (graphNormal G u v) := by
  have hm := isModelNormal_graphNormal hG
  by_contra h
  obtain ⟨c, hc, he⟩ := sign_of_not_nonOpposite ha.ne_zero hm.ne_zero h
  rcases lt_trichotomy |v| 1 with hv | hv | hv
  · obtain ⟨d, hd, rfl⟩ := ha.2.2 hv.le
    have h0 := he 0
    have hv2 : v ^ 2 < 1 := by nlinarith [sq_abs v, abs_nonneg v]
    simp [modelField, modelDepth_of_abs_le hv.le, graphNormal, max_eq_right
      (by linarith : (0 : ℝ) ≤ 1 - v ^ 2)] at h0
    rcases h0 with h0 | h0 <;> linarith
  · obtain ⟨d, hd, rfl⟩ := ha.2.2 hv.le
    have h2 := he 2
    rw [(hm.2.2.2 hv).2] at h2
    simp [modelField] at h2
    rcases h2 with h2 | h2
    · exact hd.ne' h2
    · exact (hφ hv).ne' h2
  · have h0 := he 0
    rw [hm.2.1 hv, mul_zero, neg_zero] at h0
    rcases lt_abs.1 hv with h' | h'
    · exact (ha.1 h').ne h0
    · exact (ha.2.1 (by linarith)).ne' h0

/-- No rotation of the model field is opposite to the model normal. -/
theorem nonOpposite_modelField {G : ℝ → ℝ} {φ u v : ℝ} (hφ : |v| = 1 → 0 < Real.cos φ)
    (hG : |v| = 1 → deriv G u ≠ 0) : NonOpposite (modelField φ v) (graphNormal G u v) := by
  have hm := isModelNormal_graphNormal hG
  by_contra h
  obtain ⟨c, hc, he⟩ := sign_of_not_nonOpposite (modelField_ne_zero φ v) hm.ne_zero h
  rcases lt_trichotomy |v| 1 with hv | hv | hv
  · have h0 := he 0
    have hv2 : v ^ 2 < 1 := by nlinarith [sq_abs v, abs_nonneg v]
    simp [modelField, modelDepth_of_abs_le hv.le, graphNormal, max_eq_right
      (by linarith : (0 : ℝ) ≤ 1 - v ^ 2)] at h0
    rcases h0 with h0 | h0 <;> linarith
  · have h2 := he 2
    rw [(hm.2.2.2 hv).2] at h2
    simp [modelField] at h2
    exact (hφ hv).ne' h2
  · have h0 := he 0
    rw [hm.2.1 hv, mul_zero, neg_zero] at h0
    simp [modelField] at h0
    rcases lt_abs.1 hv with h' | h'
    · exact (modelDepth_neg h').ne h0
    · exact (modelDepth_pos (by linarith)).ne' h0

namespace Window

variable (W : Window S)

/-- `θ` is the angle from the vertical, within a right angle off the open annulus, of the velocity
across the annulus. -/
structure IsAngle (θ : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (uncurry θ)
  abs_lt : ∀ u v, 1 ≤ |v| → |θ u v| < Real.pi / 2
  velocity : ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → ∀ x,
    W.chart x = γ.collar i (z, t) → ∃ c : ℝ, 0 < c ∧ W.read (W.chart x)
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3))) = c • modelField (θ (x.1 1) (x.1 2)) (x.1 2)

theorem IsAngle.cos_pos {θ : ℝ → ℝ → ℝ} (hθ : W.IsAngle θ) (u : ℝ) {v : ℝ} (hv : 1 ≤ |v|) {η : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) : 0 < Real.cos (η * θ u v) := by
  have h := hθ.abs_lt u v hv
  have h' : |η * θ u v| ≤ |θ u v| := by
    rw [abs_mul, abs_of_nonneg hη.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hη.2
  exact Real.cos_pos_of_mem_Ioo (_root_.abs_lt.1 (lt_of_le_of_lt h' h))

/-- The boundary condition in coordinates. -/
theorem isBoundaryVector_write_iff {θ : ℝ → ℝ → ℝ} (hθ : W.IsAngle θ) {x : EuclideanHalfSpace 3}
    (a : EuclideanSpace ℝ (Fin 3)) :
    γ.IsBoundaryVector (W.chart x) (W.write (W.chart x) a) ↔
      (x.1 0 = 0 → IsModelBoundary (θ (x.1 1) (x.1 2)) (x.1 2) a) := by
  have hneg : ∀ b, -W.write (W.chart x) b = W.write (W.chart x) (-b) := fun b =>
    (map_neg (W.frame _) b).symm
  constructor
  · intro h hx
    refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
    · refine (W.isOutwardPointing_write_iff hx a).1 (h.1 ⟨(W.mem_rPlus_iff x).2 ⟨hx, hv.le⟩, ?_⟩)
      rw [W.mem_annuli_iff]
      exact fun h' => absurd (abs_le.1 h'.2).2 (not_le.2 hv)
    · have h' := h.2.1 ⟨(W.mem_rMinus_iff x).2 ⟨hx, hv.le⟩, by
        rw [W.mem_annuli_iff]
        exact fun h' => absurd (abs_le.1 h'.2).1 (not_le.2 hv)⟩
      rw [hneg, W.isOutwardPointing_write_iff hx] at h'
      simpa using h'
    · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 ((W.mem_annuli_iff x).2 ⟨hx, hv⟩)
      obtain ⟨c, hc, hc'⟩ := h.2.2 i z t ht he
      obtain ⟨d, hd, hd'⟩ := hθ.velocity i z t ht x he.symm
      refine ⟨c * d, mul_pos hc hd, ?_⟩
      let w : EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)
      have h1 : W.frame (W.coords (W.chart x)) a = c • w := hc'
      have h2 : (W.frame (W.coords (W.chart x))).symm w =
          d • modelField (θ (x.1 1) (x.1 2)) (x.1 2) := hd'
      rw [← (W.frame (W.coords (W.chart x))).symm_apply_apply a, h1,
        ContinuousLinearEquiv.map_smul, h2, smul_smul]
  · intro h
    refine ⟨fun hp => ?_, fun hm => ?_, fun i z t ht he => ?_⟩
    · obtain ⟨hx, hv⟩ := (W.mem_rPlus_iff x).1 hp.1
      refine (W.isOutwardPointing_write_iff hx a).2 ((h hx).1 (lt_of_le_of_ne hv fun h1 => hp.2 ?_))
      exact (W.mem_annuli_iff x).2 ⟨hx, by rw [← h1]; simp⟩
    · obtain ⟨hx, hv⟩ := (W.mem_rMinus_iff x).1 hm.1
      rw [hneg, W.isOutwardPointing_write_iff hx]
      have := (h hx).2.1 (lt_of_le_of_ne hv fun h1 => hm.2
        ((W.mem_annuli_iff x).2 ⟨hx, by rw [h1]; simp⟩))
      simpa using this
    · have hA : W.chart x ∈ γ.annuli := mem_iUnion.2 ⟨i, (z, t), ht, he⟩
      obtain ⟨hx, hv⟩ := (W.mem_annuli_iff x).1 hA
      obtain ⟨c, hc, rfl⟩ := (h hx).2.2 hv
      obtain ⟨d, hd, hd'⟩ := hθ.velocity i z t ht x he.symm
      refine ⟨c / d, div_pos hc hd, ?_⟩
      let w : EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)
      have h2 : (W.frame (W.coords (W.chart x))).symm w =
          d • modelField (θ (x.1 1) (x.1 2)) (x.1 2) := hd'
      have h3 : w =
          W.frame (W.coords (W.chart x)) (d • modelField (θ (x.1 1) (x.1 2)) (x.1 2)) := by
        rw [← h2, ContinuousLinearEquiv.apply_symm_apply]
      show W.frame (W.coords (W.chart x)) (c • modelField (θ (x.1 1) (x.1 2)) (x.1 2)) = (c / d) • w
      rw [h3, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul, smul_smul,
        div_mul_cancel₀ _ hd.ne']

/-- Next to the boundary the surface `S₁` is the graph of `G` over the levels. -/
structure Graph (S₁ : DecomposingSurface γ) (G : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  eq_zero : ∀ u, 1 ≤ |u| → G u = 0
  deriv_ne_zero : ∀ c ∈ W.levels, ∀ u, |c + G u| = 1 → deriv G u ≠ 0
  carrier_iff : ∀ x, |3 * x.1 0| ≤ 1 → (W.chart x ∈ S₁.carrier ↔ x.1 2 - G (x.1 1) ∈ W.levels)
  positive_iff : ∀ (p : S₁.Surface) x, |3 * x.1 0| ≤ 1 → W.chart x = S₁.tube (p, 0) → ∀ a,
    (∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₁.tube (p, 0) b : EuclideanSpace ℝ (Fin 3)) =
          W.write (W.chart x) a) ↔
      0 < a 2 - deriv G (x.1 1) * a 1

theorem Graph.edge_deriv_ne_zero {S₁ : DecomposingSurface γ} {G : ℝ → ℝ} (h : W.Graph S₁ G)
    {x : EuclideanHalfSpace 3} (hr : |3 * x.1 0| ≤ 1) (hx : W.chart x ∈ S₁.carrier) :
    |x.1 2| = 1 → deriv G (x.1 1) ≠ 0 := fun hv =>
  h.deriv_ne_zero _ ((h.carrier_iff x hr).1 hx) _ (by rwa [sub_add_cancel])

end Window

end Sutured.GoodSurface
