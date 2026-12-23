/-
Integrals of products of velocities of paths of pairs with test fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderChange

/-!
# Velocities of nearby paths

The velocity of a path of pairs has a product with the field of a test function. Its integral
changes little if the path moves little, up to gauge transformations that change slowly, because one
can integrate by parts.

## Main result

* `SeibergWitten.VortexSurface.exists_integral_inner_borderField_le`: integrals for nearby paths.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he in
/-- Products of a test field with derivatives of small functions have small integrals. -/
private theorem exists_abs_integral_mul_pathDeriv_le {f : ℝ → Y → ℝ} (hf : IsTestField univ f)
    (k : Fin 4) : ∃ C, 0 ≤ C ∧ ∀ (h : ℝ → Y → ℝ) (ε : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => h p.1 p.2) →
      (∀ t y, |h t y| ≤ ε) → |∫ p : ℝ × Y, f p.1 p.2 * pathDeriv e h p.1 p.2 (unit k)
        ∂(volume.prod (frameVolume e))| ≤ C * ε := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_pathDeriv_le he
  have hd := hf.pathDeriv he (unit k)
  refine ⟨C * ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)) +
    ∫ p : ℝ × Y, |VortexSurface.pathDeriv e f p.1 p.2 (unit k)| ∂(volume.prod (frameVolume e)),
    add_nonneg (mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _), fun h ε hh hε => ?_⟩
  have h2 : IsTestField univ fun t y => f t y * h t y :=
    hf.bilin (ContinuousLinearMap.mul ℝ ℝ) hh
  have h3 : IsTestField univ fun t y => VortexSurface.pathDeriv e f t y (unit k) * h t y :=
    hd.bilin (ContinuousLinearMap.mul ℝ ℝ) hh
  have h4 (p : ℝ × Y) : f p.1 p.2 * VortexSurface.pathDeriv e h p.1 p.2 (unit k) =
      VortexSurface.pathDeriv e (fun t y => f t y * h t y) p.1 p.2 (unit k) -
        VortexSurface.pathDeriv e f p.1 p.2 (unit k) * h p.1 p.2 :=
    eq_sub_of_add_eq' (pathDeriv_bilin (ContinuousLinearMap.mul ℝ ℝ)
      (hf.1.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)) _).symm
  simp only [h4]
  rw [integral_sub ((h2.pathDeriv he _).integrable he) (h3.integrable he), add_mul]
  refine (abs_sub _ _).trans (add_le_add ((h1 _ k h2).trans ?_) ?_)
  · rw [mul_assoc, ← integral_mul_const]
    refine mul_le_mul_of_nonneg_left (integral_mono (h2.integrable he).abs
      ((hf.integrable he).abs.mul_const _) fun p => ?_) hC
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hε _ _) (abs_nonneg _))
  · rw [← integral_mul_const]
    refine abs_integral_le_integral_abs.trans (integral_mono (h3.integrable he).abs
      ((hd.integrable he).abs.mul_const _) fun p => ?_)
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hε _ _) (abs_nonneg _))

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Products of velocities with the field of a test field. -/
private theorem exists_inner_borderField_eq (r : ℝ) {φ₀ h : ℝ → Y → ℍ[ℝ]}
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₀ p.1 p.2)
    (hh : IsTestField univ h) : ∃ f : Fin 3 → ℝ → Y → ℝ, (∀ k, IsTestField univ (f k)) ∧
      ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → ∀ t y,
        ⟪extendedSection (0, timeDeriv 1 z t) y, borderField r φ₀ h t y⟫ =
          ∑ k, f k t y * deriv (fun s => (z s).1 y k) t := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
      (‖φ₀ p.1 p.2‖ ^ 2 - r) / √r :=
    (((contDiff_norm_sq ℝ).contMDiff.comp hφ₀).sub contMDiff_const).div_const _
  let B (k : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ ∘L
    ((1 / 2 : ℝ) • innerSL ℝ (imQ (Pi.single k 1)))
  refine ⟨fun k t y => B k (h t y) ((‖φ₀ t y‖ ^ 2 - r) / √r), fun k => hh.bilin (B k) hm,
    fun z hz t y => ?_⟩
  have h1 : HasDerivAt (fun s => (z s).1 y) (iteratedDeriv 1 (fun s => (z s).1 y) t) t := by
    rw [iteratedDeriv_one]
    exact (IsSmoothFunctionFamily.differentiableAt (u := fun s => (z s).1) hz.1 y t).hasDerivAt
  have h2 (k : Fin 3) := (hasDerivAt_pi.1 h1 k).deriv
  simp only [h2]
  set a := iteratedDeriv 1 (fun s => (z s).1 y) t with ha
  rw [extendedSection_apply, borderField, WithLp.prod_inner_apply]
  have h3 : ((timeDeriv 1 z t).1 y) = a := rfl
  simp only [B, h3, inner_zero_right, add_zero, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.mul_apply', innerSL_apply_apply,
    Quaternion.inner_def, Fin.sum_univ_three]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

include he in
/-- **Nearby paths of pairs** have almost the same product with the field of a test function. -/
theorem exists_integral_inner_borderField_le (r : ℝ) {φ₀ h : ℝ → Y → ℍ[ℝ]}
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₀ p.1 p.2)
    (hh : IsTestField univ h) : ∃ C, 0 ≤ C ∧ ∀ (z z' : ℝ → MonopoleFloer.Field Y)
      (b : Fin 3 → ℝ → Y → ℝ) (γ : ℝ → Y → ℝ) (ε : ℝ), IsSmoothFamily z → IsSmoothFamily z' →
      (∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => b k p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => γ p.1 p.2) →
      (∀ t y k, (z' t).1 y k = (z t).1 y k + b k t y - 2 * frameDeriv e k (γ t) y) →
      (∀ t y, (∀ k, |b k t y| ≤ ε) ∧ |deriv (fun s => γ s y) t| ≤ ε) →
      ∫ p : ℝ × Y, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2, borderField r φ₀ h p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) ≤
        ∫ p : ℝ × Y, ⟪extendedSection (0, timeDeriv 1 z' p.1) p.2, borderField r φ₀ h p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) + C * ε := by
  obtain ⟨f, hf, h1⟩ := exists_inner_borderField_eq r hφ₀ hh
  choose C hC h2 using fun k => exists_abs_integral_mul_pathDeriv_le he (hf k) 0
  choose C' hC' h3 using fun k => exists_abs_integral_mul_pathDeriv_le he (hf k) k.succ
  refine ⟨∑ k, (C k + 2 * C' k), Finset.sum_nonneg fun k _ => by linarith [hC k, hC' k],
    fun z z' b γ ε hz hz' hb hγ hzz hε => ?_⟩
  have hd := IsSmoothFunctionFamily.deriv hγ
  have hzk {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (k : Fin 3) :
      IsSmoothFunctionFamily fun s y => (z s).1 y k := contMDiff_pi_space.1 hz.1 k
  have h4 (k : Fin 3) (t : ℝ) (y : Y) : deriv (fun s => (z' s).1 y k) t =
      deriv (fun s => (z s).1 y k) t + VortexSurface.pathDeriv e (b k) t y (unit 0) -
        2 * VortexSurface.pathDeriv e (fun s y => deriv (fun s => γ s y) s) t y (unit k.succ) := by
    have h5 := ((hzk hz k).differentiableAt y t).hasDerivAt
    have h6 : HasDerivAt (fun s => b k s y) (deriv (fun s => b k s y) t) t :=
      (IsSmoothFunctionFamily.differentiableAt (hb k) y t).hasDerivAt
    have h7 := (IsSmoothFunctionFamily.differentiableAt
      (IsSmoothFunctionFamily.frameDeriv he hγ k) y t).hasDerivAt
    rw [pathDeriv_unit_zero, pathDeriv_unit_succ, ← deriv_frameDeriv hγ k t y,
      ← ((h5.add h6).sub (h7.const_mul 2)).deriv]
    exact congrArg (deriv · t) (funext fun s => hzz s y k)
  have i0 {g : ℝ → Y → ℝ} (k : Fin 3) (hg : IsSmoothFunctionFamily g) :
      Integrable (fun p : ℝ × Y => f k p.1 p.2 * g p.1 p.2) (volume.prod (frameVolume e)) :=
    ((hf k).bilin (ContinuousLinearMap.mul ℝ ℝ) hg).integrable he
  have i1 (k : Fin 3) := i0 k (hzk hz k).deriv
  have i2 (k : Fin 3) := i0 (g := fun t y => VortexSurface.pathDeriv e (b k) t y (unit 0)) k
    (contMDiff_pathDeriv he (hb k) _)
  have i3 (k : Fin 3) := i0 (g := fun t y => VortexSurface.pathDeriv e (fun s y =>
    deriv (fun s => γ s y) s) t y (unit k.succ)) k
      (contMDiff_pathDeriv he (f := fun t y => deriv (fun s => γ s y) t) hd _)
  have i4 (k : Fin 3) : Integrable (fun p : ℝ × Y => f k p.1 p.2 * deriv (fun s => (z s).1 p.2 k)
      p.1 + f k p.1 p.2 * VortexSurface.pathDeriv e (b k) p.1 p.2 (unit 0) -
        2 * (f k p.1 p.2 * VortexSurface.pathDeriv e (fun s y => deriv (fun s => γ s y) s) p.1 p.2
          (unit k.succ))) (volume.prod (frameVolume e)) :=
    ((i1 k).add (i2 k)).sub ((i3 k).const_mul 2)
  have h5 (k : Fin 3) (p : ℝ × Y) : f k p.1 p.2 * deriv (fun s => (z' s).1 p.2 k) p.1 =
      f k p.1 p.2 * deriv (fun s => (z s).1 p.2 k) p.1 +
        f k p.1 p.2 * VortexSurface.pathDeriv e (b k) p.1 p.2 (unit 0) -
          2 * (f k p.1 p.2 * VortexSurface.pathDeriv e (fun s y => deriv (fun s => γ s y) s) p.1 p.2
            (unit k.succ)) := by
    rw [h4]
    ring
  simp only [h1 z hz, h1 z' hz', h5]
  rw [integral_finsetSum _ fun k _ => i1 k,
    integral_finsetSum _ fun k _ => i4 k, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h6 := integral_sub ((i1 k).add (i2 k)) ((i3 k).const_mul 2)
  have h7 := integral_add (i1 k) (i2 k)
  simp only [Pi.add_apply] at h6
  rw [h6, h7, integral_const_mul]
  have h8 := (abs_le.1 (h2 k (b k) ε (hb k) fun t y => (hε t y).1 k)).1
  have h9 := (abs_le.1 (h3 k (fun t y => deriv (fun s => γ s y) t) ε hd fun t y => (hε t y).2)).2
  linarith

end SeibergWitten.VortexSurface
