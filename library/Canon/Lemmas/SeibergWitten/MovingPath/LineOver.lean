/-
Solutions at all times over a part of a closed three-manifold, for moving fields.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Curves
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurl

/-!
# Solutions at all times

Over an open set of a closed three-manifold we look at solutions of the Seiberg-Witten equations on
the product with a line, perturbed by a large multiple of a moving field. They may be moved in the
time.

## Main definition

* `SeibergWitten.MovingPath.IsLineOver`: these solutions.

## Main results

* `SeibergWitten.MovingPath.IsLineOver.comp_add_const`: solutions moved in the time.
* `SeibergWitten.MovingPath.IsLineOver.setIntegral_le`: the energy over a compact set.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- Integrals over a part of the product that is moved in the time. -/
theorem setIntegral_comp_add_const {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (g : ℝ × Y → ℝ) (K : Set Y) (s a b : ℝ) :
    ∫ p in Icc a b ×ˢ K, g (p.1 + s, p.2) ∂(volume.prod ν) =
      ∫ p in Icc (a + s) (b + s) ×ˢ K, g p ∂(volume.prod ν) := by
  have h1 : MeasurePreserving (fun p : ℝ × Y => (p.1 + s, p.2)) (volume.prod ν) (volume.prod ν) :=
    (measurePreserving_add_right volume s).prod (.id ν)
  have h2 : MeasurableEmbedding fun p : ℝ × Y => (p.1 + s, p.2) :=
    ((MeasurableEquiv.addRight s).prodCongr (.refl Y)).measurableEmbedding
  have h3 : (fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' (Icc (a + s) (b + s) ×ˢ K) = Icc a b ×ˢ K := by
    ext p
    simp [mem_prod]
  rw [← h1.setIntegral_preimage_emb h2 g, h3]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem pathDeriv_comp_add_const (f : ℝ → Y → V) (i : Option (Fin 3)) (s : ℝ) :
    pathDeriv e i (fun t => f (t + s)) = fun t => pathDeriv e i f (t + s) := by
  cases i with
  | none => exact funext₂ fun t y => deriv_comp_add_const (fun t => f t y) s t
  | some i => rfl

/-- The size of the derivatives of a path moved in the time. -/
theorem derivSize_comp_add_const (k : ℕ) (f : ℝ → Y → V) (s t : ℝ) (y : Y) :
    derivSize e k (fun t => f (t + s)) t y = derivSize e k f (t + s) y := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [derivSize, pathDeriv_comp_add_const, ih]

/-- Paths of functions moved in the time are smooth. -/
theorem isSmoothFunctionFamily_comp_add_const {f : ℝ → Y → V}
    (hf : IsSmoothFunctionFamily f) (s : ℝ) : IsSmoothFunctionFamily fun t => f (t + s) :=
  ContMDiff.comp hf ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)

/-- The length and the direction of a field moved in the time. -/
theorem IsFieldAt.comp_add_const {D : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y}
    (s : ℝ) (h : IsFieldAt e D l v (t + s) y) :
    IsFieldAt e D (fun t => l (t + s)) (fun t => v (t + s)) t y where
  smooth_length := isSmoothFunctionFamily_comp_add_const h.smooth_length s
  smooth_direction := isSmoothFunctionFamily_comp_add_const h.smooth_direction s
  eventually_dotProduct_self :=
    ((by fun_prop : Continuous fun p : ℝ × Y => (p.1 + s, p.2)).tendsto (t, y)).eventually
      h.eventually_dotProduct_self
  one_le := h.one_le
  derivSize_length_le := (derivSize_comp_add_const 3 l s t y).trans_le h.derivSize_length_le
  derivSize_direction_le := (derivSize_comp_add_const 3 v s t y).trans_le h.derivSize_direction_le

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

private theorem antiSelfDual_comp_add_const (a : ℝ → Y → Fin 3 → ℝ) (s t : ℝ) (y : Y) :
    antiSelfDual he u (fun t => a (t + s)) t y = antiSelfDual he u a (t + s) y :=
  funext fun k => congrArg (· - _) (deriv_comp_add_const (fun t => a t y k) s t)

/-- Solutions moved in the time. -/
theorem IsPathAt.comp_add_const {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (s : ℝ) (h : IsPathAt he u l v r z (t + s) y) :
    IsPathAt he u (fun t => l (t + s)) (fun t => v (t + s)) r (fun t => z (t + s)) t y := by
  have hc := (by fun_prop : Continuous fun p : ℝ × Y => (p.1 + s, p.2)).continuousAt (x := (t, y))
  refine ⟨isSmoothFamily_shift h.smooth s, ?_, ?_⟩
  · filter_upwards [hc.eventually h.deriv_form] with p hp k
    exact (deriv_comp_add_const (fun t => (z t).1 p.2 k) s p.1).trans (hp k)
  · filter_upwards [hc.eventually h.deriv_spinor] with p hp
    exact (deriv_comp_add_const (fun t => (z t).2 p.2) s p.1).trans hp

/-- Bounds for a solution moved in the time. -/
theorem IsBoundedAt.of_comp_add_const {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {κ r : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {t s : ℝ} {y : Y} (h : IsBoundedAt he u (fun t => l (t + s))
      (fun t => v (t + s)) κ r (fun t => z (t + s)) t y) (hz : IsPathAt he u l v r z (t + s) y) :
    IsBoundedAt he u l v κ r z (t + s) y where
  toIsPathAt := hz
  defect_nonneg := h.defect_nonneg
  norm_sq_betaField_le := h.norm_sq_betaField_le
  gradientNorm_sq_le := by
    rw [← gradientNorm_comp_add_const]
    exact h.gradientNorm_sq_le
  gradientNorm_sq_betaField_le := by
    rw [← gradientNorm_comp_add_const]
    exact h.gradientNorm_sq_betaField_le
  excess_le := by
    have h1 := h.excess_le
    rw [excess, smoothNorm, antiSelfDual_comp_add_const fun t => (z t).1] at h1
    exact h1

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Over the set `O` the smooth path `z` solves the equations at all times. There the field `r l v`
of the perturbation has bounded derivatives and is not small. The energy of the path is at most
`E * r`. -/
structure IsLineOver (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (O : Set Y) (D E : ℝ) (l : ℝ → Y → ℝ)
    (v : ℝ → Y → Fin 3 → ℝ) (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothFamily z
  isFieldAt (t : ℝ) (y : Y) (hy : y ∈ O) : IsFieldAt e D l v t y
  isPathAt (t : ℝ) (y : Y) (hy : y ∈ O) : IsPathAt he u l v r z t y
  integral_le (a b : ℝ) : ∫ t in a..b, ∫ y, (∑ k, deriv (fun s => (z s).1 y k) t ^ 2 +
    r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ E * r

namespace IsLineOver

variable {O : Set Y} {D E r : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
  {z : ℝ → MonopoleFloer.Field Y} (h : IsLineOver he u O D E l v r z)

include h

/-- **Solutions moved in the time.** -/
theorem comp_add_const (s : ℝ) : IsLineOver he u O D E (fun t => l (t + s)) (fun t => v (t + s)) r
    fun t => z (t + s) where
  smooth := isSmoothFamily_shift h.smooth s
  isFieldAt t y hy := (h.isFieldAt (t + s) y hy).comp_add_const s
  isPathAt t y hy := (h.isPathAt (t + s) y hy).comp_add_const s
  integral_le a b := by
    refine le_trans (le_of_eq ?_) (h.integral_le (a + s) (b + s))
    rw [← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
    have h1 (k : Fin 3) : deriv (fun t => (z (t + s)).1 y k) t =
        deriv (fun t => (z t).1 y k) (t + s) := deriv_comp_add_const (fun t => (z t).1 y k) s t
    have h2 : deriv (fun t => (z (t + s)).2 y) t = deriv (fun t => (z t).2 y) (t + s) :=
      deriv_comp_add_const (fun t => (z t).2 y) s t
    simp only [h1, h2]

/-- The same solution with a greater bound of the energy. -/
theorem mono {E' : ℝ} (hE : E ≤ E') (hr : 0 ≤ r) : IsLineOver he u O D E' l v r z :=
  { h with integral_le := fun a b => (h.integral_le a b).trans (mul_le_mul_of_nonneg_right hE hr) }

/-- The energy over a compact set. -/
theorem setIntegral_le [CompactSpace Y] [T2Space Y] (hr : 0 ≤ r) {B : Set (ℝ × Y)}
    (hB : IsCompact B) : ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2
        ∂(volume.prod (frameVolume e)) ≤ E * r ∧
      ∫ p in B, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r := by
  have := isFiniteMeasure_frameVolume he
  have h1 : IsSmoothFunctionFamily fun t => (z t).1 := h.smooth.1
  have h2 : IsSmoothFunctionFamily fun t => (z t).2 := h.smooth.2
  set g : ℝ × Y → ℝ := fun p => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2
  set f : ℝ × Y → ℝ := fun p => g p + r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2
  have hg : Continuous g := continuous_finsetSum _ fun k _ =>
    (isSmoothFunctionFamily_apply h1 k).deriv.continuous.pow 2
  have hf : Continuous f := hg.add (continuous_const.mul (h2.deriv.continuous.norm.pow 2))
  have hg0 (p : ℝ × Y) : 0 ≤ g p := Finset.sum_nonneg fun k _ => sq_nonneg _
  obtain ⟨R, hR⟩ := (hB.image continuous_fst).isBounded.subset_closedBall 0
  have hBR : B ⊆ Icc (-R) R ×ˢ univ := fun p hp =>
    ⟨abs_le.1 (by simpa using hR (mem_image_of_mem _ hp)), trivial⟩
  have hi : IntegrableOn f (Icc (-R) R ×ˢ univ) (volume.prod (frameVolume e)) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have h3 : ∫ p in B, f p ∂(volume.prod (frameVolume e)) ≤ E * r := by
    refine (setIntegral_mono_set hi (.of_forall fun p => add_nonneg (hg0 p) (by positivity))
      (Filter.Eventually.of_forall hBR)).trans ?_
    rw [setIntegral_prod _ hi, integral_Icc_eq_integral_Ioc]
    simp only [Measure.restrict_univ]
    rcases le_total (-R) R with hR' | hR'
    · rw [← intervalIntegral.integral_of_le hR']
      exact h.integral_le _ _
    · rw [Ioc_eq_empty_of_le hR', setIntegral_empty]
      simpa using h.integral_le 0 0
  exact ⟨(setIntegral_mono (hg.continuousOn.integrableOn_compact hB)
    (hf.continuousOn.integrableOn_compact hB) fun p => le_add_of_nonneg_right
      (by positivity)).trans h3, h3⟩

end IsLineOver

end SeibergWitten.MovingPath
