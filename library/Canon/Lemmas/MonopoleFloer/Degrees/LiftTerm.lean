/-
The terms of points near hills.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.RadialTerm
import Canon.Lemmas.MonopoleFloer.Degrees.ReducibleTerm
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies

/-!
# The terms near hills

A hill changes the terms of the points off the boundary in the direction of the spinor only.  The
further small perturbation does not change the terms of the critical points near the hill.

## Main results

* `MonopoleFloer.IsPointTerm.add_hill`: the terms with a hill.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.isPointTerm`: the terms of critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {c : BlownUp Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

/-- **A hill** changes the term of a point off the boundary in the direction of its spinor. -/
theorem IsPointTerm.add_hill (hB : IsPointTerm hn q c B)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K) {δ : ℝ} (hδ : 0 < δ)
    (hc : IsConfiguration e c) (hr : c.radius ≠ 0) {φ : FrameFields he SpinorPair}
    (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) {s : ℝ} (hs : s = c.radius ^ 2 / δ ^ 2) :
    IsPointTerm hn (q + radialTerm e fun x => k (x / δ ^ 2)) c
      (lineTerm B φ (k s + 2 * s * deriv k s)) := by
  set κ : ℝ → ℝ := fun x => k (x / δ ^ 2) with hκ
  have hκ' : ContDiff ℝ ∞ κ := hk.contDiff.comp (contDiff_id.div_const _)
  have hx := isSmoothField_blowDown hc.1
  have hR : ∀ x, δ ^ 2 ≤ x → κ x = 0 := fun x hx =>
    hk.eq_zero _ ((one_le_div (pow_pos hδ 2)).2 hx)
  have hp := isTame_radialTerm (he := he) hu hu0 hκ' hR
  have h3 : ∫ y, ‖c.blowDown.2 y‖ ^ 2 ∂frameVolume e = c.radius ^ 2 := by
    rw [← sqrt_integral_blowDown hc, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have h4 : deriv κ (c.radius ^ 2) = deriv k s / δ ^ 2 := by
    have h := (hk.contDiff.differentiable (by simp) s).hasDerivAt
    rw [← mul_one_div]
    exact (HasDerivAt.comp (h₂ := k) (c.radius ^ 2) (hs ▸ h)
      ((hasDerivAt_id _).div_const _)).deriv.trans (by rw [hs])
  convert hB.add hu hu0 hq (k := k s) (m := 2 * deriv κ (c.radius ^ 2)) hp.smooth
    (isTame_add hu hu0 hq hp).smooth hc hr ?_ (fun h hh => ?_) hφ using 2
  · rw [h4, hs]
    ring
  · rw [radialTerm_blowDown _ hc, hs]
  · rw [fieldDerivative_radialTerm_one he hκ' hx hh, radialDerivative, h3, hs, mul_left_comm,
      mul_assoc]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {C K : ℝ}
  (hk : IsHillProfile k C K) (P : D.Push p σ k)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}

/-- The perturbations near hills as sums. -/
theorem hill_add_eq (n : ℕ) : P.hill n + P.family.map (P.small n) =
    D.perturbation + P.family.map (P.small n) +
      radialTerm D.frame fun x => k (x / P.radius n ^ 2) := by
  rw [add_right_comm, ← P.isPush.eq_add]

include hk

/-- **The terms near hills.** -/
theorem isPointTerm {n : ℕ} {c : BlownUp D.Slice}
    (hc : IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) c) (hr : c.radius ≠ 0)
    {B : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hB : IsPointTerm hn D.perturbation c B) {φ : FrameFields D.isLocalFrameOn SpinorPair}
    (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) {s : ℝ} (hs : s = c.radius ^ 2 / P.radius n ^ 2) :
    IsPointTerm hn (P.datum n).perturbation c (lineTerm B φ (k s + 2 * s * deriv k s)) := by
  have h0 : P.family.map (P.small n) c.blowDown = 0 := by
    have h {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
        (h : IsCriticalPoint D.isLocalFrameOn D.field q c) :=
      ((MonopoleKnot.isCriticalPoint_iff hc.1 hr).1 h).gradient_eq_zero
    have h1 := h hc
    have h2 := h ((P.isCriticalPoint_iff n c).2 hc)
    rw [gradient_eq_add, Pi.add_apply, ← add_assoc, ← gradient_eq_add, h1, zero_add] at h2
    exact h2
  have hf := P.family.isTame (P.small n)
  have hq := isTame_add D.contMDiff_field D.field_ne_zero D.isTame hf
  have h1 := hB.add D.contMDiff_field D.field_ne_zero D.isTame (k := 0) (m := 0) hf.smooth
    hq.smooth hc.1 hr (by rw [h0, zero_smul]; rfl) (fun h hh => by
      rw [P.fieldDerivative_family hc hh]; simp; rfl) hφ
  rw [zero_mul, add_zero, lineTerm_zero] at h1
  have h2 := h1.add_hill D.contMDiff_field D.field_ne_zero hq hk (P.isPush.pos n) hc.1 hr hφ hs
  rwa [← P.hill_add_eq] at h2

end FurtherProofs.MonopoleKnot.SliceDatum.Push
