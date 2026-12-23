/-
Functions of the coordinates of a tube, carried to the manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Functions on a tube

Let `τ : ℝ × ℂ → M` be a local diffeomorphism which is `2π`-periodic in the first variable and
injective modulo that period.  A periodic function `f` of the coordinates is carried by `τ` to the
open range of the tube, and `Function.extend τ f` continues it to the manifold: smoothly where
`f` is a constant far out in the discs.

## Main results

* `SeibergWitten.Cylinder.IsPeriodicTube.extend_apply`: the values on the tube.
* `SeibergWitten.Cylinder.IsPeriodicTube.contMDiff_extend`: smoothness.
* `SeibergWitten.Cylinder.IsPeriodicTube.extend_eventuallyEq_const`: the values off the discs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace SeibergWitten.Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A tube: smooth, with bijective differential, `2π`-periodic along and injective modulo the
period. -/
structure IsPeriodicTube (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
    (τ : ℝ × ℂ → M) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ τ
  /-- It is periodic along. -/
  periodic : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w)
  /-- Its differential is bijective. -/
  bijective_mfderiv : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I τ p)
  /-- It is injective modulo the period. -/
  eq_of_apply_eq : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)

namespace IsPeriodicTube

variable {τ : ℝ × ℂ → M} (h : IsPeriodicTube I τ) {V : Type*}

/-- The closed discs of radius `r` over one period. -/
def discs (τ : ℝ × ℂ → M) (r : ℝ) : Set M :=
  τ '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) r)

include h

theorem isCompact_discs (r : ℝ) : IsCompact (discs τ r) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).image h.contMDiff.continuous

theorem mem_discs_iff {r : ℝ} {p : ℝ × ℂ} : τ p ∈ discs τ r ↔ ‖p.2‖ ≤ r := by
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, hq, e⟩
    rw [← (h.eq_of_apply_eq q p e).1]
    simpa using hq.2
  · refine ⟨(toIcoMod Real.two_pi_pos 0 p.1, p.2),
      ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 p.1),
        by simpa using hp⟩, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos]
    exact (show Periodic (fun s => τ (s, p.2)) (2 * Real.pi) from
      fun s => h.periodic s p.2).sub_zsmul_eq _

/-- A periodic function keeps its values. -/
theorem extend_apply {f : ℝ × ℂ → V} (hf : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w))
    (g : M → V) (p : ℝ × ℂ) : extend τ f g (τ p) = f p := by
  classical
  have hex : ∃ q, τ q = τ p := ⟨p, rfl⟩
  rw [extend_def, dif_pos hex]
  obtain ⟨hw, k, hk⟩ := h.eq_of_apply_eq _ _ hex.choose_spec
  set q := hex.choose
  have hper : Periodic (fun s => f (s, p.2)) (2 * Real.pi) := fun s => hf s p.2
  calc f q = f (p.1 + (k : ℝ) * (2 * Real.pi), p.2) :=
        congrArg f (Prod.ext (by linarith) hw)
    _ = f p := hper.int_mul k p.1

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
theorem isLocalDiffeomorphAt [BoundarylessManifold I M] (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ τ p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h.contMDiff y)
    (h.bijective_mfderiv p)

theorem isOpen_range : IsOpen (range τ) :=
  (IsLocalDiffeomorph.isOpen_range (fun p => h.isLocalDiffeomorphAt p))

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth periodic function is carried smoothly. -/
theorem contMDiffAt_extend {f : ℝ × ℂ → V} {p : ℝ × ℂ} (hfp : ContDiffAt ℝ ∞ f p)
    (hper : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w)) (g : M → V) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (extend τ f g) (τ p) := by
  have hl := h.isLocalDiffeomorphAt p
  have hsrc : hl.localInverse.source ∈ 𝓝 (τ p) :=
    hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem hsrc fun y hy => ?_)
    (f := fun y => f (hl.localInverse y))
  · have hp : hl.localInverse (τ p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    exact ContDiffAt.comp_contMDiffAt (by rw [hp]; exact hfp)
      (hl.contmdiffOn_localInverse.contMDiffAt hsrc)
  · conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact h.extend_apply hper g _

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] in
/-- Off the discs outside which it is constant the function is constant. -/
theorem extend_eventuallyEq_const [T2Space M] {f : ℝ × ℂ → V}
    (hper : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w)) {r : ℝ} {c : V}
    (hc : ∀ p : ℝ × ℂ, r < ‖p.2‖ → f p = c) {x : M} (hx : x ∉ discs τ r) :
    extend τ f (fun _ => c) =ᶠ[𝓝 x] fun _ => c := by
  refine eventually_of_mem ((h.isCompact_discs r).isClosed.isOpen_compl.mem_nhds hx) fun y hy => ?_
  by_cases hr : y ∈ range τ
  · obtain ⟨p, rfl⟩ := hr
    rw [h.extend_apply hper]
    exact hc p (not_le.1 fun hp => hy (h.mem_discs_iff.2 hp))
  · exact extend_apply' _ _ _ hr

/-- A function constant far out in the discs is carried to a smooth function. -/
theorem contMDiff_extend [T2Space M] {f : ℝ × ℂ → V} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ t w, f (t + 2 * Real.pi, w) = f (t, w)) {r : ℝ} {c : V}
    (hc : ∀ p : ℝ × ℂ, r < ‖p.2‖ → f p = c) :
    ContMDiff I 𝓘(ℝ, V) ∞ (extend τ f fun _ => c) := fun x => by
  by_cases hx : x ∈ discs τ r
  · obtain ⟨p, -, rfl⟩ := hx
    exact h.contMDiffAt_extend hf.contDiffAt hper _
  · exact contMDiffAt_const.congr_of_eventuallyEq (h.extend_eventuallyEq_const hper hc hx)

end IsPeriodicTube

end SeibergWitten.Cylinder
