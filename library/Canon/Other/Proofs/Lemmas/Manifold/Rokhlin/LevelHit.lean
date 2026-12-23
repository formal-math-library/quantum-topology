import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime

/-!
# The point of an orbit at a given height

For a gradient-like field the pairs of a point and a height reached by its orbit, away from the
critical points, form an open set, on which the point of the orbit at that height is smooth. The
height need not be a regular value.

## Main definitions

* `Canon.hitDomain f φ`: the pairs of a non-critical point and a height its orbit reaches;
* `Canon.hitPoint f φ`: the point of the orbit at that height.

## Main results

* `Canon.IsGradientLike.isOpen_hitDomain`, `Canon.IsGradientLike.contMDiffOn_hitPoint`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {f : X → ℝ} {v : X → EuclideanSpace ℝ (Fin n)} {φ : ℝ → X → X} {c : ℝ} {x : X}

variable (n) in
/-- The pairs of a point that is not critical and a height met by its orbit. -/
def hitDomain (f : X → ℝ) (φ : ℝ → X → X) : Set (X × ℝ) :=
  {q | ¬ IsCriticalPoint (𝓡 n) f q.1 ∧ q.1 ∈ levelReach f φ q.2}

/-- The point of the orbit at a given height. -/
def hitPoint (f : X → ℝ) (φ : ℝ → X → X) (q : X × ℝ) : X := φ (levelTime f φ q.2 q.1) q.1

/-- The point is at the given height. -/
theorem apply_hitPoint {q : X × ℝ} (hq : q ∈ hitDomain n f φ) : f (hitPoint f φ q) = q.2 :=
  apply_levelTime hq.2

variable [IsManifold (𝓡 n) ∞ X]

namespace IsGradientLike

variable [T2Space X] (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
  (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)

omit [T2Space X] in
include h hf in
/-- The points that are not critical form an open set. -/
theorem isOpen_setOf_not_isCriticalPoint : IsOpen {x | ¬ IsCriticalPoint (𝓡 n) f x} := by
  have hc : Continuous fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f x (v x) :=
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
      (hf.continuous_tangentMap (by simp))).comp h.1.continuous
  have he : {x | ¬ IsCriticalPoint (𝓡 n) f x} =
      {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (v x)} := by
    ext x
    refine ⟨h.2.1 x, fun hx hp => ?_⟩
    have hz : differential (𝓡 n) 𝓘(ℝ, ℝ) f x (v x) = 0 := DFunLike.congr_fun hp.2 (v x)
    exact hx.ne' hz
  rw [he]
  exact isOpen_lt continuous_const hc

include h hφ hf in
/-- Off the critical points an orbit meets a height once. -/
theorem levelTime_eq_of_not_isCriticalPoint (hx : ¬ IsCriticalPoint (𝓡 n) f x) {t : ℝ}
    (ht : f (φ t x) = c) : levelTime f φ c x = t :=
  (h.strictMono_height hφ hf hx).injective ((apply_levelTime ⟨t, ht⟩).trans ht.symm)

include h hφ hf in
/-- The point at a height is determined by the orbit. -/
theorem hitPoint_eq (hx : ¬ IsCriticalPoint (𝓡 n) f x) {t : ℝ} (ht : f (φ t x) = c) :
    hitPoint f φ (x, c) = φ t x := by
  rw [hitPoint, h.levelTime_eq_of_not_isCriticalPoint hφ hf hx ht]

include h hφ hf in
/-- A point is at its own height on its orbit. -/
theorem hitPoint_self (hx : ¬ IsCriticalPoint (𝓡 n) f x) : hitPoint f φ (x, f x) = x := by
  rw [h.hitPoint_eq hφ hf hx (t := 0) (by rw [hφ.map_zero]), hφ.map_zero]

include h hφ in
/-- The pairs are invariant under the flow. -/
theorem flow_mem_hitDomain_iff (t : ℝ) :
    (φ t x, c) ∈ hitDomain n f φ ↔ (x, c) ∈ hitDomain n f φ := by
  refine and_congr (not_congr ⟨fun hp => ?_, fun hp => ?_⟩) (hφ.flow_mem_levelReach_iff t)
  · have := h.flow_eq_self hφ hp (t := -t)
    rw [← hφ.map_add, neg_add_cancel, hφ.map_zero] at this
    exact this ▸ hp
  · show IsCriticalPoint (𝓡 n) f (φ t x)
    rwa [h.flow_eq_self hφ hp]

include h hφ hf in
/-- The point at a height does not depend on the point of the orbit. -/
theorem hitPoint_flow (hq : (x, c) ∈ hitDomain n f φ) (t : ℝ) :
    hitPoint f φ (φ t x, c) = hitPoint f φ (x, c) := by
  obtain ⟨hx, u, hu⟩ := hq
  have he : φ (u - t) (φ t x) = φ u x := by rw [← hφ.map_add, sub_add_cancel]
  rw [h.hitPoint_eq hφ hf (h.not_isCriticalPoint_flow hφ hx t) ((congrArg f he).trans hu),
    h.hitPoint_eq hφ hf hx hu, he]

include h hφ hf in
/-- The orbit of the point at one height passes the other heights at the same points. -/
theorem hitPoint_hitPoint {d : ℝ} (hq : (x, d) ∈ hitDomain n f φ) :
    hitPoint f φ (hitPoint f φ (x, c), d) = hitPoint f φ (x, d) :=
  h.hitPoint_flow hφ hf hq _

include h hφ hf in
/-- The pairs form an open set. -/
theorem isOpen_hitDomain : IsOpen (hitDomain n f φ) := isOpen_iff_mem_nhds.2 fun q hq => by
  obtain ⟨hx, t, ht⟩ := hq
  obtain ⟨T, -, -, hev⟩ := h.exists_time_nhds hφ hf ht (h.not_isCriticalPoint_flow hφ hx t)
  filter_upwards [hev, (continuous_fst.tendsto q).eventually
    ((h.isOpen_setOf_not_isCriticalPoint hf).mem_nhds hx)] with r hr hr'
  exact ⟨hr', T r, hr⟩

include h hφ hf in
/-- The point of an orbit at a height is smooth in both. -/
theorem contMDiffOn_hitPoint :
    ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ (hitPoint f φ) (hitDomain n f φ) := fun q hq => by
  obtain ⟨hx, t, ht⟩ := hq
  obtain ⟨T, -, hT, hev⟩ := h.exists_time_nhds hφ hf ht (h.not_isCriticalPoint_flow hφ hx t)
  refine ((hφ.contMDiff.contMDiffAt.comp q (hT.prodMk contMDiffAt_fst)).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [hev, (continuous_fst.tendsto q).eventually
    ((h.isOpen_setOf_not_isCriticalPoint hf).mem_nhds hx)] with r hr hr'
  exact h.hitPoint_eq hφ hf hr' hr

end IsGradientLike

end Canon

end
