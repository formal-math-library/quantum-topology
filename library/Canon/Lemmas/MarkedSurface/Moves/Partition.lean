/-
Fine partitions of an isotopy of a compact space.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Fine partitions of an isotopy

Let `h t`, `t ∈ [0, 1]`, be a family of homeomorphisms of a compact Hausdorff space `S`,
continuous in `(t, x)`.  Then the inverses are continuous in `(t, x)` too, and the time interval
can be cut into finitely many steps so that each step, in the pulled back form
`(h tᵢ)⁻¹ ∘ h tᵢ₊₁`, is as close to the identity as we please: its graph lies in a given
neighbourhood of the diagonal.

## Main results

* `MarkedSurface.continuous_symm_apply`: the inverses of a continuous family of homeomorphisms of
  a compact Hausdorff space form a continuous family.
* `MarkedSurface.exists_pos_forall_dist_lt_mem`: the pulled back steps between times closer than
  some `δ > 0` have their graphs in the given neighbourhood of the diagonal.
* `MarkedSurface.exists_partition_forall_mem`: a partition of the time interval all of whose
  pulled back steps have their graphs in the given neighbourhood of the diagonal.
-/

open scoped Topology Uniformity

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The inverses of a family of homeomorphisms of a compact Hausdorff space which is continuous
in the parameter and the point form such a family. -/
theorem continuous_symm_apply [T2Space S] [CompactSpace S] {T : Type*} [TopologicalSpace T]
    [T2Space T] [CompactSpace T] (h : T → S ≃ₜ S)
    (hc : Continuous fun x : T × S => h x.1 x.2) :
    Continuous fun x : T × S => (h x.1).symm x.2 := by
  let e : T × S ≃ T × S :=
    { toFun := fun x => (x.1, h x.1 x.2)
      invFun := fun x => (x.1, (h x.1).symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have he : Continuous e := continuous_fst.prodMk hc
  exact continuous_snd.comp (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous

/-- For a continuous family of homeomorphisms of a compact Hausdorff space and a neighbourhood
`V` of the diagonal there is `δ > 0` such that the graph of `(h s)⁻¹ ∘ h t` lies in `V` whenever
the times `s`, `t` are closer than `δ`. -/
theorem exists_pos_forall_dist_lt_mem [T2Space S] [CompactSpace S] (h : unitInterval → S ≃ₜ S)
    (hc : Continuous fun x : unitInterval × S => h x.1 x.2) {V : Set (S × S)}
    (hV : V ∈ 𝓝ˢ (Set.diagonal S)) :
    ∃ δ > 0, ∀ s t : unitInterval, dist s t < δ → ∀ x, (x, (h s).symm (h t x)) ∈ V := by
  have hΦ : Continuous fun z : (unitInterval × unitInterval) × S =>
      (z.2, (h z.1.1).symm (h z.1.2 z.2)) :=
    continuous_snd.prodMk ((continuous_symm_apply h hc).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  have hU : {p : unitInterval × unitInterval | ∀ x, (x, (h p.1).symm (h p.2 x)) ∈ V} ∈
      𝓤 unitInterval := by
    rw [← nhdsSet_diagonal_eq_uniformity, mem_nhdsSet_iff_forall]
    rintro ⟨s, s'⟩ hs
    obtain rfl : s = s' := hs
    have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (s, s))
      (P := fun (p : unitInterval × unitInterval) (x : S) => (x, (h p.1).symm (h p.2 x)) ∈ V)
      fun y _ => by
        have hy : V ∈ 𝓝 (y, (h s).symm (h s y)) := by
          rw [Homeomorph.symm_apply_apply]
          exact mem_nhdsSet_iff_forall.1 hV (y, y) rfl
        exact hΦ.continuousAt.preimage_mem_nhds hy
    filter_upwards [key] with p hp x using hp x (Set.mem_univ x)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.1 hU
  exact ⟨δ, hδ, fun s t hst => hδU hst⟩

/-- **Fine partitions of an isotopy.**  For a continuous family `h t`, `t ∈ [0, 1]`, of
homeomorphisms of a compact Hausdorff space and a neighbourhood `V` of the diagonal there are
times `0 = t₀, t₁, …, tₙ = 1` such that the graph of each step `(h tᵢ)⁻¹ ∘ h tᵢ₊₁` lies in
`V`. -/
theorem exists_partition_forall_mem [T2Space S] [CompactSpace S] (h : unitInterval → S ≃ₜ S)
    (hc : Continuous fun x : unitInterval × S => h x.1 x.2) {V : Set (S × S)}
    (hV : V ∈ 𝓝ˢ (Set.diagonal S)) :
    ∃ (n : ℕ) (t : ℕ → unitInterval), t 0 = 0 ∧ t n = 1 ∧
      ∀ i < n, ∀ x, (x, (h (t i)).symm (h (t (i + 1)) x)) ∈ V := by
  obtain ⟨δ, hδ, hδV⟩ := exists_pos_forall_dist_lt_mem h hc hV
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n + 1, fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / ((n : ℝ) + 1)), ?_, ?_,
    fun i _ x => hδV _ _ ?_ x⟩
  · simp
  · have e : (((n + 1 : ℕ) : ℝ)) / ((n : ℝ) + 1) = 1 := by
      push_cast
      exact div_self hn0.ne'
    exact projIcc_eq_one.2 e.ge
  · have hlip := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul
      ((i : ℝ) / ((n : ℝ) + 1)) (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))
    have e : dist ((i : ℝ) / ((n : ℝ) + 1)) (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) =
        1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq, ← sub_div]
      push_cast
      rw [sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos hn0]
    rw [e] at hlip
    simp only [NNReal.coe_one, one_mul] at hlip
    exact lt_of_le_of_lt hlip hn

end MarkedSurface
