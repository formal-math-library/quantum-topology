/-
Uniform oscillation bounds on compact connected spaces.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-!
# Uniform oscillation

A family of functions on a compact connected space that has, near each point, a bounded
oscillation uniform in the family has a bounded oscillation on the whole space, uniform in the
family. This is how a uniform gradient bound for `log R` makes the scalar curvature of a flow
comparable at all points, with no bound on the diameter.
-/

open Set Topology

namespace SmoothLimit

/-- Locally uniformly bounded oscillation on a compact connected space is bounded oscillation. -/
theorem exists_oscillation_bound {ι X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PreconnectedSpace X] (f : ι → X → ℝ)
    (h : ∀ x₀ : X, ∃ N ∈ 𝓝 x₀, ∃ K : ℝ, ∀ i, ∀ x ∈ N, |f i x - f i x₀| ≤ K) :
    ∃ K : ℝ, ∀ i x x', |f i x - f i x'| ≤ K := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · exact ⟨0, fun i x => (hX.false x).elim⟩
  choose N hN K hK using h
  -- boundedness of the oscillation against `p` is an open and closed property
  let S : Set X := {x | ∃ C : ℝ, ∀ i, |f i x - f i p| ≤ C}
  have hS : IsClopen S := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      filter_upwards [hN x] with y hy
      rintro ⟨C, hC⟩
      exact hx ⟨K x + C, fun i => by
        have h1 := abs_sub_le (f i x) (f i y) (f i p)
        have h2 := hK x i y hy
        rw [abs_sub_comm] at h2
        linarith [hC i]⟩
    · refine isOpen_iff_mem_nhds.2 fun x ⟨C, hC⟩ => ?_
      filter_upwards [hN x] with y hy
      exact ⟨K x + C, fun i => by
        linarith [abs_sub_le (f i y) (f i x) (f i p), hK x i y hy, hC i]⟩
  have hall : S = univ := hS.eq_univ ⟨p, 0, fun i => by simp⟩
  choose C hC using fun x => (hall ▸ mem_univ x : x ∈ S)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover N fun x _ => hN x
  refine ⟨2 * ∑ x ∈ s, (|K x| + |C x|), fun i x x' => ?_⟩
  have key : ∀ z, |f i z - f i p| ≤ ∑ x ∈ s, (|K x| + |C x|) := fun z => by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hs.2 (mem_univ z))
    calc |f i z - f i p| ≤ |f i z - f i a| + |f i a - f i p| := abs_sub_le _ _ _
      _ ≤ |K a| + |C a| := add_le_add ((hK a i z hza).trans (le_abs_self _))
          ((hC a i).trans (le_abs_self _))
      _ ≤ _ := Finset.single_le_sum (f := fun x => |K x| + |C x|)
          (fun _ _ => by positivity) ha
  calc |f i x - f i x'| ≤ |f i x - f i p| + |f i x' - f i p| := by
        rw [abs_sub_comm (f i x')]; exact abs_sub_le _ _ _
    _ ≤ _ := by linarith [key x, key x']

end SmoothLimit
