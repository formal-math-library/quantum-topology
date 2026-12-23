/-
The cross of two parabola arcs of the half-plane contains no closed curve.
-/
import Canon.Lemmas.SurfaceDiagram.Parabolas

/-!
# The cross of two parabola arcs contains no closed curve

The parabola arcs `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²` of the closed half-plane meet in the
single point `c₀ = (3/4, 1/2)`, so that their union is a cross.  A simple closed curve inside the
cross lies on one of the two arcs: away from `c₀` the function
`(x₀ - 1 + x₁²) / (2 x₁ - 1)` is continuous, it is `0` on the first arc and `1` on the second,
and the circle without one point is connected.  As an arc contains no simple closed curve, the
cross contains none.

## Main results

* `Skein.SurfaceDiagram.Parabolas.not_isContractibleCurve_of_subset_union`: no subset of the
  cross is a contractible closed curve.
-/

open scoped Manifold ContDiff Topology

namespace Skein.SurfaceDiagram.Parabolas

/-- No subset of the cross formed by the two parabola arcs `x₀ = 1 - x₁²` and
`x₀ = 1 - (x₁ - 1)²` is a contractible closed curve: a closed curve inside the cross would lie on
one of the two arcs. -/
theorem not_isContractibleCurve_of_subset_union {C : Set (EuclideanHalfSpace 2)}
    (hC : C ⊆ arc 0 ∪ arc 1) : ¬ Surface.IsContractibleCurve C := by
  rintro ⟨γ, hγ, hr, hn⟩
  have hmem : ∀ z, γ z ∈ arc 0 ∪ arc 1 := fun z => hC (hr ▸ Set.mem_range_self z)
  -- a connected subset `T` of the circle off which the curve is at the crossing point
  obtain ⟨T, hT, hTc, hTz⟩ : ∃ T : Set Circle, IsPreconnected T ∧
      (∀ z ∈ T, γ z ≠ c₀) ∧ ∀ z, z ∉ T → γ z = c₀ := by
    by_cases h0 : ∃ z₀, γ z₀ = c₀
    · obtain ⟨z₀, hz₀⟩ := h0
      refine ⟨{z₀}ᶜ, (Circle.isPathConnected_compl_singleton z₀).isConnected.isPreconnected,
        fun z hz h => hz (hγ.injective (h.trans hz₀.symm)), fun z hz => ?_⟩
      rw [Set.notMem_compl_iff, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hz₀
    · exact ⟨Set.univ, isPreconnected_univ, fun z _ h => h0 ⟨z, h⟩,
        fun z hz => absurd (Set.mem_univ z) hz⟩
  -- away from the crossing point the second coordinate is not `1 / 2`
  have hne : ∀ z ∈ T, 2 * (γ z).1 1 - 1 ≠ 0 := by
    intro z hz h1
    have h1' : (γ z).1 1 = 1 / 2 := by linarith
    refine hTc z hz (eq_pt (γ z) _ ?_ h1')
    rcases hmem z with h0 | h0
    · have e : (γ z).1 0 = 1 - ((γ z).1 1 - 0) ^ 2 := h0
      rw [e, h1']
      norm_num
    · have e : (γ z).1 0 = 1 - ((γ z).1 1 - 1) ^ 2 := h0
      rw [e, h1']
      norm_num
  -- a function which is `0` on the first arc and `1` on the second
  set f : Circle → ℝ := fun z =>
    ((γ z).1 0 - 1 + (γ z).1 1 ^ 2) / (2 * (γ z).1 1 - 1) with hf
  have hc0 : Continuous fun z : Circle => (γ z).1 0 := by
    have h1 : Continuous fun q : EuclideanHalfSpace 2 => q.1 0 := by fun_prop
    exact h1.comp γ.continuous
  have hc1 : Continuous fun z : Circle => (γ z).1 1 := by
    have h1 : Continuous fun q : EuclideanHalfSpace 2 => q.1 1 := by fun_prop
    exact h1.comp γ.continuous
  have hfc : ContinuousOn f T :=
    ContinuousOn.div ((hc0.sub continuous_const).add (hc1.pow 2)).continuousOn
      ((continuous_const.mul hc1).sub continuous_const).continuousOn hne
  have hf0 : ∀ z ∈ T, γ z ∈ arc 0 → f z = 0 := by
    intro z _ h0
    have e : (γ z).1 0 = 1 - ((γ z).1 1 - 0) ^ 2 := h0
    simp only [hf]
    rw [e]
    ring_nf
  have hf1 : ∀ z ∈ T, γ z ∈ arc 1 → f z = 1 := by
    intro z hz h0
    have e : (γ z).1 0 = 1 - ((γ z).1 1 - 1) ^ 2 := h0
    simp only [hf]
    rw [e, div_eq_one_iff_eq (hne z hz)]
    ring
  have hval : ∀ z ∈ T, f z = 0 ∨ f z = 1 := fun z hz =>
    (hmem z).elim (fun h0 => Or.inl (hf0 z hz h0)) fun h0 => Or.inr (hf1 z hz h0)
  have hconst : (∀ z ∈ T, f z = 0) ∨ ∀ z ∈ T, f z = 1 := by
    by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨z, hz, hz0⟩, ⟨w, hw, hw1⟩⟩ := hcon
    have hz1 : f z = 1 := (hval z hz).resolve_left hz0
    have hw0 : f w = 0 := (hval w hw).resolve_right hw1
    have hsub := (hT.image f hfc).Icc_subset ⟨w, hw, hw0⟩ ⟨z, hz, hz1⟩
    obtain ⟨u, hu, hu2⟩ :=
      hsub (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    rcases hval u hu with h' | h' <;> rw [h'] at hu2 <;> norm_num at hu2
  -- so the closed curve lies on one of the two arcs
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Set.range γ ⊆ arc c := by
    rcases hconst with h0 | h1
    · refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ T
      · refine (hmem z).resolve_right fun h' => ?_
        have := hf1 z hz h'
        rw [h0 z hz] at this
        norm_num at this
      · rw [hTz z hz]
        exact c₀_mem_arc_zero
    · refine ⟨1, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ T
      · refine (hmem z).resolve_left fun h' => ?_
        have := hf0 z hz h'
        rw [h1 z hz] at this
        norm_num at this
      · rw [hTz z hz]
        exact c₀_mem_arc_one
  exact not_isContractibleCurve_of_subset_arc hc ⟨γ, hγ, rfl, hn⟩

end Skein.SurfaceDiagram.Parabolas
