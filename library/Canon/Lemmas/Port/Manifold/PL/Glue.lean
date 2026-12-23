import Canon.Lemmas.Port.Manifold.PL.Coordinates

/-!
# Pasting piecewise-linear maps

Piecewise-affine maps, and piecewise-linear maps into a manifold, paste along finite closed
covers; a map into one chart is piecewise linear when it is piecewise affine there.
-/

open Set Topology Filter
open scoped Manifold

namespace Port

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
/-- Near a point, a finite union of closed sets consists of those containing the point. -/
theorem eventually_mem_iff_of_finite {ι : Type*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsClosed (s i)) (x : E) : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ s i → x ∈ s i := by
  rw [eventually_all]
  intro i
  by_cases hx : x ∈ s i
  · exact Eventually.of_forall fun _ _ ↦ hx
  · exact Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∉ s i from (hs i).isOpen_compl.mem_nhds hx)
      fun _ hy h ↦ absurd h hy

/-- A map is piecewise affine on a set if it is so on the traces of finitely many closed sets
which cover it. -/
theorem isPiecewiseAffineOn_of_finite_cover {ι : Type*} [Finite ι] {f : E → F} {S : Set E}
    {s : ι → Set E} (hs : ∀ i, IsClosed (s i)) (hS : S ⊆ ⋃ i, s i)
    (hf : ∀ i, IsPiecewiseAffineOn f (S ∩ s i)) : IsPiecewiseAffineOn f S := by
  classical
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h : ContinuousWithinAt f (⋃ i, S ∩ s i) x := by
      rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
      intro i
      by_cases hi : x ∈ s i
      · exact (hf i).1 x ⟨hx, hi⟩
      · exact continuousWithinAt_of_notMem_closure fun h ↦
          hi ((hs i).closure_subset (closure_mono inter_subset_right h))
    exact h.mono fun y hy ↦ mem_iUnion.2 ((mem_iUnion.1 (hS hy)).imp fun i hi ↦ ⟨hy, hi⟩)
  have key : ∀ i, ∃ U ∈ 𝓝 x, ∃ A : Set (E →ᴬ[ℝ] F), A.Finite ∧
      ∀ y ∈ U, x ∈ s i → y ∈ S ∩ s i → ∃ g ∈ A, f y = g y := fun i ↦ by
    by_cases hi : x ∈ s i
    · obtain ⟨U, hU, A, hA, hUA⟩ := (hf i).2 x ⟨hx, hi⟩
      obtain ⟨v, hv, hvU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
      exact ⟨v, hv, A, hA, fun y hy _ hyS ↦ hUA y (hvU ⟨hy, hyS⟩)⟩
    · exact ⟨univ, univ_mem, ∅, finite_empty, fun y _ h ↦ absurd h hi⟩
  choose U hU A hA hUA using key
  refine ⟨S ∩ ((⋂ i, U i) ∩ {y | ∀ i, y ∈ s i → x ∈ s i}), inter_mem_nhdsWithin S
    (inter_mem (iInter_mem.2 hU) (eventually_mem_iff_of_finite hs x)), ⋃ i, A i, finite_iUnion hA,
    fun y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hS hy.1)
  obtain ⟨g, hg, hyg⟩ := hUA i y (mem_iInter.1 hy.2.1 i) (hy.2.2 i hi) ⟨hy.1, hi⟩
  exact ⟨g, mem_iUnion.2 ⟨i, hg⟩, hyg⟩

end Port
