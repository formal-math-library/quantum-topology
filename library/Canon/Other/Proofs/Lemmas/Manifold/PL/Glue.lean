import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates

/-!
# Pasting piecewise-linear maps

Piecewise-affine maps, and piecewise-linear maps into a manifold, paste along finite closed
covers; a map into one chart is piecewise linear when it is piecewise affine there.
-/

open Set Topology Filter
open scoped Manifold

namespace Canon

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

section Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f g : E' → M} {s : Set E'}

/-- A map which agrees on a set with a piecewise-linear map is piecewise linear there. -/
theorem IsPLMapOn.congr (hf : IsPLMapOn I f s) (h : EqOn g f s) : IsPLMapOn I g s := by
  refine ⟨hf.1.congr h, fun x hx ↦ ?_⟩
  rw [h hx]
  exact ((hf.2 x hx).mono fun y hy ↦ ⟨hy.1, by simpa [h hy.1] using hy.2⟩).congr
    fun _ hy ↦ by simp [h hy.1]

/-- A piecewise-linear map stays one on a smaller set. -/
theorem IsPLMapOn.mono {t : Set E'} (hf : IsPLMapOn I f s) (h : t ⊆ s) : IsPLMapOn I f t :=
  ⟨hf.1.mono h, fun x hx ↦ (hf.2 x (h hx)).mono (inter_subset_inter_left _ h)⟩

/-- A piecewise-linear map composed with a piecewise-affine map is piecewise linear. -/
theorem IsPLMapOn.comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {t : Set E''} {a : E'' → E'} (hf : IsPLMapOn I f s) (ha : IsPiecewiseAffineOn a t)
    (h : MapsTo a t s) : IsPLMapOn I (f ∘ a) t :=
  ⟨hf.1.comp ha.1 h, fun x hx ↦ (hf.2 (a x) (h hx)).comp (ha.mono inter_subset_left)
    fun _ hy ↦ ⟨h hy.1, hy.2⟩⟩

/-- A piecewise-linear map composed with an affine map is piecewise linear. -/
theorem IsPLMapOn.comp_affine {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {t : Set E''} (hf : IsPLMapOn I f s) (a : E'' →ᴬ[ℝ] E') (h : MapsTo a t s) :
    IsPLMapOn I (f ∘ a) t :=
  hf.comp (isPiecewiseAffineOn_continuousAffineMap a _) h

variable [IsPLManifold I M]

/-- A map into the domain of a chart is piecewise linear if it is continuous and piecewise affine
in that chart. -/
theorem isPLMapOn_of_chart {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    (hfe : MapsTo f s e.source) (hf : ContinuousOn f s)
    (h : IsPiecewiseAffineOn (e.extend I ∘ f) s) : IsPLMapOn I f s := by
  refine ⟨hf, fun x _ ↦ ((isPiecewiseAffineOn_extend_transition (I := I) he
    (chart_mem_atlas H (f x))).comp (h.mono inter_subset_left) ?_).congr ?_⟩
  · rintro y ⟨hy, hy'⟩
    have hsrc : f y ∈ (e.extend I).source := by simpa using hfe hy
    exact ⟨(e.extend I).map_source hsrc, by
      simpa only [Function.comp_apply, mem_preimage, (e.extend I).left_inv hsrc] using hy'⟩
  · rintro y ⟨hy, -⟩
    have hsrc : f y ∈ (e.extend I).source := by simpa using hfe hy
    simp [(e.left_inv (hfe hy))]

/-- Piecewise-linear maps given on finitely many closed sets and agreeing on their intersections
paste to a piecewise-linear map on the union. -/
theorem exists_isPLMapOn_glue [Nonempty M] {ι : Type*} [Finite ι] {s : ι → Set E'}
    {g : ι → E' → M} (hs : ∀ i, IsClosed (s i)) (hg : ∀ i, IsPLMapOn I (g i) (s i))
    (hagree : ∀ i j, ∀ y ∈ s i, y ∈ s j → g i y = g j y) :
    ∃ G : E' → M, IsPLMapOn I G (⋃ i, s i) ∧ ∀ i, EqOn G (g i) (s i) := by
  classical
  let G : E' → M := fun y ↦ if h : ∃ i, y ∈ s i then g h.choose y else Classical.arbitrary M
  have hG : ∀ i, EqOn G (g i) (s i) := fun i y hy ↦ by
    have h : ∃ i, y ∈ s i := ⟨i, hy⟩
    simp only [G, dif_pos h]
    exact hagree _ i y h.choose_spec hy
  refine ⟨G, ⟨(locallyFinite_of_finite s).continuousOn_iUnion hs
    fun i ↦ (hg i).1.congr (hG i), fun x _ ↦ ?_⟩, hG⟩
  refine isPiecewiseAffineOn_of_finite_cover hs inter_subset_left fun i ↦ ?_
  have h := ((hg i).congr (hG i)).isPiecewiseAffineOn_chart (chart_mem_atlas H (G x))
  exact h.mono fun y hy ↦ ⟨hy.2, hy.1.2⟩

end Manifold

end Canon
