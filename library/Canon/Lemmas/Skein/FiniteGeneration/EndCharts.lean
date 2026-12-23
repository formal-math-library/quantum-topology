/-
Charts of a punctured surface around its punctures.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EndPiece
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.StandardModel
import Canon.Surface.Basic

/-!
# End charts of a punctured surface

A space `F` of type `(g, 0, p)` is a closed surface with `p` points removed.  Around each of
these punctures the surface looks like a punctured plane, and this file gives the corresponding
charts of the ends in the sense of `Surface.IsEndCharts`: open partial homeomorphisms from the
complex plane to `F`, one for each puncture, defined on the punctured plane, with pairwise
disjoint images, such that the complement of the images of the punctured discs of any radius is
compact and every compact subset of `F` misses the images of the punctured discs of some radius.

## Main statements

* `Surface.IsPlanarAt.exists_isOpenEmbedding_complex`: a planar point has, inside any of its
  neighbourhoods, a chart defined on the whole complex plane and centred at the point.
* `Surface.exists_isOpenEmbedding_pairwiseDisjoint`: finitely many planar points of a Hausdorff
  space have pairwise disjoint such charts.
* `Surface.IsOfType.exists_isEndCharts`: the end charts of a space of type `(g, 0, p)`.
-/

open Set Topology Metric

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A planar point `x` has, inside any of its neighbourhoods `U`, a chart defined on the whole
complex plane and centred at `x`: an open embedding `φ : ℂ → X` with `φ 0 = x` and image in `U`. -/
theorem IsPlanarAt.exists_isOpenEmbedding_complex {x : X} (hx : IsPlanarAt x) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ φ : ℂ → X, IsOpenEmbedding φ ∧ φ 0 = x ∧ range φ ⊆ U := by
  obtain ⟨ι, hι, hι0, hιU⟩ := hx.exists_isOpenEmbedding_subset hU
  refine ⟨ι ∘ Complex.orthonormalBasisOneI.repr,
    hι.comp Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding, ?_, ?_⟩
  · rw [Function.comp_apply, map_zero, hι0]
  · exact (range_comp_subset_range _ _).trans hιU

/-- Finitely many planar points of a Hausdorff space have pairwise disjoint charts defined on the
whole complex plane and centred at them. -/
theorem exists_isOpenEmbedding_pairwiseDisjoint [T2Space X] {P : Set X} (hP : P.Finite)
    (hpl : ∀ q ∈ P, IsPlanarAt q) :
    ∃ φ : X → ℂ → X, (∀ q ∈ P, IsOpenEmbedding (φ q)) ∧ (∀ q ∈ P, φ q 0 = q) ∧
      P.PairwiseDisjoint fun q => range (φ q) := by
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  have key : ∀ q : X, ∃ φ : ℂ → X, q ∈ P → IsOpenEmbedding φ ∧ φ 0 = q ∧ range φ ⊆ U q := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨φ, h⟩ := (hpl q hq).exists_isOpenEmbedding_complex ((hU q).2.mem_nhds (hU q).1)
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ => q, fun h => absurd h hq⟩
  choose φ hφ using key
  refine ⟨φ, fun q hq => (hφ q hq).1, fun q hq => (hφ q hq).2.1, fun q hq q' hq' hne => ?_⟩
  exact (hUd hq hq' hne).mono (hφ q hq).2.2 (hφ q' hq').2.2

/-- **End charts.**  A space `F` of type `(g, 0, p)`, a closed surface of genus `g` with `p`
points removed, has charts of its ends: open partial homeomorphisms from the complex plane to
`F`, one for each puncture, which are defined on the punctured plane and have pairwise disjoint
images, such that for every radius `r > 0` the complement of the images of the punctured discs
of radius `r` is compact, and every compact subset of `F` misses the images of the punctured
discs of some radius. -/
theorem IsOfType.exists_isEndCharts {F : Type*} [TopologicalSpace F] {g p : ℕ}
    (hF : IsOfType F g 0 p) : ∃ e : Fin p → OpenPartialHomeomorph ℂ F, IsEndCharts e := by
  obtain ⟨D, P, -, -, -, hcard, ⟨h⟩⟩ := hF
  have hcompact : CompactSpace (standard g) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  have hset : ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ = (P : Set (standard g))ᶜ := by
    rw [iUnion_of_empty, empty_union]
  have hopen : IsOpen ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
    rw [hset]
    exact P.finite_toSet.isClosed.isOpen_compl
  -- the embedding of `F` into the standard surface, with image the complement of the punctures
  let f : F → standard g := fun x => (h x : standard g)
  have hf : IsOpenEmbedding f := hopen.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
  have hfP : ∀ x, f x ∉ (P : Set (standard g)) := fun x => (Set.ext_iff.1 hset _).1 (h x).2
  -- pairwise disjoint plane charts of the standard surface centred at the punctures
  have hpl : ∀ q : standard g, IsPlanarAt q := StandardModel.exists_chart g
  obtain ⟨φ, hφ, hφ0, hφd⟩ :=
    exists_isOpenEmbedding_pairwiseDisjoint P.finite_toSet fun q _ => hpl q
  let ι : Fin p ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have hq : ∀ j, ((ι j : P) : standard g) ∈ (P : Set (standard g)) := fun j => (ι j).2
  have hmem : ∀ j (w : ℂ), w ≠ 0 →
      φ (ι j) w ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
    intro j w hw
    rw [hset]
    intro hP'
    by_cases hqq : φ (ι j) w = ι j
    · exact hw ((hφ _ (hq j)).injective (hqq.trans (hφ0 _ (hq j)).symm))
    · exact disjoint_left.1 (hφd (hq j) hP' (Ne.symm hqq)) (mem_range_self w) ⟨0, hφ0 _ hP'⟩
  have hdisj : ∀ i j, i ≠ j → ∀ z w : ℂ, φ (ι i) z ≠ φ (ι j) w := by
    intro i j hij z w hzw
    have hne : ((ι i : P) : standard g) ≠ ι j := fun h' => hij (ι.injective (Subtype.ext h'))
    exact disjoint_left.1 (hφd (hq i) (hq j) hne) (mem_range_self z) ⟨w, hzw.symm⟩
  -- the charts of the ends: the plane charts off the origin, read in `F`
  have key : ∀ j, ∃ ε : OpenPartialHomeomorph ℂ F, ε.source = {0}ᶜ ∧
      ∀ z : ℂ, z ≠ 0 → f (ε z) = φ (ι j) z := by
    intro j
    let s : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    have hs : Nonempty s := ⟨⟨1, one_ne_zero⟩⟩
    let k : s → F := fun z => h.symm ⟨φ (ι j) z, hmem j z z.2⟩
    have hfk : f ∘ k = φ (ι j) ∘ Subtype.val := funext fun z => by
      show ((h (h.symm _) : _) : standard g) = _
      rw [h.apply_symm_apply]
      rfl
    have hk : IsOpenEmbedding k := by
      refine (IsOpenEmbedding.of_comp_iff k hf).1 ?_
      rw [hfk]
      exact (hφ _ (hq j)).comp s.2.isOpenEmbedding_subtypeVal
    refine ⟨(s.openPartialHomeomorphSubtypeCoe hs).symm.trans (hk.toOpenPartialHomeomorph k),
      ?_, fun z hz => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      rfl
    · have hz' : (s.openPartialHomeomorphSubtypeCoe hs).symm z = ⟨z, hz⟩ :=
        (s.openPartialHomeomorphSubtypeCoe hs).left_inv (x := ⟨z, hz⟩) (mem_univ _)
      show f (k ((s.openPartialHomeomorphSubtypeCoe hs).symm z)) = _
      rw [hz']
      exact congrFun hfk ⟨z, hz⟩
  choose ε hεs hε using key
  refine ⟨ε, hεs, fun i j hij => ?_, fun r hr => ?_, fun K hK => ?_⟩
  · -- the images are pairwise disjoint
    refine disjoint_left.2 fun x hxi hxj => ?_
    have hzi : (ε i).symm x ≠ 0 := by
      have := (ε i).map_target hxi
      rwa [hεs i] at this
    have hzj : (ε j).symm x ≠ 0 := by
      have := (ε j).map_target hxj
      rwa [hεs j] at this
    have h1 := hε i _ hzi
    have h2 := hε j _ hzj
    rw [(ε i).right_inv hxi] at h1
    rw [(ε j).right_inv hxj] at h2
    exact hdisj i j hij _ _ (h1.symm.trans h2)
  · -- the complement of the punctured discs is compact
    have hC : IsCompact (⋃ j, φ (ι j) '' ball 0 r)ᶜ := by
      refine (isOpen_iUnion fun j => ?_).isClosed_compl.isCompact
      exact (hφ _ (hq j)).isOpenMap _ isOpen_ball
    have hrange : (⋃ j, φ (ι j) '' ball 0 r)ᶜ ⊆ range f := by
      intro y hy
      have hyP : y ∉ (P : Set (standard g)) := by
        intro hyP
        apply hy
        refine mem_iUnion.2 ⟨ι.symm ⟨y, hyP⟩, 0, mem_ball_self hr, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact hφ0 _ hyP
      refine ⟨h.symm ⟨y, ?_⟩, ?_⟩
      · rw [hset]
        exact hyP
      · show ((h (h.symm _) : _) : standard g) = _
        rw [h.apply_symm_apply]
    have heq : (⋃ j, ε j '' (ball 0 r \ {0}))ᶜ = f ⁻¹' (⋃ j, φ (ι j) '' ball 0 r)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists]
      constructor
      · rintro hx j ⟨z, hz, hzx⟩
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact hfP x (hzx ▸ (hφ0 _ (hq j)).symm ▸ hq j)
        exact hx j ⟨z, ⟨hz, hz0⟩, hf.injective ((hε j z hz0).trans hzx)⟩
      · rintro hx j ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact hx j ⟨z, hz, (hε j z hz0).symm⟩
    rw [heq]
    exact (hf.isInducing.isCompact_preimage_iff hrange).2 hC
  · -- a compact set misses small punctured discs
    have hfK : IsClosed (f '' K) := (hK.image hf.continuous).isClosed
    have hr : ∀ j, ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ φ (ι j) ⁻¹' (f '' K)ᶜ := by
      intro j
      refine Metric.isOpen_iff.1 (hfK.isOpen_compl.preimage (hφ _ (hq j)).continuous) 0 ?_
      rw [mem_preimage, hφ0 _ (hq j)]
      rintro ⟨x, -, hx⟩
      exact hfP x (hx ▸ hq j)
    choose r hr0 hr using hr
    obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, ρ ≤ r j := by
      by_cases hp : Nonempty (Fin p)
      · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
        exact ⟨r j₀, hr0 j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
      · exact ⟨1, one_pos, fun j => absurd ⟨j⟩ hp⟩
    refine ⟨ρ, hρ, fun j => ?_⟩
    rw [disjoint_left]
    rintro _ hxK ⟨z, ⟨hz, hz0⟩, rfl⟩
    have h1 := hr j (ball_subset_ball (hρr j) hz)
    rw [mem_preimage, ← hε j z hz0] at h1
    exact h1 (mem_image_of_mem f hxK)

end Surface
