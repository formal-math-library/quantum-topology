/-
Short segments in a compact Euclidean neighbourhood retract and short paths in closed subsets.
-/
import Canon.Topology.CWComplex.Classical.Neighborhood
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# Short segments and short paths

In a compact space embedded in a Euclidean space as a retract of a neighbourhood, two near points
are joined by the retract of the segment between them, which depends continuously on its end points
and is short.  In a closed subset that is locally path connected two near points are joined by a
short path in the subset.

## Main results

* `SingularSubdivision.exists_segment`: the segments.
* `SingularSubdivision.exists_short_path`: the paths.
-/

open Set Topology Metric

noncomputable section

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {i : X → EuclideanSpace ℝ (Fin n)}

/-- Near points of a compact Euclidean neighbourhood retract are joined by short segments. -/
theorem exists_segment (hi : IsEmbedding i) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hiU : range i ⊆ U) {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr : ContinuousOn r U) (hrU : MapsTo r U (range i)) (hri : ∀ x ∈ range i, r x = x) :
    ∃ (s : X × X × ℝ → X) (δ₀ : ℝ), 0 < δ₀ ∧
      ContinuousOn s {q | dist (i q.1) (i q.2.1) < δ₀ ∧ q.2.2 ∈ Icc 0 1} ∧
      (∀ x y, s (x, y, 0) = x) ∧ (∀ x y, s (x, y, 1) = y) ∧
      ∀ ε > 0, ∃ δ > 0, δ ≤ δ₀ ∧ ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, dist (i x) (i y) < δ →
        dist (i (s (x, y, t))) (i x) < ε := by
  have hK : IsCompact (range i) := isCompact_range hi.continuous
  obtain ⟨δ₀, hδ₀, hδU⟩ := hK.exists_thickening_subset_open hU hiU
  let g : X × X × ℝ → EuclideanSpace ℝ (Fin n) := fun q => (1 - q.2.2) • i q.1 + q.2.2 • i q.2.1
  have hg : Continuous g := by
    have := hi.continuous
    fun_prop
  have hgd : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, y, t)) (i x) ≤ dist (i x) (i y) := by
    intro x y t ht
    have h : g (x, y, t) - i x = t • (i y - i x) := by
      show (1 - t) • i x + t • i y - i x = t • (i y - i x)
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg ht.1, dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hgU : ∀ q ∈ {q : X × X × ℝ | dist (i q.1) (i q.2.1) < δ₀ ∧ q.2.2 ∈ Icc 0 1}, g q ∈ U := by
    rintro ⟨x, y, t⟩ ⟨h, ht⟩
    exact hδU (mem_thickening_iff.2 ⟨i x, mem_range_self x, (hgd x y t ht).trans_lt h⟩)
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    exact ⟨fun q => q.1, δ₀, hδ₀, continuous_fst.continuousOn, fun x => hX.elim x,
      fun x => hX.elim x, fun ε hε => ⟨δ₀, hδ₀, le_rfl, fun x => hX.elim x⟩⟩
  have hinv : ∀ z ∈ range i, i (Function.invFun i z) = z := fun z hz => Function.invFun_eq hz
  have hleft : ∀ x, Function.invFun i (i x) = x := Function.leftInverse_invFun hi.injective
  refine ⟨fun q => Function.invFun i (r (g q)), δ₀, hδ₀, ?_, fun x y => ?_, fun x y => ?_,
    fun ε hε => ?_⟩
  · rw [hi.continuousOn_iff]
    refine (hr.comp hg.continuousOn hgU).congr fun q hq => ?_
    exact hinv _ (hrU (hgU q hq))
  · show Function.invFun i (r ((1 - (0 : ℝ)) • i x + (0 : ℝ) • i y)) = x
    rw [sub_zero, one_smul, zero_smul, add_zero, hri _ (mem_range_self x), hleft]
  · show Function.invFun i (r ((1 - (1 : ℝ)) • i x + (1 : ℝ) • i y)) = y
    rw [sub_self, one_smul, zero_smul, zero_add, hri _ (mem_range_self y), hleft]
  · -- points near the image are moved little by the retraction
    have hV : IsOpen (U ∩ {z | dist (r z) z < ε / 2}) := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzU, hz⟩
      have hc : ContinuousAt (fun z => dist (r z) z) z :=
        (hr.continuousAt (hU.mem_nhds hzU)).dist continuousAt_id
      exact Filter.inter_mem (hU.mem_nhds hzU) (hc.eventually (gt_mem_nhds hz))
    obtain ⟨δ₁, hδ₁, hδV⟩ := hK.exists_thickening_subset_open hV fun z hz =>
      ⟨hiU hz, by simp [hri z hz, hε]⟩
    refine ⟨min δ₀ (min δ₁ (ε / 2)), by positivity, min_le_left _ _, fun x y t ht hxy => ?_⟩
    have h0 := (hgd x y t ht).trans_lt hxy
    have h1 := hδV (mem_thickening_iff.2 ⟨i x, mem_range_self x,
      h0.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
    have h2 : dist (r (g (x, y, t))) (g (x, y, t)) < ε / 2 := h1.2
    have h3 : dist (g (x, y, t)) (i x) < ε / 2 :=
      h0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    show dist (i (Function.invFun i (r (g (x, y, t))))) (i x) < ε
    rw [hinv _ (hrU h1.1)]
    linarith [dist_triangle (r (g (x, y, t))) (g (x, y, t)) (i x)]

/-- A path as a map of the standard simplex. -/
def pathSimplex {x y : X} (γ : Path x y) : C(Splx 1, X) where
  toFun t := γ.extend (t 1)
  continuous_toFun := γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)

omit [CompactSpace X] in
theorem pathSimplex_vertex_zero {x y : X} (γ : Path x y) :
    pathSimplex γ (stdSimplex.vertex 0) = x := by
  show γ.extend ((stdSimplex.vertex 0 : Splx 1) 1) = x
  simp

omit [CompactSpace X] in
theorem pathSimplex_vertex_one {x y : X} (γ : Path x y) :
    pathSimplex γ (stdSimplex.vertex 1) = y := by
  show γ.extend ((stdSimplex.vertex 1 : Splx 1) 1) = y
  simp

/-- Near points of a closed, locally path connected subset are joined by a short path in it. -/
theorem exists_short_path (hi : IsEmbedding i) {A : Set X} (hA : IsClosed A)
    [LocallyPathConnectedSpace A] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, dist (i x) (i y) < δ → ∃ γ : C(Splx 1, X),
      γ (stdSimplex.vertex 0) = x ∧ γ (stdSimplex.vertex 1) = y ∧
      range γ ⊆ A ∧ ∀ t, dist (i (γ t)) (i x) < ε := by
  -- a neighbourhood of every point of the subset is path connected and small
  have key : ∀ a : A, ∃ ρ > 0, ∀ x ∈ A, ∀ y ∈ A, dist (i x) (i a) < ρ → dist (i y) (i a) < ρ →
      ∃ γ : C(Splx 1, X), γ (stdSimplex.vertex 0) = x ∧ γ (stdSimplex.vertex 1) = y ∧
        range γ ⊆ A ∧ ∀ t, dist (i (γ t)) (i x) < ε := by
    intro a
    have hia : IsEmbedding (fun z : A => i z) := hi.comp .subtypeVal
    have hn : {z : A | dist (i z) (i a) < ε / 2} ∈ 𝓝 a :=
      (hia.continuous.dist continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos hε))
    obtain ⟨V, ⟨hV, hVc⟩, hVsub⟩ := (path_connected_basis a).mem_iff.1 hn
    rw [hia.nhds_eq_comap] at hV
    obtain ⟨T, hT, hTV⟩ := hV
    obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT
    have hV' : ∀ z : A, dist (i z) (i a) < ρ → z ∈ V := fun z hz => hTV (hρT hz)
    have hVε : ∀ z ∈ V, dist (i z) (i a) < ε / 2 := fun z hz => hVsub hz
    refine ⟨ρ, hρ, fun x hx y hy hxa hya => ?_⟩
    obtain ⟨γ, hγ⟩ := hVc.joinedIn ⟨x, hx⟩ (hV' ⟨x, hx⟩ hxa) ⟨y, hy⟩ (hV' ⟨y, hy⟩ hya)
    refine ⟨⟨fun t => ((pathSimplex γ t : A) : X),
      continuous_subtype_val.comp (pathSimplex γ).continuous⟩, ?_, ?_, ?_, fun t => ?_⟩
    · exact congrArg Subtype.val (pathSimplex_vertex_zero γ)
    · exact congrArg Subtype.val (pathSimplex_vertex_one γ)
    · rintro _ ⟨t, rfl⟩
      exact (pathSimplex γ t).2
    · have ht : pathSimplex γ t ∈ V := by
        have := γ.extend_range
        have h : pathSimplex γ t ∈ range γ := this ▸ ⟨t 1, rfl⟩
        obtain ⟨u, hu⟩ := h
        exact hu ▸ hγ u
      have h1 := hVε _ ht
      have h2 := hVε _ (hV' ⟨x, hx⟩ hxa)
      show dist (i (pathSimplex γ t : A)) (i x) < ε
      linarith [dist_triangle_right (i (pathSimplex γ t : A)) (i x) (i a)]
  choose ρ hρ hρA using key
  have hAc : IsCompact (i '' A) := hA.isCompact.image hi.continuous
  obtain ⟨δ, hδ, hδρ⟩ := lebesgue_number_lemma_of_metric (c := fun a : A => ball (i a) (ρ a)) hAc
    (fun a => isOpen_ball) (by
      rintro _ ⟨a, ha, rfl⟩
      exact mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hρ _)⟩)
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, ha⟩ := hδρ (i x) (mem_image_of_mem i hx)
  exact hρA a x hx y hy (ha (mem_ball_self hδ)) (ha (by rwa [mem_ball, dist_comm]))

end SingularSubdivision
