/-
Triangulations of stratified manifolds of dimension one.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Refinement
import Canon.Lemmas.OrientedStratified.Inner
import Canon.Lemmas.OrientedStratified.ManifoldBoundary
import Canon.Lemmas.OrientedStratified.PointStrata
import Canon.Lemmas.Triangulation.CurveExtension

/-!
# Triangulations of stratified curves

A compact stratified manifold with boundary of dimension one has a triangulation with given vertices
in which each open simplex lies in a stratum.

## Main results

* `OrientedStratified.MfdWithBoundary.finite_stratum_zero`: finitely many point strata.
* `OrientedStratified.MfdWithBoundary.exists_curve_triangulation`: the triangulation.
-/

noncomputable section

universe u

namespace OrientedStratified.MfdWithBoundary

open Set AbstractSimplicialComplex

/-- A point stratum lies in the interior. -/
theorem stratum_zero_subset {n : ℕ} (M : MfdWithBoundary.{u} n) :
    M.strat.stratum 0 ⊆ M.strat.interior := fun x hx => by
  obtain ⟨e, he, hxe⟩ := (M.strat.strataAtlas 0).exists_mem_source ⟨x, hx⟩
  exact (M.neat 0 ⟨x, hx⟩).1 ⟨e, he, hxe, interior_univ.symm.subset trivial⟩

/-- There are finitely many point strata. -/
theorem finite_stratum_zero {n : ℕ} (M : MfdWithBoundary.{u} n) : (M.strat.stratum 0).Finite := by
  refine (M.inner.isFrontierFinite.finite_stratum_zero.image Subtype.val).subset fun x hx =>
    ⟨⟨x, M.stratum_zero_subset hx⟩, hx, rfl⟩

private theorem support_nonempty {n : ℕ} {x : Fin n → ℝ} (h : ∑ v, x v = 1) :
    (Finset.univ.filter fun v => x v ≠ 0).Nonempty := by
  have h' : ∑ v, x v ≠ 0 := by
    rw [h]
    exact one_ne_zero
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩

/-- A point of the realization has a face as its support. -/
private theorem mem_std_iff {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {x : Fin n → ℝ} :
    x ∈ K.stdRealization ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧
      (Finset.univ.filter fun v => x v ≠ 0) ∈ K.faces := by
  constructor
  · intro hx
    obtain ⟨s, hs, h⟩ : ∃ s ∈ K.faces, x ∈ closedFace s := by
      simpa [stdRealization] using hx
    have hd := K.realization_subset_stdSimplex hx
    have hz : ∀ v, v ∉ s → x v = 0 := by
      simp only [closedFace, mem_setOf_eq] at h
      grind
    exact ⟨hd.1, hd.2, (K.isRelLowerSet_faces hs).2
      (fun v hv => by_contra fun hvs => (Finset.mem_filter.1 hv).2 (hz v hvs))
      (support_nonempty hd.2)⟩
  · rintro ⟨h0, h1, h2⟩
    have key : ∀ s : Finset (Fin n), (∀ v, v ∉ s → x v = 0) → x ∈ closedFace s := by
      intro s hs
      have hd : x ∈ stdSimplex ℝ (Fin n) := ⟨h0, h1⟩
      have h3 : ∑ v ∈ s, x v = 1 :=
        (Finset.sum_subset s.subset_univ fun v _ hv => hs v hv).trans h1
      simp only [closedFace, mem_setOf_eq]
      grind
    have h : ∃ s ∈ K.faces, x ∈ closedFace s := ⟨_, h2, key _ fun v hv => by simpa using hv⟩
    simpa [stdRealization] using h

private theorem isCompact_std {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    IsCompact K.stdRealization := by
  have h : K.stdRealization =
      stdSimplex ℝ (Fin n) ∩ ⋃ s ∈ K.faces, {x | ∀ v, v ∉ s → x v = 0} := by
    ext x
    constructor
    · intro hx
      exact ⟨K.realization_subset_stdSimplex hx, mem_iUnion₂.2 ⟨_, (mem_std_iff.1 hx).2.2,
        fun v hv => by simpa using hv⟩⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 hx'
      exact mem_std_iff.2 ⟨hx.1, hx.2, (K.isRelLowerSet_faces hs).2
        (fun v hv => by_contra fun hvs => (Finset.mem_filter.1 hv).2 (h v hvs))
        (support_nonempty hx.2)⟩
  rw [h]
  refine (isCompact_iff_compactSpace.2 inferInstance).inter_right
    ((Set.toFinite K.faces).isClosed_biUnion fun s _ => ?_)
  simp only [setOf_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const

/-- A complex with a homeomorphism from its realization gives a triangulation. -/
private theorem exists_triangulation {X : Type u} [TopologicalSpace X] {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (h : K.stdRealization ≃ₜ X) :
    ∃ T : TriangulationB X, ∃ e : Fin n → Fin T.numVertices,
      ∀ i, T.toHomeomorph (T.complex.vertex (e i)) = h (K.vertex i) := by
  have h1 : ∀ s ∈ K.faces, s.Nonempty := fun s hs => (K.isRelLowerSet_faces hs).1
  have h2 : ∀ s ∈ K.faces, ∀ t, t ⊆ s → t.Nonempty → t ∈ K.faces :=
    fun s hs t hts ht => (K.isRelLowerSet_faces hs).2 hts ht
  have h3 : ∀ v, {v} ∈ K.faces := fun v => K.singleton_mem v
  exact ⟨⟨n, K.faces, by grind, by grind, by grind, h⟩, id, fun _ => rfl⟩

/-- The stellar subdivision at a point that is not a vertex. -/
private theorem exists_subdivision {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (x : K.stdRealization) (hx : ∀ v, K.vertex v ≠ x) :
    ∃ (L : AbstractSimplicialComplex (Fin (n + 1))) (h : L.stdRealization ≃ₜ K.stdRealization),
      h (L.vertex 0) = x ∧ ∀ v : Fin n, h (L.vertex v.succ) = K.vertex v := by
  obtain ⟨hx0, hx1, hσ⟩ := mem_std_iff.1 x.2
  have hσ2 : ∀ v, ∃ w, x.1 w ≠ 0 ∧ w ≠ v := by
    intro v
    by_contra h
    have h' : ∀ w, w ≠ v → x.1 w = 0 := fun w hw => by_contra fun h0 => h ⟨w, h0, hw⟩
    have h1 : x.1 v = 1 := (Fintype.sum_eq_single v h').symm.trans hx1
    exact hx v (eq_vertex_of_apply_eq_one K h1).symm
  let L : AbstractSimplicialComplex (Fin (n + 1)) :=
    { faces := {s | s.Nonempty ∧ (∃ v : Fin n, x.1 v ≠ 0 ∧ v.succ ∉ s) ∧
        ∃ t ∈ K.faces, (∀ v : Fin n, v.succ ∈ s → v ∈ t) ∧ (0 ∈ s → ∀ v, x.1 v ≠ 0 → v ∈ t)}
      isRelLowerSet_faces := by
        rintro s ⟨hs, ⟨v, hv, hvs⟩, t, ht, h1, h2⟩
        exact ⟨hs, fun b (hb : b ⊆ s) hne => ⟨hne, ⟨v, hv, fun h => hvs (hb h)⟩, t, ht,
          fun w hw => h1 w (hb hw), fun h0 => h2 (hb h0)⟩⟩
      singleton_mem := by
        intro i
        induction i using Fin.cases with
        | zero =>
          obtain ⟨w, hw⟩ := support_nonempty hx1
          exact ⟨Finset.singleton_nonempty _, ⟨w, (Finset.mem_filter.1 hw).2,
            fun h => Fin.succ_ne_zero w (Finset.mem_singleton.1 h)⟩, _, hσ,
            fun v hv => absurd (Finset.mem_singleton.1 hv) (Fin.succ_ne_zero v),
            fun _ v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
        | succ v =>
          obtain ⟨w, hw, hwv⟩ := hσ2 v
          exact ⟨Finset.singleton_nonempty _, ⟨w, hw,
            fun h => hwv (Fin.succ_injective _ (Finset.mem_singleton.1 h))⟩, {v},
            K.singleton_mem v,
            fun u hu => Finset.mem_singleton.2
              (Fin.succ_injective _ (Finset.mem_singleton.1 hu)),
            fun h0 => absurd (Finset.mem_singleton.1 h0).symm (Fin.succ_ne_zero v)⟩ }
  let φ : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun y v => y v.succ + y 0 * x.1 v
  have hφ : ∀ y ∈ L.stdRealization, φ y ∈ K.stdRealization := by
    intro y hy
    obtain ⟨h0, h1, -, -, t, ht, h2, h3⟩ := mem_std_iff.1 hy
    rw [Fin.sum_univ_succ] at h1
    have hs : ∑ v, φ y v = 1 := by
      simp only [φ, Finset.sum_add_distrib, ← Finset.mul_sum, hx1]
      linarith
    refine mem_std_iff.2 ⟨fun v => add_nonneg (h0 _) (mul_nonneg (h0 _) (hx0 v)), hs,
      (K.isRelLowerSet_faces ht).2 (fun v hv => ?_) (support_nonempty hs)⟩
    by_contra hvt
    have a : y v.succ = 0 := by_contra fun h =>
      hvt (h2 v (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    have b : y 0 * x.1 v = 0 := by_contra fun h =>
      hvt (h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul h⟩) v
        (right_ne_zero_of_mul h))
    exact (Finset.mem_filter.1 hv).2 (by simp only [φ, a, b, add_zero])
  have hle : ∀ y ∈ L.stdRealization, ∀ z ∈ L.stdRealization, φ y = φ z → z 0 ≤ y 0 := by
    intro y hy z hz h
    obtain ⟨-, -, -, ⟨v, hv, hvs⟩, -⟩ := mem_std_iff.1 hy
    have a : y v.succ = 0 := by_contra fun h =>
      hvs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have b : y v.succ + y 0 * x.1 v = z v.succ + z 0 * x.1 v := congrFun h v
    have c := (mem_std_iff.1 hz).1 v.succ
    have d : 0 < x.1 v := (hx0 v).lt_of_ne' hv
    exact le_of_mul_le_mul_right (by linarith) d
  let F : L.stdRealization → K.stdRealization := fun y => ⟨φ y.1, hφ _ y.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro y z h
      have h' : φ y.1 = φ z.1 := congrArg Subtype.val h
      have h0 : y.1 0 = z.1 0 := le_antisymm (hle _ z.2 _ y.2 h'.symm) (hle _ y.2 _ z.2 h')
      refine Subtype.ext (funext fun i => ?_)
      induction i using Fin.cases with
      | zero => exact h0
      | succ v =>
        have b : y.1 v.succ + y.1 0 * x.1 v = z.1 v.succ + z.1 0 * x.1 v := congrFun h' v
        rw [h0] at b
        exact add_right_cancel b
    · intro w
      obtain ⟨w0, w1, hw⟩ := mem_std_iff.1 w.2
      obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun v => w.1 v / x.1 v)
        (support_nonempty hx1)
      have hu0 : 0 < x.1 u := (hx0 u).lt_of_ne' (Finset.mem_filter.1 hu).2
      obtain ⟨t, ht⟩ : ∃ t, t = w.1 u / x.1 u := ⟨_, rfl⟩
      have t0 : 0 ≤ t := by
        rw [ht]
        exact div_nonneg (w0 u) hu0.le
      have tu : t * x.1 u = w.1 u := by rw [ht, div_mul_cancel₀ _ hu0.ne']
      have htw : ∀ v, t * x.1 v ≤ w.1 v := by
        intro v
        by_cases hv : x.1 v = 0
        · rw [hv, mul_zero]
          exact w0 v
        · rw [← le_div_iff₀ ((hx0 v).lt_of_ne' hv), ht]
          exact hmin v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
      obtain ⟨y, y0, ys⟩ : ∃ y : Fin (n + 1) → ℝ, y 0 = t ∧
          ∀ v : Fin n, y v.succ = w.1 v - t * x.1 v :=
        ⟨Fin.cons t fun v => w.1 v - t * x.1 v, rfl, fun _ => rfl⟩
      have y1 : ∑ i, y i = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [ys, y0, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1, w1]
        ring
      have yn : ∀ i, 0 ≤ y i := by
        intro i
        induction i using Fin.cases with
        | zero => rw [y0]; exact t0
        | succ v => rw [ys]; exact sub_nonneg.2 (htw v)
      have hy : y ∈ L.stdRealization := by
        refine mem_std_iff.2 ⟨yn, y1, support_nonempty y1, ⟨u, (Finset.mem_filter.1 hu).2,
          fun h => (Finset.mem_filter.1 h).2 (by rw [ys, tu, sub_self])⟩, _, hw,
          fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hw0 => ?_⟩,
          fun h v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hw0 => ?_⟩⟩
        · have a := htw v
          have b := mul_nonneg t0 (hx0 v)
          refine (Finset.mem_filter.1 hv).2 ?_
          rw [ys]
          linarith
        · have a := htw v
          have c : t ≠ 0 := fun h0 => (Finset.mem_filter.1 h).2 (y0.trans h0)
          have b := mul_pos (t0.lt_of_ne' c) ((hx0 v).lt_of_ne' hv)
          linarith
      refine ⟨⟨y, hy⟩, Subtype.ext (funext fun v => ?_)⟩
      change y v.succ + y 0 * x.1 v = w.1 v
      rw [ys, y0]
      ring
  have hc : Continuous F := by
    have hv : ∀ i, Continuous fun y : L.stdRealization => y.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    change Continuous fun y : L.stdRealization => y.1 v.succ + y.1 0 * x.1 v
    exact (hv v.succ).add ((hv 0).mul continuous_const)
  haveI : CompactSpace L.stdRealization := isCompact_iff_compactSpace.1 (isCompact_std L)
  refine ⟨L, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF) hc,
    Subtype.ext (funext fun v => ?_), fun u => Subtype.ext (funext fun v => ?_)⟩
  · change (L.vertex 0).1 v.succ + (L.vertex 0).1 0 * x.1 v = x.1 v
    simp [vertex_apply, Fin.succ_ne_zero]
  · change (L.vertex u.succ).1 v.succ + (L.vertex u.succ).1 0 * x.1 v = (K.vertex u).1 v
    simp [vertex_apply, (Fin.succ_ne_zero u).symm]

/-- A triangulated space has a triangulation in which given points are vertices. -/
private theorem exists_vertices {X : Type u} [TopologicalSpace X] (T₀ : TriangulationB X)
    (P : Finset X) : ∃ T : TriangulationB X,
      ∀ x ∈ P, ∃ v, T.toHomeomorph (T.complex.vertex v) = x := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨T₀, by simp⟩
  | insert a s _ ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases ha : ∃ v, T.toHomeomorph (T.complex.vertex v) = a
    · refine ⟨T, fun x hx => ?_⟩
      obtain h | h := Finset.mem_insert.1 hx
      · rw [h]
        exact ha
      · exact hT x h
    · obtain ⟨L, h, h0, h1⟩ := exists_subdivision T.complex (T.toHomeomorph.symm a)
        fun v hv => ha ⟨v, by rw [hv, T.toHomeomorph.apply_symm_apply]⟩
      obtain ⟨T', e, he⟩ := exists_triangulation L (h.trans T.toHomeomorph)
      refine ⟨T', fun x hx => ?_⟩
      obtain hxa | hxs := Finset.mem_insert.1 hx
      · exact ⟨e 0, by
          rw [he, Homeomorph.trans_apply, h0, T.toHomeomorph.apply_symm_apply, hxa]⟩
      · obtain ⟨v, hv⟩ := hT x hxs
        exact ⟨e v.succ, by rw [he, Homeomorph.trans_apply, h1, hv]⟩

open scoped Manifold in
/-- A compact curve has finitely many boundary points. -/
private theorem finite_curve_boundary {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 1), x ∈ e.source) :
    (TopManifold.boundary 1 X).Finite := by
  have hI : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z 0 → (𝓡∂ 1) ((𝓡∂ 1).symm z) = z :=
    fun z hz => (𝓡∂ 1).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hz.le)
  have ho : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} :=
    isOpen_lt continuous_const (by fun_prop)
  let g : OpenPartialHomeomorph (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1)) :=
    { toFun := fun z => (𝓡∂ 1) z
      invFun := fun z => (𝓡∂ 1).symm z
      source := {z | 0 < z.1 0}
      target := {z | 0 < z 0}
      map_source' := fun _ hz => hz
      map_target' := fun z hz => by
        change 0 < ((𝓡∂ 1) ((𝓡∂ 1).symm z)) 0
        rw [hI z hz]
        exact hz
      left_inv' := fun z _ => (𝓡∂ 1).left_inv z
      right_inv' := fun z hz => hI z hz
      open_source := ho.preimage (𝓡∂ 1).continuous
      open_target := ho
      continuousOn_toFun := (𝓡∂ 1).continuous.continuousOn
      continuousOn_invFun := (𝓡∂ 1).continuous_symm.continuousOn }
  have h2 : ∀ (e : OpenPartialHomeomorph X (EuclideanHalfSpace 1)) (y : X), y ∈ e.source →
      y ∈ TopManifold.boundary 1 X → (e y).1 0 = 0 := by
    intro e y hy hb
    by_contra h
    have hpos : 0 < (e y).1 0 := lt_of_le_of_ne (e y).2 (Ne.symm h)
    have hs : y ∈ (e.trans g).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hy, hpos⟩
    exact TopManifold.notMem_boundary_of_mem_source (e.trans g) hs hb
  choose c hc using hX
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => (c x).source)
    fun x _ => (c x).open_source.mem_nhds (hc x)
  have hfin : ∀ x, ((c x).source ∩ TopManifold.boundary 1 X).Finite := fun x =>
    Set.Subsingleton.finite fun y hy z hz => (c x).injOn hy.1 hz.1 (Subtype.ext (by
      ext i
      rw [Subsingleton.elim i 0]
      exact (h2 _ y hy.1 hy.2).trans (h2 _ z hz.1 hz.2).symm))
  refine (t.finite_toSet.biUnion fun x _ => hfin x).subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact mem_iUnion₂.2 ⟨x, hx, hyx, hy⟩

/-- A point in a chart to the line lies in a chart to the half-line. -/
private theorem exists_halfSpace_chart {X : Type*} [TopologicalSpace X]
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 1))) {x : X} (hx : x ∈ Φ.source) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 1), x ∈ e.source := by
  let I := modelWithCornersEuclideanHalfSpace 1
  have key : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z 0 → I (I.symm z) = z := fun z hz =>
    I.right_inv ⟨⟨z, hz.le⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin 1), 0 < q 0 :=
    ⟨WithLp.toLp 2 fun _ => 1, (zero_lt_one : (0 : ℝ) < 1)⟩
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 1), 0 < (Φ x + d) 0 :=
    ⟨q - Φ x, by rw [add_sub_cancel]; exact hq⟩
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 := by
    first
    | fun_prop
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have ha : Continuous fun y : EuclideanSpace ℝ (Fin 1) => y + d :=
    continuous_id.add continuous_const
  have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 1) => I.symm (y + d) :=
    I.continuous_symm.comp ha
  have h2 : Continuous fun y : EuclideanHalfSpace 1 => I y - d :=
    I.continuous.sub continuous_const
  let g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1) :=
    { toFun := fun y => I.symm (y + d)
      invFun := fun y => I y - d
      source := {y : EuclideanSpace ℝ (Fin 1) | 0 < (y + d) 0}
      target := {y : EuclideanHalfSpace 1 | 0 < (I y) 0}
      map_source' := fun y hy => by
        change 0 < (I (I.symm (y + d))) 0
        rw [key (y + d) hy]
        exact hy
      map_target' := fun y hy => by
        change 0 < (I y - d + d) 0
        rw [sub_add_cancel]
        exact hy
      left_inv' := fun y hy => by
        change I (I.symm (y + d)) - d = y
        rw [key (y + d) hy, add_sub_cancel_right]
      right_inv' := fun y _ => by
        change I.symm (I y - d + d) = y
        rw [sub_add_cancel]
        exact I.left_inv y
      open_source := isOpen_lt continuous_const (h0.comp ha)
      open_target := isOpen_lt continuous_const (h0.comp I.continuous)
      continuousOn_toFun := h1.continuousOn
      continuousOn_invFun := h2.continuousOn }
  refine ⟨Φ.trans g, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, hd⟩

/-- **Triangulations of stratified curves.**  A compact stratified manifold with boundary of
dimension one has a triangulation in which given points are vertices and each open simplex lies in a
stratum. -/
theorem exists_curve_triangulation (M : MfdWithBoundary.{u} 1) [CompactSpace M.carrier]
    {P : Set M.carrier} (hP : P.Finite) : ∃ T : TriangulationB M.carrier,
      (∀ x ∈ P, ∃ v, T.toHomeomorph (T.complex.vertex v) = x) ∧ T.InStrata M.strat.stratum := by
  classical
  obtain ⟨T₀⟩ : Nonempty (TriangulationB M.carrier) := by
    have hb : (TopManifold.boundary 1 M.carrier).Finite := finite_curve_boundary (by
      obtain ⟨-, -, hM⟩ := M.strat.isTopologicalManifold
      intro x
      rcases hM x with ⟨Φ, hx⟩ | ⟨_, Φ, hx, -⟩
      · exact exists_halfSpace_chart Φ hx
      · exact ⟨Φ, hx⟩)
    obtain ⟨k, f, hf, hfr⟩ := hb.fin_param
    let K : AbstractSimplicialComplex (Fin k) :=
      { faces := {s | ∃ i, s = {i}}
        isRelLowerSet_faces := by
          rintro _ ⟨i, rfl⟩
          exact ⟨Finset.singleton_nonempty i, fun b hb hne =>
            ⟨i, (Finset.subset_singleton_iff.1 hb).resolve_left hne.ne_empty⟩⟩
        singleton_mem := fun i => ⟨i, rfl⟩ }
    have hK : Function.Bijective K.vertex := by
      refine ⟨fun i j hij => ?_, fun x => ?_⟩
      · by_contra h
        have h1 := congrArg (fun x : K.stdRealization => x.1 i) hij
        simp [vertex_apply, h] at h1
      · obtain ⟨-, hx1, i, hi⟩ := mem_std_iff.1 x.2
        have h1 : x.1 i = 1 :=
          (Fintype.sum_eq_single i fun v hv => by_contra fun h0 => hv (Finset.mem_singleton.1
            (hi.subset (Finset.mem_filter.2 ⟨Finset.mem_univ v, h0⟩)))).symm.trans hx1
        exact ⟨i, (eq_vertex_of_apply_eq_one K h1).symm⟩
    let h : Fin k ≃ₜ K.stdRealization :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hK)
        continuous_of_discreteTopology
    obtain ⟨S, -⟩ := exists_triangulation K h.symm
    have hc : Topology.IsClosedEmbedding f :=
      Continuous.isClosedEmbedding continuous_of_discreteTopology hf
    obtain ⟨T, -⟩ := @TriangulationB.exists_curve_extension M.carrier (Fin k) _ _ _
      M.strat.isTopologicalManifold S _ hc.isEmbedding hfr
    exact ⟨T⟩
  obtain ⟨k, f, hf, hfr⟩ := (M.finite_stratum_zero.union hP).fin_param
  obtain ⟨T, hT⟩ := exists_vertices T₀ (Finset.univ.image f)
  choose e he using fun i => hT (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
  refine ⟨T, fun x hx => ?_, fun s _ => ?_⟩
  · obtain ⟨i, rfl⟩ := hfr.superset (Or.inr hx)
    exact ⟨_, he i⟩
  by_cases h : ∃ x ∈ M.strat.stratum 0, (T.toHomeomorph.symm x).1 ∈ openSimplex s
  · obtain ⟨x, hx, hxs⟩ := h
    obtain ⟨i, hi⟩ := hfr.superset (Or.inl hx)
    rw [← hi, ← he, T.toHomeomorph.symm_apply_apply] at hxs
    have hs (v) (hv : v ≠ e i) : v ∉ s := fun hvs => (hxs.2.1 v hvs).ne' (by
      rw [vertex_apply, if_neg hv])
    refine ⟨0, fun y hy => ?_⟩
    have hy1 : (T.toHomeomorph.symm y : Fin T.numVertices → ℝ) (e i) = 1 :=
      (Fintype.sum_eq_single (e i) fun v hv => hy.1 v (hs v hv)).symm.trans
        (T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm y).2).2
    have h1 := eq_vertex_of_apply_eq_one T.complex hy1
    rwa [← T.toHomeomorph.apply_symm_apply y, h1, he, hi]
  · refine ⟨1, fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := M.strat.exists_mem_stratum y
    have h1 : j ≤ 1 := not_lt.1 fun h1 => by
      rw [Stratification.stratum_eq_empty _ h1] at hj
      exact hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [(h ⟨y, hj, hy⟩).elim, hj]

end OrientedStratified.MfdWithBoundary
