/-
The CW structure of a triangulated space, and the vanishing of its homology above the dimension.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Topology.SimplexToClosedBallBijective
import Canon.Lemmas.Triangulation.LocalClass
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The homology of a triangulated space vanishes above its dimension

A triangulation `T` of a space `X` makes `X` a finite CW complex: the cells of dimension `n` are
the simplices of `T` with `n + 1` vertices, and the characteristic map of a simplex is its
singular simplex, reparametrised by the closed unit ball through the radial homeomorphism between
the standard simplex and the ball.  The comparison of singular homology with the skeleta of a CW
complex then shows that the singular homology of `X` vanishes in every degree greater than the
dimension of `T`.  For a triangulated manifold the dimension of `T` is at most that of the
manifold, by invariance of dimension.

## Main definitions

* `TriangulationB.Simplex.cellMap`: the characteristic map of a simplex, a partial equivalence
  between `ℝ^n` and the space defined on the open unit ball.
* `TriangulationB.cwComplex`: the CW structure of a triangulated space.

## Main results

* `TriangulationB.subsingleton_homology_of_card_le`,
  `TriangulationB.subsingleton_singularHomology_of_card_le`: if every simplex of a triangulation of
  `X` has at most `d + 1` vertices, then `H_k(X) = 0` for `k > d`.
* `TriangulationB.card_le_of_chartedSpace`: a simplex of a triangulation of an `n`-manifold has at
  most `n + 1` vertices.
-/

universe u v

open Set Metric Topology AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-! ### The characteristic maps of the simplices -/

/-- The `i`-th face of the singular simplex of a simplex of a triangulation is the singular
simplex of its `i`-th face. -/
theorem Simplex.toSingular_stdFace (s : T.Simplex (d + 1)) (i : Fin (d + 2))
    (x : stdSimplex ℝ (Fin (d + 1))) : s.toSingular (stdFace i x) = (s.face i).toSingular x := by
  simp only [Simplex.toSingular, ContinuousMap.coe_mk]
  congr 2
  show (stdSimplex.map s.vertex (stdSimplex.map i.succAbove x) : Fin T.numVertices → ℝ) = _
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => (stdSimplex.map f x : Fin T.numVertices → ℝ))
    (funext fun j => (s.face_vertex i j).symm)

/-- The characteristic map of a simplex of a triangulation, on the closed unit ball: the radial
parametrisation of the standard simplex by the ball, followed by the singular simplex. -/
noncomputable def Simplex.ballMap (s : T.Simplex d) : C(closedBall (0 : Fin d → ℝ) 1, X) :=
  s.toSingular.comp ⟨(stdSimplex.toClosedBallHomeomorph d).symm,
    (stdSimplex.toClosedBallHomeomorph d).symm.continuous⟩

/-- The characteristic map of a simplex is a topological embedding of the closed ball. -/
theorem Simplex.isEmbedding_ballMap (s : T.Simplex d) : IsEmbedding s.ballMap :=
  s.isEmbedding_toSingular.comp (stdSimplex.toClosedBallHomeomorph d).symm.isEmbedding

/-- The characteristic map of a simplex at the image of a point of the standard simplex under the
radial parametrisation. -/
theorem Simplex.ballMap_toClosedBall (s : T.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))) :
    s.ballMap (stdSimplex.toClosedBall d x) = s.toSingular x :=
  congrArg s.toSingular ((stdSimplex.toClosedBallHomeomorph d).symm_apply_apply x)

/-- Every value of the characteristic map of a simplex is a value of the singular simplex, at a
point whose coordinates are all positive exactly when the point of the ball is interior. -/
theorem Simplex.exists_ballMap_eq (s : T.Simplex d) (y : closedBall (0 : Fin d → ℝ) 1) :
    ∃ x : stdSimplex ℝ (Fin (d + 1)), stdSimplex.toClosedBall d x = y ∧
      s.ballMap y = s.toSingular x :=
  ⟨(stdSimplex.toClosedBallHomeomorph d).symm y,
    (stdSimplex.toClosedBallHomeomorph d).apply_symm_apply y, rfl⟩

/-- The characteristic map of a simplex, extended to the whole of `ℝ^d` by a constant outside the
closed unit ball. -/
noncomputable def Simplex.cellFun (s : T.Simplex d) (y : Fin d → ℝ) : X :=
  open Classical in
  if h : y ∈ closedBall (0 : Fin d → ℝ) 1 then s.ballMap ⟨y, h⟩
  else s.ballMap ⟨0, mem_closedBall_self zero_le_one⟩

/-- On the closed unit ball the extended characteristic map is the characteristic map. -/
theorem Simplex.cellFun_coe (s : T.Simplex d) (y : closedBall (0 : Fin d → ℝ) 1) :
    s.cellFun y = s.ballMap y := by
  unfold Simplex.cellFun
  rw [dif_pos y.2]

/-- The extended characteristic map of a simplex is continuous on the closed unit ball. -/
theorem Simplex.continuousOn_cellFun (s : T.Simplex d) :
    ContinuousOn s.cellFun (closedBall (0 : Fin d → ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0 : Fin d → ℝ) 1).domRestrict s.cellFun = s.ballMap :=
    funext fun y => s.cellFun_coe y
  rw [h]
  exact s.ballMap.continuous

/-- The extended characteristic map of a simplex is injective on the closed unit ball. -/
theorem Simplex.injOn_cellFun (s : T.Simplex d) :
    InjOn s.cellFun (closedBall (0 : Fin d → ℝ) 1) := by
  intro y hy z hz h
  have h1 := s.cellFun_coe ⟨y, hy⟩
  have h2 := s.cellFun_coe ⟨z, hz⟩
  simp only at h1 h2
  rw [h1, h2] at h
  exact congrArg Subtype.val (s.isEmbedding_ballMap.injective h)

/-- The characteristic map of a simplex as a partial equivalence between `ℝ^d` and the space,
defined on the open unit ball. -/
noncomputable def Simplex.cellMap (s : T.Simplex d) : PartialEquiv (Fin d → ℝ) X :=
  (s.injOn_cellFun.mono ball_subset_closedBall).toPartialEquiv s.cellFun (ball 0 1)

/-- The characteristic map of a simplex, as a partial equivalence, is defined on the open unit
ball. -/
theorem Simplex.cellMap_source (s : T.Simplex d) : s.cellMap.source = ball 0 1 :=
  rfl

/-- The inverse of the characteristic map of a simplex is continuous on the open simplex. -/
theorem Simplex.continuousOn_cellMap_symm (s : T.Simplex d) :
    ContinuousOn s.cellMap.symm s.cellMap.target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ x : s.cellMap.target, s.cellMap.symm x ∈ closedBall (0 : Fin d → ℝ) 1 :=
    fun x => ball_subset_closedBall (s.cellMap.map_target x.2)
  have hk : Continuous fun x : s.cellMap.target =>
      (⟨s.cellMap.symm x, hmem x⟩ : closedBall (0 : Fin d → ℝ) 1) := by
    rw [s.isEmbedding_ballMap.isInducing.continuous_iff]
    have h : (s.ballMap ∘ fun x : s.cellMap.target =>
        (⟨s.cellMap.symm x, hmem x⟩ : closedBall (0 : Fin d → ℝ) 1)) = Subtype.val := by
      funext x
      have h1 := s.cellFun_coe ⟨s.cellMap.symm x, hmem x⟩
      simp only at h1
      rw [Function.comp_apply, ← h1]
      exact s.cellMap.right_inv x.2
    rw [h]
    exact continuous_subtype_val
  exact continuous_subtype_val.comp hk

/-- A point of the closed cell of a simplex is a point of the singular simplex; it lies on the
open cell exactly when all its barycentric coordinates are positive. -/
theorem Simplex.cellFun_eq (s : T.Simplex d) {y : Fin d → ℝ}
    (hy : y ∈ closedBall (0 : Fin d → ℝ) 1) :
    ∃ x : stdSimplex ℝ (Fin (d + 1)), s.cellFun y = s.toSingular x ∧
      (y ∈ ball (0 : Fin d → ℝ) 1 ↔ ∀ i, 0 < x i) ∧
      (y ∈ sphere (0 : Fin d → ℝ) 1 ↔ ∃ i, x i = 0) := by
  obtain ⟨x, hx, hx'⟩ := s.exists_ballMap_eq ⟨y, hy⟩
  have h1 := s.cellFun_coe ⟨y, hy⟩
  simp only at h1
  have hy' : (stdSimplex.toClosedBall d x : Fin d → ℝ) = y := congrArg Subtype.val hx
  refine ⟨x, h1.trans hx', ?_, ?_⟩
  · rw [mem_ball_zero_iff, ← hy']
    exact stdSimplex.norm_toClosedBall_lt_one_iff d x
  · rw [mem_sphere_zero_iff_norm, ← hy']
    exact stdSimplex.norm_toClosedBall_eq_one_iff d x

/-- Every point of the singular simplex of a simplex is a point of its closed cell. -/
theorem Simplex.exists_cellFun_eq (s : T.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))) :
    ∃ y ∈ closedBall (0 : Fin d → ℝ) 1, s.cellFun y = s.toSingular x :=
  ⟨stdSimplex.toClosedBall d x, (stdSimplex.toClosedBall d x).2,
    (s.cellFun_coe _).trans (s.ballMap_toClosedBall x)⟩

/-- If points of two simplices with positive barycentric coordinates have the same image in the
space, the simplices have the same vertices. -/
theorem Simplex.coe_eq_of_toSingular_eq {d' : ℕ} {s : T.Simplex d} {s' : T.Simplex d'}
    {x : stdSimplex ℝ (Fin (d + 1))} {y : stdSimplex ℝ (Fin (d' + 1))} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (h : s.toSingular x = s'.toSingular y) : s.1 = s'.1 := by
  have key : ∀ {e e' : ℕ} {t : T.Simplex e} {t' : T.Simplex e'}
      {a : stdSimplex ℝ (Fin (e + 1))} {b : stdSimplex ℝ (Fin (e' + 1))}, (∀ i, 0 < a i) →
      t.toSingular a = t'.toSingular b → t.1 ⊆ t'.1 := by
    intro e e' t t' a b ha hab v hv
    have h1 := Simplex.map_vertex_eq_of_toSingular_eq hab
    obtain ⟨i, rfl⟩ : ∃ i, t.vertex i = v := by
      have := (Finset.range_orderEmbOfFin t.1 t.2.2) ▸ (Finset.mem_coe.2 hv)
      exact this
    by_contra hv'
    have h2 := congrFun h1 (t.vertex i)
    rw [t.map_vertex_apply] at h2
    exact (ha i).ne' (h2.trans ((AbstractSimplicialComplex.map_mem_closedFace t'.vertex
      (Finset.orderEmbOfFin_mem _ _) b).2 _ hv'))
  exact Finset.Subset.antisymm (key hx h) (key hy h.symm)

/-! ### The CW structure -/

/-- A triangulation has no simplex with more vertices than the triangulation. -/
theorem Simplex.succ_le_numVertices (s : T.Simplex d) : d + 1 ≤ T.numVertices := by
  have h := Finset.card_le_univ s.1
  rwa [s.2.2, Fintype.card_fin] at h

/-- The open cells of two different simplices are disjoint. -/
theorem Simplex.sigma_eq_of_cellFun_eq {d' : ℕ} {s : T.Simplex d} {s' : T.Simplex d'}
    {y : Fin d → ℝ} {z : Fin d' → ℝ} (hy : y ∈ ball (0 : Fin d → ℝ) 1)
    (hz : z ∈ ball (0 : Fin d' → ℝ) 1) (h : s.cellFun y = s'.cellFun z) :
    (⟨d, ULift.up s⟩ : Σ n, ULift.{u} (T.Simplex n)) = ⟨d', ULift.up s'⟩ := by
  obtain ⟨x, hx, hxb, -⟩ := s.cellFun_eq (ball_subset_closedBall hy)
  obtain ⟨x', hx', hxb', -⟩ := s'.cellFun_eq (ball_subset_closedBall hz)
  have h1 : s.1 = s'.1 :=
    Simplex.coe_eq_of_toSingular_eq (hxb.1 hy) (hxb'.1 hz) (hx.symm.trans (h.trans hx'))
  have h2 : d = d' := by
    have h3 := s.2.2
    rw [h1, s'.2.2] at h3
    omega
  subst h2
  rw [Subtype.ext h1]

/-- The **CW structure of a triangulated space**: the cells of dimension `n` are the simplices of
dimension `n`, and the characteristic map of a simplex is its singular simplex, reparametrised
radially by the closed unit ball. -/
@[reducible] noncomputable def cwComplex (T : TriangulationB X) :
    Topology.CWComplex (univ : Set X) :=
  Topology.CWComplex.mkFinite (univ : Set X) (fun n => ULift.{u} (T.Simplex n))
    (fun _ s => s.down.cellMap)
    (Filter.eventually_atTop.2 ⟨T.numVertices, fun n hn =>
      ⟨fun s => absurd s.down.succ_le_numVertices (by omega)⟩⟩)
    (fun _ => inferInstance)
    (fun _ s => s.down.cellMap_source)
    (fun _ s => s.down.continuousOn_cellFun)
    (fun _ s => s.down.continuousOn_cellMap_symm)
    (by
      rintro ⟨n, ⟨s⟩⟩ - ⟨m, ⟨t⟩⟩ - hne
      refine Set.disjoint_left.2 ?_
      rintro p ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
      exact hne (Simplex.sigma_eq_of_cellFun_eq hy hz hzy.symm))
    (by
      rintro n ⟨s⟩ y hy
      obtain ⟨x, hx, -, hxs⟩ := s.cellFun_eq (sphere_subset_closedBall hy)
      obtain ⟨i, hi⟩ := hxs.1 hy
      rcases n with _ | m
      · exfalso
        have h1 := x.2.2
        rw [Fin.sum_univ_one] at h1
        have h2 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
        rw [h2] at hi
        exact zero_ne_one (hi.symm.trans h1)
      · obtain ⟨x', rfl⟩ : x ∈ Set.range (stdFace i) := by
          rw [range_stdFace]
          exact hi
        obtain ⟨z, hz, hzx⟩ := (s.face i).exists_cellFun_eq x'
        refine Set.mem_iUnion₂.2 ⟨m, Nat.lt_succ_self m, Set.mem_iUnion.2 ⟨ULift.up (s.face i),
          z, hz, ?_⟩⟩
        exact hzx.trans ((s.toSingular_stdFace i x').symm.trans hx.symm))
    (by
      rw [Set.eq_univ_iff_forall]
      intro p
      obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective p
      obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 y.2
      have hpos : 0 < t.card := Finset.card_pos.2 (T.nonempty_of_mem t ht)
      let s : T.Simplex (t.card - 1) := ⟨t, ht, (Nat.sub_add_cancel hpos).symm⟩
      obtain ⟨x, hx⟩ := s.mem_range_toSingular hyt
      obtain ⟨z, hz, hzx⟩ := s.exists_cellFun_eq x
      exact Set.mem_iUnion.2 ⟨t.card - 1, Set.mem_iUnion.2 ⟨ULift.up s, z, hz, hzx.trans hx⟩⟩)

/-! ### Vanishing of the homology above the dimension -/

/-- **The homology of a triangulated space vanishes above the dimension of the triangulation.**
If every simplex of a triangulation of `X` has at most `d + 1` vertices, the singular homology of
`X` with coefficients in a commutative ring vanishes in every degree greater than `d`. -/
theorem subsingleton_homology_of_card_le (R : Type v) [CommRing R] (T : TriangulationB X)
    {d k : ℕ} (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (hk : d < k) :
    Subsingleton ((singularChainComplexB R X).homology k) := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  have hN : ∀ j, d + 1 ≤ j → IsEmpty (Topology.RelCWComplex.cell (univ : Set X) j) :=
    fun j hj => ⟨fun s => by
      have h1 := hT s.down.1 s.down.2.1
      rw [s.down.2.2] at h1
      omega⟩
  have hsk := Topology.CWComplex.skeletonLT_eq_of_isEmpty_cell (univ : Set X) (d + 1) hN
  have h1 := Topology.RelCWComplex.subsingleton_homology_liftedSkeletonLT R (p := (id : X → X))
    (fun m k hk => (Topology.RelCWComplex.relativeHomology_skeletonLT_succ R (univ : Set X) m).1
      k hk) (d + 1) k hk
  have h2 := (bijective_homologyMap_subtype_val_of_eq_univ R _ hsk k).2
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := h2 a
  obtain ⟨b', rfl⟩ := h2 b
  rw [@Subsingleton.elim _ h1 a' b']

/-- If every simplex of a triangulation of `X` has at most `d + 1` vertices, the integral singular
homology group `H_k(X; ℤ)` vanishes for `k > d`. -/
theorem subsingleton_singularHomology_of_card_le (T : TriangulationB X) {d k : ℕ}
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (hk : d < k) :
    Subsingleton (singularHomology ℤ k X) :=
  subsingleton_homology_of_card_le ℤ T hT hk

/-! ### The simplices of a triangulated manifold -/

/-- **A triangulation of an `n`-manifold has no simplex of dimension greater than `n`.**  If the
triangulated space is locally Euclidean of dimension `n`, every simplex has at most `n + 1`
vertices: its open cell is a continuous injective image of the open unit ball of the dimension
of the simplex, and near a point this image lies in a chart. -/
theorem card_le_of_chartedSpace {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (T : TriangulationB X) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.card ≤ n + 1 := by
  have hpos : 0 < s.card := Finset.card_pos.2 (T.nonempty_of_mem s hs)
  let σ : T.Simplex (s.card - 1) := ⟨s, hs, (Nat.sub_add_cancel hpos).symm⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (σ.cellFun 0)
  have hcont : ContinuousOn σ.cellFun (ball (0 : Fin (s.card - 1) → ℝ) 1) :=
    σ.continuousOn_cellFun.mono ball_subset_closedBall
  have hU : IsOpen (ball (0 : Fin (s.card - 1) → ℝ) 1 ∩ σ.cellFun ⁻¹' e.source) :=
    hcont.isOpen_inter_preimage isOpen_ball e.open_source
  have hne : (ball (0 : Fin (s.card - 1) → ℝ) 1 ∩ σ.cellFun ⁻¹' e.source).Nonempty :=
    ⟨0, mem_ball_self one_pos, mem_chart_source (EuclideanSpace ℝ (Fin n)) (σ.cellFun 0)⟩
  have hf : ContinuousOn (e ∘ σ.cellFun)
      (ball (0 : Fin (s.card - 1) → ℝ) 1 ∩ σ.cellFun ⁻¹' e.source) :=
    e.continuousOn.comp (hcont.mono Set.inter_subset_left) fun _ hy => hy.2
  have hinj : InjOn (e ∘ σ.cellFun)
      (ball (0 : Fin (s.card - 1) → ℝ) 1 ∩ σ.cellFun ⁻¹' e.source) := by
    intro y hy z hz h
    exact σ.injOn_cellFun (ball_subset_closedBall hy.1) (ball_subset_closedBall hz.1)
      (e.injOn hy.2 hz.2 h)
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU hne hf hinj
  rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin] at h
  omega

end TriangulationB
