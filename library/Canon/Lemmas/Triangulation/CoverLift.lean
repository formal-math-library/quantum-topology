/-
Lifts of the simplices of a triangulated space to the covering of a path transport.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Triangulation.TwistedBoundary

/-!
# Simplices lifted to the covering of a path transport

A homomorphism `β` from the fundamental group of a space `X` at `x₀` to a commutative group `G`
and a family `γ` of classes of paths from `x₀` to the points of `X` give a path transport
(`PathTransport.ofPathClasses`): a path from `x` to `y` is closed up to a loop at `x₀` by the
classes `γ x` and `γ y`.  Its covering is path connected when `β` is surjective
(`PathTransport.Cover.pathConnectedSpace_ofPathClasses`).

Over a triangulated space the covering of any path transport `τ` is a quotient covering map
(`TriangulationB.isQuotientCoveringMap_cover_base`), and every simplex has a lift to it
(`TriangulationB.exists_simplexLift`): the lifts can be chosen so that the lift of a face of a
simplex `s` that contains the least vertex of `s` is the face of the lift, and the lift of the
face opposite the least vertex is the face of the lift moved by the transport of the edge from
the least vertex of `s` to the next one.  The second relation comes from following a lift along
the edge: a lift of `s` that starts at the group element `1` over the least vertex reaches the
next vertex at the transport of the edge between them (`TriangulationB.Simplex.lift_vertex_one`).
-/

open AlgebraicTopology

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {G : Type v} [CommGroup G]

/-- The path transport of a homomorphism `β` from the fundamental group at `x₀` to a commutative
group and of a family `γ` of classes of paths from `x₀` to the points of the space: the
transport of a path `δ` from `x` to `y` is the value of `β` at the class of the loop that runs
along `γ x`, along `δ` and back along `γ y`. -/
noncomputable def ofPathClasses (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) : PathTransport X G where
  toFun {x y} δ := β (FundamentalGroup.fromPath
    ((γ x).trans ((Path.Homotopic.Quotient.mk δ).trans (γ y).symm)))
  map_trans {x y z} δ δ' := by
    have h : (γ x).trans ((Path.Homotopic.Quotient.mk (δ.trans δ')).trans (γ z).symm) =
        ((γ x).trans ((Path.Homotopic.Quotient.mk δ).trans (γ y).symm)).trans
          ((γ y).trans ((Path.Homotopic.Quotient.mk δ').trans (γ z).symm)) := by
      rw [Path.Homotopic.Quotient.mk_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (γ y).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    have h' : ∀ q q' : Path.Homotopic.Quotient x₀ x₀, FundamentalGroup.fromPath (q.trans q') =
        FundamentalGroup.fromPath q' * FundamentalGroup.fromPath q := fun _ _ => rfl
    rw [h, h', map_mul, mul_comm]
  map_homotopic {x y δ δ'} h := by
    rw [Path.Homotopic.Quotient.eq.mpr h]

/-- The covering of the path transport of a surjective homomorphism `β` and of classes of paths
`γ` is path connected. -/
theorem Cover.pathConnectedSpace_ofPathClasses (β : FundamentalGroup X x₀ →* G)
    (hβ : Function.Surjective β) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    PathConnectedSpace (ofPathClasses β γ).Cover := by
  have key : ∀ e : (ofPathClasses β γ).Cover,
      Joined (⟨x₀, 1⟩ : (ofPathClasses β γ).Cover) e := by
    rintro ⟨y, g⟩
    obtain ⟨ℓ, rfl⟩ := hβ g
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective
      ((γ x₀).symm.trans ((FundamentalGroup.toPath ℓ).trans (γ y)))
    have hval : (ofPathClasses β γ).toFun δ = β ℓ := by
      change β (FundamentalGroup.fromPath
        ((γ x₀).trans ((Path.Homotopic.Quotient.mk δ).trans (γ y).symm))) = β ℓ
      rw [hδ]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    refine ⟨⟨⟨Cover.liftFun (ofPathClasses β γ) δ 1, Cover.continuous_liftFun δ 1⟩,
      ?_, ?_⟩⟩
    · exact Cover.liftFun_zero δ 1
    · change Cover.liftFun (ofPathClasses β γ) δ 1 1 = _
      rw [Cover.liftFun_one, hval, one_mul]
  exact ⟨⟨⟨x₀, 1⟩⟩, fun e e' => (key e).symm.trans (key e')⟩

end PathTransport

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] (T : TriangulationB X) {G : Type v} [Group G]
  (τ : PathTransport X G)

include T in
/-- Over a triangulated space, the projection of the covering of a path transport is a quotient
covering map for the action of the group. -/
theorem isQuotientCoveringMap_cover_base :
    IsQuotientCoveringMap (PathTransport.Cover.base : τ.Cover → X) G := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  have := T.finite_cwComplex
  have := Topology.CWComplex.locallyPathConnectedSpace X
  exact PathTransport.Cover.isQuotientCoveringMap_base Topology.CWComplex.semilocallySimplyConnected

section Simplex

variable {T} {d : ℕ}

/-- The singular simplex of a simplex of a triangulation sends the `k`-th vertex of the standard
simplex to the `k`-th vertex of the simplex, as a point of the triangulated space. -/
theorem Simplex.toSingular_stdSimplex_vertex (s : T.Simplex d) (k : Fin (d + 1)) :
    s.toSingular (stdSimplex.vertex k) = T.vertex (s.vertex k) := by
  classical
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  exact congrArg Subtype.val (stdSimplex.map_vertex (S := ℝ) s.vertex k)

/-- The singular simplex of a simplex of a triangulation sends the point at time `t` of the
straight segment of the standard simplex from the vertex `0` to the vertex `1` to the point at
time `t` of the edge path between the two least vertices of the simplex. -/
theorem Simplex.toSingular_eq_edgePath (s : T.Simplex (d + 1))
    (h : {(s.vertex 0 : Fin T.numVertices), s.vertex 1} ∈ T.complex.faces) (t : unitInterval)
    (x : stdSimplex ℝ (Fin (d + 2)))
    (hx : (x : Fin (d + 2) → ℝ) =
      (1 - (t : ℝ)) • (Pi.single 0 1 : Fin (d + 2) → ℝ) + (t : ℝ) • Pi.single 1 1) :
    s.toSingular x = T.edgePath h t := by
  classical
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) =
    (1 - (t : ℝ)) • (T.complex.vertex (s.vertex 0) : Fin T.numVertices → ℝ) +
      (t : ℝ) • (T.complex.vertex (s.vertex 1) : Fin T.numVertices → ℝ)
  rw [stdSimplex.map_coe, hx, map_add, map_smul, map_smul,
    AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
    ← stdSimplex.vertex_coe (S := ℝ) (0 : Fin (d + 2)),
    ← stdSimplex.vertex_coe (S := ℝ) (1 : Fin (d + 2)), ← stdSimplex.map_coe,
    ← stdSimplex.map_coe, stdSimplex.map_vertex, stdSimplex.map_vertex]
  rfl

/-- A lift of a simplex of a triangulated space to the covering of a path transport that sends
the vertex `0` of the standard simplex to the point with group element `1` sends the vertex `1`
to the point whose group element is the transport of the edge between the two least vertices
of the simplex. -/
theorem Simplex.lift_vertex_one (s : T.Simplex (d + 1))
    (h : {(s.vertex 0 : Fin T.numVertices), s.vertex 1} ∈ T.complex.faces)
    (F : C(stdSimplex ℝ (Fin (d + 2)), τ.Cover)) (hF : ∀ x, (F x).base = s.toSingular x)
    (h0 : F (stdSimplex.vertex 0) = ⟨T.vertex (s.vertex 0), 1⟩) :
    F (stdSimplex.vertex 1) = ⟨T.vertex (s.vertex 1), τ.toFun (T.edgePath h)⟩ := by
  classical
  have cov : IsCoveringMap (PathTransport.Cover.base : τ.Cover → X) :=
    (T.isQuotientCoveringMap_cover_base τ).isCoveringMap
  have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • (Pi.single 0 1 : Fin (d + 2) → ℝ) +
      (t : ℝ) • Pi.single 1 1 ∈ stdSimplex ℝ (Fin (d + 2)) := fun t =>
    convex_stdSimplex ℝ (Fin (d + 2)) (single_mem_stdSimplex ℝ 0) (single_mem_stdSimplex ℝ 1)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have hcont : Continuous fun t : unitInterval =>
      (⟨_, hmem t⟩ : stdSimplex ℝ (Fin (d + 2))) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have key := cov.eq_of_comp_eq (g₁ := fun t : unitInterval => F ⟨_, hmem t⟩)
    (g₂ := PathTransport.Cover.liftFun τ (T.edgePath h) 1) (F.continuous.comp hcont)
    (PathTransport.Cover.continuous_liftFun _ _)
    (funext fun t => (hF _).trans (s.toSingular_eq_edgePath h t _ rfl)) 0 (by
      rw [PathTransport.Cover.liftFun_zero, ← h0]
      refine congrArg F (Subtype.ext ?_)
      simp)
  have h1 := congrFun key 1
  rw [PathTransport.Cover.liftFun_one, one_mul] at h1
  rw [← h1]
  refine congrArg F (Subtype.ext ?_)
  simp

end Simplex

/-- **Lifts of the simplices to the covering of a path transport.**  The simplices of a
triangulated space have lifts `L d s` to the covering of a path transport `τ` such that, for a
simplex `s` of dimension `d + 1`, the `i`-th face of the lift of `s` is the lift of the `i`-th
face of `s` for `i ≠ 0`, and the `0`-th face of the lift of `s` is the lift of the `0`-th face
of `s` moved by the transport of the edge from the least vertex of `s` to the next one. -/
theorem exists_simplexLift :
    ∃ L : ∀ d, T.Simplex d → C(stdSimplex ℝ (Fin (d + 1)), τ.Cover),
      (∀ d (s : T.Simplex d) (x : stdSimplex ℝ (Fin (d + 1))),
        (L d s x).base = s.toSingular x) ∧
      (∀ d (s : T.Simplex (d + 1)) (i : Fin (d + 2)), i ≠ 0 →
        ∀ x : stdSimplex ℝ (Fin (d + 1)), L (d + 1) s (stdFace i x) = L d (s.face i) x) ∧
      ∀ d (s : T.Simplex (d + 1)) (h : {(s.vertex 0 : Fin T.numVertices), s.vertex 1} ∈
          T.complex.faces) (x : stdSimplex ℝ (Fin (d + 1))),
        L (d + 1) s (stdFace 0 x) = τ.toFun (T.edgePath h) • L d (s.face 0) x := by
  classical
  have cov : IsCoveringMap (PathTransport.Cover.base : τ.Cover → X) :=
    (T.isQuotientCoveringMap_cover_base τ).isCoveringMap
  have hpre : ∀ d, PreconnectedSpace (stdSimplex ℝ (Fin (d + 1))) := fun d =>
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (d + 1))).isPreconnected
  have hex : ∀ d (s : T.Simplex d), ∃ F : C(stdSimplex ℝ (Fin (d + 1)), τ.Cover),
      F (stdSimplex.vertex 0) = ⟨T.vertex (s.vertex 0), 1⟩ ∧
        ∀ x, (F x).base = s.toSingular x := by
    intro d s
    have : ContractibleSpace (stdSimplex ℝ (Fin (d + 1))) :=
      (convex_stdSimplex ℝ (Fin (d + 1))).contractibleSpace
        ⟨_, single_mem_stdSimplex ℝ (0 : Fin (d + 1))⟩
    have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (d + 1))) :=
      (convex_stdSimplex ℝ (Fin (d + 1))).locallyPathConnectedSpace
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := cov.existsUnique_continuousMap_lifts s.toSingular
      (stdSimplex.vertex 0) ⟨T.vertex (s.vertex 0), 1⟩ (s.toSingular_stdSimplex_vertex 0).symm
    exact ⟨F, h1, fun x => congrFun h2 x⟩
  choose L hL0 hLb using hex
  refine ⟨L, hLb, fun d s i hi x => ?_, fun d s h x => ?_⟩
  · have := hpre d
    refine congrFun (cov.eq_of_comp_eq (g₁ := fun x => L (d + 1) s (stdFace i x))
      (g₂ := L d (s.face i)) ((L (d + 1) s).continuous.comp (stdFace i).continuous)
      (L d (s.face i)).continuous (funext fun y => ?_) (stdSimplex.vertex 0) ?_) x
    · exact (hLb _ _ _).trans ((s.toSingular_stdFace i y).trans (hLb _ _ _).symm)
    · change L (d + 1) s (stdFace i (stdSimplex.vertex 0)) = L d (s.face i) (stdSimplex.vertex 0)
      have hv : stdFace i (stdSimplex.vertex (0 : Fin (d + 1))) = stdSimplex.vertex 0 :=
        (stdSimplex.map_vertex _ _).trans (by rw [Fin.succAbove_ne_zero_zero hi])
      rw [hv, hL0, hL0, s.face_vertex, Fin.succAbove_ne_zero_zero hi]
  · have := hpre d
    refine congrFun (cov.eq_of_comp_eq (g₁ := fun x => L (d + 1) s (stdFace 0 x))
      (g₂ := fun x => τ.toFun (T.edgePath h) • L d (s.face 0) x)
      ((L (d + 1) s).continuous.comp (stdFace 0).continuous)
      ((continuous_const_smul _).comp (L d (s.face 0)).continuous) (funext fun y => ?_)
      (stdSimplex.vertex 0) ?_) x
    · exact (hLb _ _ _).trans ((s.toSingular_stdFace 0 y).trans (hLb _ _ _).symm)
    · change L (d + 1) s (stdFace 0 (stdSimplex.vertex 0)) =
        τ.toFun (T.edgePath h) • L d (s.face 0) (stdSimplex.vertex 0)
      have hv : stdFace 0 (stdSimplex.vertex (0 : Fin (d + 1))) = stdSimplex.vertex 1 :=
        stdSimplex.map_vertex _ _
      rw [hv, s.lift_vertex_one τ h (L (d + 1) s) (hLb _ _) (hL0 _ _), hL0, s.face_vertex]
      ext
      · rfl
      · exact (mul_one _).symm

end TriangulationB
