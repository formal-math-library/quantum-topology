/-
Lifts of the simplices of a triangulated space through a simply connected covering.
-/
import Canon.Lemmas.Triangulation.UniversalChains.CoverLabels
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifted simplices in a simply connected covering space

Let a triangulated space be a retract of a space covered by a simply connected space. Every lifted
vertex gives a point of the covering space, the end of the lift of a loop followed by the chosen
path, and every lifted simplex gives the lift of the simplex through that point. The faces of the
lifts are lifts, and the point of a lifted vertex has that vertex as label.

* `TriangulationB.exists_coverLifts`: the lifts.
* `TriangulationB.exists_simplexLifts`: the lifts in a covering convex set.
-/

open SingularSubdivision

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] (T : TriangulationB X)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- A simplex as a singular simplex sends a vertex to the vertex. -/
theorem Simplex.toSingular_apply_vertex {T : TriangulationB X} {n : ℕ} (s : T.Simplex n)
    (k : Fin (n + 1)) : s.toSingular (stdSimplex.vertex k) = T.vertex (s.vertex k) := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change ((stdSimplex.map s.vertex (stdSimplex.vertex k) : stdSimplex ℝ (Fin T.numVertices)) :
    Fin T.numVertices → ℝ) = _
  rw [stdSimplex.map_vertex, AbstractSimplicialComplex.coe_vertex]
  rfl

/-- The segment between two vertices of the standard simplex. -/
noncomputable def simplexSegment {n : ℕ} (a b : Fin (n + 1)) :
    Path (stdSimplex.vertex a : Splx n) (stdSimplex.vertex b) where
  toFun t := ⟨(1 - (t : ℝ)) • (stdSimplex.vertex a : Splx n).1 +
      (t : ℝ) • (stdSimplex.vertex b : Splx n).1,
    convex_stdSimplex ℝ _ (stdSimplex.vertex a).2 (stdSimplex.vertex b).2 (sub_nonneg.2 t.2.2)
      t.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The segment between two vertices of the standard simplex maps to the edge between them. -/
theorem Simplex.toSingular_segment {T : TriangulationB X} {n : ℕ} (s : T.Simplex n)
    (a b : Fin (n + 1)) (h : {s.vertex a, s.vertex b} ∈ T.complex.faces) (t : unitInterval) :
    s.toSingular (simplexSegment a b t) = T.edgePath h t := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change ((stdSimplex.map s.vertex (simplexSegment a b t) : stdSimplex ℝ (Fin T.numVertices)) :
    Fin T.numVertices → ℝ) = (1 - (t : ℝ)) • (T.complex.vertex (s.vertex a) : Fin _ → ℝ) +
      (t : ℝ) • (T.complex.vertex (s.vertex b) : Fin _ → ℝ)
  rw [stdSimplex.map_coe, AbstractSimplicialComplex.coe_vertex,
    AbstractSimplicialComplex.coe_vertex]
  rw [show (⇑(simplexSegment a b t) : Fin (n + 1) → ℝ) = (1 - (t : ℝ)) •
      (⇑(stdSimplex.vertex a : Splx n)) + (t : ℝ) • (⇑(stdSimplex.vertex b : Splx n)) from rfl,
    stdSimplex.vertex_coe, stdSimplex.vertex_coe, map_add, map_smul, map_smul,
    FunOnFinite.linearMap_piSingle, FunOnFinite.linearMap_piSingle]

/-- Maps respect the composition of classes of paths. -/
theorem _root_.Path.Homotopic.Quotient.map_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) (f : C(X, Y)) :
    (a.trans b).map f = (a.map f).trans (b.map f) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans a b f.continuous)

section Cover

variable {E' : Type*} [TopologicalSpace E'] [SimplyConnectedSpace E'] {p : C(E', Y)}
  (hp : IsCoveringMap p) (i : C(X, Y)) (r : C(Y, X)) (hri : ∀ x, r (i x) = x) {x₀ : X} (e₀ : E')
  (he₀ : p e₀ = i x₀) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

include hri in
/-- Every path to the end of a lift lies over the class that is lifted. -/
theorem map_eq_of_monodromy (hf : (r.comp p) e₀ = x₀) {x : X}
    (G : Path.Homotopic.Quotient x₀ x) (h : (r.comp p) (hp.monodromy (G.map i) ⟨e₀, he₀⟩).1 = x)
    (Q : Path e₀ (hp.monodromy (G.map i) ⟨e₀, he₀⟩).1) :
    (Path.Homotopic.Quotient.mk (Q.map (r.comp p).continuous)).cast hf.symm rfl =
      G.cast rfl h := by
  induction G using Path.Homotopic.Quotient.ind with
  | mk q =>
    have hΓ : p e₀ = i x₀ := he₀
    let Γ : Path e₀ (hp.monodromy ((Path.Homotopic.Quotient.mk q).map i) ⟨e₀, he₀⟩).1 :=
      ⟨hp.liftPath ((q.map i.continuous) : C(unitInterval, Y)) e₀ (by simp [hΓ]),
        hp.liftPath_zero .., rfl⟩
    rw [Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic Q Γ).map (r.comp p))]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    have hl : p (Γ t) = i (q t) := congr_fun
      (hp.liftPath_lifts ((q.map i.continuous) : C(unitInterval, Y)) e₀ (by simp [hΓ])) t
    exact (congrArg r hl).trans (hri (q t))

include hp hri he₀ in
/-- **Lifted simplices in a simply connected covering.** There are lifts of the simplices, one for
every lifted simplex, whose faces are the lifts of the faces and whose vertices have the lifted
vertices as labels. -/
theorem exists_coverLifts (hf : (r.comp p) e₀ = x₀) :
    ∃ L : ∀ n, T.Simplex n → FundamentalGroup X x₀ → C(Splx n, E'),
      (∀ n s g t, r (p (L n s g t)) = s.toSingular t) ∧
      (∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
        L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g)) ∧
      ∀ (s : T.Simplex 0) g, T.coverLabel (r.comp p) e₀ hf γ (L 0 s g (stdSimplex.vertex 0)) =
        (s.vertex 0, g) := by
  classical
  have hsc : ∀ n : ℕ, SimplyConnectedSpace (Splx n) := fun n =>
    have := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex 0 : Splx n).2⟩
    inferInstance
  have hlpc : ∀ n : ℕ, LocallyPathConnectedSpace (Splx n) := fun n =>
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  let G : ∀ v : Fin T.numVertices, FundamentalGroup X x₀ →
      Path.Homotopic.Quotient (i x₀) (i (T.vertex v)) :=
    fun v g => ((FundamentalGroup.toPath g).trans (γ (T.vertex v))).map i
  let q : ∀ (v : Fin T.numVertices), FundamentalGroup X x₀ → p ⁻¹' {i (T.vertex v)} :=
    fun v g => hp.monodromy (G v g) ⟨e₀, he₀⟩
  choose L hL0 hLp using fun n (s : T.Simplex n) (g : FundamentalGroup X x₀) =>
    (hp.existsUnique_continuousMap_lifts (i.comp s.toSingular) (stdSimplex.vertex 0 : Splx n)
      (q (s.vertex 0) g).1 ((q (s.vertex 0) g).2.trans
        (congrArg i (s.toSingular_apply_vertex 0)).symm)).exists
  have hpL : ∀ n s g t, p (L n s g t) = i (s.toSingular t) := fun n s g t =>
    congr_fun (hLp n s g) t
  have hvert : ∀ n (s : T.Simplex n) g (k : Fin (n + 1)),
      L n s g (stdSimplex.vertex k) =
        (q (s.vertex k) (T.edgeLoop γ (s.vertex 0) (s.vertex k) * g)).1 := by
    intro n s g k
    have he := T.pair_mem_faces s.2.1 (s.vertex_mem 0) (s.vertex_mem k)
    let seg : Path (stdSimplex.vertex 0 : Splx n) (stdSimplex.vertex k) := simplexSegment 0 k
    have hk : p (L n s g (stdSimplex.vertex k)) = i (T.vertex (s.vertex k)) := by
      rw [hpL, s.toSingular_apply_vertex]
    have key : hp.monodromy ((Path.Homotopic.Quotient.mk (T.edgePath he)).map i)
        (q (s.vertex 0) g) =
        ⟨L n s g (stdSimplex.vertex k), hk⟩ := by
      refine hp.monodromy_eq_of_map_eq
        ((Path.Homotopic.Quotient.mk (seg.map (L n s g).continuous)).cast (hL0 n s g).symm rfl) ?_
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      exact (hpL n s g (seg t)).trans (congrArg i (s.toSingular_segment 0 k he t))
    refine (congrArg Subtype.val key).symm.trans (congrArg Subtype.val ?_)
    simp only [q]
    rw [← hp.monodromy_trans_apply]
    congr 1
    simp only [G, ← Path.Homotopic.Quotient.map_trans]
    congr 1
    rw [edgeLoop, dif_pos he, FundamentalGroup.mul_def]
    simp only [FundamentalGroup.toPath, FundamentalGroup.fromPath]
    simp [Path.Homotopic.Quotient.trans_assoc]
  refine ⟨L, fun n s g t => by rw [hpL]; exact hri _, fun n s g k => ?_, fun s g => ?_⟩
  · refine (hp.existsUnique_continuousMap_lifts (i.comp (s.face k).toSingular)
      (stdSimplex.vertex 0 : Splx n)
      (q ((s.face k).vertex 0) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g)).1
      ((q _ _).2.trans (congrArg i ((s.face k).toSingular_apply_vertex 0)).symm)).unique
      ⟨?_, ?_⟩ ⟨hL0 _ _ _, hLp _ _ _⟩
    · change L (n + 1) s g (stdSimplex.map k.succAbove (stdSimplex.vertex 0)) = _
      rw [stdSimplex.map_vertex, hvert, ← s.face_vertex]
    · funext t
      exact (hpL _ _ _ _).trans (congrArg i (s.toSingular_stdFace k t))
  · rw [hL0]
    have h : (r.comp p) (q (s.vertex 0) g).1 = T.vertex (s.vertex 0) :=
      (congrArg r (q (s.vertex 0) g).2).trans (hri _)
    rw [coverLabel, map_eq_of_monodromy hp i r hri e₀ he₀ hf _ h]
    have hcast : ∀ {x x' : X} (hx : x' = x) (a : Path.Homotopic.Quotient x₀ x),
        T.pathLabel γ (a.cast rfl hx) = T.pathLabel γ a := by
      rintro x x' rfl a
      simp
    rw [hcast, T.pathLabel_vertex]

end Cover

variable (hC : Convex ℝ C) {p : C(C, Y)} (hp : IsCoveringMap p) (i : C(X, Y)) (r : C(Y, X))
  (hri : ∀ x, r (i x) = x) {x₀ : X} (c₀ : C) (hc₀ : p c₀ = i x₀)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

include hri in
/-- The class of paths to the end of a lift is the class that is lifted. -/
theorem segmentClass_monodromy (hf : (r.comp p) c₀ = x₀) {x : X}
    (G : Path.Homotopic.Quotient x₀ x) (h : (r.comp p) (hp.monodromy (G.map i) ⟨c₀, hc₀⟩).1 = x) :
    segmentClass (r.comp p) hC c₀ hf (hp.monodromy (G.map i) ⟨c₀, hc₀⟩).1 = G.cast rfl h := by
  have := simplyConnectedSpace_of_convex hC c₀
  exact map_eq_of_monodromy hp i r hri c₀ hc₀ hf G h _

include hp hri hc₀ hC in
/-- **Lifted simplices.** There are lifts of the simplices, one for every lifted simplex, whose
faces are the lifts of the faces and whose vertices have the lifted vertices as labels. -/
theorem exists_simplexLifts (hf : (r.comp p) c₀ = x₀) :
    ∃ L : ∀ n, T.Simplex n → FundamentalGroup X x₀ → C(Splx n, C),
      (∀ n s g t, r (p (L n s g t)) = s.toSingular t) ∧
      (∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
        L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g)) ∧
      ∀ (s : T.Simplex 0) g, T.pointLabel (r.comp p) hC c₀ hf γ (L 0 s g (stdSimplex.vertex 0)) =
        (s.vertex 0, g) := by
  have := simplyConnectedSpace_of_convex hC c₀
  obtain ⟨L, h1, h2, h3⟩ := T.exists_coverLifts hp i r hri c₀ hc₀ γ hf
  exact ⟨L, h1, h2, fun s g => (T.coverLabel_eq_pointLabel γ _ hC c₀ hf _).symm.trans (h3 s g)⟩

end TriangulationB
