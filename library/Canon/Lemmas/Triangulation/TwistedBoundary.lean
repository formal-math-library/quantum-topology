/-
Lemmas on the twisted simplicial boundary matrices of a triangulated space: the cocycle identity
for the loop classes of the edges, and the vanishing of the square of the boundary.
-/
import Canon.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.HollowTriangle
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Edge loops and twisted boundary matrices of a triangulation

For a triangulated space with a class of paths from the base point to every vertex, the loop
classes of the edges satisfy the cocycle identity on every simplex: going from `a` to `b` and
then from `b` to `c` is the loop class of the edge from `a` to `c`.  It follows that the matrices
`TriangulationB.twistedBoundary` of the twisted simplicial chain complex satisfy `∂ₙ ∂ₙ₊₁ = 0`:
the signs cancel as for ordinary simplicial chains, and the twisting matrices agree on the two
ways of reaching a face of codimension two.

## Main results

* `TriangulationB.edgeLoop_self`: the loop class of a degenerate edge is trivial.
* `TriangulationB.edgeLoop_mul`: the cocycle identity on a simplex.
* `TriangulationB.edgeLoop_inv`: reversing an edge inverts its loop class.
* `TriangulationB.twistedBoundary_mul_twistedBoundary`: the twisted boundary squares to zero.
* `TriangulationB.liftChangeMatrix_mul_twistedBoundary`: the boundary matrices for two families
  of lifts are intertwined by block diagonal matrices, whose determinants are computed in
  `TriangulationB.det_liftChangeMatrix`.
* `TriangulationB.prod_det_liftChangeMatrix_moveLift`: moving the lift over the greatest vertex
  by a loop class `g` gives matrices whose determinants have the alternating product
  `det (ρ g)`.
-/

open AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- Every nonempty set of vertices of a face is a face. -/
theorem mem_faces_of_subset {s t : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hts : t ⊆ s) (ht : t.Nonempty) : t ∈ T.complex.faces :=
  (T.complex.isRelLowerSet_faces hs).2 hts ht

/-- Two vertices of a face span an edge (or a vertex, when they coincide). -/
theorem pair_mem_faces {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {a b : Fin T.numVertices} (ha : a ∈ s) (hb : b ∈ s) : {a, b} ∈ T.complex.faces :=
  T.mem_faces_of_subset hs (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hb) (by simp)

/-- A triangulation of a non-empty space has a vertex. -/
theorem nonempty_fin_numVertices [Nonempty X] : Nonempty (Fin T.numVertices) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hy := T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm x).2
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h1 := hy.2
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- Different vertices of a triangulation are different points of the space. -/
theorem vertex_injective : Function.Injective T.vertex := fun _ _ h =>
  T.complex.vertex_injective (T.toHomeomorph.injective h)

/-- There are no simplices of dimension at least the number of vertices. -/
theorem isEmpty_simplex_of_numVertices_le {i : ℕ} (h : T.numVertices ≤ i) :
    IsEmpty (T.Simplex i) :=
  ⟨fun s => by
    have h1 : s.1.card ≤ Fintype.card (Fin T.numVertices) := Finset.card_le_univ s.1
    rw [s.2.2, Fintype.card_fin] at h1
    omega⟩

/-- An enumeration of the pairs of a simplex and an index has no terms in the dimensions above
the number of vertices. -/
theorem eq_zero_of_numVertices_lt {k : ℕ} {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (i : ℕ) (h : T.numVertices < i) : N i = 0 := by
  have h1 : IsEmpty (T.Simplex i) := T.isEmpty_simplex_of_numVertices_le h.le
  have h2 : IsEmpty (Fin (N i)) := (e i).symm.isEmpty
  have h3 := Fintype.card_eq_zero_iff.2 h2
  rwa [Fintype.card_fin] at h3

/-- The straight path between two vertices of a closed face stays in that closed face. -/
theorem linePath_vertex_mem_closedFace {v w : Fin T.numVertices} (h) {s : Finset (Fin T.numVertices)}
    (hv : v ∈ s) (hw : w ∈ s) (t : unitInterval) :
    (T.complex.linePath (T.complex.vertex v) (T.complex.vertex w) h t :
      Fin T.numVertices → ℝ) ∈ closedFace s := by
  rw [linePath_apply, coe_vertex, coe_vertex]
  exact convex_closedFace s (single_mem_closedFace hv) (single_mem_closedFace hw)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

/-- In a triangulated space, the edge from `a` to `b` followed by the edge from `b` to `c` is
homotopic to the edge from `a` to `c`, when the three vertices lie in a common simplex. -/
theorem edgePath_trans_homotopic {a b c : Fin T.numVertices} (hab : {a, b} ∈ T.complex.faces)
    (hbc : {b, c} ∈ T.complex.faces) (hac : {a, c} ∈ T.complex.faces)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ((T.edgePath hab).trans (T.edgePath hbc)).Homotopic (T.edgePath hac) := by
  have h0 : ((T.complex.linePath (T.complex.vertex a) (T.complex.vertex b)
      (T.segment_vertex_mem_realization hab)).trans
      (T.complex.linePath (T.complex.vertex b) (T.complex.vertex c)
        (T.segment_vertex_mem_realization hbc))).Homotopic
      (T.complex.linePath (T.complex.vertex a) (T.complex.vertex c)
        (T.segment_vertex_mem_realization hac)) := by
    refine T.complex.homotopic_of_mem_closedFace hs _ _ (fun t => ?_)
      (fun t => T.linePath_vertex_mem_closedFace _ ha hc t)
    rw [Path.trans_apply]
    split_ifs
    · exact T.linePath_vertex_mem_closedFace _ ha hb _
    · exact T.linePath_vertex_mem_closedFace _ hb hc _
  have h := h0.map (⟨T.toHomeomorph, T.toHomeomorph.continuous⟩ : C(T.complex.stdRealization, X))
  rw [Path.map_trans] at h
  exact h

/-- The edge path from a vertex to itself is homotopic to the constant path. -/
theorem edgePath_self_homotopic {a : Fin T.numVertices} (haa : {a, a} ∈ T.complex.faces) :
    (T.edgePath haa).Homotopic (Path.refl (T.vertex a)) := by
  have h0 : (T.complex.linePath (T.complex.vertex a) (T.complex.vertex a)
      (T.segment_vertex_mem_realization haa)).Homotopic (Path.refl (T.complex.vertex a)) := by
    refine T.complex.homotopic_of_mem_closedFace (T.complex.singleton_mem a) _ _
      (fun t => T.linePath_vertex_mem_closedFace _ (Finset.mem_singleton_self a)
        (Finset.mem_singleton_self a) t) (fun t => ?_)
    change (T.complex.vertex a : Fin T.numVertices → ℝ) ∈ closedFace {a}
    rw [coe_vertex]
    exact single_mem_closedFace (Finset.mem_singleton_self a)
  have h := h0.map (⟨T.toHomeomorph, T.toHomeomorph.continuous⟩ : C(T.complex.stdRealization, X))
  have h' : (Path.refl (T.complex.vertex a)).map
      (⟨T.toHomeomorph, T.toHomeomorph.continuous⟩ : C(T.complex.stdRealization, X)).continuous =
      Path.refl (T.vertex a) := by
    ext t
    rfl
  rw [h'] at h
  exact h

section EdgeLoop

variable {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The loop class of an edge, when the edge is a face. -/
theorem edgeLoop_of_mem {v w : Fin T.numVertices} (h : {v, w} ∈ T.complex.faces) :
    T.edgeLoop γ v w = FundamentalGroup.fromPath
      (((γ (T.vertex v)).trans (Path.Homotopic.Quotient.mk (T.edgePath h))).trans
        (γ (T.vertex w)).symm) := by
  unfold edgeLoop
  rw [dif_pos h]

/-- The loop class of the degenerate edge at a vertex is trivial. -/
theorem edgeLoop_self (a : Fin T.numVertices) : T.edgeLoop γ a a = 1 := by
  have haa : ({a, a} : Finset (Fin T.numVertices)) ∈ T.complex.faces := by
    simpa using T.complex.singleton_mem a
  rw [T.edgeLoop_of_mem γ haa]
  have h : Path.Homotopic.Quotient.mk (T.edgePath haa) = Path.Homotopic.Quotient.refl _ := by
    rw [← Path.Homotopic.Quotient.mk_refl]
    exact Path.Homotopic.Quotient.eq.mpr (T.edgePath_self_homotopic haa)
  rw [h, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- The cocycle identity for edge loops: for three vertices of a common simplex, the loop class
of the edge `a → b` followed by that of `b → c` is the loop class of `a → c`.  (In Mathlib's
fundamental group the product `p * q` runs `q` first.) -/
theorem edgeLoop_mul {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {a b c : Fin T.numVertices} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    T.edgeLoop γ b c * T.edgeLoop γ a b = T.edgeLoop γ a c := by
  have hab := T.pair_mem_faces hs ha hb
  have hbc := T.pair_mem_faces hs hb hc
  have hac := T.pair_mem_faces hs ha hc
  rw [T.edgeLoop_of_mem γ hab, T.edgeLoop_of_mem γ hbc, T.edgeLoop_of_mem γ hac,
    FundamentalGroup.mul_def]
  have h : (Path.Homotopic.Quotient.mk (T.edgePath hab)).trans
      (Path.Homotopic.Quotient.mk (T.edgePath hbc)) =
      Path.Homotopic.Quotient.mk (T.edgePath hac) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr (T.edgePath_trans_homotopic hab hbc hac hs ha hb hc)
  rw [← h]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (γ (T.vertex b)).symm,
    Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Reversing an edge inverts its loop class. -/
theorem edgeLoop_inv {a b : Fin T.numVertices} (hab : {a, b} ∈ T.complex.faces) :
    (T.edgeLoop γ a b)⁻¹ = T.edgeLoop γ b a := by
  have h := T.edgeLoop_mul γ hab (Finset.mem_insert_self a {b})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (Finset.mem_insert_self a {b})
  rw [T.edgeLoop_self] at h
  exact inv_eq_of_mul_eq_one_left h

end EdgeLoop

/-- The sign rule for deleting two vertices in either order. -/
theorem sign_erase_erase {α : Type*} [LinearOrder α] {R : Type*} [CommRing R] (s : Finset α)
    {v w : α} (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    ((-1 : R) ^ (s.filter (· < v)).card) * (-1) ^ ((s.erase v).filter (· < w)).card =
      -(((-1 : R) ^ (s.filter (· < w)).card) * (-1) ^ ((s.erase w).filter (· < v)).card) := by
  wlog h : v < w generalizing v w
  · have h' : w < v := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hvw)
    rw [this hw hv (Ne.symm hvw) h', neg_neg]
  have h1 : (s.erase w).filter (· < v) = s.filter (· < v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hx⟩, hxv⟩; exact ⟨hx, hxv⟩
    · rintro ⟨hx, hxv⟩; exact ⟨⟨ne_of_lt (lt_trans hxv h), hx⟩, hxv⟩
  have h2 : (s.erase v).filter (· < w) = (s.filter (· < w)).erase v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h3 : v ∈ s.filter (· < w) := Finset.mem_filter.mpr ⟨hv, h⟩
  rw [h1, h2, Finset.card_erase_of_mem h3]
  have h4 : 0 < (s.filter (· < w)).card := Finset.card_pos.mpr ⟨v, h3⟩
  obtain ⟨m, hm⟩ : ∃ m, (s.filter (· < w)).card = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h4).symm⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  ring

/-- The face of a simplex obtained by deleting one of its vertices. -/
def Simplex.eraseVertex {T : TriangulationB X} {n : ℕ} (s : T.Simplex (n + 1))
    (v : Fin T.numVertices) (hv : v ∈ s.1) : T.Simplex n :=
  ⟨s.1.erase v, by
    have hc : (s.1.erase v).card = n + 1 := by
      rw [Finset.card_erase_of_mem hv, s.2.2]; rfl
    exact ⟨T.mem_faces_of_subset s.2.1 (Finset.erase_subset _ _)
      (Finset.card_pos.mp (by rw [hc]; exact Nat.succ_pos n)), hc⟩⟩

variable {x₀ : X} {F : Type*} [Field F] {k : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The twisting matrices compose along a chain of faces `u ⊆ t ⊆ s`. -/
theorem twist_mul {n m l : ℕ} (s : T.Simplex n) (t : T.Simplex m) (u : T.Simplex l)
    (hts : t.1 ⊆ s.1) (hut : u.1 ⊆ t.1) (a c : Fin k) :
    ∑ b, (ρ (T.edgeLoop γ (t.vertex 0) (u.vertex 0)) : Matrix (Fin k) (Fin k) F) a b *
        (ρ (T.edgeLoop γ (s.vertex 0) (t.vertex 0)) : Matrix (Fin k) (Fin k) F) b c =
      (ρ (T.edgeLoop γ (s.vertex 0) (u.vertex 0)) : Matrix (Fin k) (Fin k) F) a c := by
  have h := T.edgeLoop_mul γ s.2.1 (s.vertex_mem 0) (hts (t.vertex_mem 0))
    (hts (hut (u.vertex_mem 0)))
  rw [← h, map_mul]
  rfl

/-- The twisted boundary operator squares to zero. -/
theorem twistedBoundary_mul_twistedBoundary (n : ℕ) :
    T.twistedBoundary ρ γ n * T.twistedBoundary ρ γ (n + 1) = 0 := by
  classical
  ext ⟨u, a⟩ ⟨s, c⟩
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  -- the entry as a sum over ordered pairs of distinct vertices of `s`
  have key : ∑ t : T.Simplex (n + 1), ∑ b : Fin k,
      T.twistedBoundary ρ γ n (u, a) (t, b) * T.twistedBoundary ρ γ (n + 1) (t, b) (s, c) =
      ∑ v ∈ s.1, ∑ w ∈ s.1.erase v, if (s.1.erase v).erase w = u.1 then
        ((-1 : F) ^ (s.1.filter (· < v)).card * (-1) ^ ((s.1.erase v).filter (· < w)).card) *
          (ρ (T.edgeLoop γ (s.vertex 0) (u.vertex 0)) : Matrix (Fin k) (Fin k) F) a c
      else 0 := by
    have h1 : ∀ (t : T.Simplex (n + 1)) (b : Fin k), T.twistedBoundary ρ γ (n + 1) (t, b) (s, c) =
        ∑ v ∈ s.1, if s.1.erase v = t.1 then (-1 : F) ^ (s.1.filter (· < v)).card *
          (ρ (T.edgeLoop γ (s.vertex 0) (t.vertex 0)) : Matrix (Fin k) (Fin k) F) b c else 0 :=
      fun t b => rfl
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Finset.sum_eq_single (s.eraseVertex v hv)]
    · have h2 : ∀ b : Fin k, T.twistedBoundary ρ γ n (u, a) (s.eraseVertex v hv, b) =
          ∑ w ∈ s.1.erase v, if (s.1.erase v).erase w = u.1 then
            (-1 : F) ^ ((s.1.erase v).filter (· < w)).card *
              (ρ (T.edgeLoop γ ((s.eraseVertex v hv).vertex 0) (u.vertex 0)) : Matrix (Fin k) (Fin k) F) a b
          else 0 := fun b => rfl
      simp_rw [h2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have h3 : s.1.erase v = (s.eraseVertex v hv).1 := rfl
      simp only [if_pos h3]
      by_cases hc : (s.1.erase v).erase w = u.1
      · simp only [if_pos hc]
        have hts : (s.eraseVertex v hv).1 ⊆ s.1 := Finset.erase_subset _ _
        have hut : u.1 ⊆ (s.eraseVertex v hv).1 := by
          rw [← hc]; exact Finset.erase_subset _ _
        rw [← T.twist_mul ρ γ s (s.eraseVertex v hv) u hts hut a c, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
      · simp [if_neg hc]
    · intro t _ ht
      have hne : s.1.erase v ≠ t.1 := fun h => ht (Subtype.ext h.symm)
      simp [if_neg hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [key, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨hv, hwv, hw⟩ := hp
    have hcomm : (s.1.erase w).erase v = (s.1.erase v).erase w := Finset.erase_right_comm
    simp only [hcomm]
    split_ifs
    · rw [sign_erase_erase s.1 hv hw (Ne.symm hwv)]
      ring
    · simp
  · rintro ⟨v, w⟩ hp _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact hp.2.1 h.1
  · rintro ⟨v, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨v, w⟩ _
    rfl

/-! ### Entries of the twisted boundary matrices -/

/-- An entry of the twisted boundary matrix vanishes unless the row simplex is a face of the
column simplex. -/
theorem twistedBoundary_apply_of_not_subset (n : ℕ) (p : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) (h : ¬ p.1.1 ⊆ q.1.1) : T.twistedBoundary ρ γ n p q = 0 := by
  unfold twistedBoundary
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [if_neg]
  intro he
  exact h (he ▸ Finset.erase_subset _ _)

/-- The entry of the twisted boundary matrix at the face obtained by deleting the vertex `v`:
the sign of the position of `v`, times the entry of the twisting matrix. -/
theorem twistedBoundary_apply_of_erase_eq (n : ℕ) (p : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) {v : Fin T.numVertices} (hv : v ∈ q.1.1)
    (hp : q.1.1.erase v = p.1.1) :
    T.twistedBoundary ρ γ n p q = (-1) ^ (q.1.1.filter (· < v)).card *
      (ρ (T.edgeLoop γ (q.1.vertex 0) (p.1.vertex 0)) : Matrix (Fin k) (Fin k) F) p.2 q.2 := by
  unfold twistedBoundary
  rw [Finset.sum_eq_single v]
  · rw [if_pos hp]
  · intro w hw hwv
    rw [if_neg]
    intro he
    have hmem : w ∈ q.1.1.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
    rw [hp, ← he] at hmem
    exact Finset.notMem_erase _ _ hmem
  · intro h
    exact absurd hv h

/-- The boundary of an edge from `a` to `b`, at its source: the coefficient vector is carried
to the vertex `a` with the sign `-1`. -/
theorem twistedBoundary_edge_source {a b : Fin T.numVertices} (hab : a < b)
    (p : T.Simplex 0 × Fin k) (q : T.Simplex 1 × Fin k) (hq : q.1.1 = {a, b})
    (hp : p.1.1 = {a}) : T.twistedBoundary ρ γ 0 p q = if p.2 = q.2 then -1 else 0 := by
  have hb : b ∈ q.1.1 := by rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have he : q.1.1.erase b = p.1.1 := by
    rw [hq, hp, Finset.erase_insert_of_ne hab.ne, Finset.erase_singleton]
    rfl
  rw [T.twistedBoundary_apply_of_erase_eq ρ γ 0 p q hb he, p.1.vertex_zero_of_eq_singleton hp,
    q.1.vertex_zero_of_eq_pair hab hq, T.edgeLoop_self, map_one]
  have hf : q.1.1.filter (· < b) = {a} := by
    rw [hq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hlt⟩
      · exact hx
      · exact absurd hlt (hx ▸ lt_irrefl b)
    · rintro rfl
      exact ⟨Or.inl rfl, hab⟩
  rw [hf, Finset.card_singleton, pow_one, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

/-- The boundary of an edge from `a` to `b`, at its target: the coefficient vector is carried
to the vertex `b` after the action of the loop class of the edge. -/
theorem twistedBoundary_edge_target {a b : Fin T.numVertices} (hab : a < b)
    (p : T.Simplex 0 × Fin k) (q : T.Simplex 1 × Fin k) (hq : q.1.1 = {a, b})
    (hp : p.1.1 = {b}) :
    T.twistedBoundary ρ γ 0 p q =
      (ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) p.2 q.2 := by
  have ha : a ∈ q.1.1 := by rw [hq]; exact Finset.mem_insert_self a {b}
  have he : q.1.1.erase a = p.1.1 := by
    rw [hq, hp, Finset.erase_insert]
    simp [hab.ne]
  rw [T.twistedBoundary_apply_of_erase_eq ρ γ 0 p q ha he, p.1.vertex_zero_of_eq_singleton hp,
    q.1.vertex_zero_of_eq_pair hab hq]
  have hf : q.1.1.filter (· < a) = ∅ := by
    rw [hq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (hx | hx) hlt
    · exact absurd hlt (hx ▸ lt_irrefl a)
    · exact absurd (hx ▸ hlt) (not_lt.2 hab.le)
  rw [hf, Finset.card_empty, pow_zero, one_mul]

/-- For the trivial representation the twisted boundary is the ordinary simplicial boundary on
each coefficient: the face of `q` opposite its vertex number `m` appears with the sign
`(-1) ^ m`. -/
theorem twistedBoundary_one (n : ℕ) (p : T.Simplex n × Fin k) (q : T.Simplex (n + 1) × Fin k) :
    T.twistedBoundary (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) γ n p q =
      if p.2 = q.2 then
        ∑ m : Fin (n + 2), if q.1.1.erase (q.1.vertex m) = p.1.1 then (-1 : F) ^ (m : ℕ) else 0
      else 0 := by
  unfold twistedBoundary
  have hmap : q.1.1 = Finset.univ.map (q.1.1.orderEmbOfFin q.1.2.2).toEmbedding :=
    (Finset.map_orderEmbOfFin_univ q.1.1 q.1.2.2).symm
  conv_lhs => rw [hmap]
  rw [Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, MonoidHom.one_apply, Units.val_one, Matrix.one_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hc := q.1.card_filter_lt_vertex m
    change (q.1.1.filter (· < q.1.1.orderEmbOfFin q.1.2.2 m)).card = m at hc
    rw [← hmap, hc, mul_one]
    rfl
  · simp

/-- An entry of the twisted boundary matrix vanishes unless the row simplex is obtained from the
column simplex by deleting a vertex. -/
theorem twistedBoundary_apply_of_forall_ne (n : ℕ) (p : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) (h : ∀ v ∈ q.1.1, q.1.1.erase v ≠ p.1.1) :
    T.twistedBoundary ρ γ n p q = 0 := by
  unfold twistedBoundary
  exact Finset.sum_eq_zero fun v hv => if_neg (h v hv)

/-! ### Change of the lifts -/

section LiftChange

variable (γ' : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The loop class by which the lifts `γ'` differ from the lifts `γ` over the point `x`: the
class of the loop that runs along `γ' x` and back along `γ x`. -/
noncomputable def liftChange (x : X) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath ((γ' x).trans (γ x).symm)

/-- The loop classes of an edge for two families of lifts are intertwined by the loop classes by
which the lifts differ over the two ends of the edge. -/
theorem liftChange_mul_edgeLoop {v w : Fin T.numVertices} (h : {v, w} ∈ T.complex.faces) :
    liftChange γ γ' (T.vertex w) * T.edgeLoop γ' v w =
      T.edgeLoop γ v w * liftChange γ γ' (T.vertex v) := by
  rw [T.edgeLoop_of_mem γ' h, T.edgeLoop_of_mem γ h]
  unfold liftChange
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (γ' (T.vertex w)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (γ (T.vertex v)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The change of basis between the twisted chain complexes for two families of lifts: the
block diagonal matrix whose block at a simplex is `ρ g`, for the loop class `g` by which the
lifts differ over the least vertex of the simplex. -/
noncomputable def liftChangeMatrix (n : ℕ) :
    Matrix (T.Simplex n × Fin k) (T.Simplex n × Fin k) F :=
  fun p q => if p.1 = q.1 then
    (ρ (liftChange γ γ' (T.vertex (p.1.vertex 0))) : Matrix (Fin k) (Fin k) F) p.2 q.2 else 0

/-- The determinant of the change of basis between two families of lifts: the product over the
simplices of the determinants of `ρ g`, for the loop classes `g` by which the lifts differ. -/
theorem det_liftChangeMatrix (n : ℕ) :
    (T.liftChangeMatrix ρ γ γ' n).det =
      ∏ s : T.Simplex n,
        (ρ (liftChange γ γ' (T.vertex (s.vertex 0))) : Matrix (Fin k) (Fin k) F).det := by
  have h : T.liftChangeMatrix ρ γ γ' n =
      (Matrix.blockDiagonal fun s : T.Simplex n =>
        (ρ (liftChange γ γ' (T.vertex (s.vertex 0))) : Matrix (Fin k) (Fin k) F)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext p q
    rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    rfl
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

/-- The change of basis between two families of lifts intertwines the twisted boundary
matrices. -/
theorem liftChangeMatrix_mul_twistedBoundary (n : ℕ) :
    T.liftChangeMatrix ρ γ γ' n * T.twistedBoundary ρ γ' n =
      T.twistedBoundary ρ γ n * T.liftChangeMatrix ρ γ γ' (n + 1) := by
  classical
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp' => Finset.sum_eq_zero fun a _ => by
      unfold liftChangeMatrix
      rw [if_neg (Ne.symm hp'), zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single q (fun q' _ hq' => Finset.sum_eq_zero fun b _ => by
      unfold liftChangeMatrix
      rw [if_neg hq', mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  unfold liftChangeMatrix
  simp only [if_true]
  by_cases hpq : ∃ v ∈ q.1, q.1.erase v = p.1
  · obtain ⟨v, hv, hvp⟩ := hpq
    have hface : ({q.vertex 0, p.vertex 0} : Finset (Fin T.numVertices)) ∈ T.complex.faces :=
      T.pair_mem_faces q.2.1 (q.vertex_mem 0)
        (Finset.erase_subset v q.1 (hvp ▸ p.vertex_mem 0))
    have hloop := T.liftChange_mul_edgeLoop γ γ' hface
    have hmat := congrArg (fun g => (ρ g : Matrix (Fin k) (Fin k) F) i j) hloop
    simp only [map_mul, Units.val_mul, Matrix.mul_apply] at hmat
    simp_rw [T.twistedBoundary_apply_of_erase_eq ρ γ' n (p, _) (q, j) hv hvp,
      T.twistedBoundary_apply_of_erase_eq ρ γ n (p, i) (q, _) hv hvp]
    simp only [mul_left_comm _ ((-1 : F) ^ _), mul_assoc, ← Finset.mul_sum]
    rw [hmat]
  · have h0 : ∀ v ∈ q.1, q.1.erase v ≠ p.1 := fun v hv he => hpq ⟨v, hv, he⟩
    simp_rw [T.twistedBoundary_apply_of_forall_ne ρ γ n (p, i) (q, _) h0,
      T.twistedBoundary_apply_of_forall_ne ρ γ' n (p, _) (q, j) h0]
    simp

/-- The change of basis between two families of lifts is invertible. -/
theorem isUnit_det_liftChangeMatrix (n : ℕ) : IsUnit (T.liftChangeMatrix ρ γ γ' n).det := by
  rw [det_liftChangeMatrix, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro s _
  exact (Matrix.GeneralLinearGroup.det (ρ (liftChange γ γ' (T.vertex (s.vertex 0))))).ne_zero

/-- The alternating product of the determinants of the changes of basis between two families
of lifts is the determinant of `ρ g` for some loop class `g`. -/
theorem exists_det_eq_prod_det_liftChangeMatrix (m : ℕ) :
    ∃ g : FundamentalGroup X x₀, (ρ g : Matrix (Fin k) (Fin k) F).det =
      ∏ i ∈ Finset.range (m + 1), (T.liftChangeMatrix ρ γ γ' i).det ^ ((-1 : ℤ) ^ i) := by
  let δ : FundamentalGroup X x₀ →* Fˣ := Matrix.GeneralLinearGroup.det.comp ρ
  have hmem : (∏ i ∈ Finset.range (m + 1),
      (∏ s : T.Simplex i, δ (liftChange γ γ' (T.vertex (s.vertex 0)))) ^ ((-1 : ℤ) ^ i)) ∈
      δ.range :=
    Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _
      (Subgroup.prod_mem _ fun s _ => MonoidHom.mem_range.2 ⟨_, rfl⟩) _
  obtain ⟨g, hg⟩ := hmem
  refine ⟨g, ?_⟩
  have h := congrArg Units.val hg
  rw [Units.coe_prod] at h
  refine h.trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_prod, det_liftChangeMatrix]
  rfl

end LiftChange

/-! ### Moving the lift over one vertex -/

section MoveLift

open Classical in
/-- The lifts `γ` with the lift over the point `y` moved by the loop class `g`: the class of
paths to `y` is replaced by the loop `g` followed by `γ y`. -/
noncomputable def moveLift (y : X) (g : FundamentalGroup X x₀) :
    ∀ x, Path.Homotopic.Quotient x₀ x :=
  Function.update γ y ((FundamentalGroup.toPath g).trans (γ y))

open Classical in
/-- Moving the lift over `y` by `g` changes the lifts over `y` by the loop class `g`. -/
theorem liftChange_moveLift_self (y : X) (g : FundamentalGroup X x₀) :
    liftChange γ (moveLift γ y g) y = g := by
  unfold liftChange moveLift
  rw [Function.update_self, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

open Classical in
/-- Moving the lift over `y` does not change the lifts over the other points. -/
theorem liftChange_moveLift_of_ne {x y : X} (h : x ≠ y) (g : FundamentalGroup X x₀) :
    liftChange γ (moveLift γ y g) x = 1 := by
  unfold liftChange moveLift
  rw [Function.update_of_ne h, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Moving the lift over the greatest vertex by the loop class `g` changes the bases of the
twisted chain complex by matrices whose determinants have the alternating product `det (ρ g)`:
the greatest vertex is the least vertex of no simplex but itself. -/
theorem prod_det_liftChangeMatrix_moveLift (v : Fin T.numVertices) (hv : ∀ w, w ≤ v)
    (g : FundamentalGroup X x₀) (m : ℕ) :
    ∏ i ∈ Finset.range (m + 1),
        (T.liftChangeMatrix ρ γ (moveLift γ (T.vertex v) g) i).det ^ ((-1 : ℤ) ^ i) =
      (ρ g : Matrix (Fin k) (Fin k) F).det := by
  have hsucc : ∀ i, i ≠ 0 → (T.liftChangeMatrix ρ γ (moveLift γ (T.vertex v) g) i).det = 1 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [det_liftChangeMatrix]
    refine Finset.prod_eq_one fun s _ => ?_
    have hlt : s.vertex 0 < s.vertex 1 := s.vertex.strictMono Fin.zero_lt_one
    have hne : T.vertex (s.vertex 0) ≠ T.vertex v := fun h =>
      absurd (T.vertex_injective h ▸ hlt) (not_lt.2 (hv _))
    rw [liftChange_moveLift_of_ne γ hne, map_one, Units.val_one, Matrix.det_one]
  have hzero : (T.liftChangeMatrix ρ γ (moveLift γ (T.vertex v) g) 0).det =
      (ρ g : Matrix (Fin k) (Fin k) F).det := by
    rw [det_liftChangeMatrix]
    rw [Finset.prod_eq_single
      (⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩ : T.Simplex 0)]
    · have h0 : Simplex.vertex (T := T) (d := 0)
          ⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩ 0 = v :=
        Finset.mem_singleton.1 (Simplex.vertex_mem (T := T) (n := 0)
          ⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩ 0)
      rw [h0, liftChange_moveLift_self]
    · intro s _ hs
      have hne : T.vertex (Simplex.vertex s 0) ≠ T.vertex v := by
        intro h
        apply hs
        have h1 : Simplex.vertex s 0 = v := T.vertex_injective h
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2.2
        have h2 : Simplex.vertex s 0 = a :=
          Finset.mem_singleton.1 (ha ▸ Simplex.vertex_mem s 0)
        exact Subtype.ext (by rw [ha, ← h2, h1])
      rw [liftChange_moveLift_of_ne γ hne, map_one, Units.val_one, Matrix.det_one]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.prod_eq_single 0 (fun i _ hi => by rw [hsucc i hi, one_zpow])
    (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos m)) h), hzero, pow_zero, zpow_one]

end MoveLift

/-! ### The boundary of a triangle -/

section HollowTriangle

/-- The vertices of a complex that triangulates its own realisation. -/
theorem vertex_toTriangulation {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (v : Fin n) :
    K.toTriangulationB.vertex v = K.vertex v :=
  rfl

/-- On the boundary of a triangle, with the lifts along the spanning tree at the vertex `0`, the
loop class of an edge is the class of the loop through the tree. -/
theorem edgeLoop_hollowTriangle (a b : Fin 3) :
    hollowTriangle.toTriangulationB.edgeLoop hollowTriangleSection a b =
      hollowTriangleEdgeClass a b := by
  rw [edgeLoop_of_mem _ _ (pair_mem_hollowTriangle a b)]
  simp only [vertex_toTriangulation, hollowTriangleSection_vertex]
  rfl

/-- The twisted boundary matrix of the boundary of a triangle, for the rank one representation
in which a loop of winding number `m` acts as `t ^ m` and the lifts along the spanning tree at
the vertex `0`: rows are the vertices `0, 1, 2`, columns the edges opposite to them.  The only
twisted entry is at the edge from `1` to `2`, which is not in the tree. -/
theorem twistedBoundary_hollowTriangle {F : Type*} [Field F] (t : Fˣ) (i j : Fin 3) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t) hollowTriangleSection 0
      (hollowTriangleVertexSimplex i, 0) (hollowTriangleEdgeSimplex j, 0) =
      !![0, -1, -1; -1, 0, 1; (t : F), 1, 0] i j := by
  have h12 : (hollowTriangleEdgeSimplex 0).1 = {1, 2} := by decide
  have h02 : (hollowTriangleEdgeSimplex 1).1 = {0, 2} := by decide
  have h01 : (hollowTriangleEdgeSimplex 2).1 = {0, 1} := by decide
  fin_cases i <;> fin_cases j
  · exact twistedBoundary_apply_of_not_subset _ _ _ 0 _ _ (by decide)
  · exact (twistedBoundary_edge_source _ _ _ (by decide : (0 : Fin 3) < 2) _ _ h02 rfl).trans
      (by simp)
  · exact (twistedBoundary_edge_source _ _ _ (by decide : (0 : Fin 3) < 1) _ _ h01 rfl).trans
      (by simp)
  · exact (twistedBoundary_edge_source _ _ _ (by decide : (1 : Fin 3) < 2) _ _ h12 rfl).trans
      (by simp)
  · exact twistedBoundary_apply_of_not_subset _ _ _ 0 _ _ (by decide)
  · refine (twistedBoundary_edge_target _ _ _ (by decide : (0 : Fin 3) < 1) _ _ h01 rfl).trans ?_
    rw [edgeLoop_hollowTriangle, hollowTriangleEdgeClass_zero_left, map_one]
    simp
  · refine (twistedBoundary_edge_target _ _ _ (by decide : (1 : Fin 3) < 2) _ _ h12 rfl).trans ?_
    rw [edgeLoop_hollowTriangle, hollowTriangleRep_apply, hollowTriangleWinding_edgeClass_one_two]
    simp
  · refine (twistedBoundary_edge_target _ _ _ (by decide : (0 : Fin 3) < 2) _ _ h02 rfl).trans ?_
    rw [edgeLoop_hollowTriangle, hollowTriangleEdgeClass_zero_left, map_one]
    simp
  · exact twistedBoundary_apply_of_not_subset _ _ _ 0 _ _ (by decide)

/-- The boundary matrix of the boundary of a triangle from edges to vertices, in the order of the
enumeration of the simplices. -/
theorem submatrix_twistedBoundary_hollowTriangle {F : Type*} [Field F] (t : Fˣ) :
    (hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix
        (hollowTriangleOrder 0).symm (hollowTriangleOrder 1).symm =
      !![0, -1, -1; -1, 0, 1; (t : F), 1, 0] := by
  ext i j
  rw [Matrix.submatrix_apply, hollowTriangleOrder_zero_symm, hollowTriangleOrder_one_symm]
  exact twistedBoundary_hollowTriangle t i j

/-- The boundary matrix of the boundary of a triangle, from edges to vertices in the order of the
enumeration, has determinant `1 - t`. -/
theorem det_twistedBoundary_hollowTriangle {F : Type*} [Field F] (t : Fˣ) :
    ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix
        (hollowTriangleOrder 0).symm (hollowTriangleOrder 1).symm).det = 1 - (t : F) := by
  rw [submatrix_twistedBoundary_hollowTriangle, Matrix.det_fin_three]
  simp
  ring

end HollowTriangle

end TriangulationB
