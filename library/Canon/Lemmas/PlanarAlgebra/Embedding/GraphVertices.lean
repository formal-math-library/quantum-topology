/-
The vertices and darts of the principal graph of a subfactor planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Completeness
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape

/-!
# The principal graph as a system of vertices

The classes that form the vertices of the principal graph of a subfactor planar algebra, with
their chosen representatives, are a system of vertices of its calculus, and the darts of the
graph are those of this system.  So the frame of the system can be read on the darts of the
principal graph.

## Main definitions

* `PlanarEmbedding.EdgeFrame.relabel`: a frame read on darts with other names.
* `PlanarEmbedding.graphVertexSystem`: the system of vertices of the principal graph.
* `PlanarEmbedding.graphDartEquiv`: its darts are the darts of the principal graph.
* `PlanarEmbedding.graphFrame`: the frame on the darts of the principal graph.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar SubfactorCalculus Module

universe u

/-- A frame with its darts renamed along a bijection. -/
def EdgeFrame.relabel {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    {K : SubfactorCalculus W} {V E E' : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Fintype E'] [DecidableEq E'] (F : EdgeFrame K V E) (e : E ≃ E')
    (src tgt : E' → V) (rev : E' → E') (hsrc : ∀ d, src (e d) = F.src d)
    (htgt : ∀ d, tgt (e d) = F.tgt d) (hrev : ∀ d, rev (e d) = e (F.rev d)) :
    EdgeFrame K V E' where
  src := src
  tgt := tgt
  rev := rev
  rev_rev := e.surjective.forall.2 fun d => by rw [hrev, hrev, F.rev_rev]
  src_rev := e.surjective.forall.2 fun d => by rw [hrev, hsrc, htgt, F.src_rev]
  dep := F.dep
  lam := F.lam
  lam_pos := F.lam_pos
  proj := F.proj
  edge d := F.edge (e.symm d)
  dep_parity := e.surjective.forall.2 fun d => by rw [hsrc, htgt]; exact F.dep_parity d
  proj_mem := F.proj_mem
  adj_proj := F.adj_proj
  proj_act := F.proj_act
  trace_proj := F.trace_proj
  schur := F.schur
  scalar := F.scalar
  edge_mem := e.surjective.forall.2 fun d => by
    rw [hsrc, htgt, e.symm_apply_apply]; exact F.edge_mem d
  proj_edge := e.surjective.forall.2 fun d => by
    rw [hsrc, e.symm_apply_apply]; exact F.proj_edge d
  edge_proj := e.surjective.forall.2 fun d => by
    rw [hsrc, htgt, e.symm_apply_apply]; exact F.edge_proj d
  orth := e.surjective.forall.2 fun d => e.surjective.forall.2 fun d' h hne => by
    rw [hsrc, hsrc] at h
    rw [hsrc, htgt, e.symm_apply_apply, e.symm_apply_apply]
    exact F.orth d d' h fun he => hne (by rw [he])
  norm := e.surjective.forall.2 fun d => by
    rw [hsrc, htgt, e.symm_apply_apply]; exact F.norm d
  complete v := by
    rw [← F.complete v, Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
    exact Finset.sum_congr rfl fun d _ => by rw [hsrc, htgt, e.symm_apply_apply]
  edge_rev := e.surjective.forall.2 fun d => by
    rw [hrev, hsrc, htgt, e.symm_apply_apply, e.symm_apply_apply]; exact F.edge_rev d

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

/-- The vertices of the principal graph with their chosen representatives. -/
def graphVertexSystem : VertexSystem (subfactorCalculus h) (fun n => O.Vertex n) where
  rep n a := boxEquiv h n (Operations.GraphVertex.rep (O := O) ⟨n, a⟩)
  minimal n a := (isMinimalProjection_iff h _).1 (Quot.out a).2.1
  not_mem n a hmem := (Quot.out a).2.2 ((mem_basicIdeal_iff h _).2 hmem)
  inj n a b e := by
    rw [← Quot.out_eq a, ← Quot.out_eq b]
    exact Quot.sound ((mvNEquiv_iff h _ _).2 e)
  exhaust n p hp hmem := by
    obtain ⟨q, rfl⟩ := (boxEquiv h n).surjective p
    have hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal n :=
      ⟨(isMinimalProjection_iff h q).2 hp, fun hq => hmem ((mem_basicIdeal_iff h q).1 hq)⟩
    exact ⟨(O.vertexMk q hq).2, (mvNEquiv_iff h _ _).1 (mvNEquiv_rep h q hq)⟩

/-- The representatives of the system are those of the principal graph. -/
theorem graphVertexSystem_rep (v : O.GraphVertex) :
    (graphVertexSystem h).rep v.1 v.2 = boxEquiv h v.1 (Operations.GraphVertex.rep v) :=
  rfl

/-! ### Darts -/

/-- The edges between neighbouring levels of the principal graph are those of the system. -/
theorem adj_succ {n : ℕ} (a : O.Vertex n) (b : O.Vertex (n + 1)) :
    (O.depthGraph).adj (⟨n, a⟩ : O.GraphVertex) (⟨n + 1, b⟩ : O.GraphVertex) =
      (graphVertexSystem h).count a b :=
  (adj_eq_upCount (graphVertexSystem h) (graphVertexSystem_rep h) ⟨n, a⟩ ⟨n + 1, b⟩).trans
    ((congrArg₂ (· + ·) ((graphVertexSystem h).upCount_up a b)
      ((graphVertexSystem h).upCount_eq_zero (v := ⟨n + 1, b⟩) (w := ⟨n, a⟩)
        (show n ≠ n + 1 + 1 by omega))).trans (Nat.add_zero _))

/-- An edge of the system as an edge of the principal graph, upwards. -/
def upDart (u : (graphVertexSystem h).Up) : (O.depthGraph).Dart where
  src := u.1
  dst := ⟨u.1.1 + 1, u.2.1⟩
  index := u.2.2.cast (adj_succ h u.1.2 u.2.1).symm

/-- A dart of the system as a dart of the principal graph. -/
def toGraphDart : (graphVertexSystem h).Dart → (O.depthGraph).Dart
  | .inl u => upDart h u
  | .inr u => (upDart h u).rev

/-- The renaming of darts is injective. -/
theorem toGraphDart_injective : Function.Injective (toGraphDart h) := by
  have key : Function.Injective (upDart h) := by
    rintro ⟨⟨n, a⟩, b, i⟩ ⟨⟨n', a'⟩, b', i'⟩ e
    have hs : (⟨n, a⟩ : O.GraphVertex) = ⟨n', a'⟩ := congrArg BipartiteMultigraph.Dart.src e
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 hs
    obtain rfl := eq_of_heq ha
    have ht : (⟨n + 1, b⟩ : O.GraphVertex) = ⟨n + 1, b'⟩ :=
      congrArg BipartiteMultigraph.Dart.dst e
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 ht).2
    have hi : (i : ℕ) = i' := congrArg (fun d => (d.index : ℕ)) e
    rw [Fin.ext hi]
  have ne : ∀ u u', upDart h u ≠ (upDart h u').rev := fun u u' e => by
    have h1 := congrArg (fun d => d.src.1) e
    have h2 := congrArg (fun d => d.dst.1) e
    simp only [upDart, BipartiteMultigraph.Dart.rev] at h1 h2
    omega
  rintro (u | u) (u' | u') e
  · exact congrArg Sum.inl (key e)
  · exact absurd e (ne u u')
  · exact absurd e.symm (ne u' u)
  · refine congrArg Sum.inr (key ?_)
    rw [← (upDart h u).rev_rev, ← (upDart h u').rev_rev]
    exact congrArg BipartiteMultigraph.Dart.rev e

/-- An edge upwards of the principal graph is an edge of the system. -/
theorem exists_upDart_eq (d : (O.depthGraph).Dart) (hd : d.dst.1 = d.src.1 + 1) :
    ∃ u, upDart h u = d := by
  obtain ⟨⟨n, a⟩, ⟨m, b⟩, i⟩ := d
  obtain rfl : m = n + 1 := hd
  exact ⟨⟨⟨n, a⟩, b, i.cast (adj_succ h a b)⟩, rfl⟩

/-- The renaming of darts is surjective. -/
theorem toGraphDart_surjective : Function.Surjective (toGraphDart h) := by
  intro d
  have hne : (O.depthGraph).adj d.src d.dst ≠ 0 := fun h0 => (h0 ▸ d.index).elim0
  rw [adj_eq_upCount (graphVertexSystem h) (graphVertexSystem_rep h)] at hne
  by_cases hd : d.dst.1 = d.src.1 + 1
  · obtain ⟨u, rfl⟩ := exists_upDart_eq h d hd
    exact ⟨.inl u, rfl⟩
  · rw [(graphVertexSystem h).upCount_eq_zero hd, Nat.zero_add] at hne
    have hd' : d.rev.dst.1 = d.rev.src.1 + 1 :=
      by_contra fun hc => hne ((graphVertexSystem h).upCount_eq_zero hc)
    obtain ⟨u, hu⟩ := exists_upDart_eq h d.rev hd'
    exact ⟨.inr u, by rw [toGraphDart, hu, d.rev_rev]⟩

/-- The darts of the system are the darts of the principal graph. -/
def graphDartEquiv : (graphVertexSystem h).Dart ≃ (O.depthGraph).Dart :=
  Equiv.ofBijective _ ⟨toGraphDart_injective h, toGraphDart_surjective h⟩

/-- The frame of the system on the darts of the principal graph, over the vertices listed level
by level. -/
def sigmaFrame [Fintype (Σ n, O.Vertex n)] [DecidableEq (Σ n, O.Vertex n)]
    [Fintype (O.depthGraph).Dart] [DecidableEq (O.depthGraph).Dart] :
    EdgeFrame (subfactorCalculus h) (Σ n, O.Vertex n) (O.depthGraph).Dart :=
  letI : Fintype (graphVertexSystem h).Dart := Fintype.ofEquiv _ (graphDartEquiv h).symm
  letI : DecidableEq (graphVertexSystem h).Dart := (graphDartEquiv h).decidableEq
  (graphVertexSystem h).edgeFrame.relabel (graphDartEquiv h) BipartiteMultigraph.Dart.src
    BipartiteMultigraph.Dart.dst BipartiteMultigraph.Dart.rev
    (fun d => by cases d <;> rfl) (fun d => by cases d <;> rfl)
    (fun d => by
      cases d with
      | inl u => rfl
      | inr u => exact (upDart h u).rev_rev)

/-- The frame of the system, on the vertices and darts of the principal graph. -/
def graphFrame [hV : Fintype O.GraphVertex] [hD : DecidableEq O.GraphVertex]
    [Fintype (O.depthGraph).Dart] [DecidableEq (O.depthGraph).Dart] :
    EdgeFrame (subfactorCalculus h) O.GraphVertex (O.depthGraph).Dart :=
  @sigmaFrame P _ _ O δ h hV hD _ _

end PlanarEmbedding

end
