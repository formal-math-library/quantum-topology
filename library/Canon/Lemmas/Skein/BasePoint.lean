/-
The change of the base point of relative graphs: a relative graph with base point `x₀` is carried
along a path from `x₁` to `x₀` to a relative graph with base point `x₁`, the path being added to
the edges at its source and at its sink.  This respects the classes of relative graphs, the
stacking product and the edge along the constant loop, so the relative graph algebras at two
points joined by a path are isomorphic.
-/
import Canon.Lemmas.Skein.GraphSlide

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ x₁ : X} {n : ℕ}

/-- The path `p` at the height `c` of `X × [0, 1]`. -/
def levelPath (p : Path x₁ x₀) (c : I) : C(I, X × I) :=
  ⟨fun u ↦ (p u, c), p.continuous.prodMk continuous_const⟩

namespace SikoraGraph

variable {Y : Type u} [TopologicalSpace Y] {D D' : SikoraGraph}

/-- The paths of the vertices correspond under an isomorphism of graphs. -/
theorem endWhisker_iso (φ : Iso D D') (s t : D.V) (a b : C(I, Y)) (m : C(D'.Realization, Y))
    (v : D.V) :
    endWhisker s t a b (m.comp φ.realize) v = endWhisker (φ.V s) (φ.V t) a b m (φ.V v) := by
  unfold endWhisker
  by_cases hs : v = s
  · rw [if_pos hs, if_pos (congrArg φ.V hs)]
  · rw [if_neg hs, if_neg (φ.V.injective.ne hs)]
    by_cases ht : v = t
    · rw [if_pos ht, if_pos (congrArg φ.V ht)]
    · rw [if_neg ht, if_neg (φ.V.injective.ne ht)]
      rfl

/-- A map after the path along an edge of the slid map, pointwise. -/
theorem comp_slidePath {Z : Type u} [TopologicalSpace Z] (m : C(D.Realization, Y))
    (w : D.V → C(I, Y)) (hw : ∀ v, w v 1 = m (D.vertex v)) (θ : C(Y, Z)) (e : D.E) (u : I) :
    θ (slidePath m w hw e u) =
      slidePath (θ.comp m) (fun v ↦ θ.comp (w v)) (fun v ↦ congrArg θ (hw v)) e u :=
  congrArg (fun k : C(D.Realization, Z) ↦ k (D.cellPoint (.inl e) u)) (comp_slide m w hw θ)

end SikoraGraph

namespace RelGraphRep

variable (f : RelGraphRep X x₀ n) (p : Path x₁ x₀)

/-- The paths of the vertices of `f` for the change of the base point along `p`: the path `p` at
the height `0` for the source, at the height `1` for the sink, and constant paths for the other
vertices. -/
def rebaseWhisker (v : f.graph.V) : C(I, X × I) :=
  endWhisker f.s f.t (levelPath p 0) (levelPath p 1) f.map v

/-- The whisker at the source of a relative graph carried along the path `p` is the path `p` at the
level `0`. -/
theorem rebaseWhisker_s : f.rebaseWhisker p f.s = levelPath p 0 :=
  endWhisker_s _ _ _ _ _

/-- The whisker at the sink of a relative graph carried along the path `p` is the path `p` at the
level `1`. -/
theorem rebaseWhisker_t : f.rebaseWhisker p f.t = levelPath p 1 :=
  endWhisker_t _ _ _ _ _ f.s_ne_t

/-- The whisker at a vertex other than the source and the sink is the constant curve at the image of
the vertex. -/
theorem rebaseWhisker_of_ne {v : f.graph.V} (hs : v ≠ f.s) (ht : v ≠ f.t) :
    f.rebaseWhisker p v = .const I (f.map (f.graph.vertex v)) :=
  endWhisker_of_ne _ _ _ _ _ hs ht

/-- Every whisker of a relative graph carried along a path ends at the image of its vertex. -/
theorem rebaseWhisker_one (v : f.graph.V) : f.rebaseWhisker p v 1 = f.map (f.graph.vertex v) :=
  endWhisker_one ((congrArg (fun x ↦ (x, (0 : I))) p.target).trans f.map_s.symm)
    ((congrArg (fun x ↦ (x, (1 : I))) p.target).trans f.map_t.symm) v

/-- The relative graph `f` with base point `x₀` carried to the base point `x₁` along a path `p`
from `x₁` to `x₀`: the source moves along `p` at the height `0` and the sink along `p` at the
height `1`, so that the edge at the source first runs along `p` and the edge at the sink ends
with the reverse of `p`. -/
def rebase : RelGraphRep X x₁ n where
  graph := f.graph
  s := f.s
  t := f.t
  isGnPrime := f.isGnPrime
  map := slideEnds f.s f.t (levelPath p 0) (levelPath p 1) f.map
    ((congrArg (fun x ↦ (x, (0 : I))) p.target).trans f.map_s.symm)
    ((congrArg (fun x ↦ (x, (1 : I))) p.target).trans f.map_t.symm)
  map_s := (congrArg (fun k : C(I, X × I) ↦ k 0) (f.rebaseWhisker_s p)).trans
    (congrArg (fun x ↦ (x, (0 : I))) p.source)
  map_t := (congrArg (fun k : C(I, X × I) ↦ k 0) (f.rebaseWhisker_t p)).trans
    (congrArg (fun x ↦ (x, (1 : I))) p.source)

/-- The relative graph carried along a path sends a vertex to the beginning of its whisker. -/
theorem rebase_map_vertex (v : f.graph.V) :
    (f.rebase p).map (f.graph.vertex v) = f.rebaseWhisker p v 0 := rfl

/-- The relative graph carried along a path sends an edge to the edge with the whiskers at its two
ends. -/
theorem rebase_map_edge (e : f.graph.E) (u : I) :
    (f.rebase p).map (f.graph.cellPoint (.inl e) u) =
      slidePath f.map (f.rebaseWhisker p) (f.rebaseWhisker_one p) e u := rfl

/-- The relative graph carried along a path agrees with the given one on the loops. -/
theorem rebase_map_loop (l : f.graph.L) (u : I) :
    (f.rebase p).map (f.graph.cellPoint (.inr l) u) = f.map (f.graph.cellPoint (.inr l) u) := rfl

/-- The constant homotopy of a curve, as a curve in the space of curves. -/
def constCurve {Y : Type u} [TopologicalSpace Y] (a : C(I, Y)) : C(I, C(I, Y)) :=
  ⟨fun r ↦ ContinuousMap.const I (a r), ContinuousMap.continuous_const'.comp a.continuous⟩

/-- **The change of the base point respects homotopies**: the class of the carried graph does not
change when the map of the graph changes by a homotopy that fixes the source and the sink. -/
theorem mk_rebase_withMap {m : C(f.graph.Realization, X × I)}
    (hs : m (f.graph.vertex f.s) = (x₀, 0)) (ht : m (f.graph.vertex f.t) = (x₀, 1))
    (F : ContinuousMap.HomotopyRel m f.map {f.graph.vertex f.s, f.graph.vertex f.t}) :
    (Quot.mk _ ((f.withMap m hs ht).rebase p) : RelGraphIn X x₁ n) = Quot.mk _ (f.rebase p) := by
  let M : C(f.graph.Realization, C(I, X × I)) := ContinuousMap.curry
    ⟨fun q : f.graph.Realization × I ↦ F.symm (q.2, q.1), F.symm.continuous.comp continuous_swap⟩
  have hA : constCurve (levelPath p 0) 1 = M (f.graph.vertex f.s) :=
    ContinuousMap.ext fun r ↦ ((congrArg (fun x ↦ (x, (0 : I))) p.target).trans
      f.map_s.symm).trans (F.symm.eq_fst r (Or.inl rfl)).symm
  have hB : constCurve (levelPath p 1) 1 = M (f.graph.vertex f.t) :=
    ContinuousMap.ext fun r ↦ ((congrArg (fun x ↦ (x, (1 : I))) p.target).trans
      f.map_t.symm).trans (F.symm.eq_fst r (Or.inr rfl)).symm
  let K := slideEnds f.s f.t (constCurve (levelPath p 0)) (constCurve (levelPath p 1)) M hA hB
  have h0 : (evalAt (X × I) 0).comp K = (f.rebase p).map :=
    (comp_slideEnds _ _ _ _ _ hA hB _).trans (slideEnds_congr _ _ _ _ rfl rfl
      (ContinuousMap.ext fun z ↦ F.symm.apply_zero z)
      ((congrArg (fun x ↦ (x, (0 : I))) p.target).trans f.map_s.symm)
      ((congrArg (fun x ↦ (x, (1 : I))) p.target).trans f.map_t.symm))
  have h1 : (evalAt (X × I) 1).comp K = ((f.withMap m hs ht).rebase p).map :=
    (comp_slideEnds _ _ _ _ _ hA hB _).trans (slideEnds_congr _ _ _ _ rfl rfl
      (ContinuousMap.ext fun z ↦ F.symm.apply_one z)
      ((congrArg (fun x ↦ (x, (0 : I))) p.target).trans hs.symm)
      ((congrArg (fun x ↦ (x, (1 : I))) p.target).trans ht.symm))
  refine Quot.sound ⟨Iso.refl f.graph, ⟨⟨⟨K.uncurry.comp ⟨Prod.swap, continuous_swap⟩,
    fun z ↦ (congrFun (congrArg DFunLike.coe h0) z).trans
      (congrFun (congrArg DFunLike.coe (comp_refl_realize (f.rebase p).map).symm) z),
    fun z ↦ congrFun (congrArg DFunLike.coe h1) z⟩, ?_⟩⟩⟩
  rintro r z (rfl | rfl)
  · change endWhisker f.s f.t (constCurve (levelPath p 0)) (constCurve (levelPath p 1)) M f.s 0 r =
      endWhisker f.s f.t (levelPath p 0) (levelPath p 1) f.map f.s 0
    rw [endWhisker_s, endWhisker_s]
    rfl
  · change endWhisker f.s f.t (constCurve (levelPath p 0)) (constCurve (levelPath p 1)) M f.t 0 r =
      endWhisker f.s f.t (levelPath p 0) (levelPath p 1) f.map f.t 0
    rw [endWhisker_t _ _ _ _ _ f.s_ne_t, endWhisker_t _ _ _ _ _ f.s_ne_t]
    rfl

variable {f} in
/-- **The change of the base point respects isomorphisms** of graphs. -/
theorem mk_rebase_eq_of_iso {g : RelGraphRep X x₀ n} (φ : Iso f.graph g.graph)
    (hs : (g.map.comp φ.realize) (f.graph.vertex f.s) = (x₀, 0))
    (ht : (g.map.comp φ.realize) (f.graph.vertex f.t) = (x₀, 1)) :
    (Quot.mk _ ((f.withMap (g.map.comp φ.realize) hs ht).rebase p) : RelGraphIn X x₁ n) =
      Quot.mk _ (g.rebase p) := by
  have hw : ∀ v, (f.withMap (g.map.comp φ.realize) hs ht).rebaseWhisker p v =
      g.rebaseWhisker p (φ.V v) := fun v ↦ by
    unfold rebaseWhisker
    rw [endWhisker_iso, iso_s φ, iso_t φ]
  have hE : ∀ e u, ((f.withMap (g.map.comp φ.realize) hs ht).rebase p).map
      (f.graph.cellPoint (.inl e) u) = (g.rebase p).map (g.graph.cellPoint (.inl (φ.E e)) u) := by
    intro e u
    refine (rebase_map_edge (f.withMap (g.map.comp φ.realize) hs ht) p e u).trans
      (Eq.trans ?_ (g.rebase_map_edge p (φ.E e) u).symm)
    exact slidePath_congr_apply _ _ _ _ e (φ.E e)
      (fun r ↦ congrArg (fun k : C(I, X × I) ↦ k r) ((hw _).trans
        (congrArg (g.rebaseWhisker p) (φ.src_comm e).symm)))
      (fun _ ↦ rfl)
      (fun r ↦ congrArg (fun k : C(I, X × I) ↦ k r) ((hw _).trans
        (congrArg (g.rebaseWhisker p) (φ.tgt_comm e).symm))) u
  exact mk_eq_of_reparam (h := g.rebase p) (h' := (f.withMap (g.map.comp φ.realize) hs ht).rebase p)
    φ (fun _ ↦ ContinuousMap.id I) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v ↦ congrArg (fun k : C(I, X × I) ↦ k 0) (hw v)) hE (fun _ _ ↦ rfl)

/-- **The change of the base point is well defined on classes.** -/
theorem mk_rebase_congr {f g : RelGraphRep X x₀ n} (p : Path x₁ x₀)
    (h : ∃ φ : Iso f.graph g.graph, (g.map.comp φ.realize).HomotopicRel f.map
      {f.graph.vertex f.s, f.graph.vertex f.t}) :
    (Quot.mk _ (f.rebase p) : RelGraphIn X x₁ n) = Quot.mk _ (g.rebase p) := by
  obtain ⟨φ, ⟨F⟩⟩ := h
  have hs : (g.map.comp φ.realize) (f.graph.vertex f.s) = (x₀, 0) :=
    (congrArg (fun v ↦ g.map (g.graph.vertex v)) (iso_s φ)).trans g.map_s
  have ht : (g.map.comp φ.realize) (f.graph.vertex f.t) = (x₀, 1) :=
    (congrArg (fun v ↦ g.map (g.graph.vertex v)) (iso_t φ)).trans g.map_t
  exact (f.mk_rebase_withMap p hs ht F).symm.trans (mk_rebase_eq_of_iso p φ hs ht)

section Stack

variable (g : RelGraphRep X x₀ n)

/-- The path of a vertex of a stacking product is the compressed path of the vertex in its
factor. -/
theorem rebaseWhisker_stack (v : (f.stackGraph g).V) :
    (f.stack g).rebaseWhisker p v =
      Sum.elim (fun z ↦ (heightMap ⟨lowerHalf, continuous_lowerHalf⟩).comp (f.rebaseWhisker p z))
        (fun z ↦ (heightMap ⟨upperHalf, continuous_upperHalf⟩).comp (g.rebaseWhisker p z)) v.1 := by
  have e₀ : levelPath p 0 =
      (heightMap ⟨lowerHalf, continuous_lowerHalf⟩).comp (levelPath p 0) :=
    ContinuousMap.ext fun r ↦ Prod.ext rfl lowerHalf_zero.symm
  have e₁ : levelPath p 1 =
      (heightMap ⟨upperHalf, continuous_upperHalf⟩).comp (levelPath p 1) :=
    ContinuousMap.ext fun r ↦ Prod.ext rfl upperHalf_one.symm
  obtain ⟨z | z, hz⟩ := v
  · by_cases hs : z = f.s
    · subst hs
      exact ((f.stack g).rebaseWhisker_s p).trans (e₀.trans (congrArg
        ((heightMap ⟨lowerHalf, continuous_lowerHalf⟩).comp ·) (f.rebaseWhisker_s p).symm))
    · have ht : z ≠ f.t := fun h ↦ hz (Or.inl (congrArg Sum.inl h))
      have e : (ContinuousMap.const I ((f.stack g).map ((f.stackGraph g).vertex ⟨.inl z, hz⟩)) :
          C(I, X × I)) = (heightMap ⟨lowerHalf, continuous_lowerHalf⟩).comp
            (.const I (f.map (f.graph.vertex z))) := ContinuousMap.ext fun _ ↦ rfl
      exact ((f.stack g).rebaseWhisker_of_ne p
        (fun h ↦ hs (Sum.inl_injective (congrArg Subtype.val h)))
        (fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h))).trans (e.trans (congrArg
          ((heightMap ⟨lowerHalf, continuous_lowerHalf⟩).comp ·)
            (f.rebaseWhisker_of_ne p hs ht).symm))
  · by_cases ht : z = g.t
    · subst ht
      exact ((f.stack g).rebaseWhisker_t p).trans (e₁.trans (congrArg
        ((heightMap ⟨upperHalf, continuous_upperHalf⟩).comp ·) (g.rebaseWhisker_t p).symm))
    · have hs : z ≠ g.s := fun h ↦ hz (Or.inr (congrArg Sum.inr h))
      have e : (ContinuousMap.const I ((f.stack g).map ((f.stackGraph g).vertex ⟨.inr z, hz⟩)) :
          C(I, X × I)) = (heightMap ⟨upperHalf, continuous_upperHalf⟩).comp
            (.const I (g.map (g.graph.vertex z))) := ContinuousMap.ext fun _ ↦ rfl
      exact ((f.stack g).rebaseWhisker_of_ne p
        (fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h))
        (fun h ↦ ht (Sum.inr_injective (congrArg Subtype.val h)))).trans (e.trans (congrArg
          ((heightMap ⟨upperHalf, continuous_upperHalf⟩).comp ·)
            (g.rebaseWhisker_of_ne p hs ht).symm))

/-- **The change of the base point respects the stacking product**: the carried stacking product
of `f` and `g` has the class of the stacking product of the carried graphs. -/
theorem mk_rebase_stack :
    (Quot.mk _ ((f.stack g).rebase p) : RelGraphIn X x₁ n) =
      Quot.mk _ ((f.rebase p).stack (g.rebase p)) := by
  classical
  let θ : C(X × I, X × I) := heightMap ⟨lowerHalf, continuous_lowerHalf⟩
  let θ' : C(X × I, X × I) := heightMap ⟨upperHalf, continuous_upperHalf⟩
  have hW : ∀ (v : (f.stackGraph g).V) (r : I), (f.stack g).rebaseWhisker p v r =
      Sum.elim (fun z ↦ θ (f.rebaseWhisker p z r)) (fun z ↦ θ' (g.rebaseWhisker p z r)) v.1 := by
    intro v r
    refine (congrArg (fun k : C(I, X × I) ↦ k r) (f.rebaseWhisker_stack p g v)).trans ?_
    rcases v.1 with z | z <;> rfl
  refine mk_eq_of_homotopic' (h := (f.rebase p).stack (g.rebase p)) (h' := (f.stack g).rebase p)
    (Iso.refl (f.stackGraph g)) (fun v ↦ ?_) (fun e' ↦ ?_) (fun l u ↦ ?_)
  · refine (hW v 0).trans ?_
    obtain ⟨z | z, hz⟩ := v <;> rfl
  · have hwf : ∀ v, (θ.comp (f.rebaseWhisker p v)) 1 = (θ.comp f.map) (f.graph.vertex v) :=
      fun v ↦ congrArg θ (f.rebaseWhisker_one p v)
    have hwg : ∀ v, (θ'.comp (g.rebaseWhisker p v)) 1 = (θ'.comp g.map) (g.graph.vertex v) :=
      fun v ↦ congrArg θ' (g.rebaseWhisker_one p v)
    have K1 : ∀ (a : f.graph.E) (u : I), θ ((f.rebase p).map (f.graph.cellPoint (.inl a) u)) =
        slidePath (θ.comp f.map) (fun v ↦ θ.comp (f.rebaseWhisker p v)) hwf a u :=
      fun a u ↦ comp_slidePath f.map _ (f.rebaseWhisker_one p) θ a u
    have K2 : ∀ (a : g.graph.E) (u : I), θ' ((g.rebase p).map (g.graph.cellPoint (.inl a) u)) =
        slidePath (θ'.comp g.map) (fun v ↦ θ'.comp (g.rebaseWhisker p v)) hwg a u :=
      fun a u ↦ comp_slidePath g.map _ (g.rebaseWhisker_one p) θ' a u
    have hsrc : ((f.stackGraph g).src e').1 = Sum.map f.graph.src g.graph.src e'.1 := rfl
    by_cases he : e'.1 = .inl f.lastEdge
    · have htgt : ((f.stackGraph g).tgt e').1 = Sum.inr (g.graph.tgt g.firstEdge) :=
        congrArg (f.endVertex g true) (f.stackEdge_true_of_eq g he)
      let A := whisker (θ.comp f.map) (fun v ↦ θ.comp (f.rebaseWhisker p v)) hwf
        (f.graph.src f.lastEdge)
      let F := edgePath (θ.comp f.map) f.lastEdge
      let C := whisker (θ.comp f.map) (fun v ↦ θ.comp (f.rebaseWhisker p v)) hwf
        (f.graph.tgt f.lastEdge)
      let G := (edgePath (θ'.comp g.map) g.firstEdge).cast (f.stackSumMap_mid g) rfl
      let B := whisker (θ'.comp g.map) (fun v ↦ θ'.comp (g.rebaseWhisker p v)) hwg
        (g.graph.tgt g.firstEdge)
      refine ⟨_, _, A.trans ((F.trans G).trans B.symm),
        (A.trans (F.trans C.symm)).trans (C.trans (G.trans B.symm)),
        (homotopic_trans_cancel A F C G B.symm).symm, fun u ↦ ?_, fun u ↦ ?_⟩
      · refine ((f.stack g).rebase_map_edge p e' u).trans ?_
        refine trans_congr_apply (A := whisker (f.stack g).map ((f.stack g).rebaseWhisker p)
          ((f.stack g).rebaseWhisker_one p) ((f.stackGraph g).src e')) (A' := A) (fun r ↦ ?_)
          (trans_congr_apply (A := edgePath (f.stack g).map e') (A' := F.trans G) (fun r ↦ ?_)
            (symm_congr_apply (A := whisker (f.stack g).map ((f.stack g).rebaseWhisker p)
              ((f.stack g).rebaseWhisker_one p) ((f.stackGraph g).tgt e')) (A' := B)
                (fun r ↦ ?_))) u
        · refine (hW _ r).trans ?_
          rw [hsrc, he]
          rfl
        · refine (if_pos he).trans ?_
          exact trans_congr_apply (A := edgePath (f.stackSumMap g) (Sum.inl f.lastEdge))
            (A' := F) (fun _ ↦ rfl) (fun _ ↦ rfl) r
        · refine (hW _ r).trans ?_
          rw [htgt]
          rfl
      · refine (if_pos he).trans ?_
        refine trans_congr_apply
          (A := edgePath ((f.rebase p).stackSumMap (g.rebase p)) (Sum.inl f.lastEdge))
          (A' := A.trans (F.trans C.symm)) (fun r ↦ K1 f.lastEdge r) (fun r ↦ ?_) u
        refine (K2 g.firstEdge r).trans ?_
        refine trans_congr_apply (A := whisker (θ'.comp g.map)
          (fun v ↦ θ'.comp (g.rebaseWhisker p v)) hwg (g.graph.src g.firstEdge)) (A' := C)
          (fun r' ↦ ?_) (fun _ ↦ rfl) r
        change θ' (g.rebaseWhisker p (g.graph.src g.firstEdge) r') =
          θ (f.rebaseWhisker p (f.graph.tgt f.lastEdge) r')
        rw [g.src_firstEdge, f.tgt_lastEdge, rebaseWhisker_s, rebaseWhisker_t]
        exact Prod.ext rfl lowerHalf_one.symm
    · have htgt : ((f.stackGraph g).tgt e').1 = Sum.map f.graph.tgt g.graph.tgt e'.1 :=
        congrArg (f.endVertex g true) (f.stackEdge_true_of_ne g he)
      refine ⟨_, _, slidePath (f.stack g).map ((f.stack g).rebaseWhisker p)
        ((f.stack g).rebaseWhisker_one p) e', _, Path.Homotopic.refl _, fun _ ↦ rfl, fun u ↦ ?_⟩
      refine (if_neg he).trans ?_
      have hj : ∀ r, f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) e' r =
          f.stackSumMap g ((f.graph.sum g.graph).cellPoint (.inl e'.1) r) := fun r ↦ if_neg he
      obtain ⟨a | a, ha⟩ := e'
      · have key : slidePath (f.stack g).map ((f.stack g).rebaseWhisker p)
            ((f.stack g).rebaseWhisker_one p) ⟨.inl a, ha⟩ u =
              slidePath (θ.comp f.map) (fun v ↦ θ.comp (f.rebaseWhisker p v)) hwf a u := by
          refine slidePath_congr_apply (f.stack g).map ((f.stack g).rebaseWhisker p)
            ((f.stack g).rebaseWhisker_one p) hwf ⟨.inl a, ha⟩ a (fun r ↦ ?_) (fun r ↦ ?_)
            (fun r ↦ ?_) u
          · exact (hW _ r).trans (congrArg (Sum.elim (fun z ↦ θ (f.rebaseWhisker p z r))
              (fun z ↦ θ' (g.rebaseWhisker p z r))) hsrc)
          · exact hj r
          · exact (hW _ r).trans (congrArg (Sum.elim (fun z ↦ θ (f.rebaseWhisker p z r))
              (fun z ↦ θ' (g.rebaseWhisker p z r))) htgt)
        exact (K1 a u).trans key.symm
      · have key : slidePath (f.stack g).map ((f.stack g).rebaseWhisker p)
            ((f.stack g).rebaseWhisker_one p) ⟨.inr a, ha⟩ u =
              slidePath (θ'.comp g.map) (fun v ↦ θ'.comp (g.rebaseWhisker p v)) hwg a u := by
          refine slidePath_congr_apply (f.stack g).map ((f.stack g).rebaseWhisker p)
            ((f.stack g).rebaseWhisker_one p) hwg ⟨.inr a, ha⟩ a (fun r ↦ ?_) (fun r ↦ ?_)
            (fun r ↦ ?_) u
          · exact (hW _ r).trans (congrArg (Sum.elim (fun z ↦ θ (f.rebaseWhisker p z r))
              (fun z ↦ θ' (g.rebaseWhisker p z r))) hsrc)
          · exact hj r
          · exact (hW _ r).trans (congrArg (Sum.elim (fun z ↦ θ (f.rebaseWhisker p z r))
              (fun z ↦ θ' (g.rebaseWhisker p z r))) htgt)
        exact (K2 a u).trans key.symm
  · rcases l with l | l <;> rfl

end Stack

/-- The carried edge from the source to the sink of a relative graph, when the edge runs along
a contractible loop at `x₀` with the height as parameter: its path is homotopic to the path along
a contractible loop at `x₁` with the height as parameter. -/
theorem exists_homotopic_rebase_edge (e : f.graph.E) (hs : f.graph.src e = f.s)
    (ht : f.graph.tgt e = f.t) (q : Path x₀ x₀) (hq : q.Homotopic (Path.refl x₀))
    (hE : ∀ u, f.map (f.graph.cellPoint (.inl e) u) = (q u, u)) (q' : Path x₁ x₁)
    (hq' : q'.Homotopic (Path.refl x₁)) :
    ∃ (x y : X × I) (P Q : Path x y), P.Homotopic Q ∧
      (∀ u, (f.rebase p).map (f.graph.cellPoint (.inl e) u) = P u) ∧ ∀ u, (q' u, u) = Q u := by
  let idP : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let P : Path (x₁, (0 : I)) (x₁, (1 : I)) :=
    (p.prod (Path.refl 0)).trans ((q.prod idP).trans (p.prod (Path.refl 1)).symm)
  refine ⟨_, _, P, q'.prod idP, homotopic_of_fst_snd _ _ ?_ (homotopic_of_unitInterval _ _),
    fun u ↦ ?_, fun _ ↦ rfl⟩
  · have e1 : P.map continuous_fst = p.trans (q.trans p.symm) := by
      simp only [P, Path.map_trans]
      rfl
    have e2 : (q'.prod idP).map continuous_fst = q' := rfl
    rw [e1, e2]
    exact ((Path.Homotopic.hcomp (Path.Homotopic.refl p)
      ((Path.Homotopic.hcomp hq (Path.Homotopic.refl p.symm)).trans
        (Path.Homotopic.refl_trans p.symm))).trans (Path.Homotopic.trans_symm p)).trans hq'.symm
  · refine (f.rebase_map_edge p e u).trans ?_
    refine trans_congr_apply (A := whisker f.map (f.rebaseWhisker p) (f.rebaseWhisker_one p)
      (f.graph.src e)) (A' := p.prod (Path.refl 0)) (fun r ↦ ?_)
      (trans_congr_apply (A := edgePath f.map e) (A' := q.prod idP) hE
        (symm_congr_apply (A := whisker f.map (f.rebaseWhisker p) (f.rebaseWhisker_one p)
          (f.graph.tgt e)) (A' := p.prod (Path.refl 1)) (fun r ↦ ?_))) u
    · change f.rebaseWhisker p (f.graph.src e) r = (p r, 0)
      rw [hs, rebaseWhisker_s]
      rfl
    · change f.rebaseWhisker p (f.graph.tgt e) r = (p r, 1)
      rw [ht, rebaseWhisker_t]
      rfl

/-- The paths of the vertices for the way back are the reverses of the paths of the vertices. -/
theorem rebaseWhisker_rebase (v : f.graph.V) (r : I) :
    (f.rebase p).rebaseWhisker p.symm v r = f.rebaseWhisker p v (σ r) := by
  by_cases hs : v = f.s
  · subst hs
    exact (congrArg (fun k : C(I, X × I) ↦ k r) ((f.rebase p).rebaseWhisker_s p.symm)).trans
      (congrArg (fun k : C(I, X × I) ↦ k (σ r)) (f.rebaseWhisker_s p)).symm
  · by_cases ht : v = f.t
    · subst ht
      exact (congrArg (fun k : C(I, X × I) ↦ k r) ((f.rebase p).rebaseWhisker_t p.symm)).trans
        (congrArg (fun k : C(I, X × I) ↦ k (σ r)) (f.rebaseWhisker_t p)).symm
    · refine (congrArg (fun k : C(I, X × I) ↦ k r)
        ((f.rebase p).rebaseWhisker_of_ne p.symm hs ht)).trans ?_
      refine Eq.trans ?_ (congrArg (fun k : C(I, X × I) ↦ k (σ r))
        (f.rebaseWhisker_of_ne p hs ht)).symm
      exact (f.rebase_map_vertex p v).trans
        (congrArg (fun k : C(I, X × I) ↦ k 0) (f.rebaseWhisker_of_ne p hs ht))

/-- **Carrying a relative graph along a path and back along the reverse path gives its
class.** -/
theorem mk_rebase_rebase :
    (Quot.mk _ ((f.rebase p).rebase p.symm) : RelGraphIn X x₀ n) = Quot.mk _ f := by
  have hV : ∀ v, ((f.rebase p).rebase p.symm).map (f.graph.vertex v) = f.map (f.graph.vertex v) :=
    fun v ↦ ((f.rebaseWhisker_rebase p v 0).trans (congrArg (f.rebaseWhisker p v)
      unitInterval.symm_zero)).trans (f.rebaseWhisker_one p v)
  refine mk_eq_of_homotopic' (h := f) (h' := (f.rebase p).rebase p.symm) (Iso.refl f.graph) hV
    (fun e ↦ ?_) (fun _ _ ↦ rfl)
  let A₁ := whisker f.map (f.rebaseWhisker p) (f.rebaseWhisker_one p) (f.graph.src e)
  let B₁ := whisker f.map (f.rebaseWhisker p) (f.rebaseWhisker_one p) (f.graph.tgt e)
  let A₂ := (whisker (f.rebase p).map ((f.rebase p).rebaseWhisker p.symm)
    ((f.rebase p).rebaseWhisker_one p.symm) (f.graph.src e)).cast (hV _).symm rfl
  let B₂ := (whisker (f.rebase p).map ((f.rebase p).rebaseWhisker p.symm)
    ((f.rebase p).rebaseWhisker_one p.symm) (f.graph.tgt e)).cast (hV _).symm rfl
  refine ⟨_, _, A₂.trans ((A₁.trans ((edgePath f.map e).trans B₁.symm)).trans B₂.symm),
    edgePath f.map e, homotopic_whisker_cancel A₂ A₁ _ B₁ B₂
      (homotopic_refl_of_symm A₂ A₁ fun u ↦ f.rebaseWhisker_rebase p _ u)
      (homotopic_refl_of_symm B₂ B₁ fun u ↦ f.rebaseWhisker_rebase p _ u), fun u ↦ ?_, fun _ ↦ rfl⟩
  exact ((f.rebase p).rebase_map_edge p.symm e u).trans (trans_congr_apply
    (A := whisker (f.rebase p).map ((f.rebase p).rebaseWhisker p.symm)
      ((f.rebase p).rebaseWhisker_one p.symm) (f.graph.src e)) (A' := A₂) (fun _ ↦ rfl)
    (trans_congr_apply (A := edgePath (f.rebase p).map e)
      (A' := A₁.trans ((edgePath f.map e).trans B₁.symm)) (fun _ ↦ rfl)
      (symm_congr_apply (A := whisker (f.rebase p).map ((f.rebase p).rebaseWhisker p.symm)
        ((f.rebase p).rebaseWhisker_one p.symm) (f.graph.tgt e)) (A' := B₂) (fun _ ↦ rfl))) u)

end RelGraphRep

/-- The change of the base point on classes of relative graphs, along a path `p` from `x₁` to
`x₀`: the class of the carried graph. -/
def RelGraphIn.rebase (p : Path x₁ x₀) (c : RelGraphIn X x₀ n) : RelGraphIn X x₁ n :=
  Quot.lift (fun f : RelGraphRep X x₀ n ↦ (Quot.mk _ (f.rebase p) : RelGraphIn X x₁ n))
    (fun _ _ h ↦ RelGraphRep.mk_rebase_congr p h) c

/-- Carrying a class of relative graphs along a path and back along the reverse path gives the
class. -/
theorem RelGraphIn.rebase_rebase (p : Path x₁ x₀) (c : RelGraphIn X x₀ n) :
    (c.rebase p).rebase p.symm = c := by
  induction c using Quot.ind with
  | mk f => exact f.mk_rebase_rebase p

/-- The chosen loop in the class of the constant loop is contractible. -/
theorem homotopic_out_one (y : X) :
    (Quotient.out (s := Path.Homotopic.setoid y y)
      (FundamentalGroup.toPath (1 : FundamentalGroup.Concat X y).unop)).Homotopic (Path.refl y) :=
  Quotient.mk_out (s := Path.Homotopic.setoid y y) (Path.refl y)

/-- **The edge along the constant loop at `x₀` is carried to the edge along the constant loop at
`x₁`.** -/
theorem RelGraphIn.rebase_edgeGraph_one (p : Path x₁ x₀) :
    RelGraphIn.rebase p (edgeGraph n (1 : FundamentalGroup.Concat X x₀)) = edgeGraph n 1 := by
  refine RelGraphRep.mk_eq_of_homotopic' (Iso.refl interval) ?_ ?_ ?_
  · intro v
    cases v
    · exact RelGraphRep.map_s _
    · exact RelGraphRep.map_t _
  · intro e
    exact RelGraphRep.exists_homotopic_rebase_edge _ p e rfl rfl _ (homotopic_out_one x₀)
      (fun _ ↦ rfl) _ (homotopic_out_one x₁)
  · intro l
    exact l.elim

/-- **The edge with a loop along the constant loop at `x₀` is carried to the edge with a loop
along the constant loop at `x₁`.** -/
theorem RelGraphIn.rebase_edgeLoopGraph_one (p : Path x₁ x₀) :
    RelGraphIn.rebase p (edgeLoopGraph n (1 : FundamentalGroup.Concat X x₀)) =
      edgeLoopGraph n 1 := by
  let θ : C(X, X × I) :=
    ⟨fun x ↦ (x, ⟨1 / 2, by constructor <;> norm_num⟩), continuous_id.prodMk continuous_const⟩
  refine RelGraphRep.mk_eq_of_homotopic (Iso.refl intervalCircle) ?_ ?_ ?_
  · intro v
    cases v
    · exact RelGraphRep.map_s _
    · exact RelGraphRep.map_t _
  · intro e
    exact RelGraphRep.exists_homotopic_rebase_edge _ p e rfl rfl (Path.refl x₀)
      (Path.Homotopic.refl _) (fun _ ↦ rfl) (Path.refl x₁) (Path.Homotopic.refl _)
  · intro l
    exact ⟨_, _, ((LoopHomotopic.of_homotopic (homotopic_out_one x₀)).trans
      ((LoopHomotopic.const p.symm).trans
        (LoopHomotopic.of_homotopic (homotopic_out_one x₁)).symm)).comp θ,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

section Algebra

/-- The change of the base point as a map of relative graph algebras, along a path `p` from `x₁`
to `x₀`: the class of a relative graph goes to the class of the carried graph. -/
def rebaseHom (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀) :
    RelGraphAlgebra X R n x₀ →ₐ[R] RelGraphAlgebra X R n x₁ :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun c : RelGraphIn X x₀ n ↦
      RelGraphAlgebra.of X R n x₁ (c.rebase p), by
    have hι : ∀ c : RelGraphIn X x₀ n, FreeAlgebra.lift R (fun c : RelGraphIn X x₀ n ↦
        RelGraphAlgebra.of X R n x₁ (c.rebase p)) (FreeAlgebra.ι R c) =
          RelGraphAlgebra.of X R n x₁ (c.rebase p) := fun c ↦ FreeAlgebra.lift_ι_apply _ _
    rintro a b (⟨f, g, h, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have e1 : RelGraphIn.rebase p (Quot.mk _ h) = Quot.mk _ ((f.rebase p).stack (g.rebase p)) :=
        (congrArg (RelGraphIn.rebase p) (RelGraphRep.mk_stack_eq_of_isStackingOf hst).symm).trans
          (f.mk_rebase_stack p g)
      have e2 : RelGraphAlgebra.of X R n x₁ (Quot.mk _ ((f.rebase p).stack (g.rebase p))) =
          RelGraphAlgebra.of X R n x₁ (Quot.mk _ (f.rebase p)) *
            RelGraphAlgebra.of X R n x₁ (Quot.mk _ (g.rebase p)) :=
        (RingQuot.mkAlgHom_rel R (s := stackRel X R n x₁) (Or.inl ⟨f.rebase p, g.rebase p, _,
          (f.rebase p).isStackingOf_stack (g.rebase p), rfl, rfl⟩)).trans (map_mul _ _ _)
      exact (hι (Quot.mk _ h)).trans ((congrArg _ e1).trans (e2.trans ((congrArg₂ (· * ·)
        (hι (Quot.mk _ f)) (hι (Quot.mk _ g))).symm.trans
          (map_mul (FreeAlgebra.lift R _) _ _).symm)))
    · exact (hι _).trans ((congrArg _ (RelGraphIn.rebase_edgeGraph_one p)).trans
        ((RingQuot.mkAlgHom_rel R (s := stackRel X R n x₁) (Or.inr ⟨rfl, rfl⟩)).trans
          ((map_one _).trans (map_one (FreeAlgebra.lift R _)).symm)))⟩

/-- The homomorphism of relative graph algebras along a path sends the class of a relative graph to
the class of the graph carried along the path. -/
theorem rebaseHom_of (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀)
    (c : RelGraphIn X x₀ n) :
    rebaseHom R n p (RelGraphAlgebra.of X R n x₀ c) = RelGraphAlgebra.of X R n x₁ (c.rebase p) := by
  rw [rebaseHom, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Carrying the relative graph algebra along a path and back along the reversed path is the
identity. -/
theorem rebaseHom_comp_rebaseHom (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X}
    (p : Path x₁ x₀) :
    (rebaseHom R n p.symm).comp (rebaseHom R n p) = AlgHom.id R (RelGraphAlgebra X R n x₀) :=
  RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun c ↦
    ((congrArg (rebaseHom R n p.symm) (rebaseHom_of R n p c)).trans
      (rebaseHom_of R n p.symm _)).trans (congrArg _ (RelGraphIn.rebase_rebase p c))))

/-- **The relative graph algebras at two points joined by a path are isomorphic**: the change of
the base point along a path `p` from `x₁` to `x₀`, with inverse the change of the base point
along the reverse of `p`. -/
def rebaseEquiv (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀) :
    RelGraphAlgebra X R n x₀ ≃ₐ[R] RelGraphAlgebra X R n x₁ :=
  AlgEquiv.ofAlgHom (rebaseHom R n p) (rebaseHom R n p.symm)
    ((congrArg (fun q ↦ (rebaseHom R n q).comp (rebaseHom R n p.symm)) p.symm_symm.symm).trans
      (rebaseHom_comp_rebaseHom R n p.symm))
    (rebaseHom_comp_rebaseHom R n p)

end Algebra

end Skein

end
