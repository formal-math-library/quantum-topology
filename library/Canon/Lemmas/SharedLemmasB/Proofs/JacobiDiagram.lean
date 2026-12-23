/-
Isomorphic Jacobi diagrams in the two parts of the library.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Jacobi.DiagramIsomorphism
import Canon.Lemmas.JacobiDiagram.OfGraph

/-!
# Jacobi diagrams of uni-trivalent graphs

A uni-trivalent graph with numbered legs gives a Jacobi diagram without skeleton
(`JacobiDiagram.ofGraph`), and one of the other part of the library (`Jacobi.Diagram.toLegged`).  Both have the
same degree, and two graphs have isomorphic diagrams in one library exactly when they have
isomorphic diagrams in the other one.

## Main results

* `SharedLemmasB.nonempty_iso_iff_isIso`: the comparison of the isomorphisms.
* `SharedLemmasB.degree_toLegged`: the comparison of the degrees.
-/

open Canon.FiniteType

namespace SharedLemmasB

variable {n n' m : ℕ}

/-- The half-edges of a graph and the ends of the edges of its diagram in the other part of the library. -/
noncomputable def endsEquiv (D : Jacobi.Diagram (Fin n) (Fin m)) :
    Jacobi.HalfEdge (Fin n) (Fin m) ≃ D.toLegged.toDiagram.Ends :=
  ((Fintype.equivFin (Fin n)).prodCongr (Equiv.refl (Fin 3))).sumCongr
    ((Fintype.equivFin (Fin m)).trans
      (Equiv.emptySum (Σ _ : (Skeleton.circles 0).Component, Fin 0) _).symm)

/-- The two half-edges of an edge of the graph are the two ends of the edge of its diagram. -/
theorem mate_endsEquiv (D : Jacobi.Diagram (Fin n) (Fin m)) (a : Jacobi.HalfEdge (Fin n) (Fin m)) :
    D.toLegged.toDiagram.mate (endsEquiv D a) = endsEquiv D (D.pair a) := by
  show endsEquiv D (D.pair ((endsEquiv D).symm (endsEquiv D a))) = _
  rw [Equiv.symm_apply_apply]

variable {D : Jacobi.Diagram (Fin n) (Fin m)} {D' : Jacobi.Diagram (Fin n') (Fin m)}

/-- The diagrams of two graphs in the other part of the library are isomorphic exactly when the graphs are. -/
theorem nonempty_iso_toLegged_iff :
    Nonempty (D.toLegged.toDiagram.Iso D'.toLegged.toDiagram) ↔ D.IsIsomorphicTo D' := by
  constructor
  · rintro ⟨h⟩
    have hleg : ∀ l : Fin m, h.legEquiv (Fintype.equivFin (Fin m) l) = Fintype.equivFin (Fin m) l :=
      fun l => (Equiv.symm_apply_eq _).1
        ((h.colour_comp (Fintype.equivFin (Fin m) l)).trans (Equiv.symm_apply_apply _ _))
    let u : Fin n ≃ Fin n' :=
      (Fintype.equivFin (Fin n)).trans (h.vertexEquiv.trans (Fintype.equivFin (Fin n')).symm)
    have key : ∀ x, endsEquiv D' (Sum.map (fun p : Fin n × Fin 3 =>
        (u p.1, p.2 + h.rotation (Fintype.equivFin (Fin n) p.1))) id x) =
        Canon.FiniteType.JacobiDiagram.relabelEnd h.vertexEquiv h.rotation h.numPoints_eq
          (fun x => h.pointPerm x) h.legEquiv (endsEquiv D x) := by
      rintro (⟨v, i⟩ | l)
      · simp [endsEquiv, Canon.FiniteType.JacobiDiagram.relabelEnd, u]
      · simp [endsEquiv, Canon.FiniteType.JacobiDiagram.relabelEnd, hleg]
    refine ⟨u, fun v => h.rotation (Fintype.equivFin (Fin n) v), fun x => ?_⟩
    apply (endsEquiv D').injective
    rw [← mate_endsEquiv, key, key, ← mate_endsEquiv]
    exact (h.mate_comm _).symm
  · rintro ⟨f, r, h⟩
    have key : ∀ x, Canon.FiniteType.JacobiDiagram.relabelEnd
        ((Fintype.equivFin (Fin n)).symm.trans (f.trans (Fintype.equivFin (Fin n'))))
        (fun v => r ((Fintype.equivFin (Fin n)).symm v))
        (rfl : D.toLegged.toDiagram.numPoints = D'.toLegged.toDiagram.numPoints)
        (fun _ => Equiv.refl _) (Equiv.refl _) (endsEquiv D x) =
        endsEquiv D' (Sum.map (fun p : Fin n × Fin 3 => (f p.1, p.2 + r p.1)) id x) := by
      rintro (⟨v, i⟩ | l) <;> simp [endsEquiv, Canon.FiniteType.JacobiDiagram.relabelEnd]
    refine ⟨⟨(Fintype.equivFin (Fin n)).symm.trans (f.trans (Fintype.equivFin (Fin n'))),
      fun v => r ((Fintype.equivFin (Fin n)).symm v), rfl, fun _ => Equiv.refl _,
      ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩, Equiv.refl _, fun _ => rfl, fun a => ?_⟩⟩
    obtain ⟨x, rfl⟩ := (endsEquiv D).surjective a
    rw [mate_endsEquiv, key, key, mate_endsEquiv, h]

/-- The official diagrams of two graphs are isomorphic exactly when the graphs are. -/
theorem isIso_ofGraph_iff : JacobiDiagram.IsIso (JacobiDiagram.ofGraph id D)
    (JacobiDiagram.ofGraph id D') ↔ D.IsIsomorphicTo D' := by
  constructor
  · rintro ⟨σ, hσ, hv, hl, -⟩
    have hmem : ∀ x, σ x ∈ (JacobiDiagram.ofGraph id D').ends ↔
        x ∈ (JacobiDiagram.ofGraph id D).ends := fun x => by
      rw [← not_iff_not, ← JacobiDiagram.pair_eq_self, ← JacobiDiagram.pair_eq_self, hσ,
        σ.apply_eq_iff_eq]
    choose w r hw using hv
    have hlt : ∀ v : Fin n, w v < n' := fun v => by
      obtain ⟨⟨v', i⟩ | l, h⟩ := JacobiDiagram.mem_ends_ofGraph.1
        ((hmem (.inner v 0)).2 (JacobiDiagram.mem_ends_ofGraph.2 ⟨.inl (v, 0), rfl⟩))
      · rw [hw] at h
        injection h with h
        exact h ▸ v'.2
      · rw [hw] at h
        cases h
    let F : Jacobi.HalfEdge (Fin n) (Fin m) → Jacobi.HalfEdge (Fin n') (Fin m) :=
      Sum.map (fun p => (⟨w p.1, hlt p.1⟩, p.2 + r p.1)) id
    have hF : ∀ x, σ (JacobiDiagram.ofGraphHalfEdge n id x) =
        JacobiDiagram.ofGraphHalfEdge n' id (F x) := by
      rintro (⟨v, i⟩ | l)
      · exact (hw v i)
      · obtain ⟨⟨v', i⟩ | l', h⟩ := JacobiDiagram.mem_ends_ofGraph.1
          ((hmem (.leg l l)).2 (JacobiDiagram.mem_ends_ofGraph.2 ⟨.inr l, rfl⟩))
        · obtain ⟨k, hk⟩ := hl l l
          rw [hk] at h
          cases h
        · obtain ⟨k, hk⟩ := hl l l
          rw [hk] at h
          injection h with h h'
          obtain rfl : l' = l := h
          exact hk.trans (by rw [← h']; rfl)
    have hFi : F.Injective := fun x y h => (JacobiDiagram.ofGraphHalfEdge n id).injective
      (σ.injective (by rw [hF, hF, h]))
    have hFs : F.Surjective := fun y => by
      obtain ⟨x, hx⟩ := JacobiDiagram.mem_ends_ofGraph.1 ((hmem (σ.symm
        (JacobiDiagram.ofGraphHalfEdge n' id y))).1 (by
          rw [σ.apply_symm_apply]
          exact JacobiDiagram.mem_ends_ofGraph.2 ⟨y, rfl⟩))
      exact ⟨x, (JacobiDiagram.ofGraphHalfEdge n' id).injective
        (by rw [← hF, hx, σ.apply_symm_apply])⟩
    have hb : Function.Bijective fun v : Fin n => (⟨w v, hlt v⟩ : Fin n') := by
      refine ⟨fun v v' h => ?_, fun v' => ?_⟩
      · exact congrArg Prod.fst (Sum.inl_injective (@hFi (.inl (v, r v')) (.inl (v', r v))
          (congrArg Sum.inl (Prod.ext h (add_comm _ _)))))
      · obtain ⟨⟨v, i⟩ | l, h⟩ := hFs (.inl (v', 0))
        · exact ⟨v, congrArg Prod.fst (Sum.inl_injective h)⟩
        · cases h
    refine ⟨Equiv.ofBijective _ hb, fun v => r v, fun x => ?_⟩
    apply (JacobiDiagram.ofGraphHalfEdge n' id).injective
    have := hσ (JacobiDiagram.ofGraphHalfEdge n id x)
    rwa [JacobiDiagram.ofGraph_pair_apply, hF, hF, JacobiDiagram.ofGraph_pair_apply] at this
  · rintro ⟨f, r, h⟩
    obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨f⟩
    let g : Equiv.Perm (Jacobi.HalfEdge (Fin n) (Fin m)) :=
      Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) (Equiv.refl _)
    have hg' : ∀ x, g x = Sum.map (fun p : Fin n × Fin 3 => (f p.1, p.2 + r p.1)) id x := by
      rintro (⟨v, i⟩ | l) <;> rfl
    have hg : D' = D.map g := by
      refine Jacobi.Diagram.ext fun x => ?_
      obtain ⟨x, rfl⟩ := g.surjective x
      rw [Jacobi.Diagram.map_pair_apply, hg', hg', h]
    refine ⟨g.viaEmbedding (JacobiDiagram.ofGraphHalfEdge n id), hg ▸
      JacobiDiagram.isRelabel_ofGraph_map D g _ fun a => g.viaEmbedding_apply _ a, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v < n
      · exact ⟨f ⟨v, hv⟩, r ⟨v, hv⟩, fun k => g.viaEmbedding_apply _ (.inl (⟨v, hv⟩, k))⟩
      · refine ⟨v, 0, fun k => ?_⟩
        rw [g.viaEmbedding_apply_of_notMem, add_zero]
        rintro ⟨⟨v', i⟩ | l, h⟩
        · injection h with h
          exact hv (h ▸ v'.2)
        · cases h
    · intro y k
      refine ⟨k, ?_⟩
      by_cases h : JacobiDiagram.HalfEdge.leg y k ∈
          Set.range (JacobiDiagram.ofGraphHalfEdge n (id : Fin m → Fin m))
      · obtain ⟨⟨v', i⟩ | l, h⟩ := h
        · cases h
        · rw [← h, g.viaEmbedding_apply]
          rfl
      · exact g.viaEmbedding_apply_of_notMem _ _ h
    · exact ⟨fun _ t => t, fun j => j.elim (fun i => i.elim0) fun i => i.elim0, fun a => a.elim0,
        fun j => j.elim (fun i => i.elim0) fun i => i.elim0⟩

/-- The diagrams of two graphs are isomorphic in one library exactly when they are in the other. -/
theorem nonempty_iso_iff_isIso : Nonempty (D.toLegged.toDiagram.Iso D'.toLegged.toDiagram) ↔
    JacobiDiagram.IsIso (JacobiDiagram.ofGraph id D) (JacobiDiagram.ofGraph id D') :=
  nonempty_iso_toLegged_iff.trans isIso_ofGraph_iff.symm

/-- The diagrams of a graph in the two parts of the library have the same degree. -/
theorem degree_toLegged :
    D.toLegged.toDiagram.degree = (JacobiDiagram.ofGraph id D).degree := by
  have h (p : JacobiDiagram.HalfEdge (.twist 0) (Fin m) → Bool) :
      ((JacobiDiagram.ofGraph id D).ends.filter (p ·)).card =
        ∑ a, if p (JacobiDiagram.ofGraphHalfEdge n id a) then 1 else 0 := by
    rw [JacobiDiagram.ofGraph, Finset.filter_map, Finset.card_map, Finset.card_filter]
    rfl
  have h1 (q : Fin n × Fin 3) :
      (JacobiDiagram.ofGraphHalfEdge n (id : Fin m → Fin m) (.inl q)).isInner = true := rfl
  have h2 (l : Fin m) :
      (JacobiDiagram.ofGraphHalfEdge n (id : Fin m → Fin m) (.inr l)).isInner = false := rfl
  rw [JacobiDiagram.degree, h, h (!·.isInner), Canon.FiniteType.JacobiDiagram.degree]
  simp only [Fintype.sum_sum_type, h1, h2]
  simp

end SharedLemmasB
