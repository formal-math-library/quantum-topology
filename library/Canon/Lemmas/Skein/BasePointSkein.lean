/-
The change of the base point of the relative skein algebra: a family of skein related relative
graphs with base point `x₀` is carried along a path to a family of skein related relative graphs
with base point `x₁`, and the edge with a loop along the constant loop to the edge with a loop
along the constant loop.  So the relative skein algebras at two points joined by a path are
isomorphic.
-/
import Canon.Lemmas.Skein.BasePoint
import Canon.Lemmas.Skein.GraphRegluing
import Canon.Lemmas.Skein.GraphEvaluation

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ x₁ : X} {n : ℕ}

namespace RelSkeinFamily

variable (F : RelSkeinFamily X x₀ n)

include F in
/-- A family of skein related relative graphs exists only for `n ≠ 1`: for `n = 1` the source
and the sink of the relative graph are its only vertices, at different heights. -/
theorem ne_one : n ≠ 1 := by
  rintro rfl
  have h := F.map_eq
  rw [F.base.isGnPrime.source_unique _ F.isSource, F.base.isGnPrime.sink_unique _ F.isSink,
    F.base.map_s, F.base.map_t] at h
  exact zero_ne_one (congrArg Prod.snd h)

/-- The source `w` of a family of skein related relative graphs is not the 1-valent source of its
base. -/
theorem w_ne_s : F.w ≠ F.base.s := fun h ↦ F.ne_one (by
  have h1 := F.isSource.1
  rw [h] at h1
  exact h1.symm.trans F.base.isGnPrime.source.1)

/-- The source `w` of a family of skein related relative graphs is not the 1-valent sink of its
base. -/
theorem w_ne_t : F.w ≠ F.base.t := fun h ↦
  F.isSource.2 F.base.lastEdge (F.base.tgt_lastEdge.trans h.symm)

/-- The sink `v` of a family of skein related relative graphs is not the 1-valent source of its
base. -/
theorem v_ne_s : F.v ≠ F.base.s := fun h ↦
  F.isSink.2 F.base.firstEdge (F.base.src_firstEdge.trans h.symm)

/-- The sink `v` of a family of skein related relative graphs is not the 1-valent sink of its base.
-/
theorem v_ne_t : F.v ≠ F.base.t := fun h ↦ F.ne_one (by
  have h1 := F.isSink.1
  rw [h] at h1
  exact h1.symm.trans F.base.isGnPrime.sink.1)

/-- The combinatorial data of the regluing of the base of a family to a graph of the family. -/
theorem exists_regluing (τ : Equiv.Perm (Fin n)) :
    ∃ R : Regluing F.base.graph (F.term τ).graph {F.w, F.v}
      ((ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v),
      (∀ w, (F.term τ).map ((F.term τ).graph.vertex w) =
        F.base.map (F.base.graph.vertex (R.vert w).1)) ∧
      (∀ e t, (F.term τ).map ((F.term τ).graph.cellPoint (R.strand e) (R.param e t)) =
        F.base.map (F.base.graph.cellPoint (.inl e) t)) ∧
      ∀ l t, (F.term τ).map ((F.term τ).graph.cellPoint (.inr (R.loop l)) t) =
        F.base.map (F.base.graph.cellPoint (.inr l) t) := by
  obtain ⟨out, hout, hout', -⟩ := exists_numbering (n := n) false F.isSource.1 F.isSource.2
  obtain ⟨inn, hinn, hinn', -⟩ := exists_numbering (n := n) true F.isSink.1 F.isSink.2
  have H1 : ∀ e, F.base.graph.src e ∈ ({F.w, F.v} : Set F.base.graph.V) →
      ∃ e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e' e := by
    rintro e (he | he)
    · obtain ⟨i, rfl⟩ := hout' e he
      refine ⟨inn (τ.symm i), (hinn _).1, he, τ.symm i, (hinn _).2, ?_⟩
      rw [τ.apply_symm_apply]
      exact (hout i).2
    · exact absurd he (F.isSink.2 e)
  have H2 : ∀ e, F.base.graph.tgt e ∈ ({F.w, F.v} : Set F.base.graph.V) →
      ∃ e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e e' := by
    rintro e (he | he)
    · exact absurd he (F.isSource.2 e)
    · obtain ⟨i, rfl⟩ := hinn' e he
      exact ⟨out (τ i), he, (hout _).1, i, (hinn i).2, (hout _).2⟩
  obtain ⟨vert, strand, param, loop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    F.isRegluing τ
  exact ⟨⟨vert, strand, param, loop, fun e ↦ (h1 e).1, fun e ↦ (h1 e).2, h2, h3, h4, h5, h6, h7,
    h8, h9, H1, H2⟩, h10, h11, h12⟩

/-- **A graph of a family of skein related relative graphs, carried to another base point**: the
carried base of the family has a regluing along the coupon labelled `τ` in the class of the
carried graph of the family labelled `τ`. -/
theorem exists_rebase_term (p : Path x₁ x₀) (τ : Equiv.Perm (Fin n)) :
    ∃ T' : RelGraphRep X x₁ n,
      (ofMap F.base.graph (F.base.rebase p).map).IsRegluing {F.w, F.v}
        ((ofMap F.base.graph (F.base.rebase p).map).couponJoins n τ F.w F.v) T'.graph T'.map ∧
      (Quot.mk _ T' : RelGraphIn X x₁ n) = Quot.mk _ ((F.term τ).rebase p) := by
  obtain ⟨R, h10, h11, h12⟩ := F.exists_regluing τ
  have hs : (R.vert (F.term τ).s).1 = F.base.s :=
    R.vert_source F.base.isGnPrime (F.term τ).isGnPrime F.ne_one
  have ht : (R.vert (F.term τ).t).1 = F.base.t :=
    R.vert_sink F.base.isGnPrime (F.term τ).isGnPrime F.ne_one
  -- the paths of the vertices of the two graphs agree
  have hW : ∀ z, (F.term τ).rebaseWhisker p z = F.base.rebaseWhisker p (R.vert z).1 := by
    intro z
    by_cases hzs : z = (F.term τ).s
    · subst hzs
      exact ((F.term τ).rebaseWhisker_s p).trans
        ((congrArg (F.base.rebaseWhisker p) hs).trans (F.base.rebaseWhisker_s p)).symm
    · by_cases hzt : z = (F.term τ).t
      · subst hzt
        exact ((F.term τ).rebaseWhisker_t p).trans
          ((congrArg (F.base.rebaseWhisker p) ht).trans (F.base.rebaseWhisker_t p)).symm
      · have h1 : (R.vert z).1 ≠ F.base.s := fun h ↦
          hzs (R.vert.injective (Subtype.ext (h.trans hs.symm)))
        have h2 : (R.vert z).1 ≠ F.base.t := fun h ↦
          hzt (R.vert.injective (Subtype.ext (h.trans ht.symm)))
        rw [(F.term τ).rebaseWhisker_of_ne p hzs hzt, F.base.rebaseWhisker_of_ne p h1 h2, h10 z]
  -- the paths of the removed vertices are constant
  have hconst : ∀ u ∈ ({F.w, F.v} : Set F.base.graph.V), ∀ r,
      F.base.rebaseWhisker p u r = F.base.map (F.base.graph.vertex u) := by
    rintro u (rfl | rfl) r
    · exact congrArg (fun k : C(I, X × I) ↦ k r) (F.base.rebaseWhisker_of_ne p F.w_ne_s F.w_ne_t)
    · exact congrArg (fun k : C(I, X × I) ↦ k r) (F.base.rebaseWhisker_of_ne p F.v_ne_s F.v_ne_t)
  have hdel : ∀ u ∈ ({F.w, F.v} : Set F.base.graph.V),
      (F.base.rebase p).map (F.base.graph.vertex u) = F.base.map (F.base.graph.vertex F.w) := by
    intro u hu
    refine ((F.base.rebase_map_vertex p u).trans (hconst u hu 0)).trans ?_
    rcases hu with rfl | rfl
    · rfl
    · exact F.map_eq.symm
  obtain ⟨m', hm10, hm11, hm12⟩ := R.exists_map (F.base.rebase p).map _ hdel
  have hms : m' ((F.term τ).graph.vertex (F.term τ).s) = (x₁, 0) :=
    (hm10 _).trans ((congrArg (fun u ↦ (F.base.rebase p).map (F.base.graph.vertex u)) hs).trans
      (F.base.rebase p).map_s)
  have hmt : m' ((F.term τ).graph.vertex (F.term τ).t) = (x₁, 1) :=
    (hm10 _).trans ((congrArg (fun u ↦ (F.base.rebase p).map (F.base.graph.vertex u)) ht).trans
      (F.base.rebase p).map_t)
  refine ⟨⟨(F.term τ).graph, (F.term τ).s, (F.term τ).t, (F.term τ).isGnPrime, m', hms, hmt⟩,
    R.isRegluing _ _ hm10 hm11 hm12, ?_⟩
  -- the position of the points of an edge of the base on the carried graph of the family
  have hM : ∀ e r, ((F.term τ).rebase p).map ((F.term τ).graph.cellPoint (R.strand e)
      (Regluing.pos (R.strand e) (R.param e r))) =
        F.base.map (F.base.graph.cellPoint (.inl e) r) := by
    intro e r
    have h := h11 e r
    rcases hst : R.strand e with a | l
    · rw [hst] at h
      rw [Regluing.pos_inl]
      exact ((F.term τ).rebase_map_edge p a _).trans ((trans_upperHalf _ _ _).trans
        ((trans_lowerHalf _ _ _).trans h))
    · rw [hst] at h
      rw [Regluing.pos_inr]
      exact h
  have hρ : ∀ c : (F.term τ).graph.E ⊕ (F.term τ).graph.L, ∃ ρ : C(I, I), ρ 0 = 0 ∧ ρ 1 = 1 ∧
      ∀ u, m' ((F.term τ).graph.cellPoint c u) =
        ((F.term τ).rebase p).map ((F.term τ).graph.cellPoint c (ρ u)) := by
    intro c
    by_cases hc : ∃ l, c = .inr (R.loop l)
    · obtain ⟨l, rfl⟩ := hc
      exact ⟨ContinuousMap.id I, rfl, rfl, fun u ↦ (hm12 l u).trans (h12 l u).symm⟩
    · obtain ⟨ρ, hρ, hρ0, hρ1⟩ := R.exists_reparam c fun l hl ↦ hc ⟨l, hl⟩
      refine ⟨ρ, hρ0, hρ1, fun u ↦ ?_⟩
      obtain ⟨e, t, he, rfl⟩ := (R.cover c u).resolve_right hc
      subst he
      rw [hρ e t rfl, hm11 e t]
      refine ((F.base.rebase_map_edge p e t).trans ?_)
      refine (apply_trans_trans (A' := R.reparamFirstPath e) (E' := R.reparamMidPath e)
        (Z' := R.reparamLastPath e)
        (fun r ↦ ((F.term τ).rebase p).map ((F.term τ).graph.cellPoint (R.strand e) r))
        (A := whisker F.base.map (F.base.rebaseWhisker p) (F.base.rebaseWhisker_one p)
          (F.base.graph.src e))
        (E := edgePath F.base.map e)
        (Z := (whisker F.base.map (F.base.rebaseWhisker p) (F.base.rebaseWhisker_one p)
          (F.base.graph.tgt e)).symm) (fun r ↦ ?_) (fun r ↦ hM e r) (fun r ↦ ?_) t).symm
      · change ((F.term τ).rebase p).map ((F.term τ).graph.cellPoint (R.strand e)
          (R.reparamFirst e r)) = F.base.rebaseWhisker p (F.base.graph.src e) r
        by_cases hd : F.base.graph.src e ∈ ({F.w, F.v} : Set F.base.graph.V)
        · rw [R.reparamFirst_of_mem hd, hM e 0, hconst _ hd]
          exact congrArg F.base.map (Quot.sound (Glue.src e))
        · obtain ⟨a, ha, -, hv, -⟩ := R.src e hd
          rw [R.reparamFirst_of_notMem hd, ha, ← hv, ← hW]
          exact ((F.term τ).rebase_map_edge p a _).trans (trans_lowerHalf _ _ _)
      · change ((F.term τ).rebase p).map ((F.term τ).graph.cellPoint (R.strand e)
          (R.reparamLast e r)) = F.base.rebaseWhisker p (F.base.graph.tgt e) (σ r)
        by_cases hd : F.base.graph.tgt e ∈ ({F.w, F.v} : Set F.base.graph.V)
        · rw [R.reparamLast_of_mem hd, hM e 1, hconst _ hd]
          exact congrArg F.base.map (Quot.sound (Glue.tgt e))
        · obtain ⟨a, ha, -, hv, -⟩ := R.tgt e hd
          rw [R.reparamLast_of_notMem hd, ha, ← hv, ← hW]
          exact ((F.term τ).rebase_map_edge p a _).trans ((trans_upperHalf _ _ _).trans
            (trans_upperHalf _ _ _))
  choose ρ hρ0 hρ1 hρ using hρ
  exact RelGraphRep.mk_eq_of_reparam' (h := (F.term τ).rebase p)
    (h' := ⟨(F.term τ).graph, (F.term τ).s, (F.term τ).t, (F.term τ).isGnPrime, m', hms, hmt⟩)
    (Iso.refl (F.term τ).graph) ρ hρ0 hρ1
    (fun z ↦ (hm10 z).trans ((F.base.rebase_map_vertex p _).trans
      ((congrArg (fun k : C(I, X × I) ↦ k 0) (hW z)).symm.trans
        ((F.term τ).rebase_map_vertex p z).symm)))
    (fun a u ↦ hρ (.inl a) u) (fun l u ↦ hρ (.inr l) u)

/-- **A family of skein related relative graphs is carried to a family of skein related relative
graphs**: along a path from `x₁` to the base point `x₀` of the family there is a family with
base point `x₁` whose base and whose graphs have the classes of the carried base and of the
carried graphs. -/
theorem exists_rebase (p : Path x₁ x₀) :
    ∃ F' : RelSkeinFamily X x₁ n,
      (Quot.mk _ F'.base : RelGraphIn X x₁ n) = Quot.mk _ (F.base.rebase p) ∧
      ∀ τ, (Quot.mk _ (F'.term τ) : RelGraphIn X x₁ n) = Quot.mk _ ((F.term τ).rebase p) := by
  choose T' hT' hT'' using F.exists_rebase_term p
  have hw : ∀ {u}, u ≠ F.base.s → u ≠ F.base.t →
      (F.base.rebase p).map (F.base.graph.vertex u) = F.base.map (F.base.graph.vertex u) :=
    fun hs ht ↦ (F.base.rebase_map_vertex p _).trans
      (congrArg (fun k : C(I, X × I) ↦ k 0) (F.base.rebaseWhisker_of_ne p hs ht))
  exact ⟨⟨F.base.rebase p, F.w, F.v, F.ne, F.isSource, F.isSink,
    (hw F.w_ne_s F.w_ne_t).trans (F.map_eq.trans (hw F.v_ne_s F.v_ne_t).symm), T', hT'⟩, rfl,
    hT''⟩

end RelSkeinFamily

/-- The change of the base point as a map of relative skein algebras, along a path `p` from `x₁`
to `x₀`: the class of a relative graph goes to the class of the carried graph. -/
def rebaseSkeinHom (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀) :
    RelGraphSkeinAlgebra X R n x₀ →ₐ[R] RelGraphSkeinAlgebra X R n x₁ :=
  RingQuot.liftAlgHom R ⟨(RingQuot.mkAlgHom R (relSkeinRel X R n x₁)).comp (rebaseHom R n p), by
    rintro a b (⟨F, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨F', hb, ht⟩ := F.exists_rebase p
      have e1 : rebaseHom R n p (RelGraphAlgebra.of X R n x₀ (Quot.mk _ F.base)) =
          RelGraphAlgebra.of X R n x₁ (Quot.mk _ F'.base) :=
        (rebaseHom_of R n p _).trans (congrArg (RelGraphAlgebra.of X R n x₁) hb.symm)
      have e3 : rebaseHom R n p (∑ τ, (Equiv.Perm.sign τ : ℤ) •
          RelGraphAlgebra.of X R n x₀ (Quot.mk _ (F.term τ))) = ∑ τ, (Equiv.Perm.sign τ : ℤ) •
            RelGraphAlgebra.of X R n x₁ (Quot.mk _ (F'.term τ)) :=
        (map_sum (rebaseHom R n p) _ _).trans (Finset.sum_congr rfl fun τ _ ↦
          (map_zsmul (rebaseHom R n p) _ _).trans (congrArg _ ((rebaseHom_of R n p _).trans
            (congrArg (RelGraphAlgebra.of X R n x₁) (ht τ).symm))))
      exact (congrArg (RingQuot.mkAlgHom R (relSkeinRel X R n x₁)) e1).trans
        ((RingQuot.mkAlgHom_rel R (s := relSkeinRel X R n x₁) (Or.inl ⟨F', rfl, rfl⟩)).trans
          (congrArg (RingQuot.mkAlgHom R (relSkeinRel X R n x₁)) e3).symm)
    · exact (congrArg (RingQuot.mkAlgHom R (relSkeinRel X R n x₁)) ((rebaseHom_of R n p _).trans
        (congrArg (RelGraphAlgebra.of X R n x₁) (RelGraphIn.rebase_edgeLoopGraph_one p)))).trans
          ((RingQuot.mkAlgHom_rel R (s := relSkeinRel X R n x₁) (Or.inr ⟨rfl, rfl⟩)).trans
            (congrArg (RingQuot.mkAlgHom R (relSkeinRel X R n x₁))
              (map_natCast (rebaseHom R n p) n).symm))⟩

/-- The homomorphism of relative skein algebras along a path sends the class of a relative graph to
the class of the graph carried along the path. -/
theorem rebaseSkeinHom_of (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀)
    (c : RelGraphIn X x₀ n) :
    rebaseSkeinHom R n p (RelGraphSkeinAlgebra.of X R n x₀ c) =
      RelGraphSkeinAlgebra.of X R n x₁ (c.rebase p) := by
  rw [rebaseSkeinHom, RelGraphSkeinAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact congrArg (RingQuot.mkAlgHom R (relSkeinRel X R n x₁)) (rebaseHom_of R n p c)

/-- Carrying the relative skein algebra along a path and back along the reversed path is the
identity. -/
theorem rebaseSkeinHom_comp_rebaseSkeinHom (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X}
    (p : Path x₁ x₀) :
    (rebaseSkeinHom R n p.symm).comp (rebaseSkeinHom R n p) =
      AlgHom.id R (RelGraphSkeinAlgebra X R n x₀) :=
  RingQuot.ringQuot_ext' _ _ _ (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun c ↦
    ((congrArg (rebaseSkeinHom R n p.symm) (rebaseSkeinHom_of R n p c)).trans
      (rebaseSkeinHom_of R n p.symm _)).trans (congrArg _ (RelGraphIn.rebase_rebase p c)))))

/-- **The relative skein algebra does not depend on the base point**: the change of the base
point along a path `p` from `x₁` to `x₀` is an isomorphism of the relative skein algebra
`A_n(X, x₀)` onto `A_n(X, x₁)`, with inverse the change of the base point along the reverse of
`p`. -/
def rebaseSkeinEquiv (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀) :
    RelGraphSkeinAlgebra X R n x₀ ≃ₐ[R] RelGraphSkeinAlgebra X R n x₁ :=
  AlgEquiv.ofAlgHom (rebaseSkeinHom R n p) (rebaseSkeinHom R n p.symm)
    ((congrArg (fun q ↦ (rebaseSkeinHom R n q).comp (rebaseSkeinHom R n p.symm))
      p.symm_symm.symm).trans (rebaseSkeinHom_comp_rebaseSkeinHom R n p.symm))
    (rebaseSkeinHom_comp_rebaseSkeinHom R n p)

/-- The isomorphism of relative skein algebras along a path sends the class of a relative graph to
the class of the graph carried along the path. -/
theorem rebaseSkeinEquiv_of (R : Type v) [CommRing R] (n : ℕ) {x₀ x₁ : X} (p : Path x₁ x₀)
    (c : RelGraphIn X x₀ n) :
    rebaseSkeinEquiv R n p (RelGraphSkeinAlgebra.of X R n x₀ c) =
      RelGraphSkeinAlgebra.of X R n x₁ (c.rebase p) :=
  rebaseSkeinHom_of R n p c

end Skein

end
