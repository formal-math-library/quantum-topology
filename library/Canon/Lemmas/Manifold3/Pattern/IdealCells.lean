/-
The cells of a fine pattern with chosen ideal vertices.
-/
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceSubdivision
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Canon.Lemmas.Manifold3.Pattern.SurfacePattern

/-!
# Cells of a fine pattern with ideal vertices

A chosen ideal vertex replaces the two small triangles on a deleted edge by one square.  So an edge
that is left has as many cells as it had triangles, opposite faces of a square have no other common
neighbours, and the cells about a face are connected as the triangles were.

## Main results

* `Manifold3.Pattern.exists_common_pair`: the two faces beside a deleted edge.
* `Manifold3.Pattern.encard_cells_deleteEdges`: the cells at an edge.
* `Manifold3.Pattern.eq_or_eq_of_square_deleteEdges`, `Manifold3.Pattern.link_deleteEdges`.
-/

open FinePattern

namespace Manifold3.Pattern

section

variable {F : Type} {D : SimpleGraph F}

/-- A square read from its second face. -/
theorem IsSquare.rotate {a b c d : F} (h : IsSquare D a b c d) : IsSquare D b c d a :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.2.2,
    fun e => h.2.2.2.2.2.2.1 e.symm⟩

/-- A square read the other way round from its second face. -/
theorem IsSquare.reverse {a b c d : F} (h : IsSquare D a b c d) : IsSquare D b a d c :=
  ⟨h.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

/-- A corner read the other way round. -/
theorem IsCorner.symm {u a b : F} (h : IsCorner D u a b) : IsCorner D u b a :=
  ⟨h.2.1, h.1, h.2.2.imp SimpleGraph.Adj.symm fun ⟨c, hc⟩ => ⟨c, hc.reverse.rotate.rotate.rotate⟩⟩

/-- The cells at an edge do not depend on its direction. -/
theorem encard_cells_comm (u v : F) :
    {w | D.Adj v w ∧ D.Adj u w}.encard + {e : F × F | IsSquare D v u e.1 e.2}.encard =
      {w | D.Adj u w ∧ D.Adj v w}.encard + {e : F × F | IsSquare D u v e.1 e.2}.encard := by
  congr 1
  · simp only [and_comm]
  · exact Set.encard_congr ((Equiv.prodComm F F).subtypeEquiv fun e =>
      ⟨IsSquare.reverse, IsSquare.reverse⟩)

end

variable {W : Type} [DecidableEq W] {K : Set (Finset W)} {E : Set (Sym2 (FineVertex K))}

omit [DecidableEq W] in
/-- A deleted edge is an edge of the fine graph. -/
theorem adj_of_mem_sparse (hE : IsSparse E) {p q : FineVertex K} (h : s(p, q) ∈ E) :
    (fineGraph K).Adj p q := by
  obtain ⟨p', q', t, a, c, e, hp, hq, hac⟩ := hE.1 _ h
  have hadj : (fineGraph K).Adj p' q' := by
    rw [fineGraph_adj, hp, hq]
    exact ⟨rfl, hac⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

omit [DecidableEq W] in
/-- A face is on at most one deleted edge. -/
theorem not_mem_of_mem_sparse (hE : IsSparse E) {p q r : FineVertex K} (h : s(p, q) ∈ E)
    (hne : q ≠ r) : s(p, r) ∉ E :=
  fun h' => hne (hE.2 p q r h h')

/-- **Beside a deleted edge there are two faces, which are not adjacent.** -/
theorem exists_common_pair (hc : IsClosedComplex K) (hE : IsSparse E) {p q : FineVertex K}
    (h : s(p, q) ∈ E) :
    ∃ r r', r ≠ r' ∧ ¬ (fineGraph K).Adj r r' ∧
      {z | (fineGraph K).Adj p z ∧ (fineGraph K).Adj q z} = {r, r'} := by
  have hadj := adj_of_mem_sparse hE h
  obtain ⟨p', q', t, a, c, e, hp, hq, -⟩ := hE.1 _ h
  have key : ∀ {u v : FineVertex K}, v.1 = .inner t c → (fineGraph K).Adj u v →
      {z | (fineGraph K).Adj u z ∧ (fineGraph K).Adj v z}.encard = 2 :=
    fun hv huv => encard_common_of_inner hc hv huv
  have h2 : {z | (fineGraph K).Adj p z ∧ (fineGraph K).Adj q z}.encard = 2 := by
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key hq hadj
    · rw [← key hq hadj.symm]
      simp only [and_comm]
  obtain ⟨r, r', hne, hset⟩ := Set.encard_eq_two.1 h2
  refine ⟨r, r', hne, fun hrr => ?_, hset⟩
  have hr : r ∈ ({r, r'} : Set (FineVertex K)) := Set.mem_insert _ _
  have hr' : r' ∈ ({r, r'} : Set (FineVertex K)) := Set.mem_insert_of_mem _ rfl
  rw [← hset] at hr hr'
  refine fineGraph_cliqueFree_four {p, q, r, r'} ⟨?_, Finset.card_eq_four.2
    ⟨p, q, r, r', hadj.ne, hr.1.ne, hr'.1.ne, hr.2.ne, hr'.2.ne, hne, rfl⟩⟩
  simp [SimpleGraph.isClique_insert, hadj, hr.1, hr'.1, hr.2, hr'.2, hrr]

/-- Beside a deleted edge each of the two faces has the other as the only second one. -/
theorem exists_other_common (hc : IsClosedComplex K) (hE : IsSparse E) {p q r : FineVertex K}
    (h : s(p, q) ∈ E) (hp : (fineGraph K).Adj p r) (hq : (fineGraph K).Adj q r) :
    ∃ x, x ≠ r ∧ ¬ (fineGraph K).Adj r x ∧ (fineGraph K).Adj p x ∧ (fineGraph K).Adj q x ∧
      ∀ z, (fineGraph K).Adj p z → (fineGraph K).Adj q z → z = r ∨ z = x := by
  obtain ⟨u, u', hne, hn, hset⟩ := exists_common_pair hc hE h
  have hr : r = u ∨ r = u' := by simpa using hset.subset ⟨hp, hq⟩
  have mem : ∀ z ∈ ({u, u'} : Set (FineVertex K)),
      (fineGraph K).Adj p z ∧ (fineGraph K).Adj q z := fun z hz => hset.superset hz
  have all : ∀ z, (fineGraph K).Adj p z → (fineGraph K).Adj q z → z = u ∨ z = u' := fun z hz hz' =>
    by simpa using hset.subset ⟨hz, hz'⟩
  rcases hr with rfl | rfl
  · exact ⟨u', hne.symm, hn, (mem u' (by simp)).1, (mem u' (by simp)).2, all⟩
  · exact ⟨u, hne, fun h' => hn h'.symm, (mem u (by simp)).1, (mem u (by simp)).2,
      fun z hz hz' => (all z hz hz').symm⟩

omit [DecidableEq W] in
/-- In a square of what is left one diagonal is deleted. -/
theorem diagonal_mem_of_square {a b c d : FineVertex K}
    (h : IsSquare ((fineGraph K).deleteEdges E) a b c d) : s(a, c) ∈ E ∨ s(b, d) ∈ E :=
  deleteEdges_square h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2

omit [DecidableEq W] in
/-- What is left is part of the fine graph. -/
theorem adj_of_deleteEdges {p q : FineVertex K} (h : ((fineGraph K).deleteEdges E).Adj p q) :
    (fineGraph K).Adj p q :=
  SimpleGraph.deleteEdges_le E h

/-- **An edge that is left has as many cells as it had triangles.** -/
theorem encard_cells_deleteEdges (hc : IsClosedComplex K) (hE : IsSparse E)
    {p q : FineVertex K} (hpq : ((fineGraph K).deleteEdges E).Adj p q) :
    {r | ((fineGraph K).deleteEdges E).Adj p r ∧ ((fineGraph K).deleteEdges E).Adj q r}.encard +
        {e : FineVertex K × FineVertex K |
          IsSquare ((fineGraph K).deleteEdges E) p q e.1 e.2}.encard =
      {r | (fineGraph K).Adj p r ∧ (fineGraph K).Adj q r}.encard := by
  classical
  obtain ⟨hG, hpqE⟩ := SimpleGraph.deleteEdges_adj.1 hpq
  set H := (fineGraph K).deleteEdges E with hH
  set T := {r | (fineGraph K).Adj p r ∧ (fineGraph K).Adj q r}
  set D := {r | s(p, r) ∈ E ∨ s(q, r) ∈ E}
  let φ : FineVertex K × FineVertex K → FineVertex K := fun e =>
    if s(p, e.1) ∈ E then e.1 else e.2
  have mk : ∀ {u v : FineVertex K}, (fineGraph K).Adj u v → s(u, v) ∉ E → H.Adj u v :=
    fun h h' => SimpleGraph.deleteEdges_adj.2 ⟨h, h'⟩
  have swapE : ∀ {u v : FineVertex K}, s(u, v) ∈ E → s(v, u) ∈ E := fun h => Sym2.eq_swap ▸ h
  have tri : {r | H.Adj p r ∧ H.Adj q r} = T \ D := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, T, D, hH, SimpleGraph.deleteEdges_adj, not_or]
    tauto
  have diag : ∀ {e : FineVertex K × FineVertex K}, IsSquare H p q e.1 e.2 →
      (s(p, e.1) ∈ E ∧ φ e = e.1 ∧ (fineGraph K).Adj p e.1 ∧ (fineGraph K).Adj q e.1) ∨
        (s(q, e.2) ∈ E ∧ φ e = e.2 ∧ (fineGraph K).Adj p e.2 ∧ (fineGraph K).Adj q e.2) := by
    intro e he
    by_cases h : s(p, e.1) ∈ E
    · exact .inl ⟨h, if_pos h, adj_of_mem_sparse hE h, adj_of_deleteEdges he.2.1⟩
    · have h' := (diagonal_mem_of_square he).resolve_left h
      exact .inr ⟨h', if_neg h, adj_of_deleteEdges he.2.2.2.1.symm, adj_of_mem_sparse hE h'⟩
  have himage : φ '' {e | IsSquare H p q e.1 e.2} = T ∩ D := by
    ext r
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases diag he with ⟨h, e', h₁, h₂⟩ | ⟨h, e', h₁, h₂⟩ <;> rw [e']
      · exact ⟨⟨h₁, h₂⟩, .inl h⟩
      · exact ⟨⟨h₁, h₂⟩, .inr h⟩
    · rintro ⟨⟨hpr, hqr⟩, hD⟩
      rcases hD with h | h
      · obtain ⟨x, hxq, hqx, hpx, hrx, -⟩ := exists_other_common hc hE h hG hqr.symm
        refine ⟨(r, x), ⟨hpq, mk hqr fun h' => hG.ne
          (hE.2 r p q (swapE h) (swapE h')), mk hrx (not_mem_of_mem_sparse hE (swapE h) hpx.ne),
          mk hpx.symm fun h' => hrx.ne (hE.2 p r x h (swapE h')), hpr.ne, hxq.symm,
          fun h' => (SimpleGraph.deleteEdges_adj.1 h').2 h,
          fun h' => hqx (adj_of_deleteEdges h')⟩, if_pos h⟩
      · obtain ⟨x, hxp, hpx, hqx, hrx, -⟩ := exists_other_common hc hE h hG.symm hpr.symm
        refine ⟨(x, r), ⟨hpq, mk hqx (not_mem_of_mem_sparse hE h hrx.ne),
          mk hrx.symm fun h' => hqx.ne (hE.2 r q x (swapE h) (swapE h')),
          mk hpr.symm fun h' => hG.ne (hE.2 r p q h' (swapE h)), hxp.symm, hqr.ne,
          fun h' => hpx (adj_of_deleteEdges h'),
          fun h' => (SimpleGraph.deleteEdges_adj.1 h').2 h⟩, if_neg fun h' => ?_⟩
        exact hpx (adj_of_mem_sparse hE h')
  have hinj : Set.InjOn φ {e | IsSquare H p q e.1 e.2} := by
    intro e he f hf heq
    have only : ∀ {u v w x y : FineVertex K}, s(u, v) ∈ E →
        (fineGraph K).Adj u w → (fineGraph K).Adj v w →
        (fineGraph K).Adj u x → (fineGraph K).Adj v x →
        (fineGraph K).Adj u y → (fineGraph K).Adj v y → w ≠ x → w ≠ y → x = y := by
      intro u v w x y h h₁ h₂ h₃ h₄ h₅ h₆ hx hy
      obtain ⟨z, -, -, -, -, all⟩ := exists_other_common hc hE h h₁ h₂
      rw [(all x h₃ h₄).resolve_left hx.symm, (all y h₅ h₆).resolve_left hy.symm]
    rcases diag he with ⟨h₁, e₁, -, -⟩ | ⟨h₁, e₁, -, -⟩ <;>
      rcases diag hf with ⟨h₂, e₂, -, -⟩ | ⟨h₂, e₂, -, -⟩ <;> rw [e₁, e₂] at heq
    · refine Prod.ext heq (only h₁ hG (adj_of_deleteEdges he.2.1.symm)
        (adj_of_deleteEdges he.2.2.2.1.symm) (adj_of_deleteEdges he.2.2.1)
        (adj_of_deleteEdges hf.2.2.2.1.symm) (heq ▸ adj_of_deleteEdges hf.2.2.1)
        he.2.2.2.2.2.1 hf.2.2.2.2.2.1)
    · exact absurd (hE.2 e.1 p q (swapE h₁) (swapE (heq ▸ h₂))) hG.ne
    · exact absurd (hE.2 e.2 p q (swapE (heq ▸ h₂)) (swapE h₁)) hG.ne
    · refine Prod.ext (only h₁ hG.symm (adj_of_deleteEdges he.2.2.2.1)
        (adj_of_deleteEdges he.2.1) (adj_of_deleteEdges he.2.2.1.symm)
        (adj_of_deleteEdges hf.2.1) (heq ▸ adj_of_deleteEdges hf.2.2.1.symm)
        he.2.2.2.2.1 hf.2.2.2.2.1) heq
  rw [tri, ← hinj.encard_image, himage, Set.encard_sdiff_add_encard_inter]

/-- **Opposite faces of a chosen ideal vertex have no other common neighbour.** -/
theorem eq_or_eq_of_square_deleteEdges (hc : IsClosedComplex K) (hE : IsSparse E)
    {a b c d w : FineVertex K} (h : IsSquare ((fineGraph K).deleteEdges E) a b c d)
    (ha : ((fineGraph K).deleteEdges E).Adj a w) (hc' : ((fineGraph K).deleteEdges E).Adj c w) :
    w = b ∨ w = d := by
  have g : ∀ {x y : FineVertex K}, ((fineGraph K).deleteEdges E).Adj x y →
      (fineGraph K).Adj x y := adj_of_deleteEdges
  rcases diagonal_mem_of_square h with hd | hd
  · obtain ⟨x, -, -, -, -, all⟩ :=
      exists_other_common hc hE hd (g h.1) (g h.2.1.symm)
    rcases all w (g ha) (g hc') with e | e
    · exact .inl e
    · exact .inr (e.trans ((all d (g h.2.2.2.1.symm) (g h.2.2.1)).resolve_left
        h.2.2.2.2.2.1.symm).symm)
  · obtain ⟨x, -, hax, -, -, all⟩ :=
      exists_other_common hc hE hd (g h.1.symm) (g h.2.2.2.1)
    have hcx := (all c (g h.2.1) (g h.2.2.1.symm)).resolve_left h.2.2.2.2.1.symm
    subst hcx
    by_contra hw
    rw [not_or] at hw
    have hbw := (fineGraph_squareFree (g h.1) (g h.2.1) (g hc') (g ha.symm) h.2.2.2.2.1
      (Ne.symm hw.1)).resolve_left hax
    have hdw := (fineGraph_squareFree (g h.2.2.2.1.symm) (g h.2.2.1.symm) (g hc') (g ha.symm)
      h.2.2.2.2.1 (Ne.symm hw.2)).resolve_left hax
    rcases all w hbw hdw with rfl | rfl
    · exact ha.ne rfl
    · exact hc'.ne rfl

omit [DecidableEq W] in
/-- A corner of what is left at a face. -/
theorem isCorner_of_adj {p q r : FineVertex K} (hp : ((fineGraph K).deleteEdges E).Adj p q)
    (hr : ((fineGraph K).deleteEdges E).Adj p r) (h : ((fineGraph K).deleteEdges E).Adj q r) :
    IsCorner ((fineGraph K).deleteEdges E) p q r :=
  ⟨hp, hr, .inl h⟩

/-- **The cells about a face are connected**, as the triangles are. -/
theorem link_deleteEdges (hc : IsClosedComplex K) (hE : IsSparse E)
    (hlink : ∀ p, (linkGraph (cliques (fineGraph K)) p).Preconnected)
    {p q r : FineVertex K} (hq : ((fineGraph K).deleteEdges E).Adj p q)
    (hr : ((fineGraph K).deleteEdges E).Adj p r) :
    Relation.ReflTransGen (IsCorner ((fineGraph K).deleteEdges E) p) q r := by
  classical
  set H := (fineGraph K).deleteEdges E with hH
  have mk : ∀ {u v : FineVertex K}, (fineGraph K).Adj u v → s(u, v) ∉ E → H.Adj u v :=
    fun h h' => SimpleGraph.deleteEdges_adj.2 ⟨h, h'⟩
  have keep : ∀ {u v w : FineVertex K}, s(u, v) ∈ E → (fineGraph K).Adj u w → v ≠ w →
      H.Adj u w := fun h hw hne => mk hw (not_mem_of_mem_sparse hE h hne)
  have swapE : ∀ {u v : FineVertex K}, s(u, v) ∈ E → s(v, u) ∈ E := fun h => Sym2.eq_swap ▸ h
  let A : FineVertex K → FineVertex K := fun z =>
    if h : s(p, z) ∈ E then (exists_common_pair hc hE h).choose else z
  have hsq : ∀ {z u v : FineVertex K}, s(p, z) ∈ E → (fineGraph K).Adj p u →
      (fineGraph K).Adj z u → (fineGraph K).Adj p v → (fineGraph K).Adj z v → u ≠ v →
      IsCorner H p u v := by
    intro z u v hz hu hzu hv hzv hne
    obtain ⟨x, -, hux, -, -, all⟩ := exists_other_common hc hE hz hu hzu
    obtain rfl := (all v hv hzv).resolve_left hne.symm
    exact ⟨keep hz hu hzu.ne, keep hz hv hzv.ne,
      .inr ⟨z, (keep hz hu hzu.ne).symm, keep hz hv hzv.ne,
        (keep (swapE hz) hzv hv.ne).symm, keep (swapE hz) hzu hu.ne, hne,
        (adj_of_mem_sparse hE hz).ne, fun h => hux (adj_of_deleteEdges h),
        fun h => (SimpleGraph.deleteEdges_adj.1 h).2 hz⟩⟩
  have hA : ∀ {z u : FineVertex K}, s(p, z) ∈ E → (fineGraph K).Adj p u →
      (fineGraph K).Adj z u → A z = u ∨ IsCorner H p (A z) u := by
    intro z u hz hu hzu
    have hset := (exists_common_pair hc hE hz).choose_spec
    obtain ⟨r', -, -, hset⟩ := hset
    have h₀ : A z ∈ ({(exists_common_pair hc hE hz).choose, r'} : Set (FineVertex K)) := by
      simp [A, hz]
    rw [← hset] at h₀
    exact or_iff_not_imp_left.2 fun hne => hsq hz h₀.1 h₀.2 hu hzu hne
  have step : ∀ {u v : FineVertex K}, (fineGraph K).Adj p u → (fineGraph K).Adj p v →
      (fineGraph K).Adj u v → Relation.ReflTransGen (IsCorner H p) (A u) (A v) := by
    intro u v hu hv huv
    by_cases hu' : s(p, u) ∈ E
    · have hv' := not_mem_of_mem_sparse hE hu' huv.ne
      rw [show A v = v from dif_neg hv']
      rcases hA hu' hv huv with e | e
      · rw [e]
      · exact .single e
    · rw [show A u = u from dif_neg hu']
      by_cases hv' : s(p, v) ∈ E
      · rcases hA hv' hu huv.symm with e | e
        · rw [e]
        · exact .single e.symm
      · rw [show A v = v from dif_neg hv']
        by_cases hE' : s(u, v) ∈ E
        · obtain ⟨x, hxp, hpx, hux, hvx, -⟩ := exists_other_common hc hE hE' hu.symm hv.symm
          refine .single ⟨mk hu hu', mk hv hv', .inr ⟨x, (mk hu hu').symm, mk hv hv',
            keep (swapE hE') hvx hux.ne, (keep hE' hux hvx.ne).symm, huv.ne,
            hxp.symm, fun h => (SimpleGraph.deleteEdges_adj.1 h).2 hE',
            fun h => hpx (adj_of_deleteEdges h)⟩⟩
        · exact .single (isCorner_of_adj (mk hu hu') (mk hv hv') (mk huv hE'))
  have walk : ∀ {c d : {c // p ≠ c ∧ ({p, c} : Finset _) ∈ cliques (fineGraph K)}},
      (linkGraph (cliques (fineGraph K)) p).Walk c d →
      Relation.ReflTransGen (IsCorner H p) (A c.1) (A d.1) := fun w => by
    induction w with
    | nil => exact .refl
    | @cons u v _ h _ ih =>
      refine (step (adj_of_pair_mem_cliques u.2.2 u.2.1) (adj_of_pair_mem_cliques v.2.2 v.2.1)
        ?_).trans ih
      exact h.2.2 (by simp) (by simp) fun e => h.1 (Subtype.ext e)
  obtain ⟨w⟩ := hlink p ⟨q, hq.ne, pair_mem_cliques (adj_of_deleteEdges hq)⟩
    ⟨r, hr.ne, pair_mem_cliques (adj_of_deleteEdges hr)⟩
  have h := walk w
  rwa [show A q = q from dif_neg (SimpleGraph.deleteEdges_adj.1 hq).2,
    show A r = r from dif_neg (SimpleGraph.deleteEdges_adj.1 hr).2] at h

end Manifold3.Pattern
