/-
The redundant edge weights of the 3D index and a choice of omitted edges.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.Lemmas.ThreeDIndex.OddCycleBasis
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Sym2

/-!
# The kernel of edge weights and basic edges

An edge weight gives equal values to the three pairs of opposite edges of every tetrahedron
exactly if it is `u(c) + u(c')` for a function `u` on the vertex classes, `c`, `c'` being those of
its ends; `u` is read off from the three edges of any face at the vertex.  So there are as many
edges as vertex classes that can be omitted: every weight is, modulo the redundant ones, a unique
weight vanishing on them.  No Euler characteristic is used.
-/

noncomputable section

open Finset

namespace TuraevViro

/-- The edge joining two vertices, with value the edge `{0, 1}` on equal vertices. -/
def TetEdge.join (a b : Fin 4) : TetEdge :=
  if h : a = b then TetEdge.mk' 0 1 (by decide) else TetEdge.mk' a b h

theorem TetEdge.join_comm : ∀ a b, TetEdge.join a b = TetEdge.join b a := by decide

theorem TetEdge.exists_join : ∀ s : TetEdge, ∃ a b, a ≠ b ∧ s = TetEdge.join a b := by decide

theorem TetEdge.notMem_join : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b →
    c ∉ (TetEdge.join a b).1 := by decide

theorem TetEdge.map_join (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) (h : a ≠ b) :
    TetEdge.map σ (TetEdge.join a b) = TetEdge.join (σ a) (σ b) := by
  ext1
  simp [TetEdge.map, TetEdge.join, TetEdge.mk', h, σ.injective.ne h]

theorem TetEdge.filter_parameterIndex : ∀ j : Fin 3,
    (univ.filter fun s : TetEdge => s.parameterIndex = j) =
      {TetEdge.join 0 (![1, 2, 3] j), TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j)} := by
  decide

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The classes of the vertices of the tetrahedra, ideal or not. -/
abbrev VertexClass : Type :=
  Quot T.VertexStep

instance : Fintype T.VertexClass :=
  Fintype.ofFinite _

/-- The edge of the triangulation joining the vertices `a` and `b` of `t`. -/
def joinEdge (t : T.Tet) (a b : Fin 4) : T.Edge :=
  T.edge t (TetEdge.join a b)

/-- The vertex class of the smallest vertex of an edge of a tetrahedron and that of its largest. -/
def tetEdgeEnds (x : T.Tet × TetEdge) : Sym2 T.VertexClass :=
  Sym2.map (fun a => Quot.mk _ (x.1, a))
    s(x.2.1.min' (Finset.card_pos.1 (by rw [x.2.2]; norm_num)),
      x.2.1.max' (Finset.card_pos.1 (by rw [x.2.2]; norm_num)))

/-- The ends of an edge join the classes of its vertices. -/
theorem tetEdgeEnds_join (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    T.tetEdgeEnds (t, TetEdge.join a b) = s(Quot.mk _ (t, a), Quot.mk _ (t, b)) := by
  have key : ∀ a b : Fin 4, a ≠ b → ∀ hn hn',
      ((TetEdge.join a b).1.min' hn = a ∧ (TetEdge.join a b).1.max' hn' = b) ∨
      ((TetEdge.join a b).1.min' hn = b ∧ (TetEdge.join a b).1.max' hn' = a) := by decide
  rcases key a b h (Finset.card_pos.1 (by rw [(TetEdge.join a b).2]; norm_num))
    (Finset.card_pos.1 (by rw [(TetEdge.join a b).2]; norm_num)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [tetEdgeEnds, h1, h2]
  · simp [tetEdgeEnds, h1, h2, Sym2.eq_swap]

/-- The unordered pair of vertex classes at the ends of an edge of the triangulation. -/
def ends : T.Edge → Sym2 T.VertexClass :=
  Quot.lift T.tetEdgeEnds <| by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hs, ht', hs'⟩
    obtain ⟨a, b, hab, rfl⟩ := TetEdge.exists_join s
    simp only at ht ht' hs hs'
    subst ht ht'
    have : s' = TetEdge.join (T.perm f a) (T.perm f b) := by
      rw [← TetEdge.map_join _ _ _ hab]
      exact Subtype.ext hs'
    subst this
    have hmem : a ∈ (TetEdge.join a b).1 ∧ b ∈ (TetEdge.join a b).1 := by
      simp [TetEdge.join, TetEdge.mk', hab]
    rw [tetEdgeEnds_join _ _ hab, tetEdgeEnds_join _ _ ((T.perm f).injective.ne hab)]
    refine Sym2.eq_iff.2 (Or.inl ⟨?_, ?_⟩)
    · exact Quot.sound ⟨f, rfl, fun h => hs (h ▸ hmem.1), rfl⟩
    · exact Quot.sound ⟨f, rfl, fun h => hs (h ▸ hmem.2), rfl⟩

theorem ends_joinEdge (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    T.ends (T.joinEdge t a b) = s(Quot.mk _ (t, a), Quot.mk _ (t, b)) :=
  T.tetEdgeEnds_join t h

/-- Every edge joins two vertices of a tetrahedron. -/
theorem exists_joinEdge (e : T.Edge) : ∃ t a b, a ≠ b ∧ e = T.joinEdge t a b := by
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.mk_surjective e
  obtain ⟨a, b, h, rfl⟩ := TetEdge.exists_join s
  exact ⟨t, a, b, h, rfl⟩

/-- Glued tetrahedra give the same edge to glued pairs of vertices. -/
theorem joinEdge_glue (f : T.Face) {a b : Fin 4} (h : a ≠ b)
    (ha : a ≠ (T.side (f, false)).2) (hb : b ≠ (T.side (f, false)).2) :
    T.joinEdge (T.side (f, true)).1 (T.perm f a) (T.perm f b) =
      T.joinEdge (T.side (f, false)).1 a b := by
  rw [joinEdge, ← TetEdge.map_join _ _ _ h]
  exact T.edge_glue f _ (TetEdge.notMem_join a b _ h ha.symm hb.symm)

/-- The value of edge weights on the pair of opposite edges of `t` with parameter `j`. -/
def pairWeight {R : Type*} [CommRing R] (k : T.Edge → R) (t : T.Tet) (j : Fin 3) : R :=
  k (T.joinEdge t 0 (![1, 2, 3] j)) + k (T.joinEdge t (![2, 1, 1] j) (![3, 3, 2] j))

/-- The weighted edge rows are the values on the pairs of opposite edges. -/
theorem sum_mul_edgeCount {R : Type*} [CommRing R] (k : T.Edge → R) (t : T.Tet) (j : Fin 3) :
    ∑ e, k e * (T.edgeCount e t j : R) = T.pairWeight k t j := by
  classical
  have : ∀ e, k e * (T.edgeCount e t j : R) =
      ∑ s ∈ univ.filter (fun s : TetEdge => s.parameterIndex = j),
        if T.edge t s = e then k (T.edge t s) else 0 := fun e => by
    rw [edgeCount, Finset.natCast_card_filter, mul_sum, Finset.sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h1 : s.parameterIndex = j <;> by_cases h2 : T.edge t s = e <;> simp [h1, h2]
  simp only [this]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [TetEdge.filter_parameterIndex, sum_pair]
  · rfl
  · exact (by decide : ∀ j : Fin 3,
      TetEdge.join 0 (![1, 2, 3] j) ≠ TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j)) j

/-- A weight from a labelling of the vertex classes has equal values on the three pairs. -/
theorem pairWeight_of_labelling {R : Type*} [CommRing R] (k : T.Edge → R) (u : T.VertexClass → R)
    (c : R) (hk : ∀ t a b, a ≠ b →
      c * k (T.joinEdge t a b) = u (Quot.mk _ (t, a)) + u (Quot.mk _ (t, b))) (t : T.Tet)
    (j : Fin 3) : c * T.pairWeight k t j = ∑ a, u (Quot.mk _ (t, a)) := by
  rw [pairWeight, mul_add, hk _ _ _ (by revert j; decide), hk _ _ _ (by revert j; decide),
    Fin.sum_univ_four]
  fin_cases j <;> simp <;> ring

/-- **Equal values come from the vertices**: twice a weight with equal values on the three pairs
of every tetrahedron is a sum of labels of its ends. -/
theorem exists_labelling {R : Type*} [CommRing R] (k : T.Edge → R)
    (hk : ∀ t j, T.pairWeight k t j = T.pairWeight k t 1) :
    ∃ w : T.VertexClass → R, ∀ t a b, a ≠ b →
      2 * k (T.joinEdge t a b) = w (Quot.mk _ (t, a)) + w (Quot.mk _ (t, b)) := by
  let K : T.Tet → Fin 4 → Fin 4 → R := fun t a b => k (T.joinEdge t a b)
  let d : T.Tet → Fin 4 → R := fun t =>
    ![K t 0 1 + K t 0 2 - K t 1 2, K t 0 1 + K t 1 2 - K t 0 2, K t 0 2 + K t 1 2 - K t 0 1,
      K t 0 3 + K t 1 3 - K t 0 1]
  have sy : ∀ t a b, K t a b = K t b a := fun t a b => by
    simp only [K, joinEdge, TetEdge.join_comm a b]
  have hd : ∀ t a b c, a ≠ b → a ≠ c → b ≠ c → d t a = K t a b + K t a c - K t b c := by
    intro t a b c
    have e0 := hk t 0
    have e2 := hk t 2
    simp only [pairWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e2
    change K t 0 1 + K t 2 3 = K t 0 2 + K t 1 3 at e0
    change K t 0 3 + K t 1 2 = K t 0 2 + K t 1 3 at e2
    fin_cases a <;> fin_cases b <;> fin_cases c <;> intro h1 h2 h3 <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | (simp only [d, sy t 1 0, sy t 2 0, sy t 3 0, sy t 2 1, sy t 3 1, sy t 3 2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue] at *
         try grind)
  have hinv : ∀ x y, T.VertexStep x y → d x.1 x.2 = d y.1 y.2 := by
    rintro ⟨t, a⟩ _ ⟨f, ht, ha, rfl⟩
    simp only at ht ha ⊢
    subst ht
    have hex : ∀ a o : Fin 4, a ≠ o → ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ o ∧ c ≠ o := by decide
    obtain ⟨b, c, h1, h2, h3, hb, hc⟩ := hex a _ ha
    have i := (T.perm f).injective
    rw [hd _ a b c h1 h2 h3, hd _ _ _ _ (i.ne h1) (i.ne h2) (i.ne h3)]
    simp only [K]
    rw [T.joinEdge_glue f h1 ha hb, T.joinEdge_glue f h2 ha hc, T.joinEdge_glue f h3 hb hc]
  refine ⟨Quot.lift (fun x => d x.1 x.2) hinv, fun t a b hab => ?_⟩
  have hex : ∀ a b : Fin 4, ∃ c, a ≠ c ∧ b ≠ c := by decide
  obtain ⟨c, hac, hbc⟩ := hex a b
  show 2 * K t a b = d t a + d t b
  rw [hd t a b c hab hac hbc, hd t b a c hab.symm hbc hac, sy t b a]
  ring

/-- The redundant integer edge weights: equal values on the three pairs in each tetrahedron. -/
def redundantWeights : AddSubgroup (T.Edge → ℤ) where
  carrier := {k | ∀ t j, T.pairWeight k t j = T.pairWeight k t 1}
  zero_mem' := by simp [pairWeight]
  add_mem' {k l} hk hl t j := by
    have := hk t j; have := hl t j
    simp only [pairWeight, Pi.add_apply] at *
    linarith
  neg_mem' {k} hk t j := by
    have := hk t j
    simp only [pairWeight, Pi.neg_apply] at *
    linarith

/-- Redundant weights are those whose doubles are sums of labels of the ends, with a label for
each vertex class. -/
theorem mem_redundantWeights_iff (k : T.Edge → ℤ) :
    k ∈ T.redundantWeights ↔ ∃ w : T.VertexClass → ℤ,
      ∀ t a b, a ≠ b → 2 * k (T.joinEdge t a b) = w (Quot.mk _ (t, a)) + w (Quot.mk _ (t, b)) :=
  ⟨fun h => T.exists_labelling k h, fun ⟨w, hw⟩ t j => by
    have h1 := T.pairWeight_of_labelling k w 2 hw t j
    have h2 := T.pairWeight_of_labelling k w 2 hw t 1
    omega⟩

/-- **Basic edges**: as many edges as vertex classes can be omitted, every weight being congruent
modulo the redundant ones to exactly one weight that vanishes on them. -/
theorem exists_omittedEdges :
    ∃ X : Finset T.Edge, X.card = Fintype.card T.VertexClass ∧
      (∀ k ∈ T.redundantWeights, (∀ e ∈ X, k e = 0) → k = 0) ∧
      ∀ k : T.Edge → ℤ, ∃ l ∈ T.redundantWeights, ∀ e ∈ X, k e = l e := by
  classical
  have hpq : ∀ e, ∃ x : T.VertexClass × T.VertexClass, s(x.1, x.2) = T.ends e := fun e =>
    ⟨(T.ends e).out, (T.ends e).out_eq⟩
  choose x hx using hpq
  have hjoin : ∀ t {a b}, a ≠ b →
      ((x (T.joinEdge t a b)).1 = Quot.mk _ (t, a) ∧ (x (T.joinEdge t a b)).2 = Quot.mk _ (t, b)) ∨
      ((x (T.joinEdge t a b)).1 = Quot.mk _ (t, b) ∧ (x (T.joinEdge t a b)).2 = Quot.mk _ (t, a)) :=
    fun t {a b} h => Sym2.eq_iff.1 ((hx _).trans (T.ends_joinEdge t h))
  have hsum : ∀ (w : T.VertexClass → ℤ) t {a b}, a ≠ b → w (x (T.joinEdge t a b)).1 +
      w (x (T.joinEdge t a b)).2 = w (Quot.mk _ (t, a)) + w (Quot.mk _ (t, b)) := by
    intro w t a b h
    rcases hjoin t h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    ring
  obtain ⟨X, hcard, huniq, hex⟩ := ThreeDIndex.OddCycleBasis.exists_basis
    (p := fun e => (x e).1) (q := fun e => (x e).2) (fun v => by
      obtain ⟨⟨t, a⟩, rfl⟩ := Quot.mk_surjective v
      have hne : ∀ a : Fin 4, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a + 2 ≠ a := by decide
      obtain ⟨h1, h2, h3⟩ := hne a
      exact ⟨Quot.mk _ (t, a + 1), Quot.mk _ (t, a + 2), _, _, _, hjoin t h1, hjoin t h2,
        hjoin t h3⟩)
  refine ⟨X, hcard, fun k hk h0 => ?_, fun k => ?_⟩
  · obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff k).1 hk
    have hw' : ∀ e, w (x e).1 + w (x e).2 = 2 * k e := fun e => by
      obtain ⟨t, a, b, h, rfl⟩ := T.exists_joinEdge e
      rw [hsum w t h, hw t a b h]
    have := huniq w fun e he => by rw [hw', h0 e he, mul_zero]
    funext e
    have h2 := hw' e
    simp only [this, Pi.zero_apply, add_zero] at h2 ⊢
    omega
  · obtain ⟨w, hw, hpar⟩ := hex k
    choose l hl using fun e => hpar e
    refine ⟨l, (T.mem_redundantWeights_iff l).2 ⟨w, fun t a b h => ?_⟩, fun e he => ?_⟩
    · have := hl (T.joinEdge t a b)
      rw [hsum w t h] at this
      omega
    · have := hw e he
      have := hl e
      omega

end GluedTetrahedra

end TuraevViro

end
