/-
The cancellation by IHX among named trivalent graphs.
-/
import Canon.Lemmas.Jacobi.Linked
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# The cancellation by IHX among named trivalent graphs

In a named trivalent graph let two vertices be joined by exactly one edge.  Exchanging the
partners of a further half-edge at each of them gives a graph of the same kind, connected when the
first one is.  So a weight that changes sign under these exchanges, summed against the classes
over the connected graphs of this kind, gives zero by IHX.

## Main definitions

* `Manifold3.KKT.IsSingleEdge`: exactly one edge joins two vertices.

## Main results

* `Manifold3.KKT.of_ihx_slots`: IHX at an edge in any slots.
* `Manifold3.KKT.sum_singleEdge_eq_zero_of_three`: the cancellation of three terms.
* `Manifold3.KKT.sum_singleEdge_eq_zero`: the cancellation by IHX.

This file contains lemmas and auxiliary definitions only.
-/

open Jacobi Diagram

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ}

/-- Exactly one edge of `D` joins the vertices `v` and `w`. -/
def IsSingleEdge (D : Diagram (Fin m) Empty) (v w : Fin m) : Prop :=
  ∃! i : Fin 3, (D.slotPair (v, i)).1 = w

/-- The graph after the exchange of the partners of two slots. -/
abbrev exchange (D : Diagram (Fin m) Empty) (a b : Fin m × Fin 3) : Diagram (Fin m) Empty :=
  D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))

theorem exchange_exchange (D : Diagram (Fin m) Empty) (a b : Fin m × Fin 3) :
    exchange (exchange D a b) a b = D := by
  rw [exchange, exchange, ← conj_mul, Equiv.swap_mul_self, conj_one]

/-- The pairing of the slots after an exchange. -/
theorem slotPair_exchange (D : Diagram (Fin m) Empty) (a b h : Fin m × Fin 3) :
    (exchange D a b).slotPair (Equiv.swap a b h) = Equiv.swap a b (D.slotPair h) := by
  refine Sum.inl_injective (β := Empty) ?_
  rw [← Vacuum.pair_inl, ← Sum.inl_injective.swap_apply, map_pair_apply, Vacuum.pair_inl,
    Sum.inl_injective.swap_apply]

/-- The sign by which the class changes when the slots `0` and `i` of one vertex are exchanged. -/
def slotSign (i : Fin 3) : ℝ := if i = 0 then 1 else -1

/-- AS, the slots `0` and `i` allowed to be equal. -/
theorem of_exchange_zero (D : Diagram (Fin m) Empty) (v : Fin m) (i : Fin 3) :
    Space.of ℝ m (exchange D (v, 0) (v, i)) = slotSign i • Space.of ℝ m D := by
  unfold slotSign exchange
  split_ifs with h
  · rw [h, Equiv.swap_self, ← Equiv.Perm.one_def, conj_one, one_smul]
  · rw [Space.of_swap_slots m D v (Ne.symm h), neg_one_smul]

/-- **IHX at an edge in any slots.** -/
theorem of_ihx_slots (D : Diagram (Fin m) Empty) {v w : Fin m} (hvw : v ≠ w) {i j : Fin 3}
    (hD : D.slotPair (v, i) = (w, j)) :
    Space.of ℝ m D = Space.of ℝ m (exchange D (v, Equiv.swap 0 i 2) (w, Equiv.swap 0 j 1)) +
      Space.of ℝ m (exchange D (v, Equiv.swap 0 i 2) (w, Equiv.swap 0 j 2)) := by
  set gv : Equiv.Perm (HalfEdge (Fin m) Empty) := Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, i))
    with hgv
  set gw : Equiv.Perm (HalfEdge (Fin m) Empty) := Equiv.swap (Sum.inl (w, 0)) (Sum.inl (w, j))
    with hgw
  set g := gw * gv with hg
  have hslot : ∀ (u : Fin m) (k x : Fin 3),
      Equiv.swap (Sum.inl (u, 0) : HalfEdge (Fin m) Empty) (Sum.inl (u, k)) (Sum.inl (u, x)) =
        Sum.inl (u, Equiv.swap 0 k x) := by
    intro u k x
    have hf : Function.Injective fun x : Fin 3 => (Sum.inl (u, x) : HalfEdge (Fin m) Empty) :=
      fun a b e => (Prod.ext_iff.1 (Sum.inl_injective e)).2
    exact hf.swap_apply 0 k x
  have hfix : ∀ {u u' : Fin m}, u' ≠ u → ∀ k x : Fin 3,
      Equiv.swap (Sum.inl (u, 0) : HalfEdge (Fin m) Empty) (Sum.inl (u, k)) (Sum.inl (u', x)) =
        Sum.inl (u', x) := fun {u u'} hu k x =>
    Equiv.swap_apply_of_ne_of_ne (by simp [hu]) (by simp [hu])
  have hgv' : ∀ x, g (Sum.inl (v, x)) = Sum.inl (v, Equiv.swap 0 i x) := fun x => by
    rw [hg, Equiv.Perm.mul_apply, hgv, hslot, hgw, hfix hvw]
  have hgw' : ∀ x, g (Sum.inl (w, x)) = Sum.inl (w, Equiv.swap 0 j x) := fun x => by
    rw [hg, Equiv.Perm.mul_apply, hgv, hfix hvw.symm, hgw, hslot]
  have hclass : ∀ E : Diagram (Fin m) Empty,
      Space.of ℝ m (E.conj g) = (slotSign j * slotSign i) • Space.of ℝ m E := fun E => by
    have hi := of_exchange_zero E v i
    have hj := of_exchange_zero (E.conj gv) w j
    rw [exchange] at hi hj
    rw [hg, conj_mul, hj, hi, smul_smul]
  have h0 : (D.conj g).pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
    have e : (Sum.inl (v, (0 : Fin 3)) : HalfEdge (Fin m) Empty) = g (Sum.inl (v, i)) := by
      rw [hgv', Equiv.swap_apply_right]
    rw [e, conj, map_pair_apply, Vacuum.pair_inl, hD, hgw', Equiv.swap_apply_right]
  have hsw : ∀ x : Fin 3, (D.conj g).conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, x))) =
      (exchange D (v, Equiv.swap 0 i 2) (w, Equiv.swap 0 j x)).conj g := fun x => by
    rw [exchange, ← conj_mul, ← conj_mul, Equiv.mul_swap_eq_swap_mul, hgv', hgw',
      Equiv.swap_apply_self, Equiv.swap_apply_self]
  have h := Space.of_ihx (R := ℝ) m (D.conj g) hvw h0
  rw [hsw, hsw, hclass, hclass, hclass, ← smul_add] at h
  refine smul_right_injective _ ?_ h
  unfold slotSign
  split_ifs <;> norm_num

/-- An exchange at the ends of a single edge keeps loop-freeness, the edge and connectedness. -/
theorem exchange_mem {D : Diagram (Fin m) Empty} {v w : Fin m} (hvw : v ≠ w)
    (hD : D.IsLoopFree) (hone : IsSingleEdge D v w) {x y : Fin 3}
    (hx : (D.slotPair (v, x)).1 ≠ w) (hy : (D.slotPair (w, y)).1 ≠ v) :
    (exchange D (v, x) (w, y)).IsLoopFree ∧ IsSingleEdge (exchange D (v, x) (w, y)) v w ∧
      (D.Connected → (exchange D (v, x) (w, y)).Connected) := by
  have hfree := (Vacuum.isLoopFree_iff D).1 hD
  set a : Fin m × Fin 3 := (v, x) with ha
  set b : Fin m × Fin 3 := (w, y) with hb
  set E := exchange D a b with hE
  -- the partners of the exchanged slots are at third vertices
  have hA : (D.slotPair a).1 ≠ v ∧ (D.slotPair a).1 ≠ w := ⟨hfree a, hx⟩
  have hB : (D.slotPair b).1 ≠ w ∧ (D.slotPair b).1 ≠ v := ⟨hfree b, hy⟩
  have hnA : D.slotPair a ≠ a ∧ D.slotPair a ≠ b :=
    ⟨fun e => hA.1 (by rw [e]), fun e => hA.2 (by rw [e])⟩
  have hnB : D.slotPair b ≠ a ∧ D.slotPair b ≠ b :=
    ⟨fun e => hB.2 (by rw [e]), fun e => hB.1 (by rw [e])⟩
  have hpair : ∀ h, E.slotPair h = if h = a then D.slotPair b else if h = b then D.slotPair a
      else Equiv.swap a b (D.slotPair h) := by
    intro h
    have := slotPair_exchange D a b (Equiv.swap a b h)
    rw [Equiv.swap_apply_self] at this
    rw [hE, this]
    split_ifs with h1 h2
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnB.1 hnB.2]
    · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hnA.1 hnA.2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- elsewhere the vertex of the partner is unchanged
  have hkeep : ∀ h, (h.1 = v ∨ h.1 = w) → h ≠ a → h ≠ b →
      E.slotPair h = D.slotPair h := by
    intro h hh h1 h2
    rw [hpair, if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne]
    · intro e
      have e' : h = D.slotPair a := by rw [← e, Vacuum.slotPair_slotPair]
      rw [e'] at hh
      exact hh.elim hA.1 hA.2
    · intro e
      have e' : h = D.slotPair b := by rw [← e, Vacuum.slotPair_slotPair]
      rw [e'] at hh
      exact hh.elim hB.2 hB.1
  have hab : a ≠ b := fun e => hvw (congrArg Prod.fst e)
  refine ⟨(Vacuum.isLoopFree_iff E).2 fun h => ?_, ?_, fun hc => ⟨hc.1, fun p q => ?_⟩⟩
  · rw [hpair]
    split_ifs with h1 h2
    · rw [h1]
      exact hB.2
    · rw [h2]
      exact hA.2
    · rcases eq_or_ne (D.slotPair h) a with e | h3
      · have e' : h = D.slotPair a := by rw [← e, Vacuum.slotPair_slotPair]
        rw [e, Equiv.swap_apply_left, e']
        exact fun e'' => hA.2 e''.symm
      rcases eq_or_ne (D.slotPair h) b with e | h4
      · have e' : h = D.slotPair b := by rw [← e, Vacuum.slotPair_slotPair]
        rw [e, Equiv.swap_apply_right, e']
        exact fun e'' => hB.2 e''.symm
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      exact hfree h
  · obtain ⟨i, hi, hu⟩ := hone
    have hix : i ≠ x := fun e => hx (by rw [ha, ← e]; exact hi)
    have hne : ∀ z, (v, z) ≠ b := fun z e => hvw (congrArg Prod.fst e)
    refine ⟨i, ?_, fun z hz => ?_⟩
    · simp only
      rw [hkeep (v, i) (Or.inl rfl) (by simp [ha, hix]) (hne i)]
      exact hi
    · by_cases hzx : z = x
      · simp only [hzx, ← ha, hpair, if_pos] at hz
        exact absurd hz hB.1
      · simp only [hkeep (v, z) (Or.inl rfl) (by simp [ha, hzx]) (hne z)] at hz
        exact hu z hz
  · refine Linked.conj_swap ?_ (hc.2 p q)
    obtain ⟨i, hi, -⟩ := hone
    have hix : i ≠ x := fun e => hx (by rw [ha, ← e]; exact hi)
    have hii : E.slotPair (v, i) = D.slotPair (v, i) :=
      hkeep (v, i) (Or.inl rfl) (by simp [ha, hix]) fun e => hvw (congrArg Prod.fst e)
    have h := E.linked_pair (Sum.inl (v, i))
    rw [Vacuum.pair_inl, hii] at h
    simp only [vertexOf, hi] at h
    exact h

/-- Slots beside a single edge lead to third vertices. -/
theorem exchange_ends {D : Diagram (Fin m) Empty} {v w : Fin m}
    (hone : IsSingleEdge D v w) {i j x y : Fin 3} (hD : D.slotPair (v, i) = (w, j)) (hx : x ≠ i)
    (hy : y ≠ j) : (D.slotPair (v, x)).1 ≠ w ∧ (D.slotPair (w, y)).1 ≠ v := by
  obtain ⟨i', -, hu⟩ := hone
  refine ⟨fun e => hx ((hu x e).trans (hu i (by simp only [hD])).symm), fun e => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, D.slotPair (w, y) = (v, z) := ⟨_, Prod.ext e rfl⟩
  have hzw : D.slotPair (v, z) = (w, y) := by rw [← hz, Vacuum.slotPair_slotPair]
  have hzi : z = i := (hu z (by simp only [hzw])).trans (hu i (by simp only [hD])).symm
  rw [hzi, hD] at hzw
  exact hy (Prod.ext_iff.1 hzw).2.symm

/-- **The cancellation of three terms.**  If at every single edge between `v` and `w` in the slots
`i`, `j` a function of the graphs and its two exchanges at the ends of the edge add up to zero, it
sums to zero over the connected graphs with such an edge. -/
theorem sum_singleEdge_eq_zero_of_three {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : Fin m}
    (hvw : v ≠ w) (G : Diagram (Fin m) Empty → V)
    (hG : ∀ D : Diagram (Fin m) Empty, D.IsLoopFree → D.Connected → IsSingleEdge D v w →
      ∀ i j : Fin 3, D.slotPair (v, i) = (w, j) →
        G D + G (exchange D (v, Equiv.swap 0 i 2) (w, Equiv.swap 0 j 1)) +
          G (exchange D (v, Equiv.swap 0 i 2) (w, Equiv.swap 0 j 2)) = 0)
    (S : Finset (Diagram (Fin m) Empty))
    (hS : ∀ D, D ∈ S ↔ (D.IsLoopFree ∧ D.Connected) ∧ IsSingleEdge D v w) :
    ∑ D ∈ S, G D = 0 := by
  classical
  -- sort the graphs by the slots of the edge
  set 𝒟 : Fin 3 × Fin 3 → Finset (Diagram (Fin m) Empty) := fun p =>
    S.filter fun D => D.slotPair (v, p.1) = (w, p.2) with h𝒟
  have hcover : S = Finset.univ.biUnion 𝒟 := by
    ext D
    simp only [h𝒟, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    obtain ⟨i, hi, -⟩ := ((hS D).1 h).2
    exact ⟨(i, (D.slotPair (v, i)).2), h, Prod.ext hi rfl⟩
  rw [hcover, Finset.sum_biUnion]
  swap
  · intro p _ q _ hne
    refine Finset.disjoint_left.2 fun D hp hq => hne ?_
    simp only [h𝒟, Finset.mem_filter] at hp hq
    obtain ⟨i, -, hu⟩ := ((hS D).1 hp.1).2
    have e1 : p.1 = i := hu p.1 (by simp only [hp.2])
    have e2 : q.1 = i := hu q.1 (by simp only [hq.2])
    have e : p.1 = q.1 := e1.trans e2.symm
    exact Prod.ext e (by
      have := hp.2.symm.trans (e ▸ hq.2)
      simpa using this)
  refine Finset.sum_eq_zero fun p _ => ?_
  set x := Equiv.swap 0 p.1 (2 : Fin 3) with hx
  have hxp : x ≠ p.1 := (by decide : ∀ i : Fin 3, Equiv.swap 0 i 2 ≠ i) p.1
  have hmem : ∀ y, y ≠ p.2 → ∀ D ∈ 𝒟 p, exchange D (v, x) (w, y) ∈ 𝒟 p := by
    intro y hy D hD
    simp only [h𝒟, Finset.mem_filter] at hD ⊢
    obtain ⟨⟨hfree, hconn⟩, hone⟩ := (hS D).1 hD.1
    obtain ⟨hxw, hyv⟩ := exchange_ends hone hD.2 hxp hy
    obtain ⟨h1, h2, h3⟩ := exchange_mem hvw hfree hone hxw hyv
    refine ⟨(hS _).2 ⟨⟨h1, h3 hconn⟩, h2⟩, ?_⟩
    have e : Equiv.swap (v, x) (w, y) (v, p.1) = (v, p.1) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hxp.symm]) (by simp [hvw])
    conv_lhs => rw [← e]
    rw [slotPair_exchange, hD.2,
      Equiv.swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp [hy.symm])]
  have hterm : ∀ y, y ≠ p.2 → ∑ D ∈ 𝒟 p, G (exchange D (v, x) (w, y)) = ∑ D ∈ 𝒟 p, G D :=
    fun y hy => Finset.sum_nbij' (fun D => exchange D (v, x) (w, y))
      (fun D => exchange D (v, x) (w, y)) (hmem y hy) (hmem y hy)
      (fun D _ => exchange_exchange D _ _) (fun D _ => exchange_exchange D _ _) fun D _ => rfl
  have hne : ∀ j : Fin 3, Equiv.swap 0 j 1 ≠ j ∧ Equiv.swap 0 j 2 ≠ j := by decide
  have h : ∑ D ∈ 𝒟 p, G D + ∑ D ∈ 𝒟 p, G D + ∑ D ∈ 𝒟 p, G D = 0 := by
    conv_lhs =>
      arg 1
      arg 2
      rw [← hterm _ (hne p.2).1]
    conv_lhs =>
      arg 2
      rw [← hterm _ (hne p.2).2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun D hD => ?_
    simp only [h𝒟, Finset.mem_filter] at hD
    obtain ⟨⟨hfree, hconn⟩, hone⟩ := (hS D).1 hD.1
    exact hG D hfree hconn hone p.1 p.2 hD.2
  have h3 : (3 : ℝ) • ∑ D ∈ 𝒟 p, G D = 0 := by linear_combination (norm := module) h
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- **The cancellation by IHX.**  A weight that changes sign under the exchanges at the ends of a
single edge between `v` and `w`, summed against the classes over the connected graphs with such
an edge, gives zero. -/
theorem sum_singleEdge_eq_zero {v w : Fin m} (hvw : v ≠ w) (K : Diagram (Fin m) Empty → ℝ)
    (hK : ∀ D : Diagram (Fin m) Empty, D.IsLoopFree → IsSingleEdge D v w → ∀ x y : Fin 3,
      (D.slotPair (v, x)).1 ≠ w → (D.slotPair (w, y)).1 ≠ v →
        K (exchange D (v, x) (w, y)) = -K D)
    (S : Finset (Diagram (Fin m) Empty))
    (hS : ∀ D, D ∈ S ↔ (D.IsLoopFree ∧ D.Connected) ∧ IsSingleEdge D v w) :
    ∑ D ∈ S, K D • Space.of ℝ m D = 0 := by
  refine sum_singleEdge_eq_zero_of_three hvw _ (fun D hfree _ hone i j hD => ?_) S hS
  have hne : ∀ j : Fin 3, Equiv.swap 0 j 1 ≠ j ∧ Equiv.swap 0 j 2 ≠ j := by decide
  obtain ⟨hxw, hy1⟩ := exchange_ends hone hD (hne i).2 (hne j).1
  obtain ⟨-, hy2⟩ := exchange_ends hone hD (hne i).2 (hne j).2
  rw [hK D hfree hone _ _ hxw hy1, hK D hfree hone _ _ hxw hy2, neg_smul, neg_smul,
    of_ihx_slots D hvw hD, smul_add]
  abel

end Manifold3.KKT

end
