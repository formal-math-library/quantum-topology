/-
A graph of groups read from an action on a tree.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Hom
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Graphs of groups realised by actions on trees

A graph of groups is realised by an action when each vertex has a position whose stabiliser is
the group of the vertex, each dart has an element that carries the position of its end to a
neighbour of the position of its start, and the positions and these edges meet every orbit once.
The group of the graph is then the group that acts, if it acts on a tree.

## Main definitions

* `LowDimensionalTopology.GraphGroup.Realisation`.

## Main results

* `LowDimensionalTopology.GraphGroup.Realisation.exists_mulEquiv`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u w

variable {K O : Type u} [_root_.Group K] [_root_.Group O] {V D : Type} {X : Type w} [MulAction O X]

/-- A realisation of a graph of groups by a group acting on a graph. -/
structure Realisation (Γ : GraphGroup K V D) (O : Type u) [_root_.Group O] [MulAction O X]
    (T : SimpleGraph X) where
  /-- The position of a vertex. -/
  pos : V → X
  /-- The element of a dart. -/
  elem : D → O
  /-- The group of a vertex in the acting group. -/
  incl : ∀ v, Γ.grp v →* O
  /-- It is injective. -/
  incl_injective : ∀ v, Function.Injective (incl v)
  /-- Its image is the stabiliser of the position. -/
  range_incl : ∀ v, (incl v).range = MulAction.stabilizer O (pos v)
  /-- Opposite darts have inverse elements. -/
  elem_rev : ∀ d, elem (Γ.rev d) = (elem d)⁻¹
  /-- A dart of the spanning tree has the identity. -/
  elem_parent : ∀ v h, elem (Γ.parent v h) = 1
  /-- A dart is at an edge. -/
  adj : ∀ d, T.Adj (pos (Γ.src d)) (elem d • pos (Γ.tgt d))
  /-- The subgroup of a dart fixes that edge. -/
  edge_iff : ∀ d (a : Γ.grp (Γ.src d)), (a : K) ∈ Γ.edge d ↔
    incl (Γ.src d) a • elem d • pos (Γ.tgt d) = elem d • pos (Γ.tgt d)
  /-- The gluing is conjugation by the element. -/
  tr_eq : ∀ d a (ha : a ∈ Γ.edge d), incl (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ =
    (elem d)⁻¹ * incl (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * elem d
  /-- Different vertices are in different orbits. -/
  pos_inj : ∀ v w (g : O), g • pos v = pos w → v = w
  /-- Every orbit has a vertex. -/
  pos_cover : ∀ x, ∃ v, ∃ g : O, g • pos v = x
  /-- Every edge at a position has a dart. -/
  dart_cover : ∀ v x, T.Adj (pos v) x → ∃ d, Γ.src d = v ∧
    ∃ g : O, g • pos v = pos v ∧ g • elem d • pos (Γ.tgt d) = x
  /-- Different darts are at different orbits of edges. -/
  dart_inj : ∀ d d' (g : O), Γ.src d = Γ.src d' → g • pos (Γ.src d) = pos (Γ.src d) →
    g • elem d • pos (Γ.tgt d) = elem d' • pos (Γ.tgt d') → d = d'

namespace Realisation

variable {Γ : GraphGroup K V D} {T : SimpleGraph X} (R : Realisation Γ O T)

/-- An element of the group of a vertex fixes its position. -/
theorem incl_smul (v : V) (a : Γ.grp v) : R.incl v a • R.pos v = R.pos v :=
  MulAction.mem_stabilizer_iff.1 (R.range_incl v ▸ ⟨a, rfl⟩)

/-- What fixes a position comes from the group of the vertex. -/
theorem exists_incl_eq {v : V} {g : O} (hg : g • R.pos v = R.pos v) : ∃ a, R.incl v a = g :=
  (MonoidHom.mem_range).1 (by rw [R.range_incl]; exact hg)

/-- Reduced steps make a walk that never turns back. -/
theorem exists_walk (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y))
    (φ : Γ.Group →* O) (hv : ∀ v a, φ (Γ.vert v a) = R.incl v a)
    (hd : ∀ d, φ (Γ.dart d) = R.elem d) {v : V} {l : List (K × D)}
    (hl : Γ.IsReducedPath v l) :
    ∃ W : T.Walk (R.pos v) (φ (Γ.value v l 1) • R.pos (Γ.endPoint v l)),
      W.length = l.length ∧ W.edges.IsChain (· ≠ ·) ∧
      ∀ p ∈ l.head?, W.edges.head? = some s(R.pos v,
        φ (Γ.vertOf v p.1) • R.elem p.2 • R.pos (Γ.tgt p.2)) := by
  induction l generalizing v with
  | nil =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp [value, endPoint, vertOf_one]), ?_, ?_,
        ?_⟩ <;> simp
  | cons p l ih =>
    obtain ⟨hsrc, hp, hrep, hl', hback⟩ := hl
    subst hsrc
    obtain ⟨W, hlen, hchain, hhead⟩ := ih hl'
    set a : O := φ (Γ.vertOf (Γ.src p.2) p.1) with ha
    have ha' : a = R.incl (Γ.src p.2) ⟨p.1, hp⟩ := by rw [ha, Γ.vertOf_mem hp, hv]
    have hfix : a • R.pos (Γ.src p.2) = R.pos (Γ.src p.2) := by rw [ha']; exact R.incl_smul _ _
    set g : O := a * R.elem p.2 with hg
    let f : T →g T := ⟨fun x => g • x, fun h => hadj g h⟩
    have hstep : T.Adj (R.pos (Γ.src p.2)) (g • R.pos (Γ.tgt p.2)) := by
      have := hadj a (R.adj p.2)
      rwa [hfix, ← mul_smul] at this
    have hend : f (φ (Γ.value (Γ.tgt p.2) l 1) • R.pos (Γ.endPoint (Γ.tgt p.2) l)) =
        φ (Γ.value (Γ.src p.2) (p :: l) 1) • R.pos (Γ.endPoint (Γ.src p.2) (p :: l)) := by
      change g • φ (Γ.value (Γ.tgt p.2) l 1) • R.pos (Γ.endPoint (Γ.tgt p.2) l) = _
      simp only [value, map_mul, hd, endPoint, mul_smul, hg, ha]
    refine ⟨(SimpleGraph.Walk.cons hstep (W.map f)).copy rfl hend, ?_, ?_, ?_⟩
    · simp [hlen]
    · rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_map,
        List.isChain_cons]
      refine ⟨fun e he => ?_, List.isChain_map_of_isChain _ (fun b c hbc => ?_) hchain⟩
      · cases l with
        | nil =>
          have hW : W.edges = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          simp [hW] at he
        | cons q l =>
          obtain ⟨hqsrc, hqmem, hqrep, -, -⟩ := hl'
          rw [List.head?_map, hhead q rfl] at he
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at he
          subst he
          intro hedge
          simp only [Sym2.map_mk, Sym2.eq_iff] at hedge
          rcases hedge with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hstep.ne h1
          -- the second step returns to the start
          set b : O := φ (Γ.vertOf (Γ.tgt p.2) q.1) with hb
          have hb' : b = R.incl (Γ.tgt p.2) ⟨q.1, hqmem⟩ := by rw [hb, Γ.vertOf_mem hqmem, hv]
          have hbfix : b • R.pos (Γ.tgt p.2) = R.pos (Γ.tgt p.2) := by
            rw [hb']; exact R.incl_smul _ _
          have h2 : b • R.elem q.2 • R.pos (Γ.tgt q.2) =
              R.elem (Γ.rev p.2) • R.pos (Γ.tgt (Γ.rev p.2)) := by
            rw [Γ.tgt_rev, R.elem_rev, eq_inv_smul_iff]
            have h1' : a • R.elem p.2 • b • R.elem q.2 • R.pos (Γ.tgt q.2) =
                R.pos (Γ.src p.2) := by
              rw [← mul_smul a]; exact h1.symm
            exact smul_left_cancel a (h1'.trans hfix.symm)
          have hqd : q.2 = Γ.rev p.2 := R.dart_inj q.2 (Γ.rev p.2) b hqsrc
            (by rw [hqsrc]; exact hbfix) h2
          refine hback q rfl hqd ?_
          rw [← hqrep, hqd]
          refine Γ.rep_of_mem ((R.edge_iff (Γ.rev p.2) ⟨q.1, hqmem⟩).2 ?_)
          rw [hqd] at h2
          erw [← hb']
          exact h2
      · exact fun e => hbc (Sym2.map.injective (fun x y h => smul_left_cancel g h) e)
    · rintro q ⟨⟩
      simp [hg, mul_smul, ha]

/-- **The group of a realised graph of groups is the group that acts.** -/
theorem exists_mulEquiv (hT : T.IsTree)
    (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y)) :
    ∃ Φ : Γ.Group ≃* O,
      (∀ v a, Φ (Γ.vert v a) = R.incl v a) ∧ ∀ d, Φ (Γ.dart d) = R.elem d := by
  obtain ⟨φ, hv, hd⟩ := Γ.exists_hom R.incl R.elem
    (fun d => by rw [R.elem_rev, mul_inv_cancel])
    (fun d a ha => by rw [R.tr_eq d a ha, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul])
    R.elem_parent
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).2 fun g hg => ?_, fun g => ?_⟩,
    hv, hd⟩
  · obtain ⟨⟨⟨l, k⟩, hl, hk⟩, hw⟩ := Γ.value_bijective.2 (Γ.root, g)
    simp only [wordEnd, wordValue, Prod.mk.injEq] at hw
    obtain ⟨hend, rfl⟩ := hw
    obtain ⟨W, hlen, hchain, -⟩ := R.exists_walk hadj φ hv hd hl
    dsimp only at hk
    have hval : Γ.value Γ.root l k = Γ.value Γ.root l 1 * Γ.vertOf (Γ.endPoint Γ.root l) k := by
      rw [← Γ.value_mul (one_mem _) hk, one_mul]
    rw [hend] at hk
    rw [hval, hend, Γ.vertOf_mem hk, map_mul, hv] at hg
    have hfix : φ (Γ.value Γ.root l 1) • R.pos (Γ.endPoint Γ.root l) = R.pos Γ.root := by
      rw [hend, eq_inv_of_mul_eq_one_left hg, inv_smul_eq_iff]
      exact (R.incl_smul _ _).symm
    have hpath : (W.copy rfl hfix).IsPath :=
      (hT.isAcyclic.isPath_iff_isChain _).2 (by simpa using hchain)
    have hnil := SimpleGraph.Walk.isPath_iff_nil.1 hpath
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero <| by
      rw [← hlen]; simpa using SimpleGraph.Walk.length_eq_zero_iff.2 hnil
    subst hl0
    rw [value, vertOf_one, map_one, one_mul, ← map_one (R.incl Γ.root)] at hg
    rw [value, Γ.vertOf_mem hk, R.incl_injective _ hg, map_one]
  · have hx : ∀ x, ∃ v, ∃ r ∈ φ.range, r • R.pos v = x := by
      intro x
      obtain ⟨W⟩ := hT.connected.preconnected (R.pos Γ.root) x
      suffices ∀ {y z : X} (W : T.Walk y z), (∃ v, ∃ r ∈ φ.range, r • R.pos v = y) →
          ∃ v, ∃ r ∈ φ.range, r • R.pos v = z from
        this W ⟨Γ.root, 1, one_mem _, one_smul _ _⟩
      intro y z W
      induction W with
      | nil => exact id
      | cons h W ih =>
        rintro ⟨v, r, hr, rfl⟩
        refine ih ?_
        obtain ⟨d, rfl, c, hc, hcx⟩ :=
          R.dart_cover v _ (by simpa using hadj r⁻¹ h)
        obtain ⟨a, rfl⟩ := R.exists_incl_eq hc
        refine ⟨Γ.tgt d, r * R.incl _ a * R.elem d, mul_mem (mul_mem hr ⟨_, hv _ a⟩) ⟨_, hd d⟩,
          ?_⟩
        rw [mul_smul, mul_smul, hcx, smul_inv_smul]
    obtain ⟨v, r, hr, hrv⟩ := hx (g • R.pos Γ.root)
    have e : (r⁻¹ * g) • R.pos Γ.root = R.pos v := by rw [mul_smul, ← hrv, inv_smul_smul]
    obtain rfl := R.pos_inj _ _ _ e
    obtain ⟨a, ha⟩ := R.exists_incl_eq e
    have : r * (r⁻¹ * g) ∈ φ.range := mul_mem hr ⟨_, (hv _ a).trans ha⟩
    rwa [mul_inv_cancel_left] at this

end Realisation

end LowDimensionalTopology.GraphGroup
