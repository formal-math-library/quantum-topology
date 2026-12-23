/-
The transverse Markov theorem for polygonal links: classes of the chains on one edge.
-/
import Canon.Lemmas.PLMarkov.Transverse.Classes
import Canon.Lemmas.PLMarkov.Transverse.Resolution
import Canon.Lemmas.PLMarkov.Transverse.Teeth

/-!
# The classes of the chains on one edge

Let the resolutions of all admissible links with fewer negative edges than `Q` be related.  Then
the links with a chain in place of an unshaded negative edge of `Q` have well defined classes.
This file compares them for chains that differ by a continuous motion of a part, and reduces the
teeth over a fine cell to one another.

* `PolyLink.EdgeContext`: the situation.
* `PolyLink.EdgeContext.MidRel`: two parts of chains give one class in every context.
* `PolyLink.EdgeContext.midRel_of_family`, `PolyLink.EdgeContext.midRel_fineCell`.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop} {Q : PolyLink n} {i : Fin n} {A B : R3}
  {l : List R3}

/-- An unshaded negative edge with clear ends of an admissible link, such that the resolutions of
all links with fewer negative edges are related. -/
structure EdgeContext (E : PolyLink n → PolyLink n → Prop) (Q : PolyLink n) (i : Fin n)
    (A B : R3) (l : List R3) : Prop where
  /-- The relation is a transverse Markov relation. -/
  rel : TMarkovRel E
  /-- The link is admissible. -/
  admissible : Q.Admissible
  /-- The edge is an edge of the link. -/
  rot : (Q i).IsRotated (A :: B :: l)
  /-- The edge runs clockwise about the axis. -/
  neg : cross2 A B < 0
  /-- The edge is unshaded. -/
  unshaded : Q.Unshaded (A, B)
  /-- The start of the edge is clear. -/
  clear_left : Q.Clear A
  /-- The end of the edge is clear. -/
  clear_right : Q.Clear B
  /-- Links with fewer negative edges have related resolutions. -/
  unique : ∀ P R R' : PolyLink n, P.Admissible → P.negEdges.ncard < Q.negEdges.ncard →
    P.TResolves R → P.TResolves R' → E R R'

/-- The vertices of a chain in parts. -/
theorem chainVerts_append (A B : R3) (c c' : List (R3 × ℝ)) :
    chainVerts A B (c ++ c') = chainVerts A B c ++ chainVerts A B c' :=
  List.flatMap_append ..

/-- The vertices of a chain with one tooth more. -/
theorem chainVerts_cons (A B : R3) (a : R3 × ℝ) (c : List (R3 × ℝ)) :
    chainVerts A B (a :: c) = a.1 :: AffineMap.lineMap A B a.2 :: chainVerts A B c := rfl

/-- The vertices of a continuously moving chain. -/
theorem contList_chainVerts {X : Type*} [TopologicalSpace X] (A B : R3) :
    ∀ (c : List ((X → R3) × (X → ℝ))), (∀ a ∈ c, Continuous a.1 ∧ Continuous a.2) →
      ContList fun x => chainVerts A B (c.map fun a => (a.1 x, a.2 x))
  | [], _ => ContList.const []
  | a :: c, hc => by
    simp only [List.map_cons, chainVerts_cons]
    exact ContList.cons (hc a List.mem_cons_self).1 (ContList.cons
      (continuous_const.lineMap continuous_const (hc a List.mem_cons_self).2)
      (contList_chainVerts A B c fun b hb => hc b (List.mem_cons_of_mem _ hb)))

namespace EdgeContext

variable (h : EdgeContext E Q i A B l)
include h

/-- The edge is a negative edge. -/
theorem mem_negEdges : (A, B) ∈ Q.negEdges := ⟨mem_edges_of_isRotated h.rot, h.neg⟩

/-- The edge is transverse. -/
theorem increment_pos : 0 < contactIncrement A B :=
  h.admissible.transverse _ h.mem_negEdges.1

/-- The link with a chain is admissible and has fewer negative edges. -/
theorem admissible_chainLink {c : List (R3 × ℝ)} (hc : ChainTo Q A B 0 1 c) :
    (chainLink Q i A B l c).Admissible ∧
      (chainLink Q i A B l c).negEdges.ncard < Q.negEdges.ncard := by
  have hstep := hc.tStep h.admissible.transverse h.rot h.neg h.unshaded
  exact ⟨hstep.admissible h.admissible, by have := hstep.ncard_negEdges h.admissible.embedded; omega⟩

/-- The resolutions of the link with a chain are related. -/
theorem unique_chainLink {c : List (R3 × ℝ)} (hc : ChainTo Q A B 0 1 c) (R R' : PolyLink n)
    (hR : (chainLink Q i A B l c).TResolves R) (hR' : (chainLink Q i A B l c).TResolves R') :
    E R R' :=
  h.unique _ R R' (h.admissible_chainLink hc).1 (h.admissible_chainLink hc).2 hR hR'

/-- The link with a chain has a resolution. -/
theorem exists_tResolves_chainLink {c : List (R3 × ℝ)} (hc : ChainTo Q A B 0 1 c) :
    ∃ R, (chainLink Q i A B l c).TResolves R := by
  obtain ⟨R, hR, -⟩ := exists_tResolves (h.admissible_chainLink hc).1 ∅ (by simp)
  exact ⟨R, hR⟩

omit h in
/-- Two parts of chains from `s` to `t` give one class in every context. -/
def MidRel (_ : EdgeContext E Q i A B l) (s t : ℝ) (m m' : List (R3 × ℝ)) : Prop :=
  ∀ pre post, ChainTo Q A B 0 s pre → ChainTo Q A B t 1 post →
    TSameClass E (chainLink Q i A B l (pre ++ (m ++ post)))
      (chainLink Q i A B l (pre ++ (m' ++ post)))

omit h in
/-- A part can be put into a context. -/
theorem chainTo_context {s t : ℝ} {pre m post : List (R3 × ℝ)} (hp : ChainTo Q A B 0 s pre)
    (hm : ChainTo Q A B s t m) (hq : ChainTo Q A B t 1 post) :
    ChainTo Q A B 0 1 (pre ++ (m ++ post)) :=
  chainTo_append.2 ⟨s, hp, chainTo_append.2 ⟨t, hm, hq⟩⟩

theorem midRel_refl {s t : ℝ} {m : List (R3 × ℝ)} (hm : ChainTo Q A B s t m) :
    h.MidRel s t m m := fun pre post hp hq => by
  obtain ⟨R, hR⟩ := h.exists_tResolves_chainLink (chainTo_context hp hm hq)
  exact hR.tSameClass_self h.rel (h.admissible_chainLink (chainTo_context hp hm hq)).1

theorem midRel_symm {s t : ℝ} {m m' : List (R3 × ℝ)} (hmm' : h.MidRel s t m m') :
    h.MidRel s t m' m := fun pre post hp hq => (hmm' pre post hp hq).symm h.rel

theorem midRel_trans {s t : ℝ} {m m' m'' : List (R3 × ℝ)} (hm' : ChainTo Q A B s t m')
    (h1 : h.MidRel s t m m') (h2 : h.MidRel s t m' m'') : h.MidRel s t m m'' :=
  fun pre post hp hq => (h1 pre post hp hq).trans_of h.rel
    (h.unique_chainLink (chainTo_context hp hm' hq)) (h2 pre post hp hq)

/-- Parts that give one class can be put together. -/
theorem midRel_append {s u t : ℝ} {m₁ m₁' m₂ m₂' : List (R3 × ℝ)}
    (hm₁' : ChainTo Q A B s u m₁') (hm₂ : ChainTo Q A B u t m₂)
    (h1 : h.MidRel s u m₁ m₁') (h2 : h.MidRel u t m₂ m₂') :
    h.MidRel s t (m₁ ++ m₂) (m₁' ++ m₂') := by
  intro pre post hp hq
  have e1 := h1 pre (m₂ ++ post) hp (chainTo_append.2 ⟨t, hm₂, hq⟩)
  have e2 := h2 (pre ++ m₁') post (chainTo_append.2 ⟨s, hp, hm₁'⟩) hq
  simp only [List.append_assoc] at e2 ⊢
  exact e1.trans_of h.rel
    (h.unique_chainLink (chainTo_context hp hm₁' (chainTo_append.2 ⟨t, hm₂, hq⟩))) e2

/-- **A continuous motion of a part keeps the class.** -/
theorem midRel_of_family {s t : ℝ} (m : List ((ℝ → R3) × (ℝ → ℝ)))
    (hm : ∀ a ∈ m, Continuous a.1 ∧ Continuous a.2) {S : Set ℝ} (hS : IsPreconnected S)
    (hch : ∀ x ∈ S, ChainTo Q A B s t (m.map fun a => (a.1 x, a.2 x))) {a b : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) :
    h.MidRel s t (m.map fun c => (c.1 a, c.2 a)) (m.map fun c => (c.1 b, c.2 b)) := by
  intro pre post hp hq
  have hcf : ContFamily fun x =>
      chainLink Q i A B l (pre ++ (m.map (fun c => (c.1 x, c.2 x)) ++ post)) := by
    refine (ContFamily.const Q).update i (ContList.cons continuous_const ?_)
    simp only [chainVerts_append, List.append_assoc]
    exact (ContList.const _).append
      ((contList_chainVerts A B m hm).append ((ContList.const _).append (ContList.const _)))
  exact hcf.tSameClass_of_isPreconnected h.rel hS
    (fun x hx => (h.admissible_chainLink (chainTo_context hp (hch x hx) hq)).1)
    (fun x hx => h.exists_tResolves_chainLink (chainTo_context hp (hch x hx) hq))
    (fun x hx => h.unique_chainLink (chainTo_context hp (hch x hx) hq)) ha hb

/-- A good tooth keeps the class when its apex slides to that of a standard tooth inside it. -/
theorem midRel_lineMap_apex {s t : ℝ} {D D' : R3} (hD : GoodTooth Q A B s t D)
    (hD' : GoodTooth Q A B s t D')
    (hmem : D' ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    h.MidRel s t [(D, t)] [(D', t)] := by
  have hline : Continuous fun τ : ℝ => (AffineMap.lineMap D D' τ : R3) :=
    AffineMap.lineMap_continuous
  have := h.midRel_of_family (s := s) (t := t)
    [((fun τ : ℝ => (AffineMap.lineMap D D' τ : R3)), fun _ => t)]
    (by simpa using ⟨hline, continuous_const⟩) isPreconnected_Icc
    (fun x hx => ⟨hD.lineMap_apex hD' hmem hx, rfl⟩) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simpa using this

/-- **All good teeth over a fine cell give one class.** -/
theorem midRel_fineCell {s t : ℝ} (hF : FineCell Q A B s t) {D D' : R3}
    (hD : GoodTooth Q A B s t D) (hD' : GoodTooth Q A B s t D') :
    h.MidRel s t [(D, t)] [(D', t)] := by
  obtain ⟨ℓ, hℓ, h1⟩ := hD.exists_standard h.increment_pos h.neg
  obtain ⟨ℓ', hℓ', h2⟩ := hD'.exists_standard h.increment_pos h.neg
  have h3 := hF.good (min ℓ ℓ') (max ℓ ℓ') (lt_min hℓ.1 hℓ'.1) min_le_max (max_lt hℓ.2 hℓ'.2)
  obtain ⟨η, ⟨g1, m1⟩, ⟨g2, m2⟩, hlev⟩ := (h1.and (h2.and h3)).exists
  have hcont : Continuous fun x : ℝ => apexAt η (AffineMap.lineMap A B x) := by
    unfold apexAt axisPt
    fun_prop
  have hmid : h.MidRel s t [(apexAt η (AffineMap.lineMap A B ℓ), t)]
      [(apexAt η (AffineMap.lineMap A B ℓ'), t)] := by
    have := h.midRel_of_family (s := s) (t := t)
      [((fun x => apexAt η (AffineMap.lineMap A B x)), fun _ => t)]
      (by simpa using ⟨hcont, continuous_const⟩) isPreconnected_Icc
      (fun x hx => ⟨hlev x hx, rfl⟩)
      (show ℓ ∈ Icc (min ℓ ℓ') (max ℓ ℓ') from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show ℓ' ∈ Icc (min ℓ ℓ') (max ℓ ℓ') from ⟨min_le_right _ _, le_max_right _ _⟩)
    simpa using this
  exact h.midRel_trans (m' := [(apexAt η (AffineMap.lineMap A B ℓ), t)]) ⟨g1, rfl⟩
    (h.midRel_lineMap_apex hD g1 m1)
    (h.midRel_trans (m' := [(apexAt η (AffineMap.lineMap A B ℓ'), t)]) ⟨g2, rfl⟩ hmid
      (h.midRel_symm (h.midRel_lineMap_apex hD' g2 m2)))

omit h in
/-- A fine cell carries a standard tooth of every level, with every small apex parameter. -/
theorem _root_.PolyLink.FineCell.exists_good {s t : ℝ} (hF : FineCell Q A B s t) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ioo s t) :
    ∃ η, 0 < η ∧ GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ)) := by
  obtain ⟨η, hη, hη0⟩ := ((hF.good ℓ ℓ hℓ.1 le_rfl hℓ.2).and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, hη ℓ ⟨le_rfl, le_rfl⟩⟩

/-- The end points of the cells of a chain are clear when the inner ones are. -/
theorem clear_lineMap_zero_one : Q.Clear (AffineMap.lineMap A B (0 : ℝ)) ∧
    Q.Clear (AffineMap.lineMap A B (1 : ℝ)) := by
  simpa using ⟨h.clear_left, h.clear_right⟩

end EdgeContext

end PolyLink
