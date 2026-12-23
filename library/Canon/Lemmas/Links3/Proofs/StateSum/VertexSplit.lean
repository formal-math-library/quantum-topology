/-
The splittings of a vertex of a complex of tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Start
import Canon.Lemmas.Links3.Proofs.StateSum.SplitGlued
import Canon.Lemmas.Topology.TetrahedralGluing.PositionRelation
import Canon.Published3.Triangulation.VertexSplit

/-!
# Splitting a vertex of a complex of tetrahedra

`SpineCalculus.TetComplex.splitData` splits a vertex `v` of a complex along the sides by which a set
`X` of tetrahedra looks out there, and moves the edge `eS` of the link to the new vertex.  If these
sides form one circle, then the official contraction of the new edge,
`Published3.IsEdgeContraction`, gives the complex back, and otherwise it is no such contraction.  If
two edges of the link are at `v`, one of them `eS` on a tetrahedron of `X`, the other one on a
tetrahedron outside, then the link is led over the new edge, and the contraction carries it to the
old one.

## Main definitions

* `Published3.Links.VertexSplits.linkedSplit`: the split complex as a gluing with a link.

## Main results

* `Published3.Links.VertexSplits.isIso_linkedSplit`: it is that of the split complex.
* `Published3.Links.VertexSplits.isEdgeContraction_iff`: when the new edge can be contracted.
* `Published3.Links.VertexSplits.vertex_eq_new_iff`: the corners at the new vertex.
* `Published3.Links.VertexSplits.link_linkedSplit`: the link after the split.
* `Published3.Links.VertexSplits.isEdgeContraction_pillow`: the split along one tetrahedron.
-/

open Equiv SpineCalculus SpineCalculus.TetComplex
open scoped Classical

noncomputable section

namespace Published3.Links.VertexSplits

open LinkedComplexes

section Renumber

variable {τ : Type} (L : LinkedGluing.Data τ) (π : τ → Perm (Fin 4))

/-- The gluing with the vertices of its tetrahedra renumbered. -/
def renumber : LinkedGluing.Data τ :=
  ⟨L.1.relabel (Equiv.refl τ) π, {e | ∃ t a b h, L.1.edge t a b h ∈ L.2 ∧
    (L.1.relabel (Equiv.refl τ) π).edge t (π t a) (π t b) ((π t).injective.ne h) = e}⟩

variable {L π} {t t' : τ} {a b a' b' : Fin 4}

/-- Renumbered pairs of corners are glued when they were before. -/
theorem endPair_renumber_iff :
    (renumber L π).1.endPair (t, π t a, π t b) = (renumber L π).1.endPair (t', π t' a', π t' b') ↔
      L.1.endPair (t, a, b) = L.1.endPair (t', a', b') :=
  (L.1.relabelEndPair (Equiv.refl τ) π).apply_eq_iff_eq (x := L.1.endPair (t, a, b))
    (y := L.1.endPair (t', a', b'))

/-- Renumbered edges are glued when they were before. -/
theorem edge_renumber_iff {h : a ≠ b} {h' : a' ≠ b'} :
    (renumber L π).1.edge t (π t a) (π t b) ((π t).injective.ne h) =
      (renumber L π).1.edge t' (π t' a') (π t' b') ((π t').injective.ne h') ↔
        L.1.edge t a b h = L.1.edge t' a' b' h' := by
  rw [edge_eq_iff, edge_eq_iff, endPair_renumber_iff, endPair_renumber_iff]

/-- Renumbered vertices are glued when they were before. -/
theorem vertex_renumber_iff :
    (renumber L π).1.vertex t (π t a) = (renumber L π).1.vertex t' (π t' a') ↔
      L.1.vertex t a = L.1.vertex t' a' :=
  ((renumber L π).1.vertex_eq_vertex_iff (t, π t a) (t', π t' a')).trans
    (endPair_renumber_iff.trans (L.1.vertex_eq_vertex_iff (t, a) (t', a')).symm)

/-- Renumbered edges are in the link when they were before. -/
theorem mem_link_renumber_iff (h : a ≠ b) :
    (renumber L π).1.edge t (π t a) (π t b) ((π t).injective.ne h) ∈ (renumber L π).2 ↔
      L.1.edge t a b h ∈ L.2 :=
  ⟨fun ⟨_, _, _, _, hl, he⟩ => edge_renumber_iff.1 he ▸ hl, fun hl => ⟨_, _, _, h, hl, rfl⟩⟩

/-- The sides glued after the renumbering. -/
theorem partner_renumber (t : τ) (a : Fin 4) : (renumber L π).1.partner (t, π t a) =
    ((L.1.partner (t, a)).1, π (L.1.partner (t, a)).1 (L.1.partner (t, a)).2) := by
  simp [renumber, TetrahedralGluing.relabel]

/-- The gluings after the renumbering. -/
theorem vertexMap_renumber (t : τ) (a : Fin 4) : (renumber L π).1.vertexMap (t, π t a) =
    π (L.1.partner (t, a)).1 * L.1.vertexMap (t, a) * (π t)⁻¹ := by
  simp [renumber, TetrahedralGluing.relabel]

/-- Renumbering gives an isomorphic gluing. -/
theorem isIso_renumber : L.IsIso (renumber L π) :=
  ⟨Equiv.refl τ, π, fun f => ⟨partner_renumber f.1 f.2, vertexMap_renumber f.1 f.2⟩,
    fun _ _ _ h => mem_link_renumber_iff h⟩

end Renumber

/-- The edges that the renumbered gluings of a complex make are its own. -/
theorem exists_edgeEquiv {N : TetComplex} (hN : IsGlued N) (π : N.Tet → Perm (Fin 4)) :
    ∃ f : (renumber (linked N) π).1.Edge ≃ N.Edge, ∀ t a b h,
      f ((renumber (linked N) π).1.edge t (π t a) (π t b) ((π t).injective.ne h)) =
        N.edge t a b := by
  have hs : ∀ e : (renumber (linked N) π).1.Edge, ∃ t a b h,
      (renumber (linked N) π).1.edge t (π t a) (π t b) ((π t).injective.ne h) = e := fun e => by
    obtain ⟨t, a, b, h, rfl⟩ := LinkedComplexes.exists_edge_eq e
    obtain ⟨a, rfl⟩ := (π t).surjective a
    obtain ⟨b, rfl⟩ := (π t).surjective b
    exact ⟨t, a, b, fun h' => h (congrArg _ h'), rfl⟩
  choose t a b h he using hs
  have hf : ∀ t' a' b' h', N.edge (t ((renumber (linked N) π).1.edge t' (π t' a') (π t' b')
      ((π t').injective.ne h'))) (a _) (b _) = N.edge t' a' b' := fun t' a' b' h' =>
    edge_eq_of_eq ((edge_renumber_iff (L := linked N) (h := h _) (h' := h')).1 (he _))
  refine ⟨Equiv.ofBijective (fun e => N.edge (t e) (a e) (b e)) ⟨fun e e' hee => ?_, fun e => ?_⟩,
    hf⟩
  · rw [← he e, ← he e']
    exact (edge_renumber_iff (L := linked N)).2 (hN.edge_eq _ _ _ (h e) _ _ _ (h e') hee)
  · obtain ⟨t', a', b', h', rfl⟩ := N.exists_edge_eq e
    exact ⟨_, hf t' a' b' h'⟩

/-- One edge of the link goes on from a vertex in the renumbered gluings of a complex when one does
in the complex. -/
theorem existsUnique_renumber_iff {N : TetComplex} (hN : IsGlued N) (π : N.Tet → Perm (Fin 4))
    (t t' : N.Tet) {a b : Fin 4} (h : a ≠ b) (c : Fin 4) :
    (∃! e, e ∈ (renumber (linked N) π).2 ∧
      e ≠ (renumber (linked N) π).1.edge t (π t a) (π t b) ((π t).injective.ne h) ∧
      ∃ s k l h, (renumber (linked N) π).1.edge s k l h = e ∧
        (renumber (linked N) π).1.vertex s k = (renumber (linked N) π).1.vertex t' (π t' c)) ↔
      ∃! e, e ∈ N.link ∧ e ≠ N.edge t a b ∧ N.vertex t' c ∈ N.ends e := by
  obtain ⟨f, hf⟩ := exists_edgeEquiv hN π
  refine f.existsUnique_congr fun {e} => and_congr ?_ (and_congr ?_ ⟨?_, fun he => ?_⟩)
  · obtain ⟨s, k, l, hkl, he⟩ := N.exists_edge_eq (f e)
    obtain rfl := f.injective ((hf s k l hkl).trans he)
    rw [hf _ _ _ hkl, mem_link_renumber_iff hkl, edge_mem_link_iff]
  · rw [← hf t a b h, f.injective.ne_iff]
  · rintro ⟨s, k, l, hkl, rfl, hv⟩
    obtain ⟨k, rfl⟩ := (π s).surjective k
    obtain ⟨l, rfl⟩ := (π s).surjective l
    have hkl : k ≠ l := fun h => hkl (congrArg _ h)
    rw [hf s k l hkl, N.ends_edge _ _ _ hkl, ← vertex_eq_of_eq (vertex_renumber_iff.1 hv)]
    exact Sym2.mem_mk_left _ _
  · obtain ⟨s, k, l, hkl, hs⟩ := N.exists_edge_eq (f e)
    obtain rfl := f.injective ((hf s k l hkl).trans hs)
    rw [hf _ _ _ hkl, N.ends_edge _ _ _ hkl, Sym2.mem_iff] at he
    rcases he with he | he
    · exact ⟨s, _, _, _, rfl, vertex_renumber_iff.2 (hN.vertex_eq _ _ _ _ he.symm)⟩
    · exact ⟨s, _, _, _, edge_comm _ _ _ _ _, vertex_renumber_iff.2 (hN.vertex_eq _ _ _ _ he.symm)⟩

variable {K : TetComplex} {v : K.Vertex} {X : Finset K.Tet} (hX : K.IsSplitSet v X) (eS : K.Edge)

/-- The numbers of the vertices of the tetrahedra after the split. In a new one the old vertex gets
the number `0` and the new vertex the number `1`. -/
def number : K.SplitTet v X → Perm (Fin 4)
  | .inl _ => 1
  | .inr p => swap 1 (swap 0 p.1.2.2 p.1.2.1) * swap 0 p.1.2.2

/-- The old vertex of a new tetrahedron gets the number `0`. -/
theorem number_old (p : K.CutSide v X) : number (.inr p) p.1.2.2 = 0 := by
  have h : (0 : Fin 4) ≠ swap 0 p.1.2.2 p.1.2.1 := fun h => p.2.2.2.1 (by
    rw [← swap_apply_left 0 p.1.2.2]
    exact (swap_apply_eq_iff.1 h.symm).symm)
  simp [number, swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 1 by decide) h]

/-- The new vertex of a new tetrahedron gets the number `1`. -/
theorem number_new (p : K.CutSide v X) : number (.inr p) p.1.2.1 = 1 := by
  simp [number]

/-- The glued tetrahedra after the split with their link. -/
def linkedSplit : LinkedGluing.Data (K.SplitTet v X) :=
  renumber (linked (split hX eS)) number

/-- Up to the numbers of the vertices it is the linked gluing of the split complex. -/
theorem isIso_linkedSplit : (linked (split hX eS)).IsIso (linkedSplit hX eS) :=
  isIso_renumber

variable {hX eS}

/-- The gluing of a pair of glued sides after the split, read backwards. -/
theorem mate_gluing_symm {x y : K.SplitTet v X × Fin 4} {ρ : Perm (Fin 4)}
    (h : (split hX eS).mate x = y) (hρ : (split hX eS).gluing x = ρ) :
    (split hX eS).mate y = x ∧ (split hX eS).gluing y = ρ⁻¹ := by
  subst h hρ
  exact ⟨(split hX eS).mate_mate x, eq_inv_of_mul_eq_one_left ((split hX eS).gluing_mate_mul x)⟩

/-- **The contraction of the new edge** gives the complex back. -/
theorem isEdgeContraction [Nonempty (K.CutSide v X)] (hK : IsGlued K)
    (hC : ∀ p q : K.CutSide v X, Relation.EqvGen Meets p q) :
    IsEdgeContraction (linkedSplit hX eS).1
      (LinkedComplexes.gluing K) := by
  have hp : ∀ T a, (linkedSplit hX eS).1.partner (T, number T a) =
      (((split hX eS).mate (T, a)).1,
        number ((split hX eS).mate (T, a)).1 ((split hX eS).mate (T, a)).2) :=
    partner_renumber (L := linked (split hX eS)) (π := number)
  have hm : ∀ T a, (linkedSplit hX eS).1.vertexMap (T, number T a) =
      number ((split hX eS).mate (T, a)).1 * (split hX eS).gluing (T, a) * (number T)⁻¹ :=
    vertexMap_renumber (L := linked (split hX eS)) (π := number)
  have h0 : ∀ s : K.CutSide v X, (number (.inr s))⁻¹ 0 = s.1.2.2 := fun s =>
    Perm.inv_eq_iff_eq.2 (number_old s).symm
  have h1 : ∀ s : K.CutSide v X, (number (.inr s))⁻¹ 1 = s.1.2.1 := fun s =>
    Perm.inv_eq_iff_eq.2 (number_new s).symm
  obtain ⟨s₀⟩ := ‹Nonempty (K.CutSide v X)›
  refine ⟨⟨s₀⟩, fun s a ha ha' => ?_, fun s s' => ?_, fun s => ?_, fun s a ha => ?_, fun f => ?_,
    _, fun t k s a ha h => hK.vertex_eq t k s₀.1.1 s₀.1.2.2 (.trans ?_ s₀.2.2.1.symm)⟩
  · obtain ⟨a, rfl⟩ := (number (.inr s)).surjective a
    obtain ⟨q, hq, hi, hj⟩ := mate_around (hX := hX) (eS := eS) s
      (fun h => ha ((congrArg _ h).trans (number_old s)))
      (fun h => ha' ((congrArg _ h).trans (number_new s)))
    rw [hp, hm, hq]
    refine ⟨rfl, ?_, ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, h0, hi, number_old]
    · rw [Perm.mul_apply, Perm.mul_apply, h1, hj, number_new]
  · have := edge_renumber_iff (L := linked (split hX eS)) (π := number).2 (edge_inr_eq hC s s')
    simp only [number_old, number_new] at this
    exact this
  · rw [← number_old s, ← number_new s]
    intro h
    have h' : splitVertex (.inr s) s.1.2.2 = splitVertex (.inr s) s.1.2.1 :=
      vertex_eq_of_eq (vertex_renumber_iff.1 h)
    exact s.2.2.2.1 ((splitVertex_injective (.inr s)) h')
  · rcases ha with rfl | rfl
    · rw [← number_old s, hp, mate_inner]
      rfl
    · rw [← number_new s, hp, mate_outer]
      rfl
  · obtain ⟨t, a⟩ := f
    have hs : ∀ s : K.CutSide v X, (number (.inr s))⁻¹ * swap 0 1 * number (.inr s) =
        swap s.1.2.2 s.1.2.1 := fun s => by
      rw [← number_old s, ← number_new s, mul_assoc, ← mul_swap_eq_swap_mul, inv_mul_cancel_left]
    have ho : ∀ s, (linkedSplit hX eS).1.partner (.inr s, 1) =
          (.inl (K.mate (s.1.1, s.1.2.1)).1, (K.mate (s.1.1, s.1.2.1)).2) ∧
        (linkedSplit hX eS).1.vertexMap (.inr s, 1) =
          K.gluing (s.1.1, s.1.2.1) * (number (.inr s))⁻¹ := fun s => by
      rw [← number_new s, hp, hm, mate_outer, gluing_outer]
      exact ⟨rfl, rfl⟩
    have hi : ∀ s, (linkedSplit hX eS).1.partner (.inr s, 0) = (.inl s.1.1, s.1.2.1) ∧
        (linkedSplit hX eS).1.vertexMap (.inr s, 0) =
          swap s.1.2.2 s.1.2.1 * (number (.inr s))⁻¹ := fun s => by
      rw [← number_old s, hp, hm, mate_inner, gluing_inner]
      exact ⟨rfl, rfl⟩
    by_cases hc : ∃ p : K.CutSide v X, (p.1.1, p.1.2.1) = (t, a)
    · obtain ⟨p, hpt⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpt
      have h2 := (linkedSplit hX eS).1.partner_partner (.inr p, 0)
      have h3 := (linkedSplit hX eS).1.vertexMap_partner (.inr p, 0)
      rw [(hi p).1] at h2 h3
      refine .inr ⟨p, 0, .inl rfl, h2, (ho p).1, ?_⟩
      rw [h3, swap_apply_left, (ho p).2, (hi p).2, mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
        ← mul_assoc (swap 0 1), ← mul_assoc (number _)⁻¹, ← mul_assoc (number _)⁻¹, hs, swap_inv,
        swap_mul_self, mul_one]
      rfl
    by_cases hc' : ∃ p : K.CutSide v X, K.mate (p.1.1, p.1.2.1) = (t, a)
    · obtain ⟨p, hpt⟩ := hc'
      have h2 := (linkedSplit hX eS).1.partner_partner (.inr p, 1)
      have h3 := (linkedSplit hX eS).1.vertexMap_partner (.inr p, 1)
      have h4 := K.mate_mate (p.1.1, p.1.2.1)
      have h5 := eq_inv_of_mul_eq_one_left (K.gluing_mate_mul (p.1.1, p.1.2.1))
      rw [(ho p).1, hpt] at h2 h3
      rw [hpt] at h4 h5
      refine .inr ⟨p, 1, .inr rfl, h2, ?_, ?_⟩
      · rw [swap_apply_right, (hi p).1]
        exact congrArg (fun x : K.Tet × Fin 4 => ((.inl x.1, x.2) : K.SplitTet v X × Fin 4)) h4.symm
      · rw [h3, swap_apply_right, (ho p).2, (hi p).2, mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
          ← mul_assoc (swap 0 1), ← mul_assoc (number _)⁻¹, ← mul_assoc (number _)⁻¹, hs,
          ← mul_assoc, swap_mul_self, one_mul]
        exact h5.symm
    · obtain ⟨h2, h3⟩ := mate_old (hX := hX) (eS := eS) fun p =>
        ⟨fun h => hc ⟨p, h⟩, fun h => hc' ⟨p, h⟩⟩
      refine .inl ⟨(hp (.inl t) a).trans ?_, (hm (.inl t) a).trans ?_⟩
      · rw [h2]
        rfl
      · rw [h2, h3]
        rfl
  · obtain ⟨b, hb, rfl⟩ : ∃ b, (splitVertex (.inr s) b).getD v = v ∧ number (.inr s) b = a := by
      rcases ha with rfl | rfl
      · exact ⟨_, by rw [splitVertex_inr_eq_some.2 rfl]; rfl, number_old s⟩
      · exact ⟨_, by rw [splitVertex_inr_eq_none.2 rfl]; rfl, number_new s⟩
    refine (getD_splitVertex (v := v) (X := X) t k).symm.trans (.trans ?_ hb)
    exact congrArg (·.getD v) (vertex_eq_of_eq
      ((vertex_renumber_iff (L := linked (split hX eS)) (π := number) (t := .inl t) (a := k)).1 h))

/-- New tetrahedra around one edge stand over sides on one circle. -/
theorem eqvGen_of_edge_eq {p q : K.CutSide v X}
    (h : (splitGluing hX eS).edge (.inr p) p.1.2.2 p.1.2.1 p.2.2.2.1 =
      (splitGluing hX eS).edge (.inr q) q.1.2.2 q.1.2.1 q.2.2.2.1) : Relation.EqvGen Meets p q := by
  have key := eq_of_edge_eq (F := fun (T : K.SplitTet v X) a b => if splitEdge T a b = .inr () then
    T.elim (fun _ => none) (fun p => some (Quot.mk Meets p)) else none)
    (fun T a b => by rw [splitEdge_symm]) (fun T a b c hab ha hb => ?_) h
  · rw [if_pos (splitEdge_inr p), if_pos (splitEdge_inr q)] at key
    exact Quot.eqvGen_exact (Option.some_injective _ key)
  · have he : splitEdge ((split hX eS).mate (T, c)).1 ((split hX eS).gluing (T, c) a)
        ((split hX eS).gluing (T, c) b) = splitEdge T a b :=
      (splitEdge_eq_iff (((split hX eS).gluing (T, c)).injective.ne hab) hab).1
        (((split hX eS).vertex_gluing (T, c) b hb).2 a ha hab)
    change (if splitEdge ((split hX eS).mate (T, c)).1 ((split hX eS).gluing (T, c) a)
        ((split hX eS).gluing (T, c) b) = _ then _ else _) = _
    rw [he]
    split_ifs with h1
    swap
    · rfl
    rcases T with t | p
    · exact absurd h1 Sum.inl_ne_inr
    have hc : c ≠ p.1.2.1 ∧ c ≠ p.1.2.2 := by
      simp only [splitEdge] at h1
      split_ifs at h1 with h2 h3 h2 h3
      · exact ⟨h2 ▸ ha.symm, h3 ▸ hb.symm⟩
      · exact ⟨h2 ▸ hb.symm, h3 ▸ ha.symm⟩
    have hcell := splitCell_mate (hX := hX) (eS := eS) (.inr p, c)
    obtain ⟨q, hq, -⟩ := mate_around (hX := hX) (eS := eS) p hc.2 hc.1
    rcases hm : (split hX eS).mate (.inr p, c) with ⟨T, d⟩
    rw [hm] at hq hcell
    obtain rfl : T = .inr q := hq
    rw [show (splitGluing hX eS).partner (.inr p, c) = (.inr q, d) from hm]
    refine congrArg some (Quot.sound ?_)
    simp only [splitCell, hc.1, hc.2, if_false] at hcell
    split_ifs at hcell with h2 h3
    have key : ∀ a j i : Fin 4, a ≠ j → a ≠ i → i ≠ j →
        2 - a - j - i ≠ j ∧ 2 - a - j - i ≠ i := by decide
    obtain ⟨h4, h5⟩ := key _ _ _ h2 h3 q.2.2.2.1
    obtain ⟨h6, h7⟩ := key _ _ _ hc.1 hc.2 p.2.2.2.1
    exact ⟨_, _, h4, h5, h6, h7, Sum.inr_injective hcell⟩

variable (K) in
/-- The tetrahedron `t` lies at the edge `e`. -/
def IsAt (t : K.Tet) (e : K.Edge) : Prop :=
  ∃ a b, a ≠ b ∧ K.edge t a b = e

/-- The name of an edge of an old tetrahedron after the split. -/
theorem splitEdge_inl (t : K.Tet) (a b : Fin 4) (h : a ≠ b) :
    splitEdge (.inl t : K.SplitTet v X) a b =
      .inl (K.edge t a b, decide (t ∈ X ∧ v ∈ K.ends (K.edge t a b))) := by
  simp only [splitEdge, K.ends_edge t a b h, Sym2.mem_iff, eq_comm (a := v)]

/-- The edges of the link after the split. -/
theorem mem_link_linkedSplit_iff (t : K.Tet) (a b : Fin 4) (h : a ≠ b) :
    (linkedSplit hX eS).1.edge (.inl t) a b h ∈ (linkedSplit hX eS).2 ↔
      K.edge t a b ∈ K.link ∧ K.edge t a b ≠ eS ∧ ¬(t ∈ X ∧ v ∈ K.ends (K.edge t a b)) ∨
        K.edge t a b = eS ∧ t ∈ X ∧ v ∈ K.ends (K.edge t a b) := by
  have h1 : (linkedSplit hX eS).1.edge (.inl t) a b h ∈ (linkedSplit hX eS).2 ↔
      splitEdge (.inl t : K.SplitTet v X) a b ∈ K.splitLink eS := by
    refine (mem_link_renumber_iff (L := linked (split hX eS)) (π := number) h).trans ?_
    rw [edge_mem_link_iff]
    simp [split, splitData, h]
  rw [h1, splitEdge_inl t a b h]
  by_cases hm : t ∈ X ∧ v ∈ K.ends (K.edge t a b) <;> simp [splitLink, hm]

include hX in
/-- The copies of an edge at the vertex after the split. -/
theorem exists_splitEdge_eq_iff {e : K.Edge} {m : Bool} (hv : v ∈ K.ends e) :
    (∃ (T : K.SplitTet v X) (a b : Fin 4), a ≠ b ∧ splitEdge T a b = .inl (e, m)) ↔
      ∃ t, (t ∈ X ↔ m = true) ∧ IsAt K t e := by
  constructor
  · rintro ⟨T, a, b, h, he⟩
    rcases exists_edge_inl (hX := hX) (eS := e) T a b h with ⟨t, x, y, hxy, hx⟩ | ⟨p, hp⟩
    · have hx := ((splitEdge_eq_iff hxy h).1 (edge_eq_of_eq hx)).trans he
      rw [splitEdge_inl _ _ _ hxy, Sum.inl.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨t, by simp [hv], x, y, hxy, rfl⟩
    · have hp := ((splitEdge_eq_iff p.2.2.2.1 h).1 (edge_eq_of_eq hp)).trans he
      rw [splitEdge_inr] at hp
      exact absurd hp Sum.inr_ne_inl
  · rintro ⟨t, ht, a, b, h, rfl⟩
    exact ⟨.inl t, a, b, h, by simp [splitEdge_inl _ _ _ h, hv, ht]⟩

/-- One edge of the link goes on from an end of the new edge when there is one in the old complex to
go on there. -/
theorem existsUnique_split_iff (s : K.CutSide v X) (m : Bool) :
    (∃! x, x ∈ (split hX eS).link ∧ x ≠ (split hX eS).edge (.inr s) s.1.2.2 s.1.2.1 ∧
      (if m then none else some v) ∈ (split hX eS).ends x) ↔
      ∃! e, (if m then e = eS else e ∈ K.link ∧ e ≠ eS) ∧ v ∈ K.ends e ∧
        ∃ t, (t ∈ X ↔ m = true) ∧ IsAt K t e := by
  have key : ∀ x : (split hX eS).Edge, (x ∈ (split hX eS).link ∧
      x ≠ (split hX eS).edge (.inr s) s.1.2.2 s.1.2.1 ∧
      (if m then none else some v) ∈ (split hX eS).ends x) ↔
        ∃ e, x.1 = .inl (e, m) ∧ (if m then e = eS else e ∈ K.link ∧ e ≠ eS) ∧ v ∈ K.ends e := by
    have hn : ((split hX eS).edge (.inr s) s.1.2.2 s.1.2.1).1 = .inr () := by
      simp [s.2.2.2.1, splitEdge_inr]
    intro x
    rw [Ne, Subtype.ext_iff, hn]
    change x.1 ∈ K.splitLink eS ∧ _ ∧ _ ∈ K.splitEnds v x.1 ↔ _
    obtain ⟨⟨e, m'⟩ | u, hx⟩ := x
    · cases m <;> cases m' <;> simp [splitLink, splitEnds, Sym2.mem_map]
    · simp
  simp only [key]
  constructor
  · rintro ⟨x, ⟨e, hx, he, hv⟩, hu⟩
    refine ⟨e, ⟨he, hv, (exists_splitEdge_eq_iff (hX := hX) hv).1 (hx ▸ x.2)⟩,
      fun e' ⟨he', hv', ht⟩ => ?_⟩
    have h := congrArg Subtype.val
      (hu ⟨.inl (e', m), (exists_splitEdge_eq_iff (hX := hX) hv').2 ht⟩ ⟨e', rfl, he', hv'⟩)
    exact (Prod.mk.inj (Sum.inl_injective (h.trans hx))).1
  · rintro ⟨e, ⟨he, hv, ht⟩, hu⟩
    refine ⟨⟨.inl (e, m), (exists_splitEdge_eq_iff (hX := hX) hv).2 ht⟩, ⟨e, rfl, he, hv⟩,
      fun x ⟨e', hx, he', hv'⟩ => Subtype.ext ?_⟩
    rw [hx, hu e' ⟨he', hv', (exists_splitEdge_eq_iff (hX := hX) hv').1 (hx ▸ x.2)⟩]

/-- The same for the linked gluing of the split complex. -/
theorem existsUnique_linkedSplit_iff (hG : IsGlued (split hX eS)) (s : K.CutSide v X) (m : Bool) :
    (∃! e, e ∈ (linkedSplit hX eS).2 ∧ e ≠ (linkedSplit hX eS).1.edge (.inr s) 0 1 ∧
      ∃ t k l h, (linkedSplit hX eS).1.edge t k l h = e ∧
        (linkedSplit hX eS).1.vertex t k =
          (linkedSplit hX eS).1.vertex (.inr s) (if m then 1 else 0)) ↔
      ∃! e, (if m then e = eS else e ∈ K.link ∧ e ≠ eS) ∧ v ∈ K.ends e ∧
        ∃ t, (t ∈ X ↔ m = true) ∧ IsAt K t e := by
  have h := existsUnique_renumber_iff hG number (.inr s) (.inr s) s.2.2.2.1
    (if m then s.1.2.1 else s.1.2.2)
  have hv : (split hX eS).vertex (.inr s) (if m then s.1.2.1 else s.1.2.2) =
      if m then none else some v := by
    cases m
    exacts [splitVertex_inr_eq_some.2 rfl, splitVertex_inr_eq_none.2 rfl]
  have hn : number (.inr s) (if m then s.1.2.1 else s.1.2.2) = if m then 1 else 0 := by
    cases m
    exacts [number_old s, number_new s]
  rw [hv, hn, existsUnique_split_iff] at h
  simp only [number_old, number_new] at h
  exact h

/-- The new edge is in the link after the split. -/
theorem new_mem_link_linkedSplit (s : K.CutSide v X) :
    (linkedSplit hX eS).1.edge (.inr s) 0 1 ∈ (linkedSplit hX eS).2 := by
  have hs : (split hX eS).edge (.inr s) s.1.2.2 s.1.2.1 ∈ (split hX eS).link := by
    change ((split hX eS).edge (.inr s) s.1.2.2 s.1.2.1).1 ∈ K.splitLink eS
    simp [s.2.2.2.1, splitEdge_inr, splitLink]
  have := (mem_link_renumber_iff (L := linked (split hX eS)) (π := number) s.2.2.2.1).2
    ((edge_mem_link_iff _ (.inr s : K.SplitTet v X) _ _ _).2 hs)
  simp only [number_old, number_new] at this
  exact this

/-- **The new edge of the split complex** can be contracted to give the complex back just when the
sides by which the set looks out form one circle. -/
theorem isEdgeContraction_iff (hK : IsGlued K) :
    IsEdgeContraction (linkedSplit hX eS).1 (LinkedComplexes.gluing K) ↔
      Nonempty (K.CutSide v X) ∧ ∀ p q : K.CutSide v X, Relation.EqvGen Meets p q := by
  refine ⟨fun h => ⟨h.nonempty, fun p q => ?_⟩, fun ⟨_, hC⟩ => isEdgeContraction hK hC⟩
  have := h.edge_eq p q
  refine eqvGen_of_edge_eq (hX := hX) (eS := eS)
    ((edge_renumber_iff (L := linked (split hX eS)) (π := number)).1 ?_)
  simp only [number_old, number_new]
  exact this

variable (hK : IsGlued K) (hC : ∀ p q : K.CutSide v X, Relation.EqvGen Meets p q)

include hK hC

/-- **The corners at the new vertex** are those of the tetrahedra of `X` at `v`. -/
theorem vertex_eq_new_iff (t : K.Tet) (a : Fin 4) (s : K.CutSide v X) :
    (linkedSplit hX eS).1.vertex (.inl t) a = (linkedSplit hX eS).1.vertex (.inr s) 1 ↔
      t ∈ X ∧ K.vertex t a = v := by
  have hG := isGlued_split (hX := hX) (eS := eS) hC hK
  rw [← number_new s]
  refine Iff.trans (vertex_renumber_iff (L := linked (split hX eS)) (π := number)
    (t := .inl t) (a := a)) ?_
  refine Iff.trans ⟨vertex_eq_of_eq, hG.vertex_eq (.inl t) a (.inr s) s.1.2.1⟩ ?_
  change splitVertex (.inl t) a = splitVertex (.inr s) s.1.2.1 ↔ _
  rw [splitVertex_inr_eq_none.2 rfl, splitVertex_inl_eq_none]

/-- **The link after the split.** Let two edges of the link be at the vertex, the chosen one on a
tetrahedron of the set and the other on a tetrahedron outside. Then the new link goes over the new
edge and on along one other edge at each of its ends, and the contraction of the new edge carries it
to the old link, one edge to one edge apart from the new one. -/
theorem link_linkedSplit {eN : K.Edge} (hNe : eN ≠ eS)
    (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN) (hS : ∃ t ∈ X, IsAt K t eS)
    (hN : ∃ t, t ∉ X ∧ IsAt K t eN) :
    (∀ s, (linkedSplit hX eS).1.edge (.inr s) 0 1 ∈ (linkedSplit hX eS).2 ∧ ∀ a, a = 0 ∨ a = 1 →
      ∃! e, e ∈ (linkedSplit hX eS).2 ∧ e ≠ (linkedSplit hX eS).1.edge (.inr s) 0 1 ∧
        ∃ t k l h, (linkedSplit hX eS).1.edge t k l h = e ∧
          (linkedSplit hX eS).1.vertex t k = (linkedSplit hX eS).1.vertex (.inr s) a) ∧
    (∀ t k l h, (linked K).1.edge t k l h ∈ (linked K).2 ↔
      ∃ t' k' l' h', (linked K).1.edge t' k' l' h' = (linked K).1.edge t k l h ∧
        (linkedSplit hX eS).1.edge (.inl t') k' l' h' ∈ (linkedSplit hX eS).2) ∧
    ∀ t k l h t' k' l' h', (linked K).1.edge t k l h = (linked K).1.edge t' k' l' h' →
      (linkedSplit hX eS).1.edge (.inl t) k l h ∈ (linkedSplit hX eS).2 →
      (linkedSplit hX eS).1.edge (.inl t') k' l' h' ∈ (linkedSplit hX eS).2 →
      (linkedSplit hX eS).1.edge (.inl t) k l h =
        (linkedSplit hX eS).1.edge (.inl t') k' l' h' := by
  obtain ⟨t₀, ht₀, hN⟩ := hN
  have hG := isGlued_split (hX := hX) (eS := eS) hC hK
  obtain ⟨hl, hv⟩ := (hlink eS).2 (.inl rfl)
  refine ⟨fun s => ⟨new_mem_link_linkedSplit s, fun a ha => ?_⟩, fun t k l h => ?_,
    fun t k l h t' k' l' h' e hl hl' => ?_⟩
  · rcases ha with rfl | rfl
    · exact (existsUnique_linkedSplit_iff hG s false).2 ⟨eN,
        ⟨⟨((hlink eN).2 (.inr rfl)).1, hNe⟩, ((hlink eN).2 (.inr rfl)).2, t₀,
          iff_of_false ht₀ Bool.false_ne_true, hN⟩,
        fun e he => ((hlink e).1 ⟨he.1.1, he.2.1⟩).resolve_left he.1.2⟩
    · obtain ⟨t, ht, htS⟩ := hS
      exact (existsUnique_linkedSplit_iff hG s true).2
        ⟨eS, ⟨rfl, hv, t, iff_of_true ht rfl, htS⟩, fun e he => he.1⟩
  · rw [edge_mem_link_iff]
    constructor
    · intro he
      by_cases heS : K.edge t k l = eS
      · obtain ⟨t', ht', k', l', h', he'⟩ := hS
        exact ⟨t', k', l', h', hK.edge_eq _ _ _ _ _ _ _ _ (he'.trans heS.symm),
          (mem_link_linkedSplit_iff ..).2 (.inr ⟨he', ht', he'.symm ▸ hv⟩)⟩
      by_cases hev : v ∈ K.ends (K.edge t k l)
      · obtain ⟨k', l', h', he'⟩ := hN
        replace he' := he'.trans (((hlink _).1 ⟨he, hev⟩).resolve_left heS).symm
        exact ⟨t₀, k', l', h', hK.edge_eq _ _ _ _ _ _ _ _ he',
          (mem_link_linkedSplit_iff ..).2 (.inl ⟨he' ▸ he, he' ▸ heS, fun h => ht₀ h.1⟩)⟩
      · exact ⟨t, k, l, h, rfl,
          (mem_link_linkedSplit_iff ..).2 (.inl ⟨he, heS, fun h => hev h.2⟩)⟩
    · rintro ⟨t', k', l', h', he, hl'⟩
      have he := edge_eq_of_eq he
      rcases (mem_link_linkedSplit_iff ..).1 hl' with h' | h'
      · exact he ▸ h'.1
      · exact he ▸ h'.1 ▸ hl
  · have he := edge_eq_of_eq e
    refine (edge_renumber_iff (L := linked (split hX eS)) (π := number) (t := .inl t)
      (t' := .inl t') (h := h) (h' := h')).2
        (hG.edge_eq _ _ _ _ _ _ _ _ ((splitEdge_eq_iff h h').2 ?_))
    have hm : ∀ {t k l h}, (linkedSplit hX eS).1.edge (.inl t) k l h ∈ (linkedSplit hX eS).2 →
        (t ∈ X ∧ v ∈ K.ends (K.edge t k l) ↔ K.edge t k l = eS) := fun hl => by
      rcases (mem_link_linkedSplit_iff ..).1 hl with h | h
      exacts [iff_of_false h.2.2 h.2.1, iff_of_true h.2 h.1]
    rw [splitEdge_inl _ _ _ h, splitEdge_inl _ _ _ h', Sum.inl.injEq, Prod.mk.injEq,
      decide_eq_decide, hm hl, hm hl', he]
    exact ⟨rfl, Iff.rfl⟩

omit hC

/-- **The split of one tetrahedron** from a vertex at the place of a bubble: the contraction of the
new edge gives the complex back. -/
theorem isEdgeContraction_pillow (P : K.Pillow) (hX : K.IsSplitSet P.centre {P.base}) :
    IsEdgeContraction (linkedSplit hX P.linkEdge).1 (LinkedComplexes.gluing K) := by
  refine (isEdgeContraction_iff hK).2 ⟨⟨P.cut 1 (by decide)⟩, fun p q => ?_⟩
  obtain ⟨x, hx, rfl⟩ := P.exists_cut p
  obtain ⟨y, hy, rfl⟩ := P.exists_cut q
  obtain ⟨r, hr, hrx, hry⟩ :=
    (by decide : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → ∃ r, r ≠ 0 ∧ r ≠ x ∧ r ≠ y) x y hx hy
  exact .rel _ _ ⟨P.σ r, P.σ r, P.σ.injective.ne hrx, P.σ.injective.ne hr, P.σ.injective.ne hry,
    P.σ.injective.ne hr, rfl⟩

end Published3.Links.VertexSplits
