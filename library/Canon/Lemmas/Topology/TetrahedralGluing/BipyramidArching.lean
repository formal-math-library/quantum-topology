/-
Arches and 2–3 moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.PatchFamily
import Canon.Lemmas.Topology.TetrahedralGluing.Substitution

/-!
# Arches pass 2–3 moves

Arching a position before a 2–3 move and arching the carried position after it give gluings
equivalent by moves.  By the symmetry of the bipyramid two checked cases are enough.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}

/-- Arching a gluing is arching any relabelling of it. -/
theorem IsArching.relabel {x : σ × Fin 4 × Fin 4} (h : K.IsArching x L) {ρ : Type} (e : σ ≃ ρ)
    (π : σ → Perm (Fin 4)) : (K.relabel e π).IsArching (pairMap e π x) L := by
  refine IsArching.of_relabel (e := e.symm) (π := fun s => (π (e.symm s))⁻¹) ?_
  have hK : (K.relabel e π).relabel e.symm (fun s => (π (e.symm s))⁻¹) = K := by
    rw [relabel_relabel]
    exact Patch.gluing_ext (fun f => by simp [TetrahedralGluing.relabel])
      fun f => by simp [TetrahedralGluing.relabel]
  have hx : pairMap e.symm (fun s => (π (e.symm s))⁻¹) (pairMap e π x) = x := by simp [pairMap]
  rwa [hK, hx]

namespace Patch

/-- A permutation of three labels with the fourth fixed. -/
def extendLast (h : Perm (Fin 3)) : Perm (Fin 4) where
  toFun a := Fin.lastCases 3 (fun k => (h k).castSucc) a
  invFun a := Fin.lastCases 3 (fun k => (h.symm k).castSucc) a
  left_inv a := by
    revert h a
    decide +kernel
  right_inv a := by
    revert h a
    decide +kernel

/-- The bijection of the ports in a symmetry of the bipyramid. -/
def bipyramidPorts (q : Perm (Fin 2)) (h : Perm (Fin 3)) : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 :=
  q.prodCongr h

/-- The frames of the ports in a symmetry of the bipyramid. -/
def bipyramidFrame (h : Perm (Fin 3)) (b : Fin 2 × Fin 3) : Perm (Fin 4) :=
  swap (h b.2).castSucc 3 * extendLast h * swap b.2.castSucc 3

/-- The relabelling of the three tetrahedra in a symmetry of the bipyramid. -/
def bipyramidTurn (q : Perm (Fin 2)) (h : Perm (Fin 3)) (k : Fin 3) : Perm (Fin 4) :=
  if q 0 = 0 then extendLast h else extendLast h * swap k.castSucc 3

/-- The frames keep the labels of the ports. -/
theorem bipyramidFrame_three (h : Perm (Fin 3)) (b : Fin 2 × Fin 3) :
    bipyramidFrame h b 3 = 3 := by
  revert h b
  decide +kernel

/-- A symmetry of the bipyramid carries both sides of a 2–3 move to themselves. -/
theorem isCarriedTo_bipyramid (q : Perm (Fin 2)) (h : Perm (Fin 3)) :
    twoBipyramid.IsCarriedTo twoBipyramid q (fun _ => extendLast h) (bipyramidPorts q h)
        (bipyramidFrame h) ∧
      threeBipyramid.IsCarriedTo threeBipyramid h (bipyramidTurn q h) (bipyramidPorts q h)
        (bipyramidFrame h) := by
  revert q h
  decide +kernel

/-- Every edge of the bipyramid is one of two up to symmetry, together with the edge that it
becomes. -/
theorem exists_symmetry (x : Fin 2 × Fin 4 × Fin 4) (hx : ¬IsVertexPair x) :
    ∃ (q : Perm (Fin 2)) (h : Perm (Fin 3)),
      let k := bipyramidReplacement.fwd x
      let y : Fin 2 × Fin 4 × Fin 4 := (q x.1, extendLast h x.2.1, extendLast h x.2.2)
      let z : Fin 3 × Fin 4 × Fin 4 :=
        (h k.1, bipyramidTurn q h k.1 k.2.1, bipyramidTurn q h k.1 k.2.2)
      y = (0, 0, 1) ∧ z = (2, 0, 1) ∨ y = (0, 1, 0) ∧ z = (2, 1, 0) ∨
        y = (0, 0, 3) ∧ z = (2, 0, 3) ∨ y = (0, 3, 0) ∧ z = (2, 3, 0) := by
  revert x
  decide +kernel

/-- The numbering of the tetrahedra with an arched one among two. -/
def twoArchEquiv : {a : Fin 2 // a ≠ 0} ⊕ Fin 3 ≃ Fin 4 where
  toFun := Sum.elim (fun _ => 3) Fin.castSucc
  invFun k := if h : k.val < 3 then .inr ⟨k, h⟩ else .inl ⟨1, by decide⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The numbering of the tetrahedra with an arched one among three. -/
def threeArchEquiv : {a : Fin 3 // a ≠ 2} ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim (fun a => a.1.castLE (by decide)) fun k => ⟨k + 2, by omega⟩
  invFun k := if h : 2 ≤ k.val then .inr ⟨k - 2, by omega⟩
    else .inl ⟨⟨k, by omega⟩, fun e => h (congrArg Fin.val e).ge⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Tables certifying that an arch at `(0, i, j)` passes a 2–3 move. -/
theorem moveEquivalent_of_archTables {τ σ σ' : Type} {i j : Fin 4} {ρ : Perm (Fin 4)}
    {T U I : List ℕ} {s : List MoveCode} (hρ : ρ i = 0 ∧ ρ j = 1)
    (hT : IsTable 4 6 T) (hU : IsTable 5 6 U) (h : IsPath 6 4 T s 5 U I)
    (hP : (twoBipyramid.mapPorts finProdFinEquiv).IsArchedAt (ofTable 4 6 T hT) 0 ρ twoArchEquiv)
    (hQ : (threeBipyramid.mapPorts finProdFinEquiv).IsArchedAt (ofTable 5 6 U hU) 2 ρ
      threeArchEquiv)
    {C : Context τ (Fin 2 × Fin 3)} {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (twoBipyramid.assemble C).IsArching (.inr 0, i, j) L)
    (hL' : (threeBipyramid.assemble C).IsArching (.inr 2, i, j) L') : L.MoveEquivalent L' := by
  have a := hP.isArching (C.mapPorts finProdFinEquiv) hρ.1 hρ.2
  have b := hQ.isArching (C.mapPorts finProdFinEquiv) hρ.1 hρ.2
  rw [assemble_mapPorts] at a b
  exact ((hL.moveEquivalent a).trans (h.moveEquivalent hT hU _ _)).trans (b.moveEquivalent hL')

/-- Arching at a position of the bipyramid passes the 2–3 move. -/
theorem moveEquivalent_arching_bipyramid {τ σ σ' : Type} (C : Context τ (Fin 2 × Fin 3))
    {x : Fin 2 × Fin 4 × Fin 4} (hx : ¬IsVertexPair x)
    {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (twoBipyramid.assemble C).IsArching (.inr x.1, x.2) L)
    (hL' : (threeBipyramid.assemble C).IsArching
      (.inr (bipyramidReplacement.fwd x).1, (bipyramidReplacement.fwd x).2) L') :
    L.MoveEquivalent L' := by
  have common : ∀ {σ σ' : Type} (C : Context τ (Fin 2 × Fin 3)) {L : TetrahedralGluing σ}
      {L' : TetrahedralGluing σ'}, (twoBipyramid.assemble C).IsArching (.inr 0, 0, 1) L →
      (threeBipyramid.assemble C).IsArching (.inr 2, 0, 1) L' → L.MoveEquivalent L' := by
    intro σ σ' C L L' hL hL'
    exact moveEquivalent_of_archTables (ρ := 1) ⟨rfl, rfl⟩ (by decide +kernel) (by decide +kernel)
      bipyramid_commonEdge_isPath (by decide +kernel) (by decide +kernel) hL hL'
  have lateral : ∀ {σ σ' : Type} (C : Context τ (Fin 2 × Fin 3)) {L : TetrahedralGluing σ}
      {L' : TetrahedralGluing σ'}, (twoBipyramid.assemble C).IsArching (.inr 0, 0, 3) L →
      (threeBipyramid.assemble C).IsArching (.inr 2, 0, 3) L' → L.MoveEquivalent L' := by
    intro σ σ' C L L' hL hL'
    exact moveEquivalent_of_archTables (ρ := swap 1 2 * swap 2 3) (by decide) (by decide +kernel)
      (by decide +kernel) bipyramid_apexEdge_isPath (by decide +kernel) (by decide +kernel) hL hL'
  obtain ⟨q, h, hq⟩ := exists_symmetry x hx
  obtain ⟨c2, c3⟩ := isCarriedTo_bipyramid q h
  have hL₁ := hL.relabel ((Equiv.refl τ).sumCongr q)
    (Sum.elim (fun _ => 1) fun _ => extendLast h)
  have hL₁' := hL'.relabel ((Equiv.refl τ).sumCongr h)
    (Sum.elim (fun _ => 1) (bipyramidTurn q h))
  rw [c2.relabel_assemble (bipyramidFrame_three h)] at hL₁
  rw [c3.relabel_assemble (bipyramidFrame_three h)] at hL₁'
  simp only [pairMap, sumCongr_apply, Sum.map_inr, Sum.elim_inr] at hL₁ hL₁'
  rcases hq with ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩ <;>
    simp only [Prod.mk.injEq] at hy hz <;>
    simp only [hy, hz] at hL₁ hL₁'
  exacts [common _ hL₁ hL₁', common _ hL₁.swap hL₁'.swap, lateral _ hL₁ hL₁',
    lateral _ hL₁.swap hL₁'.swap]

end Patch

/-- Arching a position and arching the position carried by a 2–3 move give equivalent gluings. -/
theorem moveEquivalent_arching_carry {τ σ σ' : Type} (C : Context τ (Fin 2 × Fin 3))
    {x : (τ ⊕ Fin 2) × Fin 4 × Fin 4} (hx : ¬IsVertexPair x)
    {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (Patch.twoBipyramid.assemble C).IsArching x L)
    (hL' : (Patch.threeBipyramid.assemble C).IsArching (Patch.bipyramidReplacement.carry x) L') :
    L.MoveEquivalent L' := by
  classical
  obtain ⟨t | s, p⟩ := x
  · refine IsArching.moveEquivalent_outside (t := t) (i := p.1) (j := p.2) hx (fun π => ?_) hL hL'
    exact (MoveEquivalent.of_isIso (Patch.assemble_union _ _ _)).trans
      ((MoveEquivalent.of_move ⟨_, _, _, Patch.isMove23_bipyramid _, IsIso.refl _,
        IsIso.refl _⟩).trans (MoveEquivalent.of_isIso (Patch.assemble_union _ _ _).symm))
  · exact Patch.moveEquivalent_arching_bipyramid C (x := (s, p)) hx hL hL'

end TetrahedralGluing
