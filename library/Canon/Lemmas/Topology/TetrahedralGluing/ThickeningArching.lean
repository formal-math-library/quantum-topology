/-
Arches and thickenings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.BipyramidArching

/-!
# Arches pass thickenings

A tetrahedron glued along some face to another one is exchanged for its thickening by moves.
Hence arching a position before thickening and the carried position after it give gluings
equivalent by moves; inside the thickened tetrahedron this needs no other tetrahedron.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- The ports of two tetrahedra, the face `0` of the first and `3` of the second put last. -/
def neighbourPorts : Fin 4 ⊕ Fin 4 ≃ Fin 6 ⊕ Fin 2 where
  toFun := Sum.elim ![.inr 0, .inl 0, .inl 1, .inl 2] ![.inl 3, .inl 4, .inl 5, .inr 1]
  invFun := Sum.elim ![.inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2] ![.inl 0, .inr 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- A bijection of the tetrahedra of the thickening in one of its symmetries. -/
def thickTurn (s : Perm (Fin 4)) : Perm (Fin 3) :=
  if (s 0).val < 2 then 1 else swap 0 2

/-- The symmetries of the thickening. -/
def IsThickSymmetry (s : Perm (Fin 4)) : Prop :=
  ((s 0).val < 2 ↔ (s 1).val < 2)

instance (s : Perm (Fin 4)) : Decidable (IsThickSymmetry s) :=
  inferInstanceAs (Decidable (_ ↔ _))

/-- A symmetry carries the thickening to itself. -/
theorem isCarriedTo_thickTetrahedron {s : Perm (Fin 4)} (h : IsThickSymmetry s) :
    thickTetrahedron.IsCarriedTo thickTetrahedron (thickTurn s) (fun _ => s) s (cornerFrame s) := by
  revert s
  decide +kernel

/-- Every port can be turned to the first. -/
theorem exists_thickSymmetry_port (b : Fin 4) :
    ∃ s : Perm (Fin 4), IsThickSymmetry s ∧ s b = 0 := by
  revert b
  decide +kernel

/-- The one tetrahedron of a patch with one, numbered among three. -/
def soleArchEquiv : {a : Fin 1 // a ≠ 0} ⊕ Fin 3 ≃ Fin 3 where
  toFun := Sum.elim (fun a => absurd (Subsingleton.elim a.1 0) a.2) id
  invFun := Sum.inr
  left_inv := by
    rintro (a | k)
    · exact absurd (Subsingleton.elim a.1 0) a.2
    · rfl
  right_inv _ := rfl

/-- The numbering with the first of three tetrahedra arched. -/
def firstArchEquiv : {a : Fin 3 // a ≠ 0} ⊕ Fin 3 ≃ Fin 5 where
  toFun := Sum.elim (fun a => ⟨a.1 + 2, by omega⟩) fun k => k.castLE (by decide)
  invFun k := if h : k.val < 3 then .inr ⟨k, h⟩
    else .inl ⟨⟨k - 2, by omega⟩, fun e => absurd (congrArg Fin.val e) (by simp; omega)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Tables certifying that an arch passes a thickening. -/
theorem moveEquivalent_of_thickTables {τ σ σ' : Type} {i j : Fin 4} {ρ : Perm (Fin 4)}
    {T U I : List ℕ} {s : List MoveCode} (hρ : ρ i = 0 ∧ ρ j = 1)
    (hT : IsTable 3 4 T) (hU : IsTable 5 4 U) (h : IsPath 4 3 T s 5 U I)
    (hP : tetrahedron.IsArchedAt (ofTable 3 4 T hT) 0 ρ soleArchEquiv)
    (hQ : thickTetrahedron.IsArchedAt (ofTable 5 4 U hU) 0 ρ firstArchEquiv)
    {C : Context τ (Fin 4)} {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (tetrahedron.assemble C).IsArching (.inr 0, i, j) L)
    (hL' : (thickTetrahedron.assemble C).IsArching (.inr 0, i, j) L') : L.MoveEquivalent L' :=
  ((hL.moveEquivalent (hP.isArching C hρ.1 hρ.2)).trans (h.moveEquivalent hT hU _ _)).trans
    ((hQ.isArching C hρ.1 hρ.2).moveEquivalent hL')

/-- A tetrahedron and its neighbour across the face at the first port. -/
theorem moveEquivalent_thick_neighbour :
    ((tetrahedron.union tetrahedron).mapPorts neighbourPorts |>.join 1 rfl).MoveEquivalent
      ((thickTetrahedron.union tetrahedron).mapPorts neighbourPorts |>.join 1 rfl) :=
  MoveEquivalent.of_isPath thickening_neighbour_isPath (by decide +kernel) (by decide +kernel)
    (eP := finSumFinEquiv) (πP := fun _ => 1) (eQ := finSumFinEquiv) (πQ := fun _ => 1)
    (p := .refl _) (r := fun _ => 1) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

/-- A tetrahedron whose first face leads to the surroundings is exchanged for its thickening. -/
theorem moveEquivalent_thick_first {τ : Type} (C : Context τ (Fin 4))
    (h : (C.partner (.inr 0)).isLeft) :
    (tetrahedron.assemble C).MoveEquivalent (thickTetrahedron.assemble C) := by
  classical
  obtain ⟨⟨u, c⟩, hf⟩ := Sum.isLeft_iff.1 h
  set π := C.map (.inr 0) with hπ
  have h3 : π 3 = c := by
    have := C.map_self (.inr 0)
    rw [hf] at this
    exact this
  let D := (C.singleOut u π).mapPorts neighbourPorts
  have hp : (C.singleOut u π).partner (.inr (.inl 0)) = .inr (.inr 3) ∧
      (C.singleOut u π).map (.inr (.inl 0)) = 1 := by
    have e : (singleOutEquiv (B := Fin 4) u π).symm (.inl (u, c)) = .inr (.inr 3) :=
      (Equiv.symm_apply_eq _).2 (by simp [singleOutEquiv, h3])
    have e' : singleOutEquiv (B := Fin 4) u π (.inr (.inl 0)) = .inr 0 := rfl
    simp only [Pairing.singleOut, e', hf, e]
    exact ⟨trivial, by simp [singleOutFrame, ← hπ, Perm.one_def]⟩
  have hD : D.partner (.inr (.inr 0)) = .inr (.inr 1) ∧ D.map (.inr (.inr 0)) = 1 := by
    have e : (Sum.inr (Sum.inr 0) : {s // s ≠ u} × Fin 4 ⊕ (Fin 6 ⊕ Fin 2)).map id
        neighbourPorts.symm = .inr (.inl 0) := rfl
    simp only [D, Pairing.mapPorts, e, hp]
    exact ⟨rfl, trivial⟩
  have key : ∀ {α : Type} (X : Patch α (Fin 4)), ∃ D' : Context {s // s ≠ u} (Fin 6),
      ((X.union tetrahedron).mapPorts neighbourPorts).assemble D =
        ((X.union tetrahedron).mapPorts neighbourPorts |>.join 1 rfl).assemble D' := fun X =>
    exists_assemble_eq_join _ D rfl hD.1 hD.2
  have hj : ∀ {α : Type} (X : Patch α (Fin 4)), (X.assemble C).MoveEquivalent
      (((X.union tetrahedron).mapPorts neighbourPorts).assemble D) := fun X => by
    rw [assemble_mapPorts]
    exact .of_isIso (X.assemble_singleOut u π C)
  obtain ⟨D', hD'⟩ := key tetrahedron
  obtain ⟨D'', hD''⟩ := key thickTetrahedron
  suffices D' = D'' by
    refine ((hj tetrahedron).trans ?_).trans (hj thickTetrahedron).symm
    rw [hD', hD'', this]
    exact moveEquivalent_thick_neighbour _ _
  have conn : ∀ {α : Type} (X : Patch α (Fin 6 ⊕ Fin 2)) (D' : Context {s // s ≠ u} (Fin 6)),
      X.assemble D = (X.join 1 rfl).assemble D' → D = D'.connect 1 rfl := fun X D' e =>
    X.assemble_injective (e.trans (X.assemble_connect D' rfl).symm)
  have e := (conn _ D' hD').symm.trans (conn _ D'' hD'')
  refine Pairing.ext (fun x => ?_) fun x => ?_
  · have := congrArg (fun C : Context _ (Fin 6 ⊕ Fin 2) => C.partner (oldPort x)) e
    rcases x with f | b <;> exact oldPort_injective this
  · have := congrArg (fun C : Context _ (Fin 6 ⊕ Fin 2) => C.map (oldPort x)) e
    rcases x with f | b <;> exact this

/-- A tetrahedron with a face that leads to another is exchanged for its thickening. -/
theorem moveEquivalent_thick {τ : Type} (C : Context τ (Fin 4))
    (h : ∃ b, (C.partner (.inr b)).isLeft) :
    (tetrahedron.assemble C).MoveEquivalent (thickTetrahedron.assemble C) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨s, hs, hsb⟩ := exists_thickSymmetry_port b
  let D := C.carryContext (.refl τ) (fun _ => 1) s (cornerFrame s) (cornerFrame_three s)
  have hD : (D.partner (.inr 0)).isLeft := by
    obtain ⟨f, hf⟩ := Sum.isLeft_iff.1 hb
    simp [D, Pairing.carryContext, Pairing.transport, faceEquiv, s.symm_apply_eq.2 hsb.symm, hf]
  exact (moveEquivalent_thick_first D hD).congr
    ((isCarriedTo_tetrahedron s).isIso_assemble _ C (.refl τ) fun _ => 1).symm
    ((isCarriedTo_thickTetrahedron hs).isIso_assemble _ C (.refl τ) fun _ => 1).symm

/-- Arching at a position of a tetrahedron passes its thickening. -/
theorem moveEquivalent_arching_thick {τ σ σ' : Type} (C : Context τ (Fin 4))
    {x : Fin 4 × Fin 4} (hx : x.1 ≠ x.2)
    {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (tetrahedron.assemble C).IsArching (.inr 0, x) L)
    (hL' : (thickTetrahedron.assemble C).IsArching
      (.inr (thickReplacement.fwd (0, x)).1, x) L') : L.MoveEquivalent L' := by
  have first : ∀ {σ σ' : Type} (C : Context τ (Fin 4)) {L : TetrahedralGluing σ}
      {L' : TetrahedralGluing σ'}, (tetrahedron.assemble C).IsArching (.inr 0, 0, 1) L →
      (thickTetrahedron.assemble C).IsArching (.inr 0, 0, 1) L' → L.MoveEquivalent L' := by
    intro σ σ' C L L' hL hL'
    exact moveEquivalent_of_thickTables (ρ := 1) ⟨rfl, rfl⟩ (by decide +kernel) (by decide +kernel)
      thickening_firstAxis_isPath (by decide +kernel) (by decide +kernel) hL hL'
  have cross : ∀ {σ σ' : Type} (C : Context τ (Fin 4)) {L : TetrahedralGluing σ}
      {L' : TetrahedralGluing σ'}, (tetrahedron.assemble C).IsArching (.inr 0, 0, 2) L →
      (thickTetrahedron.assemble C).IsArching (.inr 0, 0, 2) L' → L.MoveEquivalent L' := by
    intro σ σ' C L L' hL hL'
    exact moveEquivalent_of_thickTables (ρ := swap 1 2) (by decide) (by decide +kernel)
      (by decide +kernel) thickening_crossEdge_isPath (by decide +kernel) (by decide +kernel) hL hL'
  have hsym : ∃ s : Perm (Fin 4), IsThickSymmetry s ∧
      thickTurn s (thickReplacement.fwd (0, x)).1 = 0 ∧
        ((s x.1, s x.2) = (0, 1) ∨ (s x.1, s x.2) = (1, 0) ∨ (s x.1, s x.2) = (0, 2) ∨
          (s x.1, s x.2) = (2, 0)) := by
    clear hL hL' first cross
    revert x
    decide +kernel
  obtain ⟨s, hs, hk, hy⟩ := hsym
  have hL₁ := hL.relabel ((Equiv.refl τ).sumCongr (.refl _)) (Sum.elim (fun _ => 1) fun _ => s)
  have hL₁' := hL'.relabel ((Equiv.refl τ).sumCongr (thickTurn s))
    (Sum.elim (fun _ => 1) fun _ => s)
  rw [(isCarriedTo_tetrahedron s).relabel_assemble (cornerFrame_three s)] at hL₁
  rw [(isCarriedTo_thickTetrahedron hs).relabel_assemble (cornerFrame_three s)] at hL₁'
  simp only [pairMap, sumCongr_apply, Sum.map_inr, Sum.elim_inr, coe_refl, id, hk] at hL₁ hL₁'
  rcases hy with hy | hy | hy | hy <;> simp only [Prod.mk.injEq] at hy <;>
    simp only [hy.1, hy.2] at hL₁ hL₁'
  exacts [first _ hL₁ hL₁', first _ hL₁.swap hL₁'.swap, cross _ hL₁ hL₁',
    cross _ hL₁.swap hL₁'.swap]

end Patch

/-- Arching a position and arching the position carried by a thickening give equivalent gluings,
when for a position off the thickened tetrahedron some face of that leads to another. -/
theorem moveEquivalent_arching_thicken {τ σ σ' : Type} (C : Context τ (Fin 4))
    (h : ∃ b, (C.partner (.inr b)).isLeft) {x : (τ ⊕ Fin 1) × Fin 4 × Fin 4}
    (hx : ¬IsVertexPair x) {L : TetrahedralGluing σ} {L' : TetrahedralGluing σ'}
    (hL : (Patch.tetrahedron.assemble C).IsArching x L)
    (hL' : (Patch.thickTetrahedron.assemble C).IsArching (Patch.thickReplacement.carry x) L') :
    L.MoveEquivalent L' := by
  classical
  obtain ⟨t | k, p⟩ := x
  · refine IsArching.moveEquivalent_outside (t := t) (i := p.1) (j := p.2) hx (fun π => ?_) hL hL'
    refine (MoveEquivalent.of_isIso (Patch.assemble_union _ _ _)).trans
      ((Patch.moveEquivalent_thick _ ?_).trans (MoveEquivalent.of_isIso
        (Patch.assemble_union _ _ _).symm))
    obtain ⟨b, hb⟩ := h
    obtain ⟨f, hf⟩ := Sum.isLeft_iff.1 hb
    refine ⟨b, ?_⟩
    have e : ((singleOutEquiv (B := Fin 4) t π).symm (.inl f)).isLeft ∨
        ∃ i, (singleOutEquiv (B := Fin 4) t π).symm (.inl f) = .inr (.inr i) := by
      obtain ⟨u, c⟩ := f
      by_cases hu : u = t <;> simp [singleOutEquiv, hu]
    have e' : singleOutEquiv (B := Fin 4) t π (.inr (.inl b)) = .inr b := rfl
    simp only [Patch.absorb, Patch.absorbClassify, Sum.elim_inl, Pairing.singleOut, e', hf]
    rcases e with e | ⟨i, e⟩
    · obtain ⟨g, hg⟩ := Sum.isLeft_iff.1 e
      simp [hg, Patch.absorbEmbed]
    · simp [e, Patch.absorbEmbed]
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    exact Patch.moveEquivalent_arching_thick C (x := p) hx hL hL'

end TetrahedralGluing
