import Canon.Other.Proofs.Knot.Diagram.Basic
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumPlanarity

/-!
# Cuts through a crossing and two edges

A flype circle crosses a code at a crossing, between two opposite corners, and at two edges. It is
given by the side of every slot and by the three faces it runs through. The part of a planar code
on one side of such a cut is a planar tangle with four ends.

## Main definitions

* `Canon.UnorientedDiagram.FlypeCut`
* `Canon.UnorientedDiagram.FlypeCut.tangle`: the part on the side of the cut.

## Main results

* `Canon.UnorientedDiagram.FlypeCut.isPlanar_tangle`
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The face on which the corner just before a slot lies. -/
abbrev faceAt (z : Fin D.numCrossings × Fin 4) : Quotient D.faceSetoid := Quotient.mk'' z

theorem faceAt_edge (z : Fin D.numCrossings × Fin 4) :
    D.faceAt (D.edge z) = D.faceAt (D.turn z) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    (Or.inl (show D.turn (D.edge (D.edge z)) = D.turn z by rw [D.edge_edge])))

theorem faceAt_turn_edge (z : Fin D.numCrossings × Fin 4) :
    D.faceAt (D.turn (D.edge z)) = D.faceAt z := by
  rw [← faceAt_edge, D.edge_edge]

/-- The two faces beside an edge differ, as one of them is shaded. -/
theorem IsPlanar.faceAt_turn_ne {D : UnorientedDiagram} (hD : D.IsPlanar)
    (z : Fin D.numCrossings × Fin 4) : D.faceAt (D.turn z) ≠ D.faceAt z := by
  obtain ⟨s⟩ := hD.nonempty_shading
  have hle : D.faceSetoid ≤ Setoid.ker s.shaded := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show s.shaded x = s.shaded (D.turn (D.edge x))
      rw [s.shaded_turn, s.shaded_edge, Bool.not_not]
    · rfl
  intro h
  have h' : s.shaded (D.turn z) = s.shaded z := hle (Quotient.exact h)
  rw [s.shaded_turn] at h'
  simp at h'

/-- The side of each slot in a cut through the crossing `c`: at `c` the slots `k` and `k + 1` are
on the side. -/
def inSide (c : Fin D.numCrossings) (k : Fin 4) (side : Fin D.numCrossings → Bool)
    (z : Fin D.numCrossings × Fin 4) : Bool :=
  if z.1 = c then decide (z.2 = k ∨ z.2 = k + 1) else side z.1

/-- A circle through a crossing and two edges: the side of each slot, the two edges cut, by their
slots on the side, and the three faces run through, those of the two corners at the crossing
being different. -/
structure FlypeCut where
  /-- The crossing. -/
  c : Fin D.numCrossings
  /-- The first slot of the crossing on the side. -/
  k : Fin 4
  /-- The side of each other crossing. -/
  side : Fin D.numCrossings → Bool
  /-- The edge cut next to the corner before slot `k`, by its slot on the side. -/
  x : Fin D.numCrossings × Fin 4
  /-- The other edge cut, by its slot on the side. -/
  y : Fin D.numCrossings × Fin 4
  inSide_x : D.inSide c k side x = true
  inSide_y : D.inSide c k side y = true
  cut_iff : ∀ z, D.inSide c k side (D.edge z) ≠ D.inSide c k side z ↔
    z = x ∨ z = y ∨ z = D.edge x ∨ z = D.edge y
  faceAt_x : D.faceAt x = D.faceAt (c, k)
  faceAt_turn_x : D.faceAt (D.turn x) = D.faceAt y
  faceAt_turn_y : D.faceAt (D.turn y) = D.faceAt (c, k + 2)
  faceAt_ne : D.faceAt (c, k) ≠ D.faceAt (c, k + 2)

namespace FlypeCut

variable {D}

open Sum

/-- The same circle with the two sides exchanged. -/
def other (C : D.FlypeCut) : D.FlypeCut :=
  have hside : ∀ z, D.inSide C.c (C.k + 2) (fun d => !C.side d) z =
      !D.inSide C.c C.k C.side z := fun z => by
    have key : ∀ k j : Fin 4, decide (j = k + 2 ∨ j = k + 2 + 1) = !decide (j = k ∨ j = k + 1) := by
      decide
    unfold inSide
    split_ifs with h
    · exact key _ _
    · rfl
  have hout : ∀ z, D.inSide C.c C.k C.side z = true →
      (z = C.x ∨ z = C.y) → D.inSide C.c C.k C.side (D.edge z) = false := fun z hz hxy => by
    have := (C.cut_iff z).2 (hxy.elim Or.inl fun h => .inr (.inl h))
    simpa [hz] using this
  { c := C.c
    k := C.k + 2
    side := fun d => !C.side d
    x := D.edge C.y
    y := D.edge C.x
    inSide_x := by rw [hside, hout _ C.inSide_y (.inr rfl)]; rfl
    inSide_y := by rw [hside, hout _ C.inSide_x (.inl rfl)]; rfl
    cut_iff := fun z => by
      rw [hside, hside, ne_eq, Bool.not_inj_iff, D.edge_edge, D.edge_edge]
      exact (C.cut_iff z).trans (by tauto)
    faceAt_x := by rw [faceAt_edge, C.faceAt_turn_y]
    faceAt_turn_x := by rw [faceAt_turn_edge, faceAt_edge, C.faceAt_turn_x]
    faceAt_turn_y := by
      rw [faceAt_turn_edge, C.faceAt_x, show C.k + 2 + 2 = C.k by rw [add_assoc]; simp]
    faceAt_ne := by
      rw [show C.k + 2 + 2 = C.k by rw [add_assoc]; simp]
      exact C.faceAt_ne.symm }

variable (C : D.FlypeCut)

/-- The crossings strictly on the side. -/
abbrev Inner : Type := {d : Fin D.numCrossings // d ≠ C.c ∧ C.side d = true}

/-- A numbering of the crossings on the side. -/
def innerEquiv : Fin (Fintype.card C.Inner) ≃ C.Inner := (Fintype.equivFin C.Inner).symm

/-- The slot of the code at each place of the tangle on the side; at the ends, anticlockwise from
the bottom left, it is the far slot of the first cut edge, two slots at the crossing, and the far
slot of the other cut edge. -/
def label : (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4 → Fin D.numCrossings × Fin 4 :=
  Sum.elim (fun p => ((C.innerEquiv p.1).1, p.2))
    ![D.edge C.y, (C.c, C.k + 1), (C.c, C.k), D.edge C.x]

theorem inSide_edge_x : D.inSide C.c C.k C.side (D.edge C.x) = false := by
  simpa [C.inSide_x] using (C.cut_iff C.x).2 (.inl rfl)

theorem inSide_edge_y : D.inSide C.c C.k C.side (D.edge C.y) = false := by
  simpa [C.inSide_y] using (C.cut_iff C.y).2 (.inr (.inl rfl))

theorem x_ne_y (hD : D.IsPlanar) : C.x ≠ C.y := fun h =>
  hD.faceAt_turn_ne C.x (C.faceAt_turn_x.trans (congrArg D.faceAt h.symm))

theorem inSide_slot (j : Fin 4) :
    D.inSide C.c C.k C.side (C.c, j) = decide (j = C.k ∨ j = C.k + 1) :=
  if_pos rfl

theorem inSide_label (p) : D.inSide C.c C.k C.side (C.label p) =
    Sum.elim (fun _ => true) ![false, true, true, false] p := by
  rcases p with ⟨a, s⟩ | i
  · obtain ⟨h, h'⟩ := (C.innerEquiv a).2
    exact (if_neg h).trans h'
  · fin_cases i
    exacts [C.inSide_edge_y, (C.inSide_slot _).trans (by simp),
      (C.inSide_slot _).trans (by simp), C.inSide_edge_x]

theorem label_injective (hD : D.IsPlanar) : Function.Injective C.label := by
  intro p q h
  have hs := congrArg (D.inSide C.c C.k C.side) h
  rw [inSide_label, inSide_label] at hs
  have hne : ∀ a : Fin (Fintype.card C.Inner), (C.innerEquiv a).1 ≠ C.c := fun a =>
    (C.innerEquiv a).2.1
  have hxy : D.edge C.x ≠ D.edge C.y := fun h => C.x_ne_y hD (D.edge.injective h)
  rcases p with ⟨a, s⟩ | i <;> rcases q with ⟨a', s'⟩ | j
  · simp only [label, Sum.elim_inl, Prod.mk.injEq] at h
    rw [C.innerEquiv.injective (Subtype.ext h.1), h.2]
  · fin_cases j <;> simp [label] at hs h
    all_goals exact absurd h.1 (hne a)
  · fin_cases i <;> simp [label] at hs h
    all_goals exact absurd h.1.symm (hne a')
  · fin_cases i <;> fin_cases j <;> simp [label] at hs h ⊢
    exacts [hxy (congrArg D.edge h.symm), hxy (congrArg D.edge h)]

theorem exists_label_eq {z : Fin D.numCrossings × Fin 4}
    (h : D.inSide C.c C.k C.side z = true ∨ z = D.edge C.x ∨ z = D.edge C.y) :
    ∃ p, C.label p = z := by
  rcases h with h | h | h
  · by_cases hc : z.1 = C.c
    · rw [inSide, if_pos hc, decide_eq_true_iff] at h
      rcases h with h | h
      exacts [⟨inr 2, Prod.ext hc.symm h.symm⟩, ⟨inr 1, Prod.ext hc.symm h.symm⟩]
    · rw [inSide, if_neg hc] at h
      exact ⟨inl (C.innerEquiv.symm ⟨z.1, hc, h⟩, z.2), by simp [label]⟩
  exacts [⟨inr 3, h.symm⟩, ⟨inr 0, h.symm⟩]

theorem exists_label_eq_edge (p) : ∃ q, C.label q = D.edge (C.label p) := by
  refine C.exists_label_eq ?_
  by_cases h : D.inSide C.c C.k C.side (C.label p) = true
  · by_cases h' : D.inSide C.c C.k C.side (D.edge (C.label p)) = true
    · exact .inl h'
    · rcases (C.cut_iff _).1 (by rw [h]; exact h') with e | e | e | e
      exacts [.inr (.inl (congrArg D.edge e)), .inr (.inr (congrArg D.edge e)),
        absurd (e ▸ h) (by simp [C.inSide_edge_x]), absurd (e ▸ h) (by simp [C.inSide_edge_y])]
  · rw [inSide_label] at h
    rcases p with a | i
    · simp at h
    · fin_cases i <;> simp at h
      · exact .inl (by simp [label, D.edge_edge, C.inSide_y])
      · exact .inl (by simp [label, D.edge_edge, C.inSide_x])

/-- Where an edge of the tangle leads. -/
def partner (p : (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4) :
    (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4 :=
  (C.exists_label_eq_edge p).choose

theorem label_partner (p) : C.label (C.partner p) = D.edge (C.label p) :=
  (C.exists_label_eq_edge p).choose_spec

/-- The tangle on the side of the cut. -/
def tangle (hD : D.IsPlanar) : UnorientedVirtualTangleDiagram 4 where
  numCrossings := Fintype.card C.Inner
  numFreeCircles := 0
  edge := Function.Involutive.toPerm C.partner fun p => C.label_injective hD <| by
    rw [label_partner, label_partner, D.edge_edge]
  edge_edge p := C.label_injective hD <| by
    show C.label (C.partner (C.partner p)) = C.label p
    rw [label_partner, label_partner, D.edge_edge]
  edge_ne p h := D.edge_ne (C.label p) <| by
    rw [← label_partner]
    exact congrArg C.label h

open Classical in
/-- The indicator of a face, bounded by a cycle of edges. -/
def faceCycle (A : Quotient D.faceSetoid) (z : Fin D.numCrossings × Fin 4) : ZMod 2 :=
  (if D.faceAt z = A then 1 else 0) + if D.faceAt (D.turn z) = A then 1 else 0

theorem faceCycle_edge (A : Quotient D.faceSetoid) (z : Fin D.numCrossings × Fin 4) :
    faceCycle A (D.edge z) = faceCycle A z := by
  simp only [faceCycle]
  rw [faceAt_turn_edge, faceAt_edge]
  exact add_comm _ _

theorem sum_faceCycle (A : Quotient D.faceSetoid) (d : Fin D.numCrossings) :
    ∑ s, faceCycle A (d, s) = 0 := by
  classical
  obtain ⟨⟨g, hg⟩, hker, h⟩ := D.faceBoundary_mem_cycles fun q => if q = A then 1 else 0
  have h' : g = fun z => faceCycle A z := h.trans (funext fun z => by
    simp only [faceCycle, faceBoundary, LinearMap.coe_mk, AddHom.coe_mk])
  subst h'
  exact congrFun hker d

/-- A cycle of the tangle extends over the whole code. -/
theorem exists_extension (hD : D.IsPlanar) {g : (C.tangle hD).Place → ZMod 2}
    (hg : (C.tangle hD).IsEdgeCycle g) :
    ∃ G : Fin D.numCrossings × Fin 4 → ZMod 2, (∀ z, G (D.edge z) = G z) ∧
      (∀ d, ∑ s, G (d, s) = 0) ∧ ∀ p, G (C.label p) = g p := by
  classical
  have hsum : g (inr 0) + g (inr 1) + g (inr 2) + g (inr 3) = 0 := by
    simpa [Fin.sum_univ_four] using hg.sum_ends
  let A := D.faceAt (C.c, C.k)
  let M := D.faceAt C.y
  let B := D.faceAt (C.c, C.k + 2)
  let ext : Fin D.numCrossings × Fin 4 → ZMod 2 := fun z =>
    g (inr 2) * faceCycle A z + g (inr 1) * faceCycle B z +
      (g (inr 3) + g (inr 2)) * faceCycle M z
  have hext : ∀ z, ext (D.edge z) = ext z := fun z => by simp only [ext, faceCycle_edge]
  have hextsum : ∀ d, ∑ s, ext (d, s) = 0 := fun d => by
    simp only [ext, Finset.sum_add_distrib, ← Finset.mul_sum, sum_faceCycle, mul_zero, add_zero]
  let G : Fin D.numCrossings × Fin 4 → ZMod 2 := fun z =>
    if h : D.inSide C.c C.k C.side z = true then g (C.exists_label_eq (.inl h)).choose
    else ext z
  have hin : ∀ p, D.inSide C.c C.k C.side (C.label p) = true → G (C.label p) = g p := fun p h => by
    simp only [G, dif_pos h]
    exact congrArg g (C.label_injective hD (C.exists_label_eq (.inl h)).choose_spec)
  have hM : M ≠ B := fun h => hD.faceAt_turn_ne C.y (C.faceAt_turn_y.trans h.symm)
  have hA : A ≠ M := fun h => hD.faceAt_turn_ne C.x
    (C.faceAt_turn_x.trans (h.symm.trans C.faceAt_x.symm))
  have hx : G C.x = g (inr 3) ∧ ext C.x = g (inr 3) := by
    refine ⟨?_, ?_⟩
    · have e : C.label ((C.tangle hD).edge (inr 3)) = C.x :=
        (C.label_partner _).trans (D.edge_edge _)
      have := hin _ (e.symm ▸ C.inSide_x)
      rw [e, hg.1] at this
      exact this
    · simp only [ext, faceCycle, C.faceAt_x, C.faceAt_turn_x]
      rw [if_neg hA, if_neg hM, if_neg C.faceAt_ne, if_pos rfl, if_pos rfl, if_neg hA.symm]
      linear_combination (CharTwo.add_self_eq_zero (g (inr 2)))
  have hy : G C.y = g (inr 0) ∧ ext C.y = g (inr 0) := by
    refine ⟨?_, ?_⟩
    · have e : C.label ((C.tangle hD).edge (inr 0)) = C.y :=
        (C.label_partner _).trans (D.edge_edge _)
      have := hin _ (e.symm ▸ C.inSide_y)
      rw [e, hg.1] at this
      exact this
    · simp only [ext, faceCycle, C.faceAt_turn_y]
      rw [if_neg hA.symm, if_neg C.faceAt_ne.symm, if_neg hM, if_pos rfl, if_pos rfl,
        if_neg hM.symm]
      linear_combination hsum - CharTwo.add_self_eq_zero (g (inr 0))
  have hedge_in : ∀ z, D.inSide C.c C.k C.side z = true → G (D.edge z) = G z := by
    intro z h
    by_cases h' : D.inSide C.c C.k C.side (D.edge z) = true
    · obtain ⟨p, rfl⟩ := C.exists_label_eq (.inl h)
      rw [hin p h, ← label_partner]
      rw [← label_partner] at h'
      rw [hin _ h']
      exact hg.1 p
    · rcases (C.cut_iff z).1 (by rw [h]; exact h') with e | e | e | e <;> subst e
      · simp only [G, dif_neg h', hext]
        exact hx.2.trans hx.1.symm
      · simp only [G, dif_neg h', hext]
        exact hy.2.trans hy.1.symm
      · simp [C.inSide_edge_x] at h
      · simp [C.inSide_edge_y] at h
  refine ⟨G, fun z => ?_, fun d => ?_, fun p => ?_⟩
  · by_cases h : D.inSide C.c C.k C.side z = true
    · exact hedge_in z h
    by_cases h' : D.inSide C.c C.k C.side (D.edge z) = true
    · have := hedge_in _ h'
      rw [D.edge_edge] at this
      exact this.symm
    · simp only [G, dif_neg h, dif_neg h', hext]
  · by_cases hd : d = C.c
    · subst hd
      have hk : ∀ j, G (C.c, j) = if j = C.k then g (inr 2) else
          if j = C.k + 1 then g (inr 1) else ext (C.c, j) := fun j => by
        split_ifs with h₁ h₂
        · subst h₁
          exact hin (inr 2) (C.inSide_label _)
        · subst h₂
          exact hin (inr 1) (C.inSide_label _)
        · exact dif_neg (by rw [C.inSide_slot]; simp [h₁, h₂])
      have hA1 : D.faceAt (C.c, C.k + 1) ≠ A := hD.faceAt_turn_ne (C.c, C.k)
      have hB1 : D.faceAt (C.c, C.k + 1) ≠ B := fun h =>
        hD.faceAt_turn_ne (C.c, C.k + 1) (by
          rw [h, turn, add_assoc]; rfl)
      have hext2 : ext (C.c, C.k) + ext (C.c, C.k + 1) = g (inr 2) + g (inr 1) := by
        have t₀ : D.turn (C.c, C.k) = (C.c, C.k + 1) := rfl
        have t₁ : D.turn (C.c, C.k + 1) = (C.c, C.k + 2) := by simp [turn, add_assoc]
        simp only [ext, faceCycle, t₀, t₁]
        simp only [A, B, C.faceAt_ne, C.faceAt_ne.symm, hA1, hB1, hA, hM.symm, if_true, if_false]
        linear_combination CharTwo.add_self_eq_zero
          ((g (inr 3) + g (inr 2)) * if D.faceAt (C.c, C.k + 1) = M then (1 : ZMod 2) else 0)
      have h4 := hextsum C.c
      rw [← Equiv.sum_comp (Equiv.addLeft C.k) fun s => ext (C.c, s), Fin.sum_univ_four] at h4
      rw [← Equiv.sum_comp (Equiv.addLeft C.k) fun s => G (C.c, s), Fin.sum_univ_four]
      have key : ∀ k : Fin 4, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 3 ≠ k + 1 ∧
          k + 1 ≠ k := by decide
      obtain ⟨a, b, c', d', e⟩ := key C.k
      simp only [Equiv.coe_addLeft, add_zero, hk, a, b, c', d', e, if_pos, if_false] at h4 ⊢
      linear_combination h4 - hext2
    · by_cases hs : C.side d = true
      · have : ∀ s, G (d, s) = g (inl (C.innerEquiv.symm ⟨d, hd, hs⟩, s)) := fun s => by
          have e : C.label (inl (C.innerEquiv.symm ⟨d, hd, hs⟩, s)) = (d, s) := by simp [label]
          conv_lhs => rw [← e]
          exact hin _ (C.inSide_label _)
        simp only [this]
        exact hg.2 _
      · have : ∀ s, G (d, s) = ext (d, s) := fun s => dif_neg (by simp [inSide, hd, hs])
        simp only [this, hextsum]
  · rcases p with a | i
    · exact hin _ (C.inSide_label _)
    · fin_cases i
      · exact (hedge_in _ C.inSide_y).trans hy.1
      · exact hin _ (C.inSide_label _)
      · exact hin _ (C.inSide_label _)
      · exact (hedge_in _ C.inSide_x).trans hx.1

/-- The tangle on the side of a cut of a planar code is planar. -/
theorem isPlanar_tangle (hD : D.IsPlanar) : (C.tangle hD).IsPlanar := by
  refine UnorientedVirtualTangleDiagram.isPlanar_of_potential fun g hg => ?_
  obtain ⟨G, hG, hGsum, hGl⟩ := C.exists_extension hD hg
  obtain ⟨F, hturn, hedge⟩ := hD.exists_faceFunction hG hGsum
  have hle : D.faceSetoid ≤ Setoid.ker F := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show F x = F (D.turn (D.edge x))
      rw [hturn, hedge, hG, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rfl
  have hface : ∀ {a b}, D.faceAt a = D.faceAt b → F a = F b := fun h => hle (Quotient.exact h)
  refine ⟨fun p => F (C.label p), ⟨fun p => ?_, fun c s => ?_⟩, fun i j hij => ?_⟩
  · exact (congrArg F (C.label_partner p)).trans
      ((hedge _).trans (congrArg (F (C.label p) + ·) (hGl p)))
  · exact (hturn (C.label (inl (c, s)))).trans (congrArg (F _ + ·) (hGl (inl (c, s))))
  · have hij' : i - 1 = j := by
      have := Sum.inr_injective hij
      subst this
      exact (by decide : ∀ i : Fin 4, i - 1 = ⟨(i + (4 - 1)) % 4, Nat.mod_lt _ i.pos⟩) i
    subst hij'
    refine Eq.trans ?_ (congrArg (F (C.label (inr i)) + ·) (hGl (inr i)))
    fin_cases i
    · show F (D.edge C.x) = F (D.edge C.y) + G (D.edge C.y)
      rw [hG, hedge C.y, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact hface ((faceAt_edge _ _).trans C.faceAt_turn_x)
    · show F (D.edge C.y) = F (C.c, C.k + 1) + G (C.c, C.k + 1)
      rw [← hturn]
      refine hface ((faceAt_edge _ _).trans (C.faceAt_turn_y.trans ?_))
      rw [turn, add_assoc]; rfl
    · exact hturn (C.c, C.k)
    · show F (C.c, C.k) = F (D.edge C.x) + G (D.edge C.x)
      rw [hG, hedge C.x, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact hface C.faceAt_x.symm

end FlypeCut

end Canon.UnorientedDiagram

end
