import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptTriangle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveCarry

/-!
# Third moves in which the top slides

A third move of either configuration that is drawn over the strip and in which the top slides is
the slide of a triangle with two corners on the top. Crossings correspond by their places in the
order, and the ends of the top are carried as the move carries points.

## Main results

* `Link.FarArc.IsTurnPair.isSlidTriangle_three`,
  `Link.FarArc.IsTurnPair.isSlidTriangle_mirrorThree`;
* `Link.FarArc.IsTurnPair.isTopEnd_three`, `Link.FarArc.IsTurnPair.isTopEnd_mirrorThree`.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (sin cos)

namespace Canon

open LinkHomology
open LinkDiagram (isUpper)
open Sum (inl)

/-- A slot at a crossing with the sign of the end of an edge, opposite to that end, is outgoing as
the beginning of the edge is. -/
theorem LinkDiagram.isOutgoing_eq_of_edge {D D' : LinkDiagram} {x : Fin D.numCrossings × Fin 4}
    {y : Fin D'.numCrossings × Fin 4} (hslot : y.2 = (D.edge x).2 + 2)
    (hpos : D'.isPositive y.1 = D.isPositive (D.edge x).1) :
    D'.isOutgoing y = D.isOutgoing x := by
  have h := D.isOutgoing_opposite (D.edge x)
  simp only [D.isOutgoing_edge, Bool.not_not] at h
  rw [← h]
  simp only [LinkDiagram.isOutgoing, UnorientedDiagram.opposite, hpos, hslot]

namespace LinkHomology.ReidemeisterThreeData

variable {E E' : LinkDiagram} (M : ReidemeisterThreeData E E')

/-- Where the slide takes the ends of the sides. -/
theorem slideEquiv_corners :
    M.slideEquiv (M.crossingA, M.s) = (M.samePlace M.crossingA, M.t + 2) ∧
    M.slideEquiv (M.crossingB, M.t) = (M.samePlace M.crossingB, M.s + 2) ∧
    M.slideEquiv (M.crossingA, M.s - cornerTurn M.s) =
      (M.samePlace M.crossingC, M.u + cornerTurn M.s + 2) ∧
    M.slideEquiv (M.crossingB, M.t + cornerTurn M.s) = (M.samePlace M.crossingC, M.u + 2) ∧
    (M.slideEquiv (M.crossingC, M.u + cornerTurn M.s)).1 = M.samePlace M.crossingB ∧
    (M.slideEquiv (M.crossingC, M.u)).1 = M.samePlace M.crossingA := by
  obtain ⟨e00, e01, -, -, -, e11, e12, -, e20, e21, -, -⟩ := M.localSlot_eq
  have h : ∀ s v : Fin 4, let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
      o 3 + (v - cornerTurn s) = v + 2 ∧ o 3 + v = v + cornerTurn s + 2 ∧
        o 2 + v = v + 2 := by decide
  rw [← e00, ← e01, ← e11, ← e12, ← e20, ← e21]
  simp only [M.slideEquiv_localSlot]
  exact ⟨Prod.ext rfl (h M.s M.t).1, Prod.ext rfl (h M.s M.s).1, Prod.ext rfl (h M.s M.u).2.1,
    Prod.ext rfl (h M.s M.u).2.2, rfl, rfl⟩

/-- The side points at the third corner. -/
theorem eq_or_eq_of_isSidePoint {j : Fin 4} (h : M.IsSidePoint (inl (M.crossingC, j))) :
    j = M.u + cornerTurn M.s ∨ j = M.u := by
  obtain ⟨⟨k, r⟩, hl, e⟩ := h
  have e' := Sum.inl.inj e
  obtain rfl : (2 : Fin 3) = k := M.corner_injective (congrArg Prod.fst e')
  have h2 : ∀ r : Fin 4, Triangle.side (2, r) ≠ (2, r) → r = 1 ∨ r = 0 := by decide
  obtain ⟨-, -, -, -, -, -, -, -, e20, e21, -, -⟩ := M.localSlot_eq
  rcases h2 r hl with rfl | rfl
  exacts [.inl (congrArg Prod.snd (e'.trans e21)), .inr (congrArg Prod.snd (e'.trans e20))]

/-- The slid side points at the third corner. -/
theorem eq_or_eq_of_isSlidSidePoint {j : Fin 4}
    (h : M.IsSlidSidePoint (inl (M.samePlace M.crossingC, j))) :
    j = M.u + cornerTurn M.s + 2 ∨ j = M.u + 2 := by
  obtain ⟨l, hl, e⟩ := h
  rw [M.slidPoint_inl] at e
  have e' := Sum.inl.inj e
  rw [M.slideEquiv_localSlot] at e'
  have hk : (2 : Fin 3) = Equiv.swap 0 1 (Triangle.slide l).1 :=
    M.corner_injective (M.samePlace_injective (congrArg Prod.fst e'))
  have h2 : ∀ l : Fin 3 × Fin 4, Triangle.side l ≠ l →
      (2 : Fin 3) = Equiv.swap 0 1 (Triangle.slide l).1 → l = (0, 0) ∨ l = (1, 2) := by decide
  obtain ⟨-, -, c₀, c₁, -, -⟩ := M.slideEquiv_corners
  obtain ⟨e00, -, -, -, -, -, e12, -, -, -, -, -⟩ := M.localSlot_eq
  have e'' := Sum.inl.inj e
  rcases h2 l hl hk with rfl | rfl
  · exact .inl (congrArg Prod.snd (e''.trans (by rw [e00, c₀])))
  · exact .inr (congrArg Prod.snd (e''.trans (by rw [e12, c₁])))

theorem isSidePoint_sides : M.IsSidePoint (inl (M.crossingA, M.s)) ∧
    M.IsSidePoint (inl (M.crossingC, M.u + cornerTurn M.s)) ∧
    M.IsSidePoint (inl (M.crossingC, M.u)) ∧
    M.IsSlidSidePoint (inl (M.samePlace M.crossingA, M.t + 2)) ∧
    M.IsSlidSidePoint (inl (M.samePlace M.crossingC, M.u + cornerTurn M.s + 2)) ∧
    M.IsSlidSidePoint (inl (M.samePlace M.crossingC, M.u + 2)) := by
  obtain ⟨e00, e01, -, -, -, -, e12, -, e20, e21, -, -⟩ := M.localSlot_eq
  obtain ⟨c, -, c₀, c₁, -, -⟩ := M.slideEquiv_corners
  rw [← c, ← c₀, ← c₁, ← M.slidPoint_inl, ← M.slidPoint_inl, ← M.slidPoint_inl,
    ← e00, ← e01, ← e12, ← e20, ← e21]
  exact ⟨⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩,
    ⟨_, by decide, rfl⟩, ⟨_, by decide, rfl⟩⟩

/-- The edges at the slid sides. -/
theorem edge_slid_sides :
    E'.edge (M.samePlace M.crossingA, M.t + 2) = (M.samePlace M.crossingB, M.s + 2) ∧
    (E'.edge (M.samePlace M.crossingC, M.u + cornerTurn M.s + 2)).1 = M.samePlace M.crossingB ∧
    (E'.edge (M.samePlace M.crossingC, M.u + 2)).1 = M.samePlace M.crossingA := by
  obtain ⟨c, cB, c₀, c₁, c₂, c₃⟩ := M.slideEquiv_corners
  have ab : E.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
  have bc : E.edge (M.crossingB, M.t + cornerTurn M.s) = (M.crossingC, M.u) := M.edge_bc
  have ac : E.edge (M.crossingA, M.s - cornerTurn M.s) =
      (M.crossingC, M.u + cornerTurn M.s) :=
    (congrArg E.edge M.edge_ca.symm).trans (E.edge_edge _)
  rw [← c, ← c₀, ← c₁, M.edge_slideEquiv, M.edge_slideEquiv, M.edge_slideEquiv, ab, ac, bc]
  exact ⟨cB, c₂, c₃⟩

theorem isPositive_samePlace :
    E'.isPositive (M.samePlace M.crossingA) = E.isPositive M.crossingB ∧
    E'.isPositive (M.samePlace M.crossingB) = E.isPositive M.crossingA ∧
    ∀ c, c ≠ M.crossingA → c ≠ M.crossingB →
      E'.isPositive (M.samePlace c) = E.isPositive c := by
  refine ⟨?_, ?_, fun c hA hB => ?_⟩
  · have := M.isPositive_eq M.crossingB
    rwa [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1)
      M.crossingB = M.crossingA from Equiv.swap_apply_right _ _] at this
  · have := M.isPositive_eq M.crossingA
    rwa [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1)
      M.crossingA = M.crossingB from Equiv.swap_apply_left _ _] at this
  · have := M.isPositive_eq c
    rwa [Equiv.swap_apply_of_ne_of_ne (show c ≠ lastThreeCrossing M.three_le 0 from hA)
      (show c ≠ lastThreeCrossing M.three_le 1 from hB)] at this

/-- An outer end at the sliding strand or an end off the corners is no side point. -/
theorem not_isSidePoint {x : Fin E.numCrossings × Fin 4}
    (h : x = (M.crossingA, M.s + 2) ∨ x = (M.crossingB, M.t + 2) ∨ ∀ k, M.corner k ≠ x.1) :
    ¬M.IsSidePoint (inl x) := by
  have hne : ∀ v : Fin 4, v + 2 ≠ v := by decide
  rcases h with rfl | rfl | h
  · exact fun hp => hne _ ((M.isSidePoint_crossingA_iff _ (.inr rfl)).1 hp)
  · exact fun hp => hne _ ((M.isSidePoint_crossingB_iff _ (.inr rfl)).1 hp)
  · rintro ⟨l, -, e⟩
    exact h l.1 (congrArg Prod.fst (Sum.inl.inj e)).symm

end LinkHomology.ReidemeisterThreeData

namespace Link.FarArc.IsTurnPair

variable {L : Link} {F : L.FarArc} {a b θ θ' : ℝ} {d d' : ℝ → ℝ} {hd : ContDiff ℝ ∞ d}
  {hf : F.Fits θ d} {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'} {D D' : LinkDiagram}
  (hT : F.IsTurnPair a b) {V : D.Drawing (F.bentLink θ d hd hf)}
  {V' : D'.Drawing (F.bentLink θ' d' hd' hf')} {U : Set (ℝ × ℝ)}
  (hU : ∀ p ∈ U, |p.1| < F.radius)

include hT hU

section Three

variable {M : ReidemeisterThreeData D D'} (hm : (ReidemeisterMove.three M).IsDrawnOver V V' U)
  (htop : F.SlidesTop a b V V' (.three M))

include hm htop

/-- A third move in which the top slides is the slide of a triangle of the top. -/
theorem isSlidTriangle_three :
    F.IsSlidTriangle V V' U (finCongr M.numCrossings_eq) (M.crossingA, M.s)
      (M.samePlace M.crossingA, M.t + 2) M.crossingC (M.u + cornerTurn M.s) M.u := by
  obtain ⟨hag, hold, hnew, honly, honly'⟩ := M.isDrawnOver_three_iff.1 hm
  obtain ⟨sA, sC₁, sC₂, tA, tC₁, tC₂⟩ := M.isSidePoint_sides
  obtain ⟨pA, pB, po⟩ := M.isPositive_samePlace
  obtain ⟨eA, eC₁, eC₂⟩ := M.edge_slid_sides
  have hab : D.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
  have hca : D.edge (M.crossingC, M.u + cornerTurn M.s) =
      (M.crossingA, M.s - cornerTurn M.s) := M.edge_ca
  have hcb : D.edge (M.crossingC, M.u) = (M.crossingB, M.t + cornerTurn M.s) :=
    (congrArg D.edge M.edge_bc.symm).trans (D.edge_edge _)
  have hpar : ∀ s t u : Fin 4, (t : ℕ) % 2 = (s : ℕ) % 2 →
      let up : Fin 4 → Bool := ![false, true, false, true]
      up (t + 2) = up s ∧ up (s + 2) = up (t + 2) ∧ up (u + cornerTurn s) ≠ up u ∧
        up (s - cornerTurn s) ≠ up s := by decide
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hpar M.s M.t M.u M.t_parity
  exact
    { strip := hU
      mem_fst := (hT.isTopCrossing_iff V).1 htop.1
      mem_edge := by rw [hab]; exact (hT.isTopCrossing_iff V).1 htop.2.1
      notMem := fun h => htop.2.2 ((hT.isTopCrossing_iff V).2 h)
      ne := by rw [hab]; exact M.crossing_ne.1
      fst_eq := rfl
      fst_edge_eq := by rw [eA, hab]; rfl
      isUpper_eq := q₁
      isUpper_edge := by rw [eA]; exact q₂
      isOutgoing_eq :=
        LinkDiagram.isOutgoing_eq_of_edge (by rw [hab]) (by rw [hab]; exact pA)
      fst_edge₁ := by rw [hca]
      fst_edge₂ := by rw [hcb, hab]
      fst_slid₁ := by rw [hab]; exact eC₁
      fst_slid₂ := eC₂
      isUpper_ne := q₃
      isUpper_ne_side := by rw [hca]; exact q₄
      isPositive_fst := by rw [hab]; exact pA
      isPositive_edge := by rw [hab]; exact pB
      isPositive_eq := fun c h₁ h₂ => po c h₁ (by rw [hab] at h₂; exact h₂)
      outside := fun c h₁ h₂ h₃ =>
        (hag.1 c (by rw [hab] at h₂; simp [h₁, h₂, h₃])).2
      mem_U := fun c hc => by
        simp only [hab, List.mem_cons, List.not_mem_nil, or_false] at hc
        refine ⟨hag.2.1 c (by simpa using hc), hag.2.2.1 _ ?_⟩
        rcases hc with rfl | rfl | rfl <;>
          simp [ReidemeisterThreeData.samePlace, finCongr_apply]
      inside := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        exacts [hold _ sA, hold _ sC₁, hold _ sC₂]
      inside' := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        exacts [hnew _ tA, hnew _ tC₁, hnew _ tC₂]
      only := fun j hj => M.eq_or_eq_of_isSidePoint
        (honly (M.crossingC, j) (hag.2.1 _ (by simp)) hj)
      only' := fun j hj => M.eq_or_eq_of_isSlidSidePoint
        (honly' (M.samePlace M.crossingC, j) (hag.2.2.1 _ (by simp)) hj) }

/-- The ends of the top are no side points and go with the slide. -/
theorem isTopEnd_three (hs : 0 < sin θ) (hs' : 0 < sin θ') {e : Bool}
    {p : MarkedPoint D.toUnorientedDiagram} {p' : MarkedPoint D'.toUnorientedDiagram}
    (hp : F.IsTopEnd V e p) (hp' : F.IsTopEnd V' e p') :
    ¬M.IsSidePoint p ∧ p' = M.slidPoint p := by
  have hab : D.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
  obtain ⟨eA, -, -⟩ := M.edge_slid_sides
  have cA : M.slideEquiv (M.crossingA, M.s + 2) = (M.samePlace M.crossingA, M.t) :=
    Sum.inl.inj ((M.slidPoint_inl _).symm.trans M.slidPoint_outer.1)
  have cB : M.slideEquiv (M.crossingB, M.t + 2) = (M.samePlace M.crossingB, M.s) :=
    Sum.inl.inj ((M.slidPoint_inl _).symm.trans M.slidPoint_outer.2)
  have h4 : ∀ v : Fin 4, v + 2 + 2 = v := by decide
  obtain ⟨y, y', rfl, rfl, h⟩ :=
    (hT.isSlidTriangle_three hU hm htop).isTopEnd hT hs hs' hp hp'
  rw [M.slidPoint_inl, Sum.inl.injEq]
  simp only [hab, eA, UnorientedDiagram.opposite, h4] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨h₁, h₂, h₃⟩, rfl⟩
  · exact ⟨M.not_isSidePoint (.inl rfl), cA.symm⟩
  · exact ⟨M.not_isSidePoint (.inr (.inl rfl)), cB.symm⟩
  · have hk : ∀ k, M.corner k ≠ y.1 := fun k => by
      fin_cases k
      exacts [Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
    exact ⟨M.not_isSidePoint (.inr (.inr hk)), (M.slideEquiv_of_not hk).symm⟩

end Three

section MirrorThree

variable {M : ReidemeisterThreeData D.mirror D'.mirror}
  (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' U)
  (htop : F.SlidesTop a b V V' (.mirrorThree M))

include hm htop

/-- A third move of the mirror configuration in which the top slides is the slide of a triangle
of the top, read in the slots of the diagrams. -/
theorem isSlidTriangle_mirrorThree :
    F.IsSlidTriangle V V' U (finCongr M.numCrossings_eq)
      (D.rotateSlots (LinkDiagram.mirrorShift D) (M.crossingA, M.s))
      (D'.rotateSlots (LinkDiagram.mirrorShift D') (M.samePlace M.crossingA, M.t + 2))
      M.crossingC (M.u + cornerTurn M.s + LinkDiagram.mirrorShift D M.crossingC)
      (M.u + LinkDiagram.mirrorShift D M.crossingC) := by
  obtain ⟨hag, hold, hnew, honly, honly'⟩ :=
    (ReidemeisterThreeData.isDrawnOver_mirrorThree_iff M).1 hm
  obtain ⟨sA, sC₁, sC₂, tA, tC₁, tC₂⟩ := M.isSidePoint_sides
  obtain ⟨eA, eC₁, eC₂⟩ := M.edge_slid_sides
  obtain ⟨mA, mB, mo⟩ := M.isPositive_samePlace
  set r := D.rotateSlots (LinkDiagram.mirrorShift D) with hr
  set r' := D'.rotateSlots (LinkDiagram.mirrorShift D') with hr'
  let A : Fin D.numCrossings := M.crossingA
  let B : Fin D.numCrossings := M.crossingB
  let C : Fin D.numCrossings := M.crossingC
  let A' : Fin D'.numCrossings := M.samePlace M.crossingA
  let B' : Fin D'.numCrossings := M.samePlace M.crossingB
  let C' : Fin D'.numCrossings := M.samePlace M.crossingC
  have pA : D'.isPositive A' = D.isPositive B := Bool.not_inj mA
  have pB : D'.isPositive B' = D.isPositive A := Bool.not_inj mB
  have po : ∀ c : Fin D.numCrossings, c ≠ A → c ≠ B →
      D'.isPositive (M.samePlace c) = D.isPositive c := fun c h₁ h₂ =>
    Bool.not_inj (mo c h₁ h₂)
  have sh : LinkDiagram.mirrorShift D' C' = LinkDiagram.mirrorShift D C := by
    simp only [LinkDiagram.mirrorShift, show D'.isPositive C' = D.isPositive C from
      po C (M.corner_injective.ne (by decide : (2 : Fin 3) ≠ 0))
        (M.corner_injective.ne (by decide : (2 : Fin 3) ≠ 1))]
  have shA : LinkDiagram.mirrorShift D' A' = LinkDiagram.mirrorShift D B := by
    simp only [LinkDiagram.mirrorShift, pA]
  have hedge : ∀ x, D.edge (r x) = r (D.mirror.edge x) :=
    ReidemeisterThreeData.edge_rotateSlots_mirrorShift D
  have hedge' : ∀ x, D'.edge (r' x) = r' (D'.mirror.edge x) :=
    ReidemeisterThreeData.edge_rotateSlots_mirrorShift D'
  have hab : D.edge (r (A, M.s)) = r (B, M.t) := (hedge _).trans (congrArg r M.edge_ab)
  have hC : ∀ j : Fin 4, ((C, j + LinkDiagram.mirrorShift D C) :
      Fin D.numCrossings × Fin 4) = r (C, j) := fun j => rfl
  have hC' : ∀ j : Fin 4, ((C', j + LinkDiagram.mirrorShift D C + 2) :
      Fin D'.numCrossings × Fin 4) = r' (C', j + 2) := fun j => by
    rw [← sh, add_right_comm]
    rfl
  have hca : D.edge (r (C, M.u + cornerTurn M.s)) = r (A, M.s - cornerTurn M.s) :=
    (hedge _).trans (congrArg r M.edge_ca)
  have hcb : D.edge (r (C, M.u)) = r (B, M.t + cornerTurn M.s) :=
    (hedge _).trans (congrArg r ((congrArg D.mirror.edge M.edge_bc.symm).trans
      (D.mirror.edge_edge _)))
  have hA' : D'.edge (r' (A', M.t + 2)) = r' (B', M.s + 2) :=
    (hedge' _).trans (congrArg r' eA)
  have hpar : ∀ s t u κ κ' : Fin 4, (t : ℕ) % 2 = (s : ℕ) % 2 → (κ : ℕ) % 2 = 1 →
      (κ' : ℕ) % 2 = 1 →
      let up : Fin 4 → Bool := ![false, true, false, true]
      up (t + 2 + κ') = up (s + κ) ∧ up (s + 2 + κ) = up (t + 2 + κ') ∧
        up (u + cornerTurn s + κ) ≠ up (u + κ) ∧ up (s - cornerTurn s + κ) ≠ up (s + κ) := by
    decide
  exact
    { strip := hU
      mem_fst := (hT.isTopCrossing_iff V).1 htop.1
      mem_edge := by rw [hab]; exact (hT.isTopCrossing_iff V).1 htop.2.1
      notMem := fun h => htop.2.2 ((hT.isTopCrossing_iff V).2 h)
      ne := by rw [hab]; exact M.crossing_ne.1
      fst_eq := rfl
      fst_edge_eq := by rw [hA', hab]; rfl
      isUpper_eq := (hpar M.s M.t M.u _ _ M.t_parity (D.mirrorShift_mod A)
        (D'.mirrorShift_mod A')).1
      isUpper_edge := by
        rw [hA']
        exact (hpar M.s M.t M.u _ _ M.t_parity (D'.mirrorShift_mod B')
          (D'.mirrorShift_mod A')).2.1
      isOutgoing_eq := LinkDiagram.isOutgoing_eq_of_edge
        (by
          rw [hab]
          show M.t + 2 + LinkDiagram.mirrorShift D' A' = M.t + LinkDiagram.mirrorShift D B + 2
          rw [shA, add_right_comm])
        (by rw [hab]; exact pA)
      fst_edge₁ := by rw [hC, hca]; rfl
      fst_edge₂ := by rw [hC, hcb, hab]; rfl
      fst_slid₁ := by
        rw [hab]
        show (D'.edge (C', _)).1 = B'
        rw [hC', hedge']
        exact eC₁
      fst_slid₂ := by
        show (D'.edge (C', _)).1 = A'
        rw [hC', hedge']
        exact eC₂
      isUpper_ne := (hpar M.s M.t M.u _ _ M.t_parity (D.mirrorShift_mod C)
        (D.mirrorShift_mod C)).2.2.1
      isUpper_ne_side := by
        rw [hC, hca]
        exact (hpar M.s M.t M.u _ _ M.t_parity (D.mirrorShift_mod A)
          (D.mirrorShift_mod A)).2.2.2
      isPositive_fst := by rw [hab]; exact pA
      isPositive_edge := by rw [hab]; exact pB
      isPositive_eq := fun c h₁ h₂ => po c h₁ (by rw [hab] at h₂; exact h₂)
      outside := fun c h₁ h₂ h₃ => by
        rw [hab] at h₂
        exact (hag.1 c fun hc => (Finset.mem_insert.1 hc).elim h₁ fun hc =>
          (Finset.mem_insert.1 hc).elim h₂ fun hc => h₃ (Finset.mem_singleton.1 hc)).2
      mem_U := fun c hc => by
        have hc' : c = A ∨ c = B ∨ c = C := by
          rcases List.mem_cons.1 hc with h | hc
          · exact .inl h
          rcases List.mem_cons.1 hc with h | hc
          · exact .inr (.inl (h.trans (congrArg Prod.fst hab)))
          · exact .inr (.inr (List.mem_singleton.1 hc))
        rcases hc' with rfl | rfl | rfl
        exacts [⟨hag.2.1 _ (Finset.mem_insert_self _ _),
            hag.2.2.1 _ (Finset.mem_insert_self _ _)⟩,
          ⟨hag.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            hag.2.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩,
          ⟨hag.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _))),
            hag.2.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)))⟩]
      inside := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        exacts [hold _ sA, hold _ sC₁, hold _ sC₂]
      inside' := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact hnew _ tA
        · show V'.EdgeInside (C', _) U
          rw [hC']
          exact hnew _ tC₁
        · show V'.EdgeInside (C', _) U
          rw [hC']
          exact hnew _ tC₂
      only := fun j hj => by
        obtain ⟨⟨c, i⟩, hi⟩ := r.surjective (C, j)
        obtain ⟨rfl, hij⟩ := Prod.mk.inj hi
        have hCU : V.crossingPoint C ∈ U :=
          hag.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)))
        rcases M.eq_or_eq_of_isSidePoint (honly (C, i) hCU (hi.symm ▸ hj)) with rfl | rfl
        exacts [.inl hij.symm, .inr hij.symm]
      only' := fun j hj => by
        obtain ⟨⟨c, i⟩, hi⟩ := r'.surjective (C', j)
        obtain ⟨rfl, hij⟩ := Prod.mk.inj hi
        have hCU : V'.crossingPoint C' ∈ U :=
          hag.2.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)))
        rcases M.eq_or_eq_of_isSlidSidePoint (honly' (C', i) hCU (hi.symm ▸ hj)) with rfl | rfl
        · exact .inl ((congrArg Prod.snd hi).symm.trans (congrArg Prod.snd
            (hC' (M.u + cornerTurn M.s)).symm))
        · exact .inr ((congrArg Prod.snd hi).symm.trans (congrArg Prod.snd (hC' M.u).symm)) }

/-- The ends of the top, read in the mirror images, are no side points and go with the slide. -/
theorem isTopEnd_mirrorThree (hs : 0 < sin θ) (hs' : 0 < sin θ') {e : Bool}
    {p : MarkedPoint D.toUnorientedDiagram} {p' : MarkedPoint D'.toUnorientedDiagram}
    (hp : F.IsTopEnd V e p) (hp' : F.IsTopEnd V' e p') :
    ∃ u : MarkedPoint D.mirror.toUnorientedDiagram, p = mirrorPoint D u ∧ ¬M.IsSidePoint u ∧
      p' = mirrorPoint D' (M.slidPoint u) := by
  suffices ∃ x : Fin D.numCrossings × Fin 4,
      p = inl (D.rotateSlots (LinkDiagram.mirrorShift D) x) ∧ ¬M.IsSidePoint (inl x) ∧
      p' = inl (D'.rotateSlots (LinkDiagram.mirrorShift D') (M.slideEquiv x)) by
    obtain ⟨x, hx, hside, hx'⟩ := this
    exact ⟨inl x, hx, hside, hx'.trans (congrArg (mirrorPoint D') (M.slidPoint_inl x)).symm⟩
  obtain ⟨eA, -, -⟩ := M.edge_slid_sides
  have cA : M.slideEquiv (M.crossingA, M.s + 2) = (M.samePlace M.crossingA, M.t) :=
    Sum.inl.inj ((M.slidPoint_inl _).symm.trans M.slidPoint_outer.1)
  have cB : M.slideEquiv (M.crossingB, M.t + 2) = (M.samePlace M.crossingB, M.s) :=
    Sum.inl.inj ((M.slidPoint_inl _).symm.trans M.slidPoint_outer.2)
  obtain ⟨-, -, mo⟩ := M.isPositive_samePlace
  have h4 : ∀ v k : Fin 4, v + 2 + k + 2 = v + k ∧ v + k + 2 = v + 2 + k := by decide
  obtain ⟨y, y', rfl, rfl, h⟩ :=
    (hT.isSlidTriangle_mirrorThree hU hm htop).isTopEnd hT hs hs' hp hp'
  set r := D.rotateSlots (LinkDiagram.mirrorShift D) with hr
  set r' := D'.rotateSlots (LinkDiagram.mirrorShift D') with hr'
  let A : Fin D.numCrossings := M.crossingA
  let B : Fin D.numCrossings := M.crossingB
  let A' : Fin D'.numCrossings := M.samePlace M.crossingA
  let B' : Fin D'.numCrossings := M.samePlace M.crossingB
  have hab : D.edge (r (A, M.s)) = r (B, M.t) :=
    (ReidemeisterThreeData.edge_rotateSlots_mirrorShift D _).trans (congrArg r M.edge_ab)
  have hA' : D'.edge (r' (A', M.t + 2)) = r' (B', M.s + 2) :=
    (ReidemeisterThreeData.edge_rotateSlots_mirrorShift D' _).trans (congrArg r' eA)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨h₁, h₂, h₃⟩, rfl⟩
  · exact ⟨(A, M.s + 2), congrArg inl (Prod.ext rfl (h4 _ _).2), M.not_isSidePoint (.inl rfl),
      congrArg inl (Eq.trans (b := r' (A', M.t)) (Prod.ext rfl (h4 _ _).1)
        (congrArg r' cA.symm))⟩
  · exact ⟨(B, M.t + 2),
      congrArg inl ((congrArg D.opposite hab).trans (Prod.ext rfl (h4 _ _).2)),
      M.not_isSidePoint (.inr (.inl rfl)),
      congrArg inl ((congrArg D'.opposite hA').trans (Eq.trans (b := r' (B', M.s))
        (Prod.ext rfl (h4 _ _).1) (congrArg r' cB.symm)))⟩
  · have h₂' : y.1 ≠ B := fun e => h₂ (e.trans (congrArg Prod.fst hab).symm)
    have hk : ∀ k, M.corner k ≠ y.1 := fun k => by
      fin_cases k
      exacts [Ne.symm h₁, Ne.symm h₂', Ne.symm h₃]
    have hs : LinkDiagram.mirrorShift D' (M.samePlace y.1) = LinkDiagram.mirrorShift D y.1 := by
      simp only [LinkDiagram.mirrorShift,
        show D'.isPositive (M.samePlace y.1) = D.isPositive y.1 from
          Bool.not_inj (mo y.1 h₁ h₂')]
    refine ⟨(y.1, y.2 - LinkDiagram.mirrorShift D y.1),
      congrArg inl (Prod.ext rfl (sub_add_cancel _ _).symm),
      M.not_isSidePoint (.inr (.inr hk)), congrArg inl (Eq.trans
        (b := r' (M.samePlace y.1, y.2 - LinkDiagram.mirrorShift D y.1)) (Prod.ext rfl ?_)
        (congrArg r' (M.slideEquiv_of_not
          (x := (y.1, y.2 - LinkDiagram.mirrorShift D y.1)) hk).symm))⟩
    show y.2 = y.2 - LinkDiagram.mirrorShift D y.1 + LinkDiagram.mirrorShift D' (M.samePlace y.1)
    rw [hs, sub_add_cancel]

end MirrorThree

end Link.FarArc.IsTurnPair

end Canon

end
