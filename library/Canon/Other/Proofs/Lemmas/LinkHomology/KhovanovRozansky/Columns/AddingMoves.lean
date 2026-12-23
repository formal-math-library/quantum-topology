import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MoveStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SwappedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle

/-!
# The column of a first or second move

Over the column of a first or second move, in either direction, the replacement of the column
with passing arcs matched is made by the move.

## Main results

* `LinkCobordism.ColumnCut.isMadeBy_move_one`, `LinkCobordism.ColumnCut.isMadeBy_unmove_one`;
* `LinkCobordism.ColumnCut.isMadeBy_move_two`, `LinkCobordism.ColumnCut.isMadeBy_unmove_two`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky

/-- A replacement turned round twice is the replacement. -/
theorem DiagramMatching.symm_symm {D D' : LinkDiagram} (L : DiagramMatching D D') :
    L.symm.symm = L := by
  cases L
  simp [DiagramMatching.symm]

end LinkHomology.KhovanovRozansky

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r₀ r a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  {s' : Finset (Fin D'.numCrossings)} {e : Fin D.numCrossings → Fin D'.numCrossings}
  {f : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles}
  {sides : List (Fin D'.numCrossings × Fin 4)}

/-- The column of a move forwards has the crossings that the move adds at the last time. -/
theorem IsMoveColumn.isAddition (h : T.IsMoveColumn c r₀ r a b V V')
    (hA : V.AgreesOutside V' (openRoundDisc c r₀) ∅ s' e f)
    (hsurj : ∀ y, y ∉ s' → ∃ x, e x = y)
    (hside : ∀ z ∈ sides, V'.EdgeInside z (openRoundDisc c r₀))
    (hmem : ∀ z ∈ sides, z.1 ∈ s' ∧ (D'.edge z).1 ∈ s')
    (hlast : ∀ z, V'.crossingPoint z.1 ∈ openRoundDisc c r₀ →
      V'.EdgeInside z (closure (openRoundDisc c r₀)) → z ∈ sides ∨ D'.edge z ∈ sides) :
    IsAddition V V' c r₀ r s' e f sides :=
  ⟨hA, hsurj, hside, hmem, hlast, h.subset, h.crossing, h.crossing', h.leaves, h.leaves',
    h.edgeInside', fun x y hxy => (h.runsThrough x y hxy).2,
    h.exists_sweep.elim fun γ hγ => ⟨γ.final, hγ⟩⟩

/-- The column of a move backwards has the crossings that the move adds at the first time. -/
theorem IsMoveColumn.isAddition_symm (h : T.IsMoveColumn c r₀ r a b V' V)
    (hA : V.AgreesOutside V' (openRoundDisc c r₀) ∅ s' e f)
    (hsurj : ∀ y, y ∉ s' → ∃ x, e x = y)
    (hside : ∀ z ∈ sides, V'.EdgeInside z (openRoundDisc c r₀))
    (hmem : ∀ z ∈ sides, z.1 ∈ s' ∧ (D'.edge z).1 ∈ s')
    (hlast : ∀ z, V'.crossingPoint z.1 ∈ openRoundDisc c r₀ →
      V'.EdgeInside z (closure (openRoundDisc c r₀)) → z ∈ sides ∨ D'.edge z ∈ sides) :
    IsAddition V V' c r₀ r s' e f sides :=
  ⟨hA, hsurj, hside, hmem, hlast, h.subset, h.crossing', h.crossing, h.leaves', h.leaves,
    h.edgeInside, fun x y hxy => (h.runsThrough x y hxy).1,
    h.exists_sweep.elim fun γ hγ => ⟨γ.final.symm, fun i z hz => by
      simpa using (hγ (γ.final.symm i) z hz).symm⟩⟩

namespace ColumnCut

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)
  (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))

include hcol hrest

/-- A crossing added to a diagram by a first move is inside and gives one arc. -/
theorem isMove_one {M : ReidemeisterOneData X.diagram Y.diagram}
    (hM : IsAddition X.drawing Y.drawing c r₀ r {M.crossing} M.old
      (fun k => kinkPoint M.crossing M.s k) (ReidemeisterMove.one M).newSides) :
    K.passingReplacement.IsMove (.one M) := by
  have hk : Y.diagram.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
  have hk' : Y.diagram.edge (M.crossing, M.s + 1) = (M.crossing, M.s) := by
    rw [← hk, Y.diagram.edge_edge]
  have hout : ∀ w : Fin Y.diagram.numCrossings × Fin 4,
      w.1 ∈ ({M.crossing} : Finset _) ∧ w ∉ (ReidemeisterMove.one M).newSides ∧
        Y.diagram.edge w ∉ (ReidemeisterMove.one M).newSides ↔
      w.1 = M.crossing ∧ w.2 ≠ M.s ∧ w.2 ≠ M.s + 1 := by
    rintro ⟨x, j⟩
    simp only [Finset.mem_singleton, ReidemeisterMove.newSides, List.mem_singleton]
    refine and_congr_right fun hx => ?_
    subst hx
    refine ⟨fun h => ⟨fun e => h.1 (by rw [e]), fun e => h.2 (by rw [e, hk'])⟩,
      fun h => ⟨fun e => h.1 (congrArg Prod.snd e), fun e => h.2 ?_⟩⟩
    exact congrArg Prod.snd ((Y.diagram.edge_edge _).symm.trans ((congrArg _ e).trans hk))
  have hp := K.isPrescribed_passingReplacement hcol hrest hM
    (point := fun i z => z = kinkPoint M.crossing M.s i) fun i m m' hm hmem => by
      rcases K.outer_of_markLiesOn_circle hcol hrest hM hm hmem with
        ⟨g, hg, hl⟩ | ⟨y, z, hy, hz, hO, -⟩
      · exact ⟨_, hg.symm, hl⟩
      refine ⟨.inl y, hy.symm, ?_⟩
      have hy' : y = (M.crossing, M.s + 2) := by
        unfold kinkPoint at hy
        split at hy
        · exact absurd hy Sum.inr_ne_inl
        · exact (Sum.inl_injective hy).symm
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        hout] at hO
      obtain ⟨-, -, ⟨hz₁, hz₂⟩, hz₃, hz₄⟩ := hO
      have key : z = y ∨ Y.diagram.edge z = y := by
        have hne : (Y.diagram.edge z).2 ≠ z.2 := fun e =>
          Y.diagram.edge_ne z (Prod.ext (hz₃.trans hz₁.symm) e)
        rcases (by decide : ∀ s i j : Fin 4, i ≠ s → i ≠ s + 1 → j ≠ s → j ≠ s + 1 → j ≠ i →
          i = s + 2 ∨ j = s + 2) M.s _ _ hz₂.1 hz₂.2 hz₄.1 hz₄.2 hne with e | e
        exacts [.inl (hy' ▸ Prod.ext hz₁ e), .inr (hy' ▸ Prod.ext hz₃ e)]
      rcases key with rfl | rfl
      exacts [hz, LinkMarking.MarkLiesOn.edge hz]
  have hcount : Nat.card {z : Fin Y.diagram.numCrossings × Fin 4 //
      z.1 ∈ ({M.crossing} : Finset _) ∧ Y.diagram.isOutgoing z = false ∧
        z ∉ (ReidemeisterMove.one M).newSides ∧
          Y.diagram.edge z ∉ (ReidemeisterMove.one M).newSides} = 1 := by
    let F : Bool → Fin 4 → Bool := fun p => ![false, p, true, !p]
    have hshape : F (Y.diagram.isPositive M.crossing) (M.s + 1) =
        !F (Y.diagram.isPositive M.crossing) M.s := by
      have := Y.diagram.isOutgoing_edge (M.crossing, M.s)
      rwa [hk] at this
    refine (Nat.card_congr (β := {j : Fin 4 // F (Y.diagram.isPositive M.crossing) j = false ∧
      j ≠ M.s ∧ j ≠ M.s + 1}) (Equiv.ofBijective (fun j => ⟨(M.crossing, j.1), ?mem⟩)
        ⟨fun j j' h => ?inj, fun ⟨w, hw, ho, hs⟩ => ?surj⟩).symm).trans ?card
    case mem => exact ⟨Finset.mem_singleton_self _, j.2.1, ((hout _).2 ⟨rfl, j.2.2⟩).2⟩
    case inj => exact Subtype.ext (congrArg (fun z => z.1.2) h)
    case surj =>
      obtain ⟨h₁, h₂⟩ := (hout w).1 ⟨hw, hs⟩
      obtain ⟨x, j⟩ := w
      cases h₁
      exact ⟨⟨j, ho, h₂⟩, rfl⟩
    case card =>
      rw [Nat.card_eq_fintype_card]
      exact (by decide : ∀ (p : Bool) (s : Fin 4),
        (![false, p, true, !p] : Fin 4 → Bool) (s + 1) =
            !(![false, p, true, !p] : Fin 4 → Bool) s →
          Fintype.card {j : Fin 4 // (![false, p, true, !p] : Fin 4 → Bool) j = false ∧
            j ≠ s ∧ j ≠ s + 1} = 1) _ _ hshape
  rw [hcount] at hp
  exact hp

/-- Two crossings added to a diagram by a second move are inside and give two arcs. -/
theorem isMove_two {M : ReidemeisterTwoData X.diagram Y.diagram}
    (hM : IsAddition X.drawing Y.drawing c r₀ r {M.crossingA, M.crossingB} M.old M.freeCircle
      (ReidemeisterMove.two M).newSides) :
    K.passingReplacement.IsMove (.two M) := by
  obtain ⟨hne, hA₁, hA₂, hpar⟩ := M.isBigon
  change M.crossingA ≠ M.crossingB at hne
  change Y.diagram.edge (M.crossingA, M.s) = (M.crossingB, M.t) at hA₁
  change Y.diagram.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) at hA₂
  let ψ : Fin 2 → Fin Y.diagram.numCrossings := ![M.crossingA, M.crossingB]
  have hψ : Function.Injective ψ := fun i j h => by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h hne | exact absurd h hne.symm
  have hout : ∀ i j, (ψ i, j) ∉ (ReidemeisterMove.two M).newSides ∧
        Y.diagram.edge (ψ i, j) ∉ (ReidemeisterMove.two M).newSides ↔
      (i, j) ∉ [((0 : Fin 2), M.s), (0, M.s + 3), (1, M.t), (1, M.t + 1)] := by
    intro i j
    have hinj : ∀ i' j', (ψ i, j) = (ψ i', j') ↔ (i, j) = (i', j') := fun i' j' => by
      simp [Prod.ext_iff, hψ.eq_iff]
    have hedge : ∀ u v, Y.diagram.edge u = v →
        (Y.diagram.edge (ψ i, j) = u ↔ (ψ i, j) = v) := fun u v huv =>
      ⟨fun h => (Y.diagram.edge_edge _).symm.trans ((congrArg _ h).trans huv),
        fun h => by rw [h, ← huv, Y.diagram.edge_edge]⟩
    simp only [ReidemeisterMove.newSides, List.mem_cons, List.not_mem_nil, or_false,
      hedge _ _ hA₁, hedge _ _ hA₂]
    simp only [show M.crossingA = ψ 0 from rfl, show M.crossingB = ψ 1 from rfl, hinj, not_or]
    exact and_assoc
  have hmemS : ∀ x, x ∈ ({M.crossingA, M.crossingB} : Finset _) ↔ ∃ i, ψ i = x := fun x => by
    simp [Fin.exists_fin_two, ψ, eq_comm]
  have hcount : Nat.card {z : Fin Y.diagram.numCrossings × Fin 4 //
      z.1 ∈ ({M.crossingA, M.crossingB} : Finset _) ∧ Y.diagram.isOutgoing z = false ∧
        z ∉ (ReidemeisterMove.two M).newSides ∧
          Y.diagram.edge z ∉ (ReidemeisterMove.two M).newSides} = 2 := by
    let p : Fin 2 → Bool := ![Y.diagram.isPositive M.crossingA, Y.diagram.isPositive M.crossingB]
    have hp : ∀ i, Y.diagram.isPositive (ψ i) = p i := fun i => by fin_cases i <;> rfl
    have h₁ := Y.diagram.isOutgoing_edge (M.crossingA, M.s)
    have h₂ := Y.diagram.isOutgoing_edge (M.crossingA, M.s + 3)
    rw [hA₁] at h₁
    rw [hA₂] at h₂
    refine (Nat.card_congr (β := {x : Fin 2 × Fin 4 //
      (![false, p x.1, true, !p x.1] : Fin 4 → Bool) x.2 = false ∧
        x ∉ [((0 : Fin 2), M.s), (0, M.s + 3), (1, M.t), (1, M.t + 1)]})
      (Equiv.ofBijective (fun x => ⟨(ψ x.1.1, x.1.2), ?mem⟩)
        ⟨fun x x' h => ?inj, fun ⟨w, hw, ho, hs⟩ => ?surj⟩).symm).trans ?card
    case mem =>
      refine ⟨(hmemS _).2 ⟨_, rfl⟩, ?_, (hout _ _).2 x.2.2⟩
      unfold LinkDiagram.isOutgoing
      rw [hp]
      exact x.2.1
    case inj =>
      exact Subtype.ext (Prod.ext (hψ (congrArg (fun z => z.1.1) h))
        (congrArg (fun z => z.1.2) h))
    case surj =>
      obtain ⟨i, hi⟩ := (hmemS _).1 hw
      obtain ⟨x, j⟩ := w
      obtain rfl : ψ i = x := hi
      refine ⟨⟨(i, j), ?_, (hout _ _).1 hs⟩, rfl⟩
      rw [← hp]
      exact ho
    case card =>
      rw [Nat.card_eq_fintype_card]
      exact (by decide +kernel : ∀ (q q' : Bool) (s t : Fin 4),
        (![false, q', true, !q'] : Fin 4 → Bool) t =
            !(![false, q, true, !q] : Fin 4 → Bool) s →
        (![false, q', true, !q'] : Fin 4 → Bool) (t + 1) =
            !(![false, q, true, !q] : Fin 4 → Bool) (s + 3) →
          Fintype.card {x : Fin 2 × Fin 4 //
            (![false, (![q, q'] : Fin 2 → Bool) x.1, true, !(![q, q'] : Fin 2 → Bool) x.1] :
              Fin 4 → Bool) x.2 = false ∧
              x ∉ [((0 : Fin 2), s), (0, s + 3), (1, t), (1, t + 1)]} = 2) _ _ _ _ h₁ h₂
  have hp := K.isPrescribed_passingReplacement hcol hrest hM
    (point := fun i z => markedCircle z {M.crossingB} =
      markedCircle (M.freeCircle i) {M.crossingB}) fun i m m' hm hmem => by
    rcases K.outer_of_markLiesOn_circle hcol hrest hM hm hmem with
      ⟨g, hg, hl⟩ | ⟨y, z, hy, hz, hO, huniq⟩
    · exact ⟨.inr g, by rw [hg], hl⟩
    refine ⟨.inl z, ?_, hz⟩
    rw [hy]
    let U := Y.diagram.toUnorientedDiagram
    let C : Fin Y.diagram.numCrossings × Fin 4 → U.Circle {M.crossingB} :=
      U.circleThrough {M.crossingB}
    show C z = C y
    by_contra hzy
    -- the four outer slots and the two slots between them and each other
    have hout' : ∀ w, (w.1 ∈ ({M.crossingA, M.crossingB} : Finset _) ∧
        w ∉ (ReidemeisterMove.two M).newSides ∧
          Y.diagram.edge w ∉ (ReidemeisterMove.two M).newSides) →
        ∃ i j, w = (ψ i, j) ∧
          (i, j) ∉ [((0 : Fin 2), M.s), (0, M.s + 3), (1, M.t), (1, M.t + 1)] := by
      rintro ⟨x, j⟩ ⟨hx, hw⟩
      obtain ⟨i, rfl⟩ := (hmemS x).1 hx
      exact ⟨i, j, rfl, (hout i j).1 hw⟩
    let o : Bool → Fin 2 → Fin Y.diagram.numCrossings × Fin 4 := fun k =>
      if k then ![(M.crossingA, M.s + 1), (M.crossingB, M.t + 3)]
      else ![(M.crossingA, M.s + 2), (M.crossingB, M.t + 2)]
    let side : Bool → Fin 2 → Fin Y.diagram.numCrossings × Fin 4 := fun k =>
      if k then ![(M.crossingA, M.s), (M.crossingB, M.t)]
      else ![(M.crossingA, M.s + 3), (M.crossingB, M.t + 1)]
    have hsp : ∀ k i, U.smoothPartner {M.crossingB} (o k i) = side k i ∧
        U.smoothPartner {M.crossingB} (side k i) = o k i := by
      have hs := M.s_even
      have ht : (M.t : ℕ) % 2 = 0 := hpar ▸ hs
      have e₁ := (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 0 →
        (![1, 0, 3, 2] : Fin 4 → Fin 4) (s + 1) = s ∧
          (![1, 0, 3, 2] : Fin 4 → Fin 4) s = s + 1 ∧
          (![1, 0, 3, 2] : Fin 4 → Fin 4) (s + 2) = s + 3 ∧
          (![1, 0, 3, 2] : Fin 4 → Fin 4) (s + 3) = s + 2) M.s hs
      have e₂ := (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 0 →
        (![3, 2, 1, 0] : Fin 4 → Fin 4) (t + 3) = t ∧
          (![3, 2, 1, 0] : Fin 4 → Fin 4) t = t + 3 ∧
          (![3, 2, 1, 0] : Fin 4 → Fin 4) (t + 1) = t + 2 ∧
          (![3, 2, 1, 0] : Fin 4 → Fin 4) (t + 2) = t + 1) M.t ht
      intro k i
      cases k <;> fin_cases i <;>
        simp [o, side, U, UnorientedDiagram.smoothPartner, hne, e₁, e₂]
    have hse : ∀ k, Y.diagram.edge (side k 0) = side k 1 := by
      rintro (- | -)
      exacts [hA₂, hA₁]
    have hCo : ∀ k i, C (o k i) = C (side k 0) := by
      intro k i
      have hsm : C (o k i) = C (side k i) := by
        rw [← (hsp k i).1]
        exact (U.circleThrough_smoothPartner _ _).symm
      rw [hsm]
      fin_cases i
      · rfl
      · show C (side k 1) = C (side k 0)
        rw [← hse k]
        exact U.circleThrough_edge _ _
    have hcls : ∀ w, (w.1 ∈ ({M.crossingA, M.crossingB} : Finset _) ∧
        w ∉ (ReidemeisterMove.two M).newSides ∧
          Y.diagram.edge w ∉ (ReidemeisterMove.two M).newSides) → ∃ k i, w = o k i := by
      intro w hw
      obtain ⟨i, j, rfl, hij⟩ := hout' w hw
      rcases (by decide : ∀ (s t : Fin 4) (x : Fin 2 × Fin 4),
          x ∉ [((0 : Fin 2), s), (0, s + 3), (1, t), (1, t + 1)] →
            x = (0, s + 1) ∨ x = (1, t + 3) ∨ x = (0, s + 2) ∨ x = (1, t + 2))
          M.s M.t (i, j) hij with e | e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [⟨true, 0, rfl⟩, ⟨true, 1, rfl⟩, ⟨false, 0, rfl⟩, ⟨false, 1, rfl⟩]
    obtain ⟨k, u, rfl⟩ := hcls z (hO _ (by simp))
    obtain ⟨k', v, hez⟩ := hcls (Y.diagram.edge (o k u)) (hO _ (by simp))
    obtain ⟨l, v', rfl⟩ := hcls y (hO _ (by simp))
    have hedgeC : ∀ w, C (Y.diagram.edge w) = C w := fun w => U.circleThrough_edge _ w
    have hkl : k ≠ l := fun h => hzy (by rw [hCo, hCo, h])
    have hkk : k' = k := by
      by_contra hk
      have hl : k' = l := (by decide : ∀ a b c : Bool, a ≠ c → b ≠ a → b = c) k k' l hkl hk
      exact hzy ((hedgeC _).symm.trans (by rw [hez, hCo, hCo, hl]))
    rw [hkk] at hez
    have hvu : v ≠ u := fun h => Y.diagram.edge_ne _ (h ▸ hez)
    -- the circle through the edge at `z` has a free circle, which is that of `i`
    have hoo : ∀ i, Y.diagram.edge (o k i) = o k (1 - i) := by
      intro i
      rcases (by decide : ∀ u v i : Fin 2, v ≠ u → (i = u ∧ 1 - i = v) ∨ (i = v ∧ 1 - i = u))
        u v i hvu with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
      · exact hez
      · rw [← hez, Y.diagram.edge_edge]
    let W : Fin Y.diagram.numCrossings × Fin 4 → Prop := fun w =>
      ∃ i, w = o k i ∨ w = side k i
    have hW : U.stateSetoid {M.crossingB} ≤ Setoid.ker W := by
      have hstep : ∀ w, W w → W (Y.diagram.edge w) ∧ W (U.smoothPartner {M.crossingB} w) := by
        rintro w ⟨i, rfl | rfl⟩
        · exact ⟨⟨_, .inl (hoo i)⟩, i, .inr (hsp k i).1⟩
        · refine ⟨⟨1 - i, .inr ?_⟩, i, .inl (hsp k i).2⟩
          fin_cases i
          · exact hse k
          · show Y.diagram.edge (side k 1) = side k 0
            rw [← hse k, Y.diagram.edge_edge]
      refine Setoid.eqvGen_le ?_
      rintro w w' (rfl | rfl)
      · exact propext ⟨fun h => (hstep w h).1, fun h => by
          have := (hstep _ h).1
          rwa [show Y.diagram.edge (U.edge w) = w from Y.diagram.edge_edge w] at this⟩
      · exact propext ⟨fun h => (hstep w h).2, fun h => by
          simpa [U.smoothPartner_involutive {M.crossingB} w] using (hstep _ h).2⟩
    have hclosed : ∀ w, C w = C (o k u) → W w := fun w hw =>
      (iff_of_eq (Setoid.ker_def.1 (hW ((U.circleThrough_eq_iff _).1 hw.symm)))).1 ⟨u, .inl rfl⟩
    obtain ⟨i', hi'⟩ := (M.freeCircle_range (C (o k u))).2 fun d x hx => by
      obtain ⟨i, hi⟩ := hclosed _ hx
      have hd : oldCrossing M.numCrossings_eq d ∈
          ({M.crossingA, M.crossingB} : Finset _) := by
        rcases hi with e | e <;>
          rw [show oldCrossing M.numCrossings_eq d = _ from congrArg Prod.fst e] <;>
          cases k <;> fin_cases i <;> simp [o, side]
      exact (M.isErasure.2.1 _).1 ⟨d, rfl⟩ hd
    rcases hi'' : M.freeCircle i' with y' | g
    · rw [hi''] at hi'
      obtain ⟨q, q', hq, hq', hqU, hqc⟩ := hM.agrees.2.2.2.1 i'
      rw [hi''] at hq'
      have hqU' : Y.link.shadow q'.1 q'.2 ∉ openRoundDisc c r₀ := by
        rw [show Y.link.shadow q'.1 q'.2 = X.link.shadow q.1 q.2 from
          congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w 0, w 1)) hqc.symm]
        exact hqU
      obtain ⟨i₁, e | e⟩ := hclosed y' hi'
      · have hyz : y' = o k u ∨ y' = Y.diagram.edge (o k u) := by
          rw [hez]
          rcases (by decide : ∀ u v i : Fin 2, v ≠ u → i = u ∨ i = v) u v i₁ hvu with rfl | rfl
          exacts [.inl e, .inr e]
        obtain rfl := huniq i' y' hi'' hyz
        rw [hy] at hi''
        exact hzy (hi'.symm.trans (congrArg C (Sum.inl_injective hi'').symm))
      · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i₁ with rfl | rfl
        · exact hqU' (hM.side y' (by cases k <;> simp [e, side, ReidemeisterMove.newSides]) q' hq')
        · refine hqU' (hM.side (side k 0) (by cases k <;> simp [side, ReidemeisterMove.newSides])
            q' ?_)
          have := Y.drawing.liesOn_edge hq'
          rwa [e, ← hse k, Y.diagram.edge_edge] at this
    · rw [hi''] at hi'
      exact Sum.inr_ne_inl hi'
  rw [hcount] at hp
  exact hp

omit hcol hrest

variable {M : ReidemeisterOneData X.diagram Y.diagram}
  {M₂ : ReidemeisterTwoData X.diagram Y.diagram}

omit K in
private theorem one_facts {U : Set (ℝ × ℝ)}
    (hm : (ReidemeisterMove.one M).IsDrawnOver X.drawing Y.drawing U) :
    X.drawing.AgreesOutside Y.drawing U ∅ {M.crossing} M.old
        (fun k => kinkPoint M.crossing M.s k) ∧
      (∀ y, y ∉ ({M.crossing} : Finset _) → ∃ x, M.old x = y) ∧
      ∀ z ∈ (ReidemeisterMove.one M).newSides,
        z.1 ∈ ({M.crossing} : Finset _) ∧ (Y.diagram.edge z).1 ∈ ({M.crossing} : Finset _) := by
  refine ⟨hm.1, fun y hy => (M.isErasure.2.1 y).2 hy, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  rw [show Y.diagram.edge (M.crossing, M.s) = (M.crossing, M.s + 1) from M.isKink]
  simp

omit K in
private theorem two_facts {U : Set (ℝ × ℝ)}
    (hm : (ReidemeisterMove.two M₂).IsDrawnOver X.drawing Y.drawing U) :
    X.drawing.AgreesOutside Y.drawing U ∅ {M₂.crossingA, M₂.crossingB} M₂.old M₂.freeCircle ∧
      (∀ y, y ∉ ({M₂.crossingA, M₂.crossingB} : Finset _) → ∃ x, M₂.old x = y) ∧
      ∀ z ∈ (ReidemeisterMove.two M₂).newSides,
        z.1 ∈ ({M₂.crossingA, M₂.crossingB} : Finset _) ∧
          (Y.diagram.edge z).1 ∈ ({M₂.crossingA, M₂.crossingB} : Finset _) := by
  refine ⟨hm.1, fun y hy => (M₂.isErasure.2.1 y).2 hy, fun z hz => ?_⟩
  have h₁ : Y.diagram.edge (M₂.crossingA, M₂.s) = (M₂.crossingB, M₂.t) := M₂.isBigon.2.1
  have h₂ : Y.diagram.edge (M₂.crossingA, M₂.s + 3) = (M₂.crossingB, M₂.t + 1) :=
    M₂.isBigon.2.2.1
  simp only [ReidemeisterMove.newSides, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> simp [h₁, h₂]

include hcol hrest

/-- Over the column of a first move the replacement with passing arcs matched is made by it. -/
theorem isMadeBy_move_one
    (hm : (ReidemeisterMove.one M).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b X.drawing Y.drawing) :
    K.passingReplacement.IsMadeBy (.move (.one M)) :=
  have hf := one_facts hm
  K.isMove_one hcol hrest (h.isAddition hf.1 hf.2.1 hm.2.2.1 hf.2.2 hm.2.2.2.2)

/-- Over the column of a second move the replacement with passing arcs matched is made by it. -/
theorem isMadeBy_move_two
    (hm : (ReidemeisterMove.two M₂).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b X.drawing Y.drawing) :
    K.passingReplacement.IsMadeBy (.move (.two M₂)) :=
  have hf := two_facts hm
  K.isMove_two hcol hrest (h.isAddition hf.1 hf.2.1 hm.2.2.1 hf.2.2 hm.2.2.2.2)

omit hcol hrest

variable (K' : T.ColumnCut c r a b Y.drawing X.drawing) (hcol' : T.IsColumn c r a b)
  (hrestY : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ Y.link.image))
  (hrestX : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))

include hcol' hrestY hrestX

omit K in
/-- Over the column of a first move undone the replacement with passing arcs matched is made by
it. -/
theorem isMadeBy_unmove_one
    (hm : (ReidemeisterMove.one M).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b Y.drawing X.drawing) :
    K'.passingReplacement.IsMadeBy (.unmove (.one M)) := by
  have hf := one_facts hm
  show DiagramMatching.IsMove K'.passingReplacement.symm (.one M)
  rw [show K'.passingReplacement = ((K'.swap hcol' hrestY).passingReplacement).symm from
    (K'.replacementWith_sameArcs_swap hcol' hrestY).symm, DiagramMatching.symm_symm]
  exact (K'.swap hcol' hrestY).isMove_one hcol' hrestX
    (h.isAddition_symm hf.1 hf.2.1 hm.2.2.1 hf.2.2 hm.2.2.2.2)

omit K in
/-- Over the column of a second move undone the replacement with passing arcs matched is made by
it. -/
theorem isMadeBy_unmove_two
    (hm : (ReidemeisterMove.two M₂).IsDrawnOver X.drawing Y.drawing (openRoundDisc c r₀))
    (h : T.IsMoveColumn c r₀ r a b Y.drawing X.drawing) :
    K'.passingReplacement.IsMadeBy (.unmove (.two M₂)) := by
  have hf := two_facts hm
  show DiagramMatching.IsMove K'.passingReplacement.symm (.two M₂)
  rw [show K'.passingReplacement = ((K'.swap hcol' hrestY).passingReplacement).symm from
    (K'.replacementWith_sameArcs_swap hcol' hrestY).symm, DiagramMatching.symm_symm]
  exact (K'.swap hcol' hrestY).isMove_two hcol' hrestX
    (h.isAddition_symm hf.1 hf.2.1 hm.2.2.1 hf.2.2 hm.2.2.2.2)

end ColumnCut

end LinkCobordism

end Canon

end
