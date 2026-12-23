import Canon.Other.Proofs.Lemmas.Knot.Flyping.Cut
import Canon.Other.Proofs.Lemmas.Knot.Flyping.GluedTangles

/-!
# The flype of a cut

A cut of a planar code through a crossing and two edges cuts the code into two tangles and the
crossing in a row, so the code with the tangle on the far side turned over and the crossing put
where the edges were cut is obtained from it by one flype. The latter code is described edge by
edge.

## Main results

* `Canon.UnorientedDiagram.FlypeCut.isFlype`
-/

noncomputable section

namespace Canon

open Sum

namespace UnorientedDiagram.FlypeCut

variable {D : UnorientedDiagram} (C : D.FlypeCut)

open UnorientedVirtualTangleDiagram (Fitting singleCrossing)

/-- No edge at the crossing joins two neighbouring slots on one side. -/
theorem edge_k_ne : D.edge (C.c, C.k) ≠ (C.c, C.k + 1) := fun h => C.faceAt_ne <| by
  rw [← D.faceAt_turn_edge (C.c, C.k), h, turn, add_assoc]
  rfl

/-- An edge of the tangle that has an end joins the crossing, the inner crossings and the cut
edges, no two of a kind. -/
theorem edge_kinds_ne (i : Fin 4) (q) (h : C.partner (inr i) = q) :
    ¬ ((i = 0 ∨ i = 3) ∧ (q = inr 0 ∨ q = inr 3)) ∧
      ¬ ((i = 1 ∨ i = 2) ∧ (q = inr 1 ∨ q = inr 2)) := by
  subst h
  have hl := C.label_partner (inr i)
  have hxy' : C.x ≠ D.edge C.y := fun h => by
    have := C.inSide_x
    rw [h, C.inSide_edge_y] at this
    simp at this
  have hxy : D.edge (D.edge C.x) ≠ D.edge C.y := fun h => by
    rw [D.edge_edge] at h
    have := C.inSide_x
    rw [h, C.inSide_edge_y] at this
    simp at this
  constructor <;> rintro ⟨hi | hi, hq | hq⟩ <;> subst hi <;> rw [hq] at hl <;>
    simp only [label, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue] at hl
  all_goals first
    | exact D.edge_ne _ hl.symm
    | exact hxy hl.symm
    | exact hxy (congrArg D.edge hl)
    | exact C.edge_k_ne hl.symm
    | exact C.edge_k_ne ((congrArg D.edge hl).trans (D.edge_edge _))
    | exact hxy' hl
    | exact hxy' hl.symm
    | exact hxy' (by simpa [D.edge_edge] using congrArg D.edge hl)

variable {D' : UnorientedDiagram} (lev : Fin D'.numCrossings × Fin 4 → ℤ)
  (ψ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4)
  (a : Fin 4 → Fin D'.numCrossings × Fin 4)

/-- The label in another code of a place of the tangle on the side. -/
def placeLabel (p : (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4) :
    Fin D'.numCrossings × Fin 4 :=
  Sum.elim (fun z => ψ (C.label (inl z))) a p

/-- The labels in another code go with the edges. -/
theorem placeLabel_partner
    (hI : ∀ z w, D.edge (C.label (inl z)) = C.label (inl w) →
      D'.edge (ψ (C.label (inl z))) = ψ (C.label (inl w)))
    (hE : ∀ z j, D.edge (C.label (inl z)) = C.label (inr j) →
      D'.edge (ψ (C.label (inl z))) = a j)
    (hA : ∀ i j, D.edge (C.label (inr i)) = C.label (inr j) → D'.edge (a i) = a j)
    (p : (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4) :
    C.placeLabel ψ a (C.partner p) = D'.edge (C.placeLabel ψ a p) := by
  have h := (C.label_partner p).symm
  rcases p with z | i <;> rcases hq : C.partner _ with w | j <;> rw [hq] at h
  · exact (hI z w h).symm
  · exact (hE z j h).symm
  · have := hE w i (by rw [← h, D.edge_edge])
    show ψ (C.label (inl w)) = D'.edge (a i)
    rw [← this, D'.edge_edge]
  · exact (hA i j h).symm

/-- On the side the levels of the labels lie behind the heights. -/
theorem placeLabel_behind (hn hm hf : ℤ)
    (hin : ∀ z, lev (ψ (C.label (inl z))) = hm)
    (hlev : hn < hm ∧ hm < hf ∧ (lev (a 1) ≤ hn ∧ lev (a 2) ≤ hn) ∧
        (hf ≤ lev (a 0) ∧ hf ≤ lev (a 3)) ∨
      hf < hm ∧ hm < hn ∧ (hn ≤ lev (a 1) ∧ hn ≤ lev (a 2)) ∧
        (lev (a 0) ≤ hf ∧ lev (a 3) ≤ hf))
    (p : (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4)
    (hp : ∃ i, p = inr i ∨ C.partner p = inr i) :
    let h : (Fin (Fintype.card C.Inner) × Fin 4) ⊕ Fin 4 → ℤ :=
      Sum.elim (fun _ => hm) ![hf, hn, hn, hf]
    lev (C.placeLabel ψ a p) ≤ h p ∧ h p < h (C.partner p) ∨
      h p ≤ lev (C.placeLabel ψ a p) ∧ h (C.partner p) < h p := by
  intro h
  rcases p with z | i
  · obtain ⟨j, hj | hj⟩ := hp
    · simp at hj
    · rw [hj]
      have := hin z
      fin_cases j <;> simp [h, placeLabel] <;> omega
  · rcases hq : C.partner (inr i) with z | j
    · fin_cases i <;> simp [h, placeLabel] <;> omega
    · have := C.edge_kinds_ne i _ hq
      fin_cases i <;> fin_cases j <;> simp [h, placeLabel] at this ⊢ <;> omega

/-- Where the edge at the far end of a cut edge leads, in the other code. -/
theorem edge_far_end
    (hI : ∀ z w, D.edge (C.label (inl z)) = C.label (inl w) →
      D'.edge (ψ (C.label (inl z))) = ψ (C.label (inl w)))
    (hE : ∀ z j, D.edge (C.label (inl z)) = C.label (inr j) →
      D'.edge (ψ (C.label (inl z))) = a j)
    (hA : ∀ i j, D.edge (C.label (inr i)) = C.label (inr j) → D'.edge (a i) = a j)
    (i : Fin 4) (hi : i = 0 ∨ i = 3) :
    (∃ z, D'.edge (a i) = ψ (C.label (inl z))) ∨ ∃ j, (j = 1 ∨ j = 2) ∧ D'.edge (a i) = a j := by
  have h := C.placeLabel_partner ψ a hI hE hA (inr i)
  rcases hq : C.partner (inr i) with z | j <;> rw [hq] at h
  · exact .inl ⟨z, h.symm⟩
  · refine .inr ⟨j, ?_, h.symm⟩
    have := (C.edge_kinds_ne i _ hq).1
    fin_cases j <;> simp_all

/-- It is enough to check the edges from a far end to an end at the crossing. -/
theorem edge_ends (hD : D.IsPlanar)
    (h : ∀ i j, (i = 0 ∨ i = 3) → (j = 1 ∨ j = 2) →
      D.edge (C.label (inr i)) = C.label (inr j) → D'.edge (a i) = a j)
    (i j : Fin 4) (he : D.edge (C.label (inr i)) = C.label (inr j)) : D'.edge (a i) = a j := by
  have hq : C.partner (inr i) = inr j := C.label_injective hD ((C.label_partner _).trans he)
  have hk := C.edge_kinds_ne i _ hq
  have hsymm : (j = 0 ∨ j = 3) → (i = 1 ∨ i = 2) → D'.edge (a i) = a j := fun hj hi => by
    rw [← h j i hj hi (by rw [← he, D.edge_edge]), D'.edge_edge]
  fin_cases i <;> fin_cases j <;> simp at hk hsymm ⊢
  all_goals first
    | exact h _ _ (by decide) (by decide) he
    | exact hsymm

/-- The tangle on the side fitted to a code `D'`: the edges inside go to edges, the four labels
`a` go with the edges at the ends, and the levels are on the two sides. -/
def sideFitting (hD : D.IsPlanar) (hn hm hf : ℤ)
    (hI : ∀ z w, D.edge (C.label (inl z)) = C.label (inl w) →
      D'.edge (ψ (C.label (inl z))) = ψ (C.label (inl w)))
    (hE : ∀ z j, D.edge (C.label (inl z)) = C.label (inr j) →
      D'.edge (ψ (C.label (inl z))) = a j)
    (hA : ∀ i j, D.edge (C.label (inr i)) = C.label (inr j) → D'.edge (a i) = a j)
    (hin : ∀ z, lev (ψ (C.label (inl z))) = hm)
    (hlev : hn < hm ∧ hm < hf ∧ (lev (a 1) ≤ hn ∧ lev (a 2) ≤ hn) ∧
        (hf ≤ lev (a 0) ∧ hf ≤ lev (a 3)) ∨
      hf < hm ∧ hm < hn ∧ (hn ≤ lev (a 1) ∧ hn ≤ lev (a 2)) ∧
        (lev (a 0) ≤ hf ∧ lev (a 3) ≤ hf)) :
    Fitting (C.tangle hD) D' (Fitting.Rising D' lev) :=
  Fitting.ofLevel lev (C.placeLabel ψ a) (Sum.elim (fun _ => hm) ![hf, hn, hn, hf])
    (C.placeLabel_partner ψ a hI hE hA) (C.placeLabel_behind lev ψ a hn hm hf hin hlev)

/-- The crossing between the two tangles, fitted. -/
def crossingFitting (c' : Fin D'.numCrossings) (k : Fin 4) (hl hr : ℤ)
    (hlev : ∀ s, (s = k ∨ s = k + 1) ∧ (lev (c', s) < hl ∧ hl ≤ lev (D'.edge (c', s)) ∨
        hl < lev (c', s) ∧ lev (D'.edge (c', s)) ≤ hl) ∨
      (s = k + 2 ∨ s = k + 3) ∧ (lev (c', s) < hr ∧ hr ≤ lev (D'.edge (c', s)) ∨
        hr < lev (c', s) ∧ lev (D'.edge (c', s)) ≤ hr)) :
    Fitting (singleCrossing (decide (k = 0 ∨ k = 2))) D' (Fitting.Rising D' lev) :=
  let o : Fin 4 := k + 1 + if decide (k = 0 ∨ k = 2) then 1 else 0
  Fitting.ofLevel lev
    (Sum.elim (fun z => (c', z.2 + o)) fun i => D'.edge (c', i + (k + 1)))
    (Sum.elim (fun z => lev (c', z.2 + o)) ![hl, hr, hr, hl])
    (fun p => by
      rcases p with ⟨c, s⟩ | i
      · show D'.edge (c', s + (if decide (k = 0 ∨ k = 2) then 1 else 0) + (k + 1)) =
          D'.edge (c', s + o)
        exact congrArg (fun t => D'.edge (c', t)) (by simp only [o]; abel)
      · show (c', i - (if decide (k = 0 ∨ k = 2) then 1 else 0) + o) =
          D'.edge (D'.edge (c', i + (k + 1)))
        rw [D'.edge_edge]
        exact congrArg (Prod.mk c') (by simp only [o]; abel))
    fun p _ => by
      have key : ∀ (k : Fin 4) (i : Fin 4), ((i + (k + 1) = k ∨ i + (k + 1) = k + 1) →
          i = 3 ∨ i = 0) ∧ ((i + (k + 1) = k + 2 ∨ i + (k + 1) = k + 3) → i = 1 ∨ i = 2) := by
        decide
      have hh : ∀ i : Fin 4, (lev (c', i + (k + 1)) < (![hl, hr, hr, hl] : Fin 4 → ℤ) i ∧
            (![hl, hr, hr, hl] : Fin 4 → ℤ) i ≤ lev (D'.edge (c', i + (k + 1)))) ∨
          ((![hl, hr, hr, hl] : Fin 4 → ℤ) i < lev (c', i + (k + 1)) ∧
            lev (D'.edge (c', i + (k + 1))) ≤ (![hl, hr, hr, hl] : Fin 4 → ℤ) i) := fun i => by
        rcases hlev (i + (k + 1)) with ⟨hs, h⟩ | ⟨hs, h⟩
        · rcases (key k i).1 hs with rfl | rfl <;> exact h
        · rcases (key k i).2 hs with rfl | rfl <;> exact h
      rcases p with ⟨c, s⟩ | i
      · have := hh (s + if decide (k = 0 ∨ k = 2) then 1 else 0)
        rw [show s + (if decide (k = 0 ∨ k = 2) then 1 else 0) + (k + 1) = s + o by
          simp only [o]; abel] at this
        show lev (c', s + o) ≤ lev (c', s + o) ∧ lev (c', s + o) < (![hl, hr, hr, hl] : Fin 4 → ℤ)
              (s + if decide (k = 0 ∨ k = 2) then 1 else 0) ∨
          lev (c', s + o) ≤ lev (c', s + o) ∧ (![hl, hr, hr, hl] : Fin 4 → ℤ)
              (s + if decide (k = 0 ∨ k = 2) then 1 else 0) < lev (c', s + o)
        rcases this with h | h
        exacts [.inl ⟨le_rfl, h.1⟩, .inr ⟨le_rfl, h.1⟩]
      · have e : i - (if decide (k = 0 ∨ k = 2) then 1 else 0) + o = i + (k + 1) := by
          simp only [o]; abel
        show lev (D'.edge (c', i + (k + 1))) ≤ (![hl, hr, hr, hl] : Fin 4 → ℤ) i ∧
            (![hl, hr, hr, hl] : Fin 4 → ℤ) i <
              lev (c', i - (if decide (k = 0 ∨ k = 2) then 1 else 0) + o) ∨
          (![hl, hr, hr, hl] : Fin 4 → ℤ) i ≤ lev (D'.edge (c', i + (k + 1))) ∧
            lev (c', i - (if decide (k = 0 ∨ k = 2) then 1 else 0) + o) <
              (![hl, hr, hr, hl] : Fin 4 → ℤ) i
        rw [e]
        rcases hh i with h | h
        exacts [.inr ⟨h.2, h.1⟩, .inl ⟨h.2, h.1⟩]

/-- Sums the tangle on the side, the crossing and the tangle on the far side, each once. -/
def crossingEquiv : (C.Inner ⊕ C.other.Inner) ⊕ Fin 1 ≃ Fin D.numCrossings :=
  Equiv.ofBijective (Sum.elim (Sum.elim Subtype.val Subtype.val) fun _ => C.c) <| by
    refine ⟨fun p q h => ?_, fun d => ?_⟩
    · rcases p with (⟨d, hd, hs⟩ | ⟨d, hd, hs⟩) | u <;>
        rcases q with (⟨d', hd', hs'⟩ | ⟨d', hd', hs'⟩) | u'
      all_goals simp only [Sum.elim_inl, Sum.elim_inr] at h
      all_goals first
        | exact congrArg inr (Subsingleton.elim (α := Fin 1) _ _)
        | exact absurd h hd
        | exact absurd h.symm hd'
        | (subst h; first | rfl | (simp [FlypeCut.other] at hs hs'; simp_all))
    · by_cases hd : d = C.c
      · exact ⟨inr 0, hd.symm⟩
      · cases hs : C.side d
        · exact ⟨inl (inr ⟨d, hd, by simpa [FlypeCut.other] using hs⟩), rfl⟩
        · exact ⟨inl (inl ⟨d, hd, hs⟩), rfl⟩

/-- Where the edge that goes on from the crossing on the side arrives, in the flyped code. -/
def reachIn (v : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if v = D.edge C.x then (C.c, C.k + 3) else if v = D.edge C.y then (C.c, C.k + 2) else v

/-- Where the edge that goes on from the crossing on the far side arrives, in the flyped code: a
slot on that side is turned over. -/
def reachOut (v : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if v = C.x then (C.c, C.k + 1) else if v = C.y then (C.c, C.k) else (v.1, 1 - v.2)

/-- The level of a slot in the flyped code: the crossing, the side, the far side, the crossing
again. -/
def flypedLevel (z : Fin D.numCrossings × Fin 4) : ℤ :=
  if z.1 = C.c then (if z.2 = C.k ∨ z.2 = C.k + 1 then 6 else 0) else if C.side z.1 then 2 else 4

/-- The level of a slot in the code: the crossing on the side, the side, the far side, the
crossing on the far side. -/
def level (z : Fin D.numCrossings × Fin 4) : ℤ :=
  if z.1 = C.c then (if z.2 = C.k ∨ z.2 = C.k + 1 then 0 else 6) else if C.side z.1 then 2 else 4

theorem other_label_inr (i : Fin 4) : C.other.label (inr i) =
    ![C.x, (C.c, C.k + 3), (C.c, C.k + 2), C.y] i := by
  fin_cases i <;> simp [label, FlypeCut.other, D.edge_edge, add_assoc]

theorem fst_other_label_ne (z) : (C.other.label (inl z)).1 ≠ C.c := (C.other.innerEquiv z.1).2.1

theorem fst_label_ne (z) : (C.label (inl z)).1 ≠ C.c := (C.innerEquiv z.1).2.1

theorem side_label (z) : C.side (C.label (inl z)).1 = true := (C.innerEquiv z.1).2.2

theorem side_other_label (z) : C.side (C.other.label (inl z)).1 = false := by
  have := (C.other.innerEquiv z.1).2.2
  change (!C.side (C.other.label (inl z)).1) = true at this
  simpa using this

/-- The level of a slot on the side. -/
theorem level_inSide {z} (h : D.inSide C.c C.k C.side z = true) :
    C.level z ≤ 2 ∧ (z.1 = C.c → C.level z = 0) := by
  unfold inSide at h
  unfold level
  split_ifs at h ⊢ <;> simp_all

/-- The level of a slot on the far side. -/
theorem level_not_inSide {z} (h : D.inSide C.c C.k C.side z = false) :
    4 ≤ C.level z ∧ (z.1 = C.c → C.level z = 6) := by
  unfold inSide at h
  unfold level
  split_ifs at h ⊢ <;> simp_all

variable {ε : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- The code is the tangle on the side, the crossing and the tangle on the far side in a row. -/
theorem isIso_glued (hD : D.IsPlanar) (hfree : D.numFreeCircles = 0) :
    D.IsIso (((C.tangle hD).sum (singleCrossing (decide (C.k = 0 ∨ C.k = 2)))).sum
      ((C.other.tangle hD).renumberEnds (Equiv.addRight 2))).numeratorClosure := by
  let positive := decide (C.k = 0 ∨ C.k = 2)
  let F₁ := C.sideFitting C.level id (fun i => C.label (inr i)) hD 1 2 3
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun z => by simp [level, C.fst_label_ne z, C.side_label z])
    (.inl ⟨by omega, by omega, ⟨by simp [level, label], by simp [level, label]⟩,
      by have := C.level_not_inSide C.inSide_edge_y; simp [label]; omega,
      by have := C.level_not_inSide C.inSide_edge_x; simp [label]; omega⟩)
  let F₂ := C.other.sideFitting C.level id (fun i => C.other.label (inr i)) hD 5 4 3
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun z => by simp [level, C.fst_other_label_ne z, C.side_other_label z])
    (.inr ⟨by omega, by omega,
      ⟨by simp [other_label_inr, level], by simp [other_label_inr, level]⟩,
      by have := C.level_inSide C.inSide_x; simp [other_label_inr]; omega,
      by have := C.level_inSide C.inSide_y; simp [other_label_inr]; omega⟩)
  have hkink : ∀ j, (j = C.k ∨ j = C.k + 1) → 1 ≤ C.level (D.edge (C.c, j)) := fun j hj => by
    have hne : D.edge (C.c, j) ≠ (C.c, C.k) ∧ D.edge (C.c, j) ≠ (C.c, C.k + 1) := by
      rcases hj with rfl | rfl
      · exact ⟨D.edge_ne _, C.edge_k_ne⟩
      · exact ⟨fun h => C.edge_k_ne (by rw [← h, D.edge_edge]), D.edge_ne _⟩
    obtain ⟨h₁, h₂⟩ := hne
    generalize D.edge (C.c, j) = z at h₁ h₂
    obtain ⟨d, t⟩ := z
    unfold level
    dsimp only
    split_ifs with e₁ e₂ <;> first | omega | (subst e₁; simp_all)
  have hkink' : ∀ j, (j = C.k + 2 ∨ j = C.k + 3) → C.level (D.edge (C.c, j)) ≤ 5 := fun j hj => by
    have hne : D.edge (C.c, j) ≠ (C.c, C.k + 2) ∧ D.edge (C.c, j) ≠ (C.c, C.k + 3) := by
      have h := C.other.edge_k_ne
      simp only [FlypeCut.other, add_assoc] at h
      rcases hj with rfl | rfl
      · exact ⟨D.edge_ne _, h⟩
      · exact ⟨fun h' => h (by rw [← h', D.edge_edge]; rfl), D.edge_ne _⟩
    obtain ⟨h₁, h₂⟩ := hne
    generalize D.edge (C.c, j) = z at h₁ h₂
    obtain ⟨d, t⟩ := z
    have key : ∀ k t : Fin 4, ¬ (t = k ∨ t = k + 1) → t = k + 2 ∨ t = k + 3 := by decide
    unfold level
    dsimp only
    split_ifs with e₁ e₂ <;>
      first | omega | (subst e₁; rcases key _ _ e₂ with rfl | rfl <;> simp_all)
  let X := crossingFitting C.level C.c C.k 1 5 fun s => by
    by_cases hs : s = C.k ∨ s = C.k + 1
    · exact .inl ⟨hs, .inl ⟨by simp [level, hs], hkink s hs⟩⟩
    · have hs' : s = C.k + 2 ∨ s = C.k + 3 :=
        (by decide : ∀ k t : Fin 4, ¬ (t = k ∨ t = k + 1) → t = k + 2 ∨ t = k + 3) _ _ hs
      exact .inr ⟨hs', .inr ⟨by simp [level, hs], hkink' s hs'⟩⟩
  have e30 : ∀ k : Fin 4, 3 + (k + 1) = k ∧ 0 + (k + 1) = k + 1 ∧ 1 + (k + 1) = k + 2 ∧
      2 + (k + 1) = k + 3 := by decide
  obtain ⟨e3, e0, e1, e2⟩ := e30 C.k
  have m₁ : F₁.Meets X 1 0 := ⟨rfl, by show D.edge (C.c, 0 + (C.k + 1)) = _; rw [e0]; rfl⟩
  have m₂ : F₁.Meets X 2 3 := ⟨rfl, by show D.edge (C.c, 3 + (C.k + 1)) = _; rw [e3]; rfl⟩
  let G₂ := F₂.renumberEnds (Equiv.addRight 2)
  have n₁ : (F₁.sum X m₁ m₂).Meets G₂ 1 0 := ⟨rfl, by
    show C.other.label (inr (0 + -2)) = D.edge (D.edge (C.c, 1 + (C.k + 1)))
    rw [D.edge_edge, e1, other_label_inr, show (0 : Fin 4) + -2 = 2 by decide]
    rfl⟩
  have n₂ : (F₁.sum X m₁ m₂).Meets G₂ 2 3 := ⟨rfl, by
    show C.other.label (inr (3 + -2)) = D.edge (D.edge (C.c, 2 + (C.k + 1)))
    rw [D.edge_edge, e2, other_label_inr, show (3 : Fin 4) + -2 = 1 by decide]
    rfl⟩
  let o : Fin 4 := C.k + 1 + if positive then 1 else 0
  let e : Fin (Fintype.card C.Inner + 1 + Fintype.card C.other.Inner) ≃ Fin D.numCrossings :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumFinEquiv.symm.trans (Equiv.sumCongr
        C.innerEquiv (Equiv.refl (Fin 1)))) C.other.innerEquiv)).trans
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans C.crossingEquiv)))
  let r : Fin (Fintype.card C.Inner + 1 + Fintype.card C.other.Inner) → Bool :=
    Fin.addCases (Fin.addCases (fun _ => false) fun _ => decide (o = 2)) fun _ => false
  have ho : o = 0 ∨ o = 2 :=
    (by decide : ∀ k : Fin 4, k + 1 + (if decide (k = 0 ∨ k = 2) then 1 else 0) = 0 ∨
      k + 1 + (if decide (k = 0 ∨ k = 2) then 1 else 0) = 2) C.k
  have hslot : ∀ d s, Fin.addCases (Fin.addCases
        (fun a => ((C.innerEquiv a).1, s)) fun _ => (C.c, s + o))
        (fun a => ((C.other.innerEquiv a).1, s)) d =
      (e d, s + if r d then 2 else 0) := fun d s => by
    refine Fin.addCases (fun d' => Fin.addCases (fun a => ?_) (fun a => ?_) d') (fun a => ?_) d
    · simp [e, r, crossingEquiv] ; rfl
    · simp [e, r, crossingEquiv] ; rfl
    · simp [e, r, crossingEquiv]
      exact ⟨rfl, by rcases ho with h | h <;> simp [h]⟩
  refine Fitting.isIso_numeratorClosure ((F₁.sum X m₁ m₂).sum G₂ n₁ n₂) ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ ?_
    e r fun d s => ?_
  · show C.label (inr 3) = D.edge (C.other.label (inr (2 + -2)))
    rw [other_label_inr]
    rfl
  · show C.other.label (inr (1 + -2)) = D.edge (C.label (inr 0))
    rw [other_label_inr]
    exact (D.edge_edge C.y).symm
  · refine ((F₁.sum X m₁ m₂).numFreeCircles_sum G₂ n₁ n₂).trans ?_
    rw [F₁.numFreeCircles_sum X m₁ m₂]
    exact hfree.symm
  · refine ((F₁.sum X m₁ m₂).sum_label_inl G₂ n₁ n₂ d s).trans (Eq.trans ?_ (hslot d s))
    exact congrArg (fun f : Fin (Fintype.card C.Inner + 1) → Fin D.numCrossings × Fin 4 =>
        Fin.addCases (motive := fun _ => Fin D.numCrossings × Fin 4) f
          (fun a => ((C.other.innerEquiv a).1, s)) d)
      (funext fun a => (F₁.sum_label_inl X m₁ m₂ a s).trans rfl)

/-- The edge that goes on from the crossing on the side arrives on the side, or at a cut edge. -/
theorem edge_slot (j : Fin 4) (hj : j = C.k ∨ j = C.k + 1) :
    (D.edge (C.c, j)).1 ≠ C.c ∧ C.side (D.edge (C.c, j)).1 = true ∨
      D.edge (C.c, j) = D.edge C.x ∨ D.edge (C.c, j) = D.edge C.y := by
  have hs : D.inSide C.c C.k C.side (C.c, j) = true := (C.inSide_slot j).trans (by simpa using hj)
  by_cases h : D.inSide C.c C.k C.side (D.edge (C.c, j)) = true
  · left
    have h₁ : D.edge (C.c, j) ≠ (C.c, C.k) ∧ D.edge (C.c, j) ≠ (C.c, C.k + 1) := by
      rcases hj with rfl | rfl
      · exact ⟨D.edge_ne _, C.edge_k_ne⟩
      · exact ⟨fun h => C.edge_k_ne (by rw [← h, D.edge_edge]), D.edge_ne _⟩
    generalize D.edge (C.c, j) = z at h h₁
    obtain ⟨d, t⟩ := z
    by_cases hd : d = C.c
    · simp [inSide, hd] at h h₁
      rcases h with rfl | rfl <;> simp at h₁
    · exact ⟨hd, (if_neg hd).symm.trans h⟩
  · right
    rcases (C.cut_iff _).1 (by rw [hs]; exact h) with e | e | e | e
    · exact .inl (congrArg D.edge e)
    · exact .inr (congrArg D.edge e)
    · exact absurd (e ▸ hs) (by simp [C.inSide_edge_x])
    · exact absurd (e ▸ hs) (by simp [C.inSide_edge_y])

theorem reachIn_edge (hD : D.IsPlanar) (j : Fin 4) (hj : j = C.k ∨ j = C.k + 1) :
    (D.edge (C.c, j)).1 ≠ C.c ∧ C.side (D.edge (C.c, j)).1 = true ∧
        C.reachIn (D.edge (C.c, j)) = D.edge (C.c, j) ∨
      D.edge (C.c, j) = D.edge C.x ∧ C.reachIn (D.edge (C.c, j)) = (C.c, C.k + 3) ∨
      D.edge (C.c, j) = D.edge C.y ∧ C.reachIn (D.edge (C.c, j)) = (C.c, C.k + 2) := by
  have hxy : D.edge C.y ≠ D.edge C.x := fun h => C.x_ne_y hD (D.edge.injective h).symm
  rcases C.edge_slot j hj with ⟨hc, hs⟩ | h | h
  · have : ∀ z, D.inSide C.c C.k C.side z = false → D.edge (C.c, j) ≠ z := fun z hz h => by
      rw [← h, inSide, if_neg hc, hs] at hz
      simp at hz
    exact .inl ⟨hc, hs, by
      rw [reachIn, if_neg (this _ C.inSide_edge_x), if_neg (this _ C.inSide_edge_y)]⟩
  · exact .inr (.inl ⟨h, by rw [reachIn, if_pos h]⟩)
  · exact .inr (.inr ⟨h, by rw [reachIn, h, if_neg hxy, if_pos rfl]⟩)

theorem reachOut_edge (hD : D.IsPlanar) (j : Fin 4) (hj : j = C.k + 2 ∨ j = C.k + 3) :
    (D.edge (C.c, j)).1 ≠ C.c ∧ C.side (D.edge (C.c, j)).1 = false ∧
        C.reachOut (D.edge (C.c, j)) = ((D.edge (C.c, j)).1, 1 - (D.edge (C.c, j)).2) ∨
      D.edge (C.c, j) = C.x ∧ C.reachOut (D.edge (C.c, j)) = (C.c, C.k + 1) ∨
      D.edge (C.c, j) = C.y ∧ C.reachOut (D.edge (C.c, j)) = (C.c, C.k) := by
  have hxy : C.y ≠ C.x := (C.x_ne_y hD).symm
  have := C.other.edge_slot j (by simpa [FlypeCut.other, add_assoc] using hj)
  change (D.edge (C.c, j)).1 ≠ C.c ∧ (!C.side (D.edge (C.c, j)).1) = true ∨
    D.edge (C.c, j) = D.edge (D.edge C.y) ∨ D.edge (C.c, j) = D.edge (D.edge C.x) at this
  rw [D.edge_edge, D.edge_edge] at this
  rcases this with ⟨hc, hs⟩ | h | h
  · have : ∀ z, D.inSide C.c C.k C.side z = true → D.edge (C.c, j) ≠ z := fun z hz h => by
      rw [← h, inSide, if_neg hc] at hz
      simp [hz] at hs
    exact .inl ⟨hc, by simpa using hs, by
      rw [reachOut, if_neg (this _ C.inSide_x), if_neg (this _ C.inSide_y)]⟩
  · exact .inr (.inr ⟨h, by rw [reachOut, h, if_neg hxy, if_pos rfl]⟩)
  · exact .inr (.inl ⟨h, by rw [reachOut, if_pos h]⟩)

/-- A code with the edges of the flype is the same row, the far tangle turned over before the
crossing. -/
theorem isIso_flyped (hD : D.IsPlanar) (hfree' : D'.numFreeCircles = 0)
    (hin : ∀ z w, z.1 ≠ C.c → C.side z.1 = true → w.1 ≠ C.c → C.side w.1 = true →
      D.edge z = w → D'.edge (ε z.1, z.2) = (ε w.1, w.2))
    (hout : ∀ z w, z.1 ≠ C.c → C.side z.1 = false → w.1 ≠ C.c → C.side w.1 = false →
      D.edge z = w → D'.edge (ε z.1, 1 - z.2) = (ε w.1, 1 - w.2))
    (hx : C.x.1 ≠ C.c → D'.edge (ε C.x.1, C.x.2) = (ε C.c, C.k + 3))
    (hy : C.y.1 ≠ C.c → D'.edge (ε C.y.1, C.y.2) = (ε C.c, C.k + 2))
    (hx' : (D.edge C.x).1 ≠ C.c →
      D'.edge (ε (D.edge C.x).1, 1 - (D.edge C.x).2) = (ε C.c, C.k + 1))
    (hy' : (D.edge C.y).1 ≠ C.c →
      D'.edge (ε (D.edge C.y).1, 1 - (D.edge C.y).2) = (ε C.c, C.k))
    (hacross : ∀ j, (j = C.k ∨ j = C.k + 1) →
      D'.edge (ε (C.reachIn (D.edge (C.c, j))).1, (C.reachIn (D.edge (C.c, j))).2) =
        (ε (C.reachOut (D.edge (C.c, j + 2))).1, (C.reachOut (D.edge (C.c, j + 2))).2)) :
    D'.IsIso (((C.tangle hD).sum
      ((C.other.tangle hD).renumberEnds (Equiv.addRight 2)).turnOver).sum
        (singleCrossing (decide (C.k = 0 ∨ C.k = 2)))).numeratorClosure := by
  let ψ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := fun z => (ε z.1, z.2)
  let ψ' : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := fun z => (ε z.1, 1 - z.2)
  let lev : Fin D'.numCrossings × Fin 4 → ℤ := fun z => C.flypedLevel (ε.symm z.1, z.2)
  let a : Fin 4 → Fin D'.numCrossings × Fin 4 := ![ψ (C.c, C.k + 2),
    ψ (C.reachOut (D.edge (C.c, C.k + 3))), ψ (C.reachOut (D.edge (C.c, C.k + 2))),
    ψ (C.c, C.k + 3)]
  let a' : Fin 4 → Fin D'.numCrossings × Fin 4 := ![ψ (C.c, C.k + 1),
    ψ (C.reachIn (D.edge (C.c, C.k + 1))), ψ (C.reachIn (D.edge (C.c, C.k))),
    ψ (C.c, C.k)]
  have hlev : ∀ z, lev (ψ z) = C.flypedLevel z := fun z => by simp [lev, ψ]
  have e32 : ∀ k : Fin 4, k + 1 + 2 = k + 3 := by decide
  have hk3 := e32 C.k
  have hxy : C.x ≠ C.y := C.x_ne_y hD
  have hedge : D.edge C.x ≠ D.edge C.y := fun h => hxy (D.edge.injective h)
  have hI : ∀ z w, D.edge (C.label (inl z)) = C.label (inl w) →
      D'.edge (ψ (C.label (inl z))) = ψ (C.label (inl w)) := fun z w h =>
    hin _ _ (C.fst_label_ne z) (C.side_label z) (C.fst_label_ne w) (C.side_label w) h
  have hI' : ∀ z w, D.edge (C.other.label (inl z)) = C.other.label (inl w) →
      D'.edge (ψ' (C.other.label (inl z))) = ψ' (C.other.label (inl w)) := fun z w h =>
    hout _ _ (C.fst_other_label_ne z) (C.side_other_label z) (C.fst_other_label_ne w)
      (C.side_other_label w) h
  have hA₀ : ∀ i j, (i = 0 ∨ i = 3) → (j = 1 ∨ j = 2) →
      D.edge (C.label (inr i)) = C.label (inr j) → D'.edge (a i) = a j := fun i j hi hj he => by
    have h₁ := hacross (C.k + 1) (.inr rfl)
    have h₂ := hacross C.k (.inl rfl)
    rw [hk3] at h₁
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [label, D.edge_edge] at he <;> simp [a, ψ]
    all_goals first
      | simpa [← he, reachIn, hedge.symm] using h₁
      | simpa [← he, reachIn, hedge.symm] using h₂
  have hA₀' : ∀ i j, (i = 0 ∨ i = 3) → (j = 1 ∨ j = 2) →
      D.edge (C.other.label (inr i)) = C.other.label (inr j) → D'.edge (a' i) = a' j :=
    fun i j hi hj he => by
    have h₁ := congrArg D'.edge (hacross (C.k + 1) (.inr rfl))
    have h₂ := congrArg D'.edge (hacross C.k (.inl rfl))
    rw [D'.edge_edge] at h₁ h₂
    rw [hk3] at h₁
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [other_label_inr] at he <;> simp [a', ψ]
    all_goals first
      | simpa [← he, D.edge_edge, reachOut, hxy.symm] using h₁.symm
      | simpa [← he, D.edge_edge, reachOut, hxy.symm] using h₂.symm
  have hE : ∀ z j, D.edge (C.label (inl z)) = C.label (inr j) →
      D'.edge (ψ (C.label (inl z))) = a j := fun z j he => by
    have hz : ∀ t, D.inSide C.c C.k C.side t = false → C.label (inl z) ≠ t := fun t ht h => by
      rw [← h, inSide, if_neg (C.fst_label_ne z), C.side_label z] at ht
      simp at ht
    have he' := congrArg D.edge he
    rw [D.edge_edge] at he'
    have h₁ := hacross (C.k + 1) (.inr rfl)
    have h₂ := hacross C.k (.inl rfl)
    rw [hk3] at h₁
    have hc := C.fst_label_ne z
    generalize C.label (inl z) = t at hz he' hc
    fin_cases j <;> simp [label, D.edge_edge] at he' <;> subst he' <;> simp [a, ψ]
    · exact hy hc
    · simpa [reachIn, hz _ C.inSide_edge_x, hz _ C.inSide_edge_y] using h₁
    · simpa [reachIn, hz _ C.inSide_edge_x, hz _ C.inSide_edge_y] using h₂
    · exact hx hc
  have hE' : ∀ z j, D.edge (C.other.label (inl z)) = C.other.label (inr j) →
      D'.edge (ψ' (C.other.label (inl z))) = a' j := fun z j he => by
    have hz : ∀ t, D.inSide C.c C.k C.side t = true → C.other.label (inl z) ≠ t := fun t ht h => by
      rw [← h, inSide, if_neg (C.fst_other_label_ne z), C.side_other_label z] at ht
      simp at ht
    have he' := congrArg D.edge he
    rw [D.edge_edge] at he'
    have h₁ := congrArg D'.edge (hacross (C.k + 1) (.inr rfl))
    have h₂ := congrArg D'.edge (hacross C.k (.inl rfl))
    rw [D'.edge_edge] at h₁ h₂
    rw [hk3] at h₁
    have hc := C.fst_other_label_ne z
    generalize C.other.label (inl z) = t at hz he' hc
    fin_cases j <;> simp [other_label_inr] at he' <;> subst he' <;> simp [a', ψ, ψ']
    · exact hx' hc
    · simpa [reachOut, hz _ C.inSide_x, hz _ C.inSide_y] using h₁.symm
    · simpa [reachOut, hz _ C.inSide_x, hz _ C.inSide_y] using h₂.symm
    · exact hy' hc
  have hA := C.edge_ends a hD hA₀
  have hA' := C.other.edge_ends a' hD hA₀'
  have hne : ∀ k : Fin 4, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 3 ≠ k + 1 := by decide
  obtain ⟨ne₁, ne₂, ne₃, ne₄⟩ := hne C.k
  have hnear : ∀ j, (j = C.k + 2 ∨ j = C.k + 3) →
      3 ≤ lev (ψ (C.reachOut (D.edge (C.c, j)))) := fun j hj => by
    rcases C.reachOut_edge hD j hj with ⟨hc, hs, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [hlev, e] <;> simp [flypedLevel, *]
  have hnear' : ∀ j, (j = C.k ∨ j = C.k + 1) →
      lev (ψ (C.reachIn (D.edge (C.c, j)))) ≤ 3 := fun j hj => by
    rcases C.reachIn_edge hD j hj with ⟨hc, hs, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [hlev, e] <;> simp [flypedLevel, *]
  have hm₂ : ∀ z, lev (ψ (C.label (inl z))) = 2 := fun z => by
    simp [hlev, flypedLevel, C.fst_label_ne z, C.side_label z]
  have hm₄ : ∀ z, lev (ψ' (C.other.label (inl z))) = 4 := fun z => by
    simp [lev, ψ', flypedLevel, C.fst_other_label_ne z, C.side_other_label z]
  let F₁ := C.sideFitting lev ψ a hD 3 2 1 hI hE hA hm₂
    (.inr ⟨by omega, by omega, ⟨hnear _ (.inr rfl), hnear _ (.inl rfl)⟩,
      by simp [a, flypedLevel, *], by simp [a, flypedLevel, *]⟩)
  let F₂ := C.other.sideFitting lev ψ' a' hD 3 4 5 hI' hE' hA' hm₄
    (.inl ⟨by omega, by omega, ⟨hnear' _ (.inr rfl), hnear' _ (.inl rfl)⟩,
      by simp [a', hlev, flypedLevel], by simp [a', hlev, flypedLevel]⟩)
  let G₂ := (F₂.renumberEnds (Equiv.addRight 2)).turnOver
  have hfar : ∀ i, (i = 0 ∨ i = 3) → 1 ≤ lev (D'.edge (a i)) := fun i hi => by
    rcases C.edge_far_end ψ a hI hE hA i hi with ⟨z, e⟩ | ⟨j, rfl | rfl, e⟩ <;> rw [e]
    · rw [hm₂]; omega
    · exact le_trans (by omega) (hnear _ (.inr rfl))
    · exact le_trans (by omega) (hnear _ (.inl rfl))
  have hfar' : ∀ i, (i = 0 ∨ i = 3) → lev (D'.edge (a' i)) ≤ 5 := fun i hi => by
    rcases C.other.edge_far_end ψ' a' hI' hE' hA' i hi with ⟨z, e⟩ | ⟨j, rfl | rfl, e⟩ <;> rw [e]
    · rw [hm₄]; omega
    · exact le_trans (hnear' _ (.inr rfl)) (by omega)
    · exact le_trans (hnear' _ (.inl rfl)) (by omega)
  let X := crossingFitting lev (ε C.c) C.k 5 1 fun s => by
    rcases (by decide : ∀ k s : Fin 4, s = k ∨ s = k + 1 ∨ s = k + 2 ∨ s = k + 3) C.k s with
      rfl | rfl | rfl | rfl
    · exact .inl ⟨.inl rfl, .inr ⟨by simp [lev, flypedLevel], hfar' 3 (.inr rfl)⟩⟩
    · exact .inl ⟨.inr rfl, .inr ⟨by simp [lev, flypedLevel], hfar' 0 (.inl rfl)⟩⟩
    · exact .inr ⟨.inl rfl, .inl ⟨by simp [lev, flypedLevel, *], hfar 0 (.inl rfl)⟩⟩
    · exact .inr ⟨.inr rfl, .inl ⟨by simp [lev, flypedLevel, *], hfar 3 (.inr rfl)⟩⟩
  have e30 : ∀ k : Fin 4, 3 + (k + 1) = k ∧ 0 + (k + 1) = k + 1 ∧ 1 + (k + 1) = k + 2 ∧
      2 + (k + 1) = k + 3 := by decide
  obtain ⟨e3, e0, e1, e2⟩ := e30 C.k
  have m₁ : F₁.Meets G₂ 1 0 := ⟨rfl, by
    show a' 1 = D'.edge (a 1)
    have := congrArg D'.edge (hacross (C.k + 1) (.inr rfl))
    rw [D'.edge_edge, hk3] at this
    exact this⟩
  have m₂ : F₁.Meets G₂ 2 3 := ⟨rfl, by
    show a' 2 = D'.edge (a 2)
    have := congrArg D'.edge (hacross C.k (.inl rfl))
    rw [D'.edge_edge] at this
    exact this⟩
  have n₁ : (F₁.sum G₂ m₁ m₂).Meets X 1 0 :=
    ⟨rfl, by show D'.edge (ε C.c, 0 + (C.k + 1)) = D'.edge (a' 0); rw [e0]; rfl⟩
  have n₂ : (F₁.sum G₂ m₁ m₂).Meets X 2 3 :=
    ⟨rfl, by show D'.edge (ε C.c, 3 + (C.k + 1)) = D'.edge (a' 3); rw [e3]; rfl⟩
  let o : Fin 4 := C.k + 1 + if decide (C.k = 0 ∨ C.k = 2) then 1 else 0
  let e : Fin (Fintype.card C.Inner + Fintype.card C.other.Inner + 1) ≃ Fin D'.numCrossings :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumFinEquiv.symm.trans (Equiv.sumCongr
        C.innerEquiv C.other.innerEquiv)) (Equiv.refl (Fin 1)))).trans (C.crossingEquiv.trans ε)
  let r : Fin (Fintype.card C.Inner + Fintype.card C.other.Inner + 1) → Bool :=
    Fin.addCases (fun _ => false) fun _ => decide (o = 2)
  have ho : o = 0 ∨ o = 2 :=
    (by decide : ∀ k : Fin 4, k + 1 + (if decide (k = 0 ∨ k = 2) then 1 else 0) = 0 ∨
      k + 1 + (if decide (k = 0 ∨ k = 2) then 1 else 0) = 2) C.k
  have hslot : ∀ d s, Fin.addCases (Fin.addCases (fun b => (ε (C.innerEquiv b).1, s))
        fun b => (ε (C.other.innerEquiv b).1, 1 - (1 - s))) (fun _ => (ε C.c, s + o)) d =
      (e d, s + if r d then 2 else 0) := fun d s => by
    refine Fin.addCases (fun d' => Fin.addCases (fun b => ?_) (fun b => ?_) d') (fun b => ?_) d
    all_goals simp [e, r, crossingEquiv]
    all_goals first
      | rfl
      | exact ⟨rfl, by rcases ho with h | h <;> simp [h]⟩
  refine Fitting.isIso_numeratorClosure ((F₁.sum G₂ m₁ m₂).sum X n₁ n₂) ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ ?_
    e r fun d s => ?_
  · show a 3 = D'.edge (D'.edge (ε C.c, 2 + (C.k + 1)))
    rw [D'.edge_edge, e2]
    rfl
  · show D'.edge (ε C.c, 1 + (C.k + 1)) = D'.edge (a 0)
    rw [e1]
    rfl
  · refine ((F₁.sum G₂ m₁ m₂).numFreeCircles_sum X n₁ n₂).trans ?_
    rw [F₁.numFreeCircles_sum G₂ m₁ m₂]
    exact hfree'.symm
  · refine ((F₁.sum G₂ m₁ m₂).sum_label_inl X n₁ n₂ d s).trans (Eq.trans ?_ (hslot d s))
    exact congrArg (fun f : Fin (Fintype.card C.Inner + Fintype.card C.other.Inner) →
          Fin D'.numCrossings × Fin 4 =>
        Fin.addCases (motive := fun _ => Fin D'.numCrossings × Fin 4) f
          (fun _ => (ε C.c, s + o)) d)
      (funext fun b => (F₁.sum_label_inl G₂ m₁ m₂ b s).trans rfl)

/-- A code with one crossing where a cut's two edges were, joined across the cut's crossing and
with the far side turned over, is obtained by a flype. The crossings are renumbered by `ε`; the
edges inside either side are kept, up to the turn. -/
theorem isFlype (hD : D.IsPlanar) (hfree : D.numFreeCircles = 0) (hfree' : D'.numFreeCircles = 0)
    (hin : ∀ z w, z.1 ≠ C.c → C.side z.1 = true → w.1 ≠ C.c → C.side w.1 = true →
      D.edge z = w → D'.edge (ε z.1, z.2) = (ε w.1, w.2))
    (hout : ∀ z w, z.1 ≠ C.c → C.side z.1 = false → w.1 ≠ C.c → C.side w.1 = false →
      D.edge z = w → D'.edge (ε z.1, 1 - z.2) = (ε w.1, 1 - w.2))
    (hx : C.x.1 ≠ C.c → D'.edge (ε C.x.1, C.x.2) = (ε C.c, C.k + 3))
    (hy : C.y.1 ≠ C.c → D'.edge (ε C.y.1, C.y.2) = (ε C.c, C.k + 2))
    (hx' : (D.edge C.x).1 ≠ C.c →
      D'.edge (ε (D.edge C.x).1, 1 - (D.edge C.x).2) = (ε C.c, C.k + 1))
    (hy' : (D.edge C.y).1 ≠ C.c →
      D'.edge (ε (D.edge C.y).1, 1 - (D.edge C.y).2) = (ε C.c, C.k))
    (hacross : ∀ j, (j = C.k ∨ j = C.k + 1) →
      D'.edge (ε (C.reachIn (D.edge (C.c, j))).1, (C.reachIn (D.edge (C.c, j))).2) =
        (ε (C.reachOut (D.edge (C.c, j + 2))).1, (C.reachOut (D.edge (C.c, j + 2))).2)) :
    D.IsFlype D' :=
  ⟨C.tangle hD, (C.other.tangle hD).renumberEnds (Equiv.addRight 2), decide (C.k = 0 ∨ C.k = 2),
    C.isPlanar_tangle hD, (C.other.isPlanar_tangle hD).renumberEnds_addRight 2,
    C.isIso_glued hD hfree, C.isIso_flyped hD hfree' hin hout hx hy hx' hy' hacross⟩

end UnorientedDiagram.FlypeCut

end Canon

end
