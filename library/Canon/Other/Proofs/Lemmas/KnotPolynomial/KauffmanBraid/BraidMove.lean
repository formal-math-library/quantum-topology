import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Moves

/-!
# The braid relation as a third move

The three crossings of `σ i σ j σ i`, for neighbouring `i` and `j`, bound a triangle in the
closed-up diagram, and sliding it gives the diagram of `σ j σ i σ j`.
-/

namespace Canon

namespace BraidWord

open BraidGroup UnorientedDiagram

variable {n : ℕ} {w : BraidWord n}

section Gadget

variable {a b c : Fin (n - 1) × Bool}

/-- The place of a letter of the rest below three letters. -/
abbrev shiftThree (k : Fin w.length) : Fin (a :: b :: c :: w).length := k.succ.succ.succ

theorem exists_eq_shiftThree {k : Fin (a :: b :: c :: w).length} (hk : 3 ≤ (k : ℕ)) :
    ∃ t, k = shiftThree t :=
  ⟨⟨k - 3, by have : (k : ℕ) < w.length + 3 := k.isLt; omega⟩,
    Fin.ext (by show (k : ℕ) = k - 3 + 1 + 1 + 1; omega)⟩

/-- The crossing after the lowest of three letters on top in a position. -/
theorem nextCrossing_gadget {d : Fin (a :: b :: c :: w).length} {p : Fin n}
    (hd : Touches (a :: b :: c :: w) d p) (hd3 : (d : ℕ) < 3)
    (hbelow : ∀ t, d < t → (t : ℕ) < 3 → ¬ Touches (a :: b :: c :: w) t p) :
    (∀ k, IsFirst w k p → nextCrossing (a :: b :: c :: w) p d = shiftThree k) ∧
      ((∀ k, ¬ w.Touches k p) → ∀ f, IsFirst (a :: b :: c :: w) f p →
        nextCrossing (a :: b :: c :: w) p d = f) := by
  refine ⟨fun k hk => nextCrossing_eq hd hk.1 (.inl ⟨?_, fun t h₁ h₂ => ?_⟩),
    fun hw f hf => nextCrossing_of_isFirst hd (fun t ht => ?_) hf⟩
  · show (d : ℕ) < (k : ℕ) + 1 + 1 + 1
    omega
  · rcases lt_or_ge (t : ℕ) 3 with h | h
    · exact hbelow t h₁ h
    · obtain ⟨t, rfl⟩ := exists_eq_shiftThree h
      refine hk.2 t ?_
      have : (t : ℕ) + 1 + 1 + 1 < (k : ℕ) + 1 + 1 + 1 := h₂
      exact Fin.lt_def.2 (by omega)
  · rcases lt_or_ge (t : ℕ) 3 with h | h
    · exact hbelow t ht h
    · obtain ⟨t, rfl⟩ := exists_eq_shiftThree h
      exact hw t

/-- The crossing after a letter below three letters on top. -/
theorem nextCrossing_shiftThree {k : Fin w.length} {p : Fin n} (hk : w.Touches k p) :
    (nextCrossing (a :: b :: c :: w) p (shiftThree k) = shiftThree (w.nextCrossing p k)) ∨
      ∃ f, IsFirst (a :: b :: c :: w) f p ∧ (f : ℕ) < 3 ∧ (∀ t, k < t → ¬ w.Touches t p) ∧
        nextCrossing (a :: b :: c :: w) p (shiftThree k) = f := by
  rcases nextCrossing_spec hk with ⟨hlt, -⟩ | ⟨ha, hb⟩
  · have h₁ := nextCrossing_cons_of_lt c hk hlt
    have h₂ : nextCrossing (b :: c :: w) p k.succ.succ = (w.nextCrossing p k).succ.succ :=
      (nextCrossing_cons_of_lt (w := c :: w) b (c := k.succ) hk
        (by rw [h₁]; exact Fin.succ_lt_succ_iff.2 hlt)).trans (congrArg Fin.succ h₁)
    exact .inl ((nextCrossing_cons_of_lt (w := b :: c :: w) a (c := k.succ.succ) hk
      (by rw [h₂]; exact Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hlt))).trans
      (congrArg Fin.succ h₂))
  obtain ⟨f, hf⟩ := exists_isFirst (w := a :: b :: c :: w) ⟨shiftThree k, hk⟩
  have hn := nextCrossing_of_isFirst (w := a :: b :: c :: w) (c := shiftThree k) hk
    (forall_lt_cons (forall_lt_cons (forall_lt_cons ha))) hf
  rcases lt_or_ge (f : ℕ) 3 with h | h
  · exact .inr ⟨f, hf, h, ha, hn⟩
  · obtain ⟨t, rfl⟩ := exists_eq_shiftThree h
    refine .inl (hn.trans (congrArg shiftThree (IsFirst.unique ⟨hf.1, fun s hs => ?_⟩
      ⟨w.touches_nextCrossing hk, hb⟩)))
    exact hf.2 (shiftThree s) (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2
      (Fin.succ_lt_succ_iff.2 hs)))

end Gadget

section Sandwich

variable (a b : Fin (n - 1) × Bool)

/-- The three places of the letters on top. -/
abbrev place₀ : Fin (a :: b :: a :: w).length := ⟨0, Nat.succ_pos _⟩

/-- The second place. -/
abbrev place₁ : Fin (a :: b :: a :: w).length := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩

/-- The third place. -/
abbrev place₂ : Fin (a :: b :: a :: w).length :=
  ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩

variable {a b} {p : Fin n}

theorem nextCrossing_place₀_middle (ha : p = left a.1 ∨ p = right a.1)
    (hb : p = left b.1 ∨ p = right b.1) :
    nextCrossing (a :: b :: a :: w) p (place₀ a b) = place₁ a b :=
  nextCrossing_cons_zero ha (isFirst_cons_zero hb)

theorem nextCrossing_place₀_side (ha : p = left a.1 ∨ p = right a.1)
    (hb : ¬(p = left b.1 ∨ p = right b.1)) :
    nextCrossing (a :: b :: a :: w) p (place₀ a b) = place₂ a b :=
  nextCrossing_cons_zero ha
    (isFirst_cons_succ (not_or.1 hb).1 (not_or.1 hb).2 (isFirst_cons_zero ha))

theorem nextCrossing_place₁_middle (ha : p = left a.1 ∨ p = right a.1)
    (hb : p = left b.1 ∨ p = right b.1) :
    nextCrossing (a :: b :: a :: w) p (place₁ a b) = place₂ a b :=
  nextCrossing_eq hb ha (.inl ⟨Nat.lt_succ_self 1, fun t h₁ h₂ _ => by
    have : (1 : ℕ) < t := h₁
    have : (t : ℕ) < 2 := h₂
    omega⟩)

theorem isFirst_place₁ (ha : ¬(p = left a.1 ∨ p = right a.1))
    (hb : p = left b.1 ∨ p = right b.1) : IsFirst (a :: b :: a :: w) (place₁ a b) p :=
  isFirst_cons_succ (not_or.1 ha).1 (not_or.1 ha).2 (isFirst_cons_zero hb)

theorem forall_below_place₁ (ha : ¬(p = left a.1 ∨ p = right a.1))
    (t : Fin (a :: b :: a :: w).length) (h₁ : place₁ a b < t) (h₂ : (t : ℕ) < 3) :
    ¬ Touches (a :: b :: a :: w) t p := by
  obtain rfl : t = place₂ a b := Fin.ext (by
    have : (1 : ℕ) < t := h₁
    show (t : ℕ) = 2
    omega)
  exact ha

theorem forall_below_place₂ (t : Fin (a :: b :: a :: w).length) (h₁ : place₂ a b < t)
    (h₂ : (t : ℕ) < 3) : ¬ Touches (a :: b :: a :: w) t p := by
  have : (2 : ℕ) < t := h₁
  omega

end Sandwich

/-- Where the slide of the triangle of the braid relation takes the slots of its corners. -/
theorem triangleSlide_apply {D : UnorientedDiagram} {a b c : Fin D.numCrossings} (hab : a ≠ b)
    (hbc : b ≠ c) (hca : c ≠ a) :
    let φ := D.triangleSlide a b c 1 3 1
    φ (c, 0) = (a, 0) ∧ φ (c, 1) = (b, 2) ∧ φ (c, 2) = (a, 2) ∧ φ (c, 3) = (b, 0) ∧
      φ (a, 0) = (c, 0) ∧ φ (a, 1) = (b, 1) ∧ φ (a, 2) = (c, 2) ∧ φ (a, 3) = (b, 3) ∧
      φ (b, 0) = (c, 3) ∧ φ (b, 1) = (a, 1) ∧ φ (b, 2) = (c, 1) ∧ φ (b, 3) = (a, 3) ∧
      ∀ d s, d ≠ a → d ≠ b → d ≠ c → φ (d, s) = (d, s) := by
  intro φ
  simp only [φ, triangleSlide, Equiv.Perm.mul_apply, show (1 : Fin 4) + 1 = 2 from rfl,
    show (1 : Fin 4) + 2 = 3 from rfl, show (1 : Fin 4) + 3 = 0 from rfl,
    show (3 : Fin 4) + 1 = 0 from rfl, show (3 : Fin 4) + 2 = 1 from rfl,
    show (3 : Fin 4) + 3 = 2 from rfl]
  simp +contextual [Equiv.swap_apply_def, hab, hab.symm, hbc, hbc.symm, hca, hca.symm]

/-- The braid relation between positive letters is a third move. -/
theorem isReidemeisterThree_braid {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) (w : BraidWord n) :
    (closureDiagram ((i, true) :: (j, true) :: (i, true) :: w)).toUnorientedDiagram
      |>.IsReidemeisterThree
        (closureDiagram ((j, true) :: (i, true) :: (j, true) :: w)).toUnorientedDiagram := by
  classical
  set W : BraidWord n := (i, true) :: (j, true) :: (i, true) :: w
  set V : BraidWord n := (j, true) :: (i, true) :: (j, true) :: w
  let x₀ : Fin W.length := place₀ (i, true) (j, true)
  let x₁ : Fin W.length := place₁ (i, true) (j, true)
  let x₂ : Fin W.length := place₂ (i, true) (j, true)
  let y₀ : Fin V.length := place₀ (j, true) (i, true)
  let y₁ : Fin V.length := place₁ (j, true) (i, true)
  let y₂ : Fin V.length := place₂ (j, true) (i, true)
  have hm : left j = right i := Fin.ext (by simp [left, right, hij])
  have il : left i = left i ∨ left i = right i := .inl rfl
  have im : right i = left i ∨ right i = right i := .inr rfl
  have jm : right i = left j ∨ right i = right j := .inl hm.symm
  have jr : right j = left j ∨ right j = right j := .inr rfl
  have jl : ¬(left i = left j ∨ left i = right j) := by simp [left, right, Fin.ext_iff]; omega
  have ir : ¬(right j = left i ∨ right j = right i) := by simp [left, right, Fin.ext_iff]; omega
  let e : Fin W.length ≃ Fin V.length := Equiv.swap x₀ x₂
  have e₀ : e x₀ = y₂ := Equiv.swap_apply_left _ _
  have e₁ : e x₁ = y₁ := Equiv.swap_apply_of_ne_of_ne
    (fun h => Nat.one_ne_zero (congrArg Fin.val h))
    (fun h => absurd (congrArg Fin.val h) (show ¬ (1 : ℕ) = 2 by omega))
  have e₂ : e x₂ = y₀ := Equiv.swap_apply_right _ _
  have ek : ∀ k : Fin w.length, e (shiftThree k) = shiftThree k := fun k =>
    Equiv.swap_apply_of_ne_of_ne
      (fun h => absurd (congrArg Fin.val h) (show ¬ (k : ℕ) + 1 + 1 + 1 = 0 by omega))
      (fun h => absurd (congrArg Fin.val h) (show ¬ (k : ℕ) + 1 + 1 + 1 = 2 by omega))
  let φ : Equiv.Perm (Fin W.length × Fin 4) := W.closureDiagram.triangleSlide x₁ x₂ x₀ 1 3 1
  obtain ⟨φ00, φ01, φ02, φ03, φ10, φ11, φ12, φ13, φ20, φ21, φ22, φ23, φrest⟩ :
      φ (x₀, 0) = (x₁, 0) ∧ φ (x₀, 1) = (x₂, 2) ∧ φ (x₀, 2) = (x₁, 2) ∧ φ (x₀, 3) = (x₂, 0) ∧
        φ (x₁, 0) = (x₀, 0) ∧ φ (x₁, 1) = (x₂, 1) ∧ φ (x₁, 2) = (x₀, 2) ∧ φ (x₁, 3) = (x₂, 3) ∧
        φ (x₂, 0) = (x₀, 3) ∧ φ (x₂, 1) = (x₁, 1) ∧ φ (x₂, 2) = (x₀, 1) ∧ φ (x₂, 3) = (x₁, 3) ∧
        ∀ d s, d ≠ x₁ → d ≠ x₂ → d ≠ x₀ → φ (d, s) = (d, s) :=
    triangleSlide_apply (D := W.closureDiagram.toUnorientedDiagram)
      (fun h => absurd (congrArg Fin.val h) (show ¬ (1 : ℕ) = 2 by omega))
      (fun h => absurd (congrArg Fin.val h) (show ¬ (2 : ℕ) = 0 by omega))
      (fun h => absurd (congrArg Fin.val h) (show ¬ (0 : ℕ) = 1 by omega))
  -- the transfer of slots
  let ψ : Fin W.length × Fin 4 → Fin V.length × Fin 4 := fun x => Prod.map e id (φ x)
  have ψk : ∀ (k : Fin w.length) o p,
      ψ (slotOf W (shiftThree k) o p) = slotOf V (shiftThree k) o p := fun k o p =>
    (congrArg (Prod.map e id) (φrest _ _
      (fun h => absurd (congrArg Fin.val h) (show ¬ (k : ℕ) + 1 + 1 + 1 = 1 by omega))
      (fun h => absurd (congrArg Fin.val h) (show ¬ (k : ℕ) + 1 + 1 + 1 = 2 by omega))
      (fun h => absurd (congrArg Fin.val h) (show ¬ (k : ℕ) + 1 + 1 + 1 = 0 by omega)))).trans
      (Prod.ext (ek k) rfl)
  have img : ∀ {x x' : Fin W.length} {y : Fin V.length} {s s' : Fin 4},
      φ (x, s) = (x', s') → e x' = y → ψ (x, s) = (y, s') := fun h h' =>
    (congrArg (Prod.map e id) h).trans (Prod.ext h' rfl)
  have W0l : ∀ o, slotOf W x₀ o (left i) = (x₀, slotAt true o false) := slotOf_left (w := W) x₀
  have W0m : ∀ o, slotOf W x₀ o (right i) = (x₀, slotAt true o true) := slotOf_right (w := W) x₀
  have W1m : ∀ o, slotOf W x₁ o (right i) = (x₁, slotAt true o false) :=
    hm ▸ slotOf_left (w := W) x₁
  have W1r : ∀ o, slotOf W x₁ o (right j) = (x₁, slotAt true o true) := slotOf_right (w := W) x₁
  have W2l : ∀ o, slotOf W x₂ o (left i) = (x₂, slotAt true o false) := slotOf_left (w := W) x₂
  have W2m : ∀ o, slotOf W x₂ o (right i) = (x₂, slotAt true o true) := slotOf_right (w := W) x₂
  have V0m : ∀ o, slotOf V y₀ o (right i) = (y₀, slotAt true o false) :=
    hm ▸ slotOf_left (w := V) y₀
  have V0r : ∀ o, slotOf V y₀ o (right j) = (y₀, slotAt true o true) := slotOf_right (w := V) y₀
  have V1l : ∀ o, slotOf V y₁ o (left i) = (y₁, slotAt true o false) := slotOf_left (w := V) y₁
  have V1m : ∀ o, slotOf V y₁ o (right i) = (y₁, slotAt true o true) := slotOf_right (w := V) y₁
  have V2m : ∀ o, slotOf V y₂ o (right i) = (y₂, slotAt true o false) :=
    hm ▸ slotOf_left (w := V) y₂
  have V2r : ∀ o, slotOf V y₂ o (right j) = (y₂, slotAt true o true) := slotOf_right (w := V) y₂
  -- in each position of the gadget: the highest and lowest crossings on both sides
  have top : ∀ p, (p = left i ∨ p = right i) ∨ (p = left j ∨ p = right j) →
      ∃ f f', IsFirst W f p ∧ IsFirst V f' p ∧
        ψ (slotOf W f false p) = slotOf V f' false p := by
    rintro p ((rfl | rfl) | (rfl | rfl))
    · exact ⟨x₀, y₁, isFirst_cons_zero il, isFirst_place₁ jl il,
        W0l false ▸ V1l false ▸ img φ00 e₁⟩
    · exact ⟨x₀, y₀, isFirst_cons_zero im, isFirst_cons_zero jm,
        W0m false ▸ V0m false ▸ img φ03 e₂⟩
    · rw [hm]
      exact ⟨x₀, y₀, isFirst_cons_zero im, isFirst_cons_zero jm,
        W0m false ▸ V0m false ▸ img φ03 e₂⟩
    · exact ⟨x₁, y₀, isFirst_place₁ ir jr, isFirst_cons_zero jr,
        W1r false ▸ V0r false ▸ img φ13 e₂⟩
  have low : ∀ p (d : Fin W.length) (d' : Fin V.length), W.Touches d p → V.Touches d' p →
      (d : ℕ) < 3 → (d' : ℕ) < 3 →
      (∀ t, d < t → (t : ℕ) < 3 → ¬ W.Touches t p) →
      (∀ t, d' < t → (t : ℕ) < 3 → ¬ V.Touches t p) →
      ((p = left i ∨ p = right i) ∨ (p = left j ∨ p = right j)) →
      ψ (slotOf W (W.nextCrossing p d) false p) = slotOf V (V.nextCrossing p d') false p := by
    intro p d d' hd hd' h3 h3' hW hV hp
    obtain ⟨hw₁, hw₂⟩ := nextCrossing_gadget hd h3 hW
    obtain ⟨hv₁, hv₂⟩ := nextCrossing_gadget hd' h3' hV
    by_cases h : ∃ k, w.Touches k p
    · obtain ⟨k, hk⟩ := exists_isFirst h
      rw [hw₁ k hk, hv₁ k hk]
      exact ψk k false p
    · obtain ⟨f, f', hf, hf', hff⟩ := top p hp
      rw [hw₂ (not_exists.1 h) f hf, hv₂ (not_exists.1 h) f' hf']
      exact hff
  -- the edges, from their lower ends
  have out : ∀ (d : Fin W.length) (d' : Fin V.length) (p q : Fin n), W.Touches d p →
      V.Touches d' q → ψ (slotOf W d true p) = slotOf V d' true q →
      ψ (slotOf W (W.nextCrossing p d) false p) = slotOf V (V.nextCrossing q d') false q →
      ψ (W.closureDiagram.edge (slotOf W d true p)) =
        V.closureDiagram.edge (ψ (slotOf W d true p)) :=
    fun d d' p q hd hd' h₁ h₂ => (congrArg ψ (edge_slotOf_out hd)).trans
      (h₂.trans ((edge_slotOf_out hd').symm.trans (congrArg V.closureDiagram.edge h₁.symm)))
  refine ⟨?_, x₁, x₂, x₀, 1, 3, 1, e, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, fun y => ?_⟩
  · show (Finset.univ.filter fun p => ∀ c, ¬ V.Touches c p).card =
      (Finset.univ.filter fun p => ∀ c, ¬ W.Touches c p).card
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    show (∀ c : Fin (w.length + 3), _) ↔ ∀ c : Fin (w.length + 3), _
    simp only [Fin.forall_fin_succ, Touches, W, V, List.get_eq_getElem, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero, List.getElem_cons_succ, not_or]
    exact ⟨fun ⟨h₁, h₂, _, h₃⟩ => ⟨h₂, h₁, h₂, h₃⟩, fun ⟨h₁, h₂, _, h₃⟩ => ⟨h₂, h₁, h₂, h₃⟩⟩
  · exact fun h => absurd (congrArg Fin.val h) (show ¬ (1 : ℕ) = 2 by omega)
  · exact fun h => absurd (congrArg Fin.val h) (show ¬ (2 : ℕ) = 0 by omega)
  · exact fun h => absurd (congrArg Fin.val h) (show ¬ (0 : ℕ) = 1 by omega)
  · have h := edge_slotOf_out (w := W) (c := x₁) jm
    rw [nextCrossing_place₁_middle im jm] at h
    exact ((congrArg W.closureDiagram.edge (W1m true)).symm.trans h).trans (W2m false)
  · have h := edge_slotOf_next (w := W) (c := x₀) il
    rw [nextCrossing_place₀_side il jl] at h
    exact ((congrArg W.closureDiagram.edge (W2l false)).symm.trans h).trans (W0l true)
  · have h := edge_slotOf_out (w := W) (c := x₀) im
    rw [nextCrossing_place₀_middle im jm] at h
    exact ((congrArg W.closureDiagram.edge (W0m true)).symm.trans h).trans (W1m false)
  refine forall_of_out (w := W)
    (P := fun y => ψ (W.closureDiagram.edge y) = V.closureDiagram.edge (ψ y))
    (fun c p hc => ?_) (fun y hy => ?_) y
  swap
  · exact (congrArg ψ (W.closureEdge_closureEdge y)).trans
      ((congrArg V.closureDiagram.edge hy).trans (V.closureDiagram.edge_edge _)).symm
  rcases lt_or_ge (c : ℕ) 3 with h | h
  · obtain rfl | rfl | rfl : c = x₀ ∨ c = x₁ ∨ c = x₂ := by
      rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 ∨ (c : ℕ) = 2 by omega) with h | h | h
      exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
    · rcases hc with rfl | rfl
      · refine out x₀ y₀ (left i) (right j) il jr (W0l true ▸ V0r true ▸ img φ01 e₂) ?_
        rw [nextCrossing_place₀_side il jl, nextCrossing_place₀_side jr ir]
        exact W2l false ▸ V2r false ▸ img φ20 e₀
      · refine out x₀ y₁ (right i) (right i) im im (W0m true ▸ V1m true ▸ img φ02 e₁) ?_
        rw [nextCrossing_place₀_middle im jm, nextCrossing_place₁_middle jm im]
        exact W1m false ▸ V2m false ▸ img φ10 e₀
    · rcases hc with rfl | rfl
      · refine out x₁ y₀ (left j) (left j) (.inl rfl) (.inl rfl) ?_ ?_ <;> rw [hm]
        · exact W1m true ▸ V0m true ▸ img φ11 e₂
        · rw [nextCrossing_place₁_middle im jm, nextCrossing_place₀_middle jm im]
          exact W2m false ▸ V1m false ▸ img φ23 e₁
      · exact out x₁ y₂ (right j) (right j) jr jr (W1r true ▸ V2r true ▸ img φ12 e₀)
          (low _ _ _ jr jr (show (1 : ℕ) < 3 by omega) (show (2 : ℕ) < 3 by omega)
            (forall_below_place₁ ir) forall_below_place₂
            (.inr jr))
    · rcases hc with rfl | rfl
      · exact out x₂ y₁ (left i) (left i) il il (W2l true ▸ V1l true ▸ img φ21 e₁)
          (low _ _ _ il il (show (2 : ℕ) < 3 by omega) (show (1 : ℕ) < 3 by omega)
            forall_below_place₂ (forall_below_place₁ jl)
            (.inl il))
      · exact out x₂ y₂ (right i) (right i) im jm (W2m true ▸ V2m true ▸ img φ22 e₀)
          (low _ _ _ im jm (show (2 : ℕ) < 3 by omega) (show (2 : ℕ) < 3 by omega)
            forall_below_place₂ forall_below_place₂
            (.inl im))
  · obtain ⟨k, rfl⟩ := exists_eq_shiftThree h
    refine out (shiftThree k) (shiftThree k) p p hc hc (ψk k true p) ?_
    rcases nextCrossing_shiftThree (a := (i, true)) (b := (j, true)) (c := (i, true))
      (w := w) (k := k) (p := p) hc with hn | ⟨f, hf, h3, ha, hn⟩
    · rcases nextCrossing_shiftThree (a := (j, true)) (b := (i, true)) (c := (j, true))
        (w := w) (k := k) (p := p) hc with hn' | ⟨f', hf', h3', ha', hn'⟩
      · rw [hn, hn']
        exact ψk _ false p
      · have hp : (p = left i ∨ p = right i) ∨ (p = left j ∨ p = right j) := by
          obtain rfl | rfl | rfl : f' = y₀ ∨ f' = y₁ ∨ f' = y₂ := by
            rcases (show (f' : ℕ) = 0 ∨ (f' : ℕ) = 1 ∨ (f' : ℕ) = 2 by omega) with h | h | h
            exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
          exacts [.inr hf'.1, .inl hf'.1, .inr hf'.1]
        obtain ⟨g, g', hg, hg', hgg⟩ := top p hp
        rw [nextCrossing_of_isFirst (w := W) hc (forall_lt_cons (forall_lt_cons
          (forall_lt_cons ha'))) hg, nextCrossing_of_isFirst (w := V) (c := shiftThree k) hc
          (forall_lt_cons (forall_lt_cons (forall_lt_cons ha'))) hg']
        exact hgg
    · have hp : (p = left i ∨ p = right i) ∨ (p = left j ∨ p = right j) := by
        obtain rfl | rfl | rfl : f = x₀ ∨ f = x₁ ∨ f = x₂ := by
          rcases (show (f : ℕ) = 0 ∨ (f : ℕ) = 1 ∨ (f : ℕ) = 2 by omega) with h | h | h
          exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
        exacts [.inl hf.1, .inr hf.1, .inl hf.1]
      obtain ⟨g, g', hg, hg', hgg⟩ := top p hp
      rw [hn, hf.unique hg, nextCrossing_of_isFirst (w := V) (c := shiftThree k) hc (forall_lt_cons
        (forall_lt_cons (forall_lt_cons ha))) hg']
      exact hgg

end BraidWord

end Canon
