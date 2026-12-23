import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCodes
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalReplacement

/-!
# The moves on tangle codes are local

The codes of a kink, of a bigon with one strand over and of a triangle with one side over, each
with its outer slots led to ends. The two sides of a move on codes are, up to isomorphism, the
same outside part with one of these and with what replaces it spliced in.
-/

namespace Canon.VirtualTangleDiagram

open Sum Function

variable {b m : ℕ}

/-- Whether a strand leaves at slot `r` of a crossing of sign `p`. -/
abbrev slotLeaves (p : Bool) (r : Fin 4) : Bool := ![false, p, true, !p] r

/-- The code given by the partner of each slot and the slot at which each end arrives. -/
def ofSlotTable (N : ℕ) (sign : Fin N → Bool) (T : Fin N × Fin 4 → (Fin N × Fin 4) ⊕ Fin m)
    (z : Fin m → Fin N × Fin 4) (h₁ : ∀ a, Sum.elim T (fun j => inl (z j)) (T a) = inl a)
    (h₂ : ∀ j, T (z j) = inr j) (h₃ : ∀ a, T a ≠ inl a)
    (h₄ : ∀ a, Sum.elim (fun a' => slotLeaves (sign a'.1) a'.2)
      (fun _ => !slotLeaves (sign a.1) a.2) (T a) = !slotLeaves (sign a.1) a.2) :
    VirtualTangleDiagram m where
  numCrossings := N
  numFreeCircles := 0
  edge := Involutive.toPerm (Sum.elim T fun j => inl (z j))
    (by rintro (a | j); exacts [h₁ a, h₂ j])
  edge_edge := by rintro (a | j); exacts [h₁ a, h₂ j]
  edge_ne := by rintro (a | j); exacts [h₃ a, inl_ne_inr]
  isPositive := sign
  isInward j := !slotLeaves (sign (z j).1) (z j).2
  edge_outgoing := by
    rintro (a | j)
    · show Sum.elim _ _ (T a) = _
      have h := h₄ a
      rcases hT : T a with a' | j
      · rw [hT] at h; exact h
      · have hz : z j = a := by
          have := h₁ a
          rw [hT] at this
          exact Sum.inl_injective this
        simp [hz]
    · show Sum.elim _ _ (inl (z j)) = _
      simp [slotLeaves]

/-- Which slots of a code given by a table are starts depends on the signs alone. -/
lemma leaves_ofSlotTable {N : ℕ} {sign : Fin N → Bool}
    {T : Fin N × Fin 4 → (Fin N × Fin 4) ⊕ Fin m} {z : Fin m → Fin N × Fin 4} {h₁ h₂ h₃ h₄}
    (a : Fin N × Fin 4) :
    (ofSlotTable N sign T z h₁ h₂ h₃ h₄).leaves (inl a) = slotLeaves (sign a.1) a.2 :=
  rfl

/-- Slot `a` is met when walking from end `j` by edges and straight passages. -/
def IsOnWalk {N : ℕ} (T : Fin N × Fin 4 → (Fin N × Fin 4) ⊕ Fin m) (z : Fin m → Fin N × Fin 4)
    (j : Fin m) (a : Fin N × Fin 4) : Prop :=
  let step := fun y => Sum.elim (fun a => inl (a.1, a.2 + 2)) inr
    (Sum.elim T (fun j => inl (z j)) y)
  ∃ k : Fin 4, step^[(k : ℕ)] (inr j) = inl a ∨
    Sum.elim T (fun j => inl (z j)) (step^[(k : ℕ)] (inr j)) = inl a

instance {N : ℕ} (T : Fin N × Fin 4 → (Fin N × Fin 4) ⊕ Fin m) (z : Fin m → Fin N × Fin 4)
    (j : Fin m) (a : Fin N × Fin 4) : Decidable (IsOnWalk T z j a) := by
  unfold IsOnWalk; infer_instance

/-- A place on the walk from an end is reached by iterating the walk of the code. -/
lemma IsOnWalk.exists_iterate {N : ℕ} {sign : Fin N → Bool}
    {T : Fin N × Fin 4 → (Fin N × Fin 4) ⊕ Fin m} {z : Fin m → Fin N × Fin 4} {h₁ h₂ h₃ h₄}
    {j : Fin m} {a : Fin N × Fin 4} (h : IsOnWalk T z j a) :
    let L := ofSlotTable N sign T z h₁ h₂ h₃ h₄
    ∃ k : Fin 4, (fun y => L.opposite (L.edge y))^[(k : ℕ)] (inr j) = inl a ∨
      L.edge ((fun y => L.opposite (L.edge y))^[(k : ℕ)] (inr j)) = inl a := by
  intro L
  have hstep : (fun y => L.opposite (L.edge y)) = fun y =>
      Sum.elim (fun a => inl (a.1, a.2 + 2)) inr (Sum.elim T (fun j => inl (z j)) y) := by
    funext y
    have : ∀ w, L.opposite w = Sum.elim (fun a => inl (a.1, a.2 + 2)) inr w := by
      rintro (a | i) <;> rfl
    exact this _
  rw [hstep]
  exact h

section Kink

/-- The partners of the slots of a kink at the corner after slot `s`. -/
def kinkSlots (s : Fin 4) (a : Fin 1 × Fin 4) : (Fin 1 × Fin 4) ⊕ Fin 2 :=
  ![inl (0, s + 1), inl (0, s), inr 0, inr 1] (a.2 - s)

/-- The slots of a kink at the ends. -/
def kinkEnds (s : Fin 4) : Fin 2 → Fin 1 × Fin 4 := ![(0, s + 2), (0, s + 3)]

/-- A kink whose loop runs from slot `s` to the next one; this fixes the sign of its crossing. -/
def kinkAt (s : Fin 4) : VirtualTangleDiagram 2 :=
  ofSlotTable 1 (fun _ => decide ((s : ℕ) % 2 = 0)) (kinkSlots s) (kinkEnds s)
    (by revert s; decide) (by revert s; decide) (by revert s; decide) (by revert s; decide)

/-- One end of a kink enters and the other leaves. -/
lemma isInward_kinkAt_one (s : Fin 4) : (kinkAt s).isInward 1 = !(kinkAt s).isInward 0 := by
  revert s; decide

/-- A kink is taken out inside a small disc only. -/
theorem IsReidemeisterOne.exists_splice {D D' : VirtualTangleDiagram b}
    (h : D.IsReidemeisterOne D') :
    ∃ (O : VirtualTangleDiagram (b + 2)) (s : Fin 4)
      (h₁ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (kinkAt s).isInward j)
      (h₂ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (oneStrand ((kinkAt s).isInward 0)).isInward j),
      D.IsIso (splice O (kinkAt s) h₁) ∧
        D'.IsIso (splice O (oneStrand ((kinkAt s).isInward 0)) h₂) := by
  obtain ⟨hin, c, s, e, hk, he, hsign⟩ := h
  have hp : D.isPositive c = decide ((s : ℕ) % 2 = 0) := by
    have hout := D.edge_outgoing (inl (c, s))
    rw [hk] at hout
    revert hout
    exact (by decide : ∀ (p : Bool) (s : Fin 4), slotLeaves p (s + 1) = !slotLeaves p s →
      p = decide ((s : ℕ) % 2 = 0)) _ s
  have hinner : ∀ a a', (kinkAt s).edge (inl a) = inl a' →
      D.edge (inl (c, a.2)) = inl (c, a'.2) := by
    intro a a' ha
    rcases (by decide : ∀ (s : Fin 4) (a a' : Fin 1 × Fin 4), kinkSlots s a = inl a' →
      a.2 = s ∧ a'.2 = s + 1 ∨ a.2 = s + 1 ∧ a'.2 = s) s a a' ha with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ <;>
      rw [ha₁, ha₂]
    · exact hk
    · rw [← hk, D.edge_edge]
  obtain ⟨O, g, H⟩ := exists_isOuterPart (D := D) (L := kinkAt s) (fun _ => c)
    (fun u v _ => Subsingleton.elim (α := Fin 1) u v) (kinkEnds s) (fun j => rfl) hinner
    (fun _ => hp.symm) rfl
  have hstrand : (oneStrand ((kinkAt s).isInward 0)).isInward = (kinkAt s).isInward := by
    funext j
    fin_cases j
    exacts [rfl, (isInward_kinkAt_one s).symm]
  refine ⟨O, s, H.isInward_new, fun j => hstrand.symm ▸ H.isInward_new j, H.isIso, ?_⟩
  refine H.isIso_erasure (L' := oneStrand ((kinkAt s).isInward 0)) he (fun d => ?_) hin hsign rfl
    rfl hstrand ![1, 0] (fun j => rfl) (fun _ => 0) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun j => by fin_cases j <;> simp) ?_
  · exact ⟨fun hd => ⟨(0 : Fin 1), (Finset.mem_singleton.1 hd).symm⟩,
      fun ⟨_, hd⟩ => Finset.mem_singleton.2 hd.symm⟩
  · exact fun a => ((by decide +kernel : ∀ (s : Fin 4) (a : Fin 1 × Fin 4),
      IsOnWalk (kinkSlots s) (kinkEnds s) 0 a) s a).exists_iterate

end Kink

section Bigon

/-- The signs and slots fit a bigon with one side over at both ends. -/
def IsBigonShape (p q : Bool) (s t : Fin 4) : Prop :=
  (s : ℕ) % 2 = (t : ℕ) % 2 ∧ slotLeaves q t = !slotLeaves p s ∧
    slotLeaves q (t + 1) = !slotLeaves p (s + 3)

instance (p q : Bool) (s t : Fin 4) : Decidable (IsBigonShape p q s t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The partners of the slots of a bigon with corners at `s` and `t`. -/
def bigonSlots (s t : Fin 4) (a : Fin 2 × Fin 4) : (Fin 2 × Fin 4) ⊕ Fin 4 :=
  ![![inl (1, t), inr 0, inr 1, inl (1, t + 1)] (a.2 - s),
    ![inl (0, s), inl (0, s + 3), inr 2, inr 3] (a.2 - t)] a.1

/-- The slots of a bigon at the ends, which run round it. -/
def bigonEnds (s t : Fin 4) : Fin 4 → Fin 2 × Fin 4 :=
  ![(0, s + 1), (0, s + 2), (1, t + 2), (1, t + 3)]

/-- A bigon: two crossings of the given signs joined at the slots `s` and `t`, one side over at
both. -/
def bigonAt (p q : Bool) (s t : Fin 4) (h : IsBigonShape p q s t) : VirtualTangleDiagram 4 :=
  ofSlotTable 2 ![p, q] (bigonSlots s t) (bigonEnds s t)
    (by clear h; revert s t; decide +kernel) (by clear h; revert s t; decide +kernel)
    (by clear h; revert s t; decide +kernel) (by revert h; revert p q s t; decide +kernel)

/-- Two strands without crossings, joining the first end to the last and the middle two. -/
def arcsPair (u v : Bool) : VirtualTangleDiagram 4 where
  numCrossings := 0
  numFreeCircles := 0
  edge := ⟨Sum.map id ![3, 2, 1, 0], Sum.map id ![3, 2, 1, 0],
    by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := fun c => c.elim0
  isInward := ![u, v, !v, !u]
  edge_outgoing := by revert u v; decide

/-- Two arcs in the directions of the first two ends of a bigon have the directions of all four. -/
lemma isInward_bigonAt (p q : Bool) (s t : Fin 4) (h : IsBigonShape p q s t) :
    (arcsPair ((bigonAt p q s t h).isInward 0) ((bigonAt p q s t h).isInward 1)).isInward =
      (bigonAt p q s t h).isInward := by
  funext j
  revert j
  revert h; revert p q s t
  decide +kernel

/-- The strand of each slot of a bigon, named by an end. -/
def bigonStrand (s t : Fin 4) (a : Fin 2 × Fin 4) : Fin 4 :=
  ![1, 0, 1, 0] (![a.2 - s, a.2 - t] a.1)

/-- A bigon is taken out inside a small disc only. -/
theorem IsReidemeisterTwo.exists_splice {D D' : VirtualTangleDiagram b}
    (h : D.IsReidemeisterTwo D') :
    ∃ (O : VirtualTangleDiagram (b + 4)) (p q : Bool) (s t : Fin 4) (hs : IsBigonShape p q s t)
      (h₁ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (bigonAt p q s t hs).isInward j)
      (h₂ : ∀ j, O.isInward (Fin.natAdd b j) ≠
        (arcsPair ((bigonAt p q s t hs).isInward 0) ((bigonAt p q s t hs).isInward 1)).isInward j),
      D.IsIso (splice O (bigonAt p q s t hs) h₁) ∧
        D'.IsIso (splice O
          (arcsPair ((bigonAt p q s t hs).isInward 0) ((bigonAt p q s t hs).isInward 1)) h₂) := by
  obtain ⟨hin, c, d, s, t, e, ⟨hcd, he₁, he₂, hpar⟩, he, hsign⟩ := h
  have hs : IsBigonShape (D.isPositive c) (D.isPositive d) s t := by
    have h₁ := D.edge_outgoing (inl (c, s))
    have h₂ := D.edge_outgoing (inl (c, s + 3))
    rw [he₁] at h₁
    rw [he₂] at h₂
    exact ⟨hpar, h₁, h₂⟩
  let ψ : Fin 2 → Fin D.numCrossings := ![c, d]
  have hψ : Injective ψ := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [ψ, hcd, hcd.symm]
  have hinner : ∀ a a', (bigonAt _ _ s t hs).edge (inl a) = inl a' →
      D.edge (inl (ψ a.1, a.2)) = inl (ψ a'.1, a'.2) := by
    intro a a' ha
    have key : ∀ (s t : Fin 4) (a a' : Fin 2 × Fin 4), bigonSlots s t a = inl a' →
        a = (0, s) ∧ a' = (1, t) ∨ a = (0, s + 3) ∧ a' = (1, t + 1) ∨
          a = (1, t) ∧ a' = (0, s) ∨ a = (1, t + 1) ∧ a' = (0, s + 3) := by decide +kernel
    rcases key s t a a' ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he₁
    · exact he₂
    · show D.edge (inl (d, t)) = inl (c, s)
      rw [← he₁, D.edge_edge]
    · show D.edge (inl (d, t + 1)) = inl (c, s + 3)
      rw [← he₂, D.edge_edge]
  obtain ⟨O, g, H⟩ := exists_isOuterPart (D := D) (L := bigonAt _ _ s t hs) ψ hψ (bigonEnds s t)
    (fun j => rfl) hinner
    (fun u => by revert u; show ∀ u : Fin 2, _; intro u; fin_cases u <;> rfl) rfl
  refine ⟨O, _, _, s, t, hs, H.isInward_new,
    fun j => (isInward_bigonAt _ _ s t hs).symm ▸ H.isInward_new j, H.isIso, ?_⟩
  refine H.isIso_erasure he (fun x => ?_) hin hsign rfl rfl (isInward_bigonAt _ _ s t hs)
    ![3, 2, 1, 0] (fun j => rfl) (bigonStrand s t) ?_ ?_ ?_ ?_
  · constructor
    · intro hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨(0 : Fin 2), rfl⟩
      · exact ⟨(1 : Fin 2), (Finset.mem_singleton.1 hx).symm⟩
    · rintro ⟨(u : Fin 2), rfl⟩
      fin_cases u <;> simp [ψ]
  · exact (by decide +kernel : ∀ (s t : Fin 4) (a : Fin 2 × Fin 4),
      bigonStrand s t (a.1, a.2 + 2) = bigonStrand s t a) s t
  · show ∀ a a' : Fin 2 × Fin 4, bigonSlots s t a = inl a' → bigonStrand s t a = bigonStrand s t a'
    exact (by decide +kernel : ∀ (s t : Fin 4) (a a' : Fin 2 × Fin 4),
      bigonSlots s t a = inl a' → bigonStrand s t a = bigonStrand s t a') s t
  · exact (by decide +kernel : ∀ (s t : Fin 4) (j : Fin 4),
      (bigonStrand s t (bigonEnds s t j) = j ∨
          bigonStrand s t (bigonEnds s t j) = ![3, 2, 1, 0] j) ∧
        bigonStrand s t (bigonEnds s t j) =
          bigonStrand s t (bigonEnds s t (![3, 2, 1, 0] j))) s t
  · exact fun a => ((by decide +kernel : ∀ (s t : Fin 4) (a : Fin 2 × Fin 4),
      IsOnWalk (bigonSlots s t) (bigonEnds s t) (bigonStrand s t a) a) s t a).exists_iterate

end Bigon

section Triangle

/-- The signs and slots fit a triangle whose first side is over at both ends. -/
def IsTriangleShape (p q w : Bool) (s t u : Fin 4) : Prop :=
  (s : ℕ) % 2 = 1 ∧ (t : ℕ) % 2 = 1 ∧ slotLeaves q t = !slotLeaves p s ∧
    slotLeaves w u = !slotLeaves q (t + 1) ∧ slotLeaves p (s + 3) = !slotLeaves w (u + 1)

instance (p q w : Bool) (s t u : Fin 4) : Decidable (IsTriangleShape p q w s t u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The partners of the slots of a triangle with corners at `s`, `t` and `u`. -/
def triangleSlots (s t u : Fin 4) (a : Fin 3 × Fin 4) : (Fin 3 × Fin 4) ⊕ Fin 6 :=
  ![![inl (1, t), inr 0, inr 1, inl (2, u + 1)] (a.2 - s),
    ![inl (0, s), inl (2, u), inr 4, inr 5] (a.2 - t),
    ![inl (1, t + 1), inl (0, s + 3), inr 2, inr 3] (a.2 - u)] a.1

/-- The slots of a triangle at the ends, which run round it. -/
def triangleEnds (s t u : Fin 4) : Fin 6 → Fin 3 × Fin 4 :=
  ![(0, s + 1), (0, s + 2), (2, u + 2), (2, u + 3), (1, t + 2), (1, t + 3)]

/-- A triangle: three crossings of the given signs with sides from `s`, `t` and `u`, the first
over at both ends. -/
def triangleAt (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    VirtualTangleDiagram 6 :=
  ofSlotTable 3 ![p, q, w] (triangleSlots s t u) (triangleEnds s t u)
    (by clear h; revert s t u; decide +kernel) (by clear h; revert s t u; decide +kernel)
    (by clear h; revert s t u; decide +kernel) (by revert h; revert p q w s t u; decide +kernel)

/-- How the slots move when the triangle at the crossings `a`, `d`, `c` is slid. -/
def slideSlots {N : ℕ} (a d c : Fin N) (s t u : Fin 4) : Equiv.Perm (Fin N × Fin 4) :=
  Equiv.swap (a, s + 2) (d, t) * Equiv.swap (a, s) (d, t + 2) *
    (Equiv.swap (d, t + 3) (c, u) * Equiv.swap (d, t + 1) (c, u + 2)) *
    (Equiv.swap (c, u + 3) (a, s + 3) * Equiv.swap (c, u + 1) (a, s + 1))

/-- Sliding a triangle keeps which slots are starts. -/
lemma leaves_slideSlots (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u)
    (a : Fin (triangleAt p q w s t u h).numCrossings × Fin 4) :
    (triangleAt p q w s t u h).leaves (inl (slideSlots (N := 3) 0 1 2 s t u a)) =
      (triangleAt p q w s t u h).leaves (inl a) := by
  have key : ∀ (p q w : Bool) (s t u : Fin 4), IsTriangleShape p q w s t u → ∀ a : Fin 3 × Fin 4,
      slotLeaves (![p, q, w] (slideSlots (N := 3) 0 1 2 s t u a).1)
          (slideSlots (N := 3) 0 1 2 s t u a).2 =
        slotLeaves (![p, q, w] a.1) a.2 := by decide +kernel
  exact (leaves_ofSlotTable _).trans ((key p q w s t u h a).trans (leaves_ofSlotTable _).symm)

/-- The slid triangle. -/
def slidTriangle (p q w : Bool) (s t u : Fin 4) (h : IsTriangleShape p q w s t u) :
    VirtualTangleDiagram 6 :=
  (triangleAt p q w s t u h).relabelSlots (slideSlots (N := 3) 0 1 2 s t u)
    (leaves_slideSlots p q w s t u h)

/-- Sliding the triangle with the given corners changes a small disc only. -/
theorem exists_splice_of_isTriangle {D D' : VirtualTangleDiagram b} {a d c : Fin D.numCrossings}
    {s t u : Fin 4} (h : D.IsTriangle a d c s t u) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hfree : D'.numFreeCircles = D.numFreeCircles) (hin : D'.isInward = D.isInward)
    (hsign : ∀ x, D'.isPositive (e x) = D.isPositive x)
    (hedge : ∀ x, Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u (D.edge x)) =
      D'.edge (Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u x))) :
    ∃ (hs : IsTriangleShape (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u)
      (O : VirtualTangleDiagram (b + 6))
      (h₁ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (triangleAt _ _ _ s t u hs).isInward j)
      (h₂ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (slidTriangle _ _ _ s t u hs).isInward j),
      D.IsIso (splice O (triangleAt _ _ _ s t u hs) h₁) ∧
        D'.IsIso (splice O (slidTriangle _ _ _ s t u hs) h₂) := by
  obtain ⟨had, hdc, hca, he₁, he₂, he₃, hs₁, ht₁⟩ := h
  have hs : IsTriangleShape (D.isPositive a) (D.isPositive d) (D.isPositive c) s t u := by
    have h₁ := D.edge_outgoing (inl (a, s))
    have h₂ := D.edge_outgoing (inl (d, t + 1))
    have h₃ := D.edge_outgoing (inl (c, u + 1))
    rw [he₁] at h₁
    rw [he₂] at h₂
    rw [he₃] at h₃
    exact ⟨hs₁, ht₁, h₁, h₂, h₃⟩
  let ψ : Fin 3 → Fin D.numCrossings := ![a, d, c]
  have hψ : Injective ψ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ψ, had, had.symm, hdc, hdc.symm, hca, hca.symm]
  have hinner : ∀ x x', (triangleAt _ _ _ s t u hs).edge (inl x) = inl x' →
      D.edge (inl (ψ x.1, x.2)) = inl (ψ x'.1, x'.2) := by
    intro x x' hx
    have key : ∀ (s t u : Fin 4) (x x' : Fin 3 × Fin 4), triangleSlots s t u x = inl x' →
        (x, x') ∈ [(((0 : Fin 3), s), ((1 : Fin 3), t)), ((0, s + 3), (2, u + 1)),
          ((1, t), (0, s)), ((1, t + 1), (2, u)), ((2, u), (1, t + 1)),
          ((2, u + 1), (0, s + 3))] := by decide +kernel
    have hmem := key s t u x x' hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he₁
    · show D.edge (inl (a, s + 3)) = inl (c, u + 1)
      rw [← he₃, D.edge_edge]
    · show D.edge (inl (d, t)) = inl (a, s)
      rw [← he₁, D.edge_edge]
    · exact he₂
    · show D.edge (inl (c, u)) = inl (d, t + 1)
      rw [← he₂, D.edge_edge]
    · exact he₃
  obtain ⟨O, g, H⟩ := exists_isOuterPart (D := D) (L := triangleAt _ _ _ s t u hs) ψ hψ
    (triangleEnds s t u) (fun j => rfl) hinner
    (fun i => by revert i; show ∀ i : Fin 3, _; intro i; fin_cases i <;> rfl) rfl
  let Ψ : Fin 3 × Fin 4 → Fin D.numCrossings × Fin 4 := fun x => (ψ x.1, x.2)
  have hΨ : Injective Ψ := fun x y h =>
    Prod.ext (hψ (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have H' := H.relabel (D' := D') e (slideSlots (N := 3) 0 1 2 s t u)
    (leaves_slideSlots _ _ _ s t u hs)
    (D.triangleSlide a d c s t u) (fun x => ?_) (fun v r hv => ?_) (fun i => rfl) hedge hsign hin
    hfree
  · exact ⟨hs, O, H.isInward_new, H'.isInward_new, H.isIso, H'.isIso⟩
  · change Fin 3 × Fin 4 at x
    show inl ((_ : Equiv.Perm (Fin D.numCrossings × Fin 4)) (Ψ x)) =
      inl (Ψ (slideSlots (N := 3) 0 1 2 s t u x))
    refine congrArg inl ?_
    simp only [slideSlots, Equiv.Perm.mul_apply, ← hΨ.swap_apply]
    rfl
  · have ha : ∀ r', (v, r) ≠ (a, r') := fun r' h => hv ⟨(0 : Fin 3), (congrArg Prod.fst h).symm⟩
    have hd : ∀ r', (v, r) ≠ (d, r') := fun r' h => hv ⟨(1 : Fin 3), (congrArg Prod.fst h).symm⟩
    have hc : ∀ r', (v, r) ≠ (c, r') := fun r' h => hv ⟨(2 : Fin 3), (congrArg Prod.fst h).symm⟩
    show inl ((_ : Equiv.Perm (Fin D.numCrossings × Fin 4)) (v, r)) = inl (v, r)
    refine congrArg inl ?_
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hc _) (ha _), Equiv.swap_apply_of_ne_of_ne (hc _) (ha _),
      Equiv.swap_apply_of_ne_of_ne (hd _) (hc _), Equiv.swap_apply_of_ne_of_ne (hd _) (hc _),
      Equiv.swap_apply_of_ne_of_ne (ha _) (hd _), Equiv.swap_apply_of_ne_of_ne (ha _) (hd _)]

/-- A triangle is slid inside a small disc only. -/
theorem IsReidemeisterThree.exists_splice {D D' : VirtualTangleDiagram b}
    (h : D.IsReidemeisterThree D') :
    ∃ (O : VirtualTangleDiagram (b + 6)) (p q w : Bool) (s t u : Fin 4)
      (hs : IsTriangleShape p q w s t u)
      (h₁ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (triangleAt p q w s t u hs).isInward j)
      (h₂ : ∀ j, O.isInward (Fin.natAdd b j) ≠ (slidTriangle p q w s t u hs).isInward j),
      D.IsIso (splice O (triangleAt p q w s t u hs) h₁) ∧
        D'.IsIso (splice O (slidTriangle p q w s t u hs) h₂) := by
  obtain ⟨hfree, hin, a, d, c, s, t, u, e, htri, hsign, hedge⟩ := h
  obtain ⟨hs, O, h₁, h₂, hD, hD'⟩ :=
    exists_splice_of_isTriangle htri e hfree hin hsign hedge
  exact ⟨O, _, _, _, s, t, u, hs, h₁, h₂, hD, hD'⟩

end Triangle

end Canon.VirtualTangleDiagram
