import Canon.Lemmas.TemperleyLieb.CupCap
import Canon.Lemmas.TemperleyLieb.Interchange

/-!
# Relations between cup–cap pairings

The cup–cap pairing at a given position is unique; juxtaposition with identity strands moves it;
and the last two cup–cap pairings satisfy the Temperley–Lieb relations at the level of pairings
and loop counts.
-/

namespace TemperleyLiebB

open Sum

section

variable {n : ℕ}

/-- A cup–cap pairing at a given position is determined by that position. -/
theorem IsCupCapAt.eq {u v : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    (hv : IsPairing v ∅) {i : ℕ} (h : IsCupCapAt u i) (h' : IsCupCapAt v i) : u = v := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  obtain ⟨_, h1', h2', h3'⟩ := h'
  have e1 : u (inl ⟨i + 1, hi⟩) = v (inl ⟨i + 1, hi⟩) := by
    rw [← h1, hu.1, h1, ← h1', hv.1]
  have e2 : u (inr ⟨i + 1, hi⟩) = v (inr ⟨i + 1, hi⟩) := by
    rw [← h2, hu.1, h2, ← h2', hv.1]
  funext w
  rcases w with k | k
  · by_cases hk : (k : ℕ) = i
    · subst hk
      exact h1.trans h1'.symm
    · by_cases hk' : (k : ℕ) = i + 1
      · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
        rw [this]
        exact e1
      · rw [h3 k hk hk', h3' k hk hk']
  · by_cases hk : (k : ℕ) = i
    · subst hk
      exact h2.trans h2'.symm
    · by_cases hk' : (k : ℕ) = i + 1
      · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
        rw [this]
        exact e2
      · rw [← h3 k hk hk', hu.1, h3 k hk hk', ← h3' k hk hk', hv.1]

/-- Identity strands placed to the right of a cup–cap pairing: a cup–cap pairing at the same
position. -/
theorem IsCupCapAt.tensorPartner_idPartner {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} {i : ℕ}
    (h : IsCupCapAt u i) (b : ℕ) : IsCupCapAt (tensorPartner u (idPartner b)) i := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, ?_, fun k hk hk' => ?_⟩
  · have := tensorPartner_apply u (idPartner b) (inl (inl ⟨i, by omega⟩))
    rw [Sum.map_inl, h1] at this
    exact this
  · have := tensorPartner_apply u (idPartner b) (inl (inr ⟨i, by omega⟩))
    rw [Sum.map_inl, h2] at this
    exact this
  · induction k using Fin.addCases with
    | left k =>
      have := tensorPartner_apply u (idPartner b) (inl (inl k))
      rw [Sum.map_inl, h3 k (by simpa using hk) (by simpa using hk')] at this
      exact this
    | right k =>
      exact tensorPartner_apply u (idPartner b) (inr (inl k))

/-- Identity strands placed to the left of a cup–cap pairing: a cup–cap pairing at the shifted
position. -/
theorem IsCupCapAt.idPartner_tensorPartner {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} {i : ℕ}
    (h : IsCupCapAt u i) (a : ℕ) : IsCupCapAt (tensorPartner (idPartner a) u) (a + i) := by
  obtain ⟨hi, h1, h2, h3⟩ := h
  refine ⟨by omega, ?_, ?_, fun k hk hk' => ?_⟩
  · have := tensorPartner_apply (idPartner a) u (inr (inl ⟨i, by omega⟩))
    rw [Sum.map_inr, h1] at this
    exact this
  · have := tensorPartner_apply (idPartner a) u (inr (inr ⟨i, by omega⟩))
    rw [Sum.map_inr, h2] at this
    exact this
  · induction k using Fin.addCases with
    | left k =>
      exact tensorPartner_apply (idPartner a) u (inl (inl k))
    | right k =>
      have := tensorPartner_apply (idPartner a) u (inr (inl k))
      rw [Sum.map_inr, h3 k (by simp at hk; omega) (by simp at hk'; omega)] at this
      exact this

end

/-- The cup–cap pairing on two strands: the two bottom points are joined, and so are the two top
points. -/
def capCup : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 :=
  Sum.map Fin.rev Fin.rev

/-- `capCup` is a pairing of all the ends. -/
theorem isPairing_capCup : IsPairing capCup ∅ := by
  refine ⟨by decide, fun w => ?_⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  revert w
  decide

/-- `capCup` has its cap and cup at position `0`. -/
theorem isCupCapAt_capCup : IsCupCapAt capCup 0 := by
  refine ⟨by decide, rfl, rfl, fun k hk hk' => ?_⟩
  omega

/-- Stacking a cup–cap pairing on itself closes one loop and gives it back. -/
theorem IsCupCapAt.stack_self {n : ℕ} {u : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    {i : ℕ} (h : IsCupCapAt u i) : stack u u = (u, 1) := by
  obtain ⟨h1, h2⟩ := stack_cupCap hu hu h (fun hi => by obtain ⟨_, _, h2, _⟩ := h; exact h2)
  exact Prod.ext h2 h1

/-- The last two cup–cap pairings on `n + 3` strands satisfy the braid-like relations
`u v u = u` and `v u v = v`, and no loop is closed on the way. -/
theorem stack_cupCap_braid {n : ℕ}
    {u v : Fin (n + 3) ⊕ Fin (n + 3) → Fin (n + 3) ⊕ Fin (n + 3)}
    (hu : IsPairing u ∅) (hv : IsPairing v ∅) (h : IsCupCapAt u (n + 1)) (h' : IsCupCapAt v n) :
    ((stack u v).2 = 0 ∧ stack (stack u v).1 u = (u, 0)) ∧
      ((stack v u).2 = 0 ∧ stack (stack v u).1 v = (v, 0)) := by
  have hT1 : IsPairing (tensorPartner (idPartner 1) capCup) ∅ :=
    isPairing_tensorPartner (isPairing_idPartner 1) isPairing_capCup
  have hT2 : IsPairing (tensorPartner capCup (idPartner 1)) ∅ :=
    isPairing_tensorPartner isPairing_capCup (isPairing_idPartner 1)
  have hI := isPairing_idPartner n
  obtain ⟨i0, i1⟩ := stack_idPartner_left hI
  have hU : u = tensorPartner (idPartner n) (tensorPartner (idPartner 1) capCup) :=
    IsCupCapAt.eq hu (isPairing_tensorPartner hI hT1) h
      ((isCupCapAt_capCup.idPartner_tensorPartner 1).idPartner_tensorPartner n)
  have hV : v = tensorPartner (idPartner n) (tensorPartner capCup (idPartner 1)) :=
    IsCupCapAt.eq hv (isPairing_tensorPartner hI hT2) h'
      ((isCupCapAt_capCup.tensorPartner_idPartner 1).idPartner_tensorPartner n)
  have d1 : (stack (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).2 = 0 := by decide
  have d2 : stack (stack (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).1
      (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) =
      (tensorPartner (idPartner 1) capCup, 0) := by decide
  have d3 : (stack (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).2 = 0 := by decide
  have d4 : stack (stack (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)
      (tensorPartner (idPartner 1) capCup : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3)).1
      (tensorPartner capCup (idPartner 1) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) =
      (tensorPartner capCup (idPartner 1), 0) := by decide
  subst hU hV
  constructor
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hI hI hT1 hT2
    rw [i0, d1] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner hI hI (isPairing_stack hT1 hT2) hT1
    rw [i0, d2] at b1
    rw [i1, d2] at b2
    exact Prod.ext b2 b1
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hI hI hT2 hT1
    rw [i0, d3] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner hI hI (isPairing_stack hT2 hT1) hT2
    rw [i0, d4] at b1
    rw [i1, d4] at b2
    exact Prod.ext b2 b1

/-- Two identity strands placed to the right, one after the other, are the same as two at once. -/
theorem tensorPartner_idPartner_one_one {n : ℕ} (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n) :
    tensorPartner (tensorPartner f (idPartner 1)) (idPartner 1) =
      tensorPartner f (idPartner 2) := by
  have hc : ∀ x : Fin (n + 1 + 1) ⊕ Fin (n + 1 + 1), assocCast n n 1 1 1 1 x = x := by
    rintro (i | j) <;> rfl
  funext w
  have := assocCast_tensorPartner f (idPartner 1) (idPartner 1) w
  rw [hc, hc, tensorPartner_idPartner] at this
  exact this

/-- The last cup–cap pairing on `n + 2` strands commutes with every pairing of the first `n`
strands extended by two identity strands, and no loop is closed. -/
theorem stack_cupCap_comm {n : ℕ} {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hf : IsPairing f ∅)
    {u : Fin (n + 1 + 1) ⊕ Fin (n + 1 + 1) → Fin (n + 1 + 1) ⊕ Fin (n + 1 + 1)}
    (hu : IsPairing u ∅) (h : IsCupCapAt u n) :
    stack (tensorPartner (tensorPartner f (idPartner 1)) (idPartner 1)) u =
        (tensorPartner f capCup, 0) ∧
      stack u (tensorPartner (tensorPartner f (idPartner 1)) (idPartner 1)) =
        (tensorPartner f capCup, 0) := by
  have hI := isPairing_idPartner n
  have hI2 := isPairing_idPartner 2
  have hU : u = tensorPartner (idPartner n) capCup :=
    IsCupCapAt.eq hu (isPairing_tensorPartner hI isPairing_capCup) h
      (isCupCapAt_capCup.idPartner_tensorPartner n)
  subst hU
  rw [tensorPartner_idPartner_one_one]
  constructor
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hf hI hI2 isPairing_capCup
    rw [(stack_idPartner_right hf).1, (stack_idPartner_left isPairing_capCup).1] at a1
    rw [(stack_idPartner_right hf).2, (stack_idPartner_left isPairing_capCup).2] at a2
    exact Prod.ext a2 a1
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hI hf isPairing_capCup hI2
    rw [(stack_idPartner_left hf).1, (stack_idPartner_right isPairing_capCup).1] at a1
    rw [(stack_idPartner_left hf).2, (stack_idPartner_right isPairing_capCup).2] at a2
    exact Prod.ext a2 a1

/-- Two cup–cap pairings at neighbouring positions satisfy the braid-like relations `u v u = u`
and `v u v = v`, and no loop is closed on the way. -/
theorem stack_cupCap_braid_general {n i : ℕ} {u v : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hu : IsPairing u ∅) (hv : IsPairing v ∅) (h : IsCupCapAt u (i + 1)) (h' : IsCupCapAt v i) :
    ((stack u v).2 = 0 ∧ stack (stack u v).1 u = (u, 0)) ∧
      ((stack v u).2 = 0 ∧ stack (stack v u).1 v = (v, 0)) := by
  obtain ⟨b, rfl⟩ : ∃ b, n = i + 3 + b := by
    obtain ⟨hi, -⟩ := h
    exact ⟨n - (i + 3), by omega⟩
  have hT1 : IsPairing (tensorPartner (idPartner 1) capCup) ∅ :=
    isPairing_tensorPartner (isPairing_idPartner 1) isPairing_capCup
  have hT2 : IsPairing (tensorPartner capCup (idPartner 1)) ∅ :=
    isPairing_tensorPartner isPairing_capCup (isPairing_idPartner 1)
  have hI := isPairing_idPartner i
  have hIb := isPairing_idPartner b
  obtain ⟨i0, i1⟩ := stack_idPartner_left hIb
  have hu0 : IsPairing (tensorPartner (idPartner i) (tensorPartner (idPartner 1) capCup)) ∅ :=
    isPairing_tensorPartner hI hT1
  have hv0 : IsPairing (tensorPartner (idPartner i) (tensorPartner capCup (idPartner 1))) ∅ :=
    isPairing_tensorPartner hI hT2
  have cu0 : IsCupCapAt (tensorPartner (idPartner i) (tensorPartner (idPartner 1) capCup))
      (i + 1) := (isCupCapAt_capCup.idPartner_tensorPartner 1).idPartner_tensorPartner i
  have cv0 : IsCupCapAt (tensorPartner (idPartner i) (tensorPartner capCup (idPartner 1))) i :=
    (isCupCapAt_capCup.tensorPartner_idPartner 1).idPartner_tensorPartner i
  obtain ⟨⟨B1, B2⟩, B3, B4⟩ := stack_cupCap_braid (n := i) hu0 hv0 cu0 cv0
  have hU : u = tensorPartner (tensorPartner (idPartner i) (tensorPartner (idPartner 1) capCup))
      (idPartner b) :=
    IsCupCapAt.eq hu (isPairing_tensorPartner hu0 hIb) h (cu0.tensorPartner_idPartner b)
  have hV : v = tensorPartner (tensorPartner (idPartner i) (tensorPartner capCup (idPartner 1)))
      (idPartner b) :=
    IsCupCapAt.eq hv (isPairing_tensorPartner hv0 hIb) h' (cv0.tensorPartner_idPartner b)
  subst hU hV
  constructor
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hu0 hv0 hIb hIb
    rw [i0, B1] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner (isPairing_stack hu0 hv0) hu0 hIb hIb
    rw [i0, B2] at b1
    rw [i1, B2] at b2
    exact Prod.ext b2 b1
  · obtain ⟨a1, a2⟩ := stack_tensorPartner hv0 hu0 hIb hIb
    rw [i0, B3] at a1
    rw [i1] at a2
    refine ⟨a1, ?_⟩
    rw [a2]
    obtain ⟨b1, b2⟩ := stack_tensorPartner (isPairing_stack hv0 hu0) hv0 hIb hIb
    rw [i0, B4] at b1
    rw [i1, B4] at b2
    exact Prod.ext b2 b1

/-- A pairing `w` with an arc joining the top points `i`, `i + 1` is recovered, with no closed
loop, by stacking on it first a neighbouring cup–cap pairing `v` and then the cup–cap pairing `u`
at `i`: in the Temperley–Lieb algebra, `w = u v w` without any power of the loop value. -/
theorem stack_stack_cupCap_of_arc {l n i j : ℕ} {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) {u v : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hu : IsPairing u ∅)
    (hv : IsPairing v ∅) (h : IsCupCapAt u i) (h' : IsCupCapAt v j) (hij : j = i + 1 ∨ i = j + 1)
    (hwi : ∀ hi : i + 1 < n, w (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩) :
    (stack w v).2 = 0 ∧ stack (stack w v).1 u = (w, 0) := by
  have B : ((stack u v).2 = 0 ∧ stack (stack u v).1 u = (u, 0)) ∧ (stack v u).2 = 0 := by
    rcases hij with rfl | rfl
    · obtain ⟨⟨-, -⟩, b3, b4⟩ := stack_cupCap_braid_general hv hu h' h
      obtain ⟨⟨b1, -⟩, -, -⟩ := stack_cupCap_braid_general hv hu h' h
      exact ⟨⟨b3, b4⟩, b1⟩
    · obtain ⟨⟨b1, b2⟩, b3, -⟩ := stack_cupCap_braid_general hu hv h h'
      exact ⟨⟨b1, b2⟩, b3⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := B
  obtain ⟨s1, s2⟩ := stack_cupCap hw hu h hwi
  -- the triple `u, v, u`
  obtain ⟨c1, c2⟩ := stack_assoc hu hv hu
  rw [b1, b2, b3] at c1
  rw [b2] at c2
  have x1 : (stack u (stack v u).1).2 = 0 := by omega
  have x2 : (stack u (stack v u).1).1 = u := c2.symm
  -- the triple `w, u, v u`
  obtain ⟨d1, d2⟩ := stack_assoc hw hu (isPairing_stack hv hu)
  rw [s1, s2, x1, x2, s1] at d1
  rw [s2, x2, s2] at d2
  have y1 : (stack w (stack v u).1).2 = 0 := by omega
  -- the triple `w, v, u`
  obtain ⟨e1, e2⟩ := stack_assoc hw hv hu
  rw [b3, y1] at e1
  rw [d2] at e2
  exact ⟨by omega, Prod.ext e2 (by omega)⟩

end TemperleyLiebB
