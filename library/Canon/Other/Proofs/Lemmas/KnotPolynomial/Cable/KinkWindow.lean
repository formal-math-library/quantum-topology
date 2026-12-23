import Canon.Other.Proofs.Lemmas.KnotPolynomial.CurlCoefficient
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Cable

/-!
# The grid of a kink moved into a box

In the cable of a cut knot diagram with a kink next to the cut, the parallels of the small loop are
cut and closed by a box of nested cups. Starting from the corner of the loop, the crossings of the
grid of the kink move into this box one by one, column by column.
-/

noncomputable section

namespace Canon.CutDiagram

open Finset

variable {N : ℕ}

/-- `K'` is the cut diagram `K` with the kink `c` next to the second end taken out. The loop of
the kink joins the slots `s` and `s + 1`. -/
structure IsKinkRemoval (K K' : CutDiagram) (c : Fin K.numCrossings) (s : Fin 4)
    (e : Fin K'.numCrossings → Fin K.numCrossings) : Prop where
  loop : K.edge (.inl (c, s)) = .inl (c, s + 1)
  end_one : K.edge (.inr 1) = .inl (c, s + 2)
  injective : Function.Injective e
  mem_range : ∀ x, x ∈ Set.range e ↔ x ≠ c
  edge_lift : ∀ x, K.edge (Sum.elim (fun y => .inl (e y.1, y.2)) ![.inr 0, .inl (c, s + 3)] x) =
    Sum.elim (fun y => .inl (e y.1, y.2)) ![.inr 0, .inl (c, s + 3)] (K'.edge x)

variable (K : CutDiagram) {K' : CutDiagram} {c : Fin K.numCrossings} {s : Fin 4}
  {e : Fin K'.numCrossings → Fin K.numCrossings}

/-- The points of the cable with a second box at the loop of a kink. -/
abbrev WindowPoint (N : ℕ) : Type :=
  (((Fin K.numCrossings × Fin N × Fin N) × Fin 4) ⊕ (Fin N ⊕ Fin N)) ⊕ (Fin 0 ⊕ Fin (N + N))

/-- The points of the cable, without the empty summand. -/
def outerEquiv (N : ℕ) : K.CablePoint N ≃
    ((Fin K.numCrossings × Fin N × Fin N) × Fin 4) ⊕ (Fin N ⊕ Fin N) :=
  Equiv.sumCongr (Equiv.sumEmpty _ _) (Equiv.refl _)

/-- A port among the points of the window. -/
def windowPort (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (p : Fin N) : K.WindowPoint N :=
  .inl (K.outerEquiv N (K.port x p))

/-- A top end of the second box. -/
def windowEnd (i : Fin (N + N)) : K.WindowPoint N := .inr (.inr i)

variable (c s) in
/-- The exchange of the ports on one side of the loop with the matching ends of the second box. -/
def loopSwap : K.WindowPoint N → K.WindowPoint N
  | .inl (.inl ((c', ab), r)) =>
    if c' = c ∧ r = s + 1 ∧ (((gridPos r).symm ab).2 : ℕ) = 0 then
      K.windowEnd (Fin.castAdd N ((gridPos r).symm ab).1.rev)
    else .inl (.inl ((c', ab), r))
  | .inl (.inr v) => .inl (.inr v)
  | .inr (.inl v) => v.elim0
  | .inr (.inr i) => Fin.addCases (fun p => K.windowPort (.inl (c, s + 1)) p.rev)
      (fun q => K.windowEnd (Fin.natAdd N q)) i

theorem loopSwap_port (p : Fin N) :
    K.loopSwap c s (K.windowPort (.inl (c, s + 1)) p) = K.windowEnd (Fin.castAdd N p.rev) := by
  simp [windowPort, outerEquiv, port, loopSwap]

theorem loopSwap_end (p : Fin N) :
    K.loopSwap c s (K.windowEnd (Fin.castAdd N p)) = K.windowPort (.inl (c, s + 1)) p.rev := by
  simp [windowEnd, loopSwap]

theorem loopSwap_end' (q : Fin N) :
    K.loopSwap c s (K.windowEnd (Fin.natAdd N q)) = K.windowEnd (Fin.natAdd N q) := by
  simp only [windowEnd, loopSwap, Fin.addCases_right]

/-- The exchange fixes the grid slots off that side of the loop. -/
theorem loopSwap_slot {c' : Fin K.numCrossings} {ab : Fin N × Fin N} {r : Fin 4}
    (h : ¬(c' = c ∧ r = s + 1 ∧ (((gridPos r).symm ab).2 : ℕ) = 0)) :
    K.loopSwap c s (.inl (.inl ((c', ab), r))) = .inl (.inl ((c', ab), r)) := if_neg h

theorem loopSwap_involutive : Function.Involutive (K.loopSwap c s : K.WindowPoint N → _) := by
  rintro ((⟨⟨c', ab⟩, r⟩ | v) | (v | i))
  · by_cases h : c' = c ∧ r = s + 1 ∧ (((gridPos r).symm ab).2 : ℕ) = 0
    · obtain ⟨rfl, rfl, h0⟩ := h
      obtain ⟨⟨p, j⟩, rfl⟩ := (gridPos (s + 1)).surjective ab
      rw [Equiv.symm_apply_apply] at h0
      have hp : (.inl (.inl ((c', gridPos (s + 1) (p, j)), s + 1)) : K.WindowPoint N) =
          K.windowPort (.inl (c', s + 1)) p := by
        simp [windowPort, outerEquiv, port, show j = ⟨0, p.pos⟩ from Fin.ext h0]
      rw [hp, loopSwap_port, loopSwap_end, Fin.rev_rev]
    · rw [K.loopSwap_slot h, K.loopSwap_slot h]
  · rfl
  · exact v.elim0
  · induction i using Fin.addCases with
    | left p => rw [show (.inr (.inr (Fin.castAdd N p)) : K.WindowPoint N) =
        K.windowEnd (Fin.castAdd N p) from rfl, loopSwap_end, loopSwap_port, Fin.rev_rev]
    | right q => rw [show (.inr (.inr (Fin.natAdd N q)) : K.WindowPoint N) =
        K.windowEnd (Fin.natAdd N q) from rfl, loopSwap_end', loopSwap_end']

/-- The edges with the loop still in one piece and the second box paired by nested cups. -/
def uncutStep (N : ℕ) : K.WindowPoint N → K.WindowPoint N :=
  Sum.map (fun v => K.outerEquiv N (K.cableStep N ((K.outerEquiv N).symm v)))
    (PlanarMatching.nestedCup N).partner

variable (c s) in
/-- The edges when the parallels of the loop are cut by the second box. -/
def loopStep (N : ℕ) (z : K.WindowPoint N) : K.WindowPoint N :=
  K.loopSwap c s (K.uncutStep N (K.loopSwap c s z))

theorem uncutStep_involutive : Function.Involutive (K.uncutStep N) := by
  rintro (v | v)
  · simp [uncutStep, K.cableStep_involutive _]
  · simp [uncutStep]

theorem uncutStep_ne (z : K.WindowPoint N) : K.uncutStep N z ≠ z := by
  rcases z with v | v
  · simp only [uncutStep, Sum.map_inl, ne_eq, Sum.inl.injEq]
    rw [← Equiv.eq_symm_apply]
    exact K.cableStep_ne _
  · simpa [uncutStep] using (PlanarMatching.nestedCup N).partner_ne v

theorem loopStep_involutive : Function.Involutive (K.loopStep c s N) := fun z => by
  simp [loopStep, K.loopSwap_involutive _, K.uncutStep_involutive _]

theorem loopStep_ne (z : K.WindowPoint N) : K.loopStep c s N z ≠ z := fun h =>
  K.uncutStep_ne (K.loopSwap c s z)
    (K.loopSwap_involutive.injective (h.trans (K.loopSwap_involutive z).symm))

theorem loopSwap_windowPort {x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2}
    (h : x ≠ .inl (c, s + 1)) (p : Fin N) :
    K.loopSwap c s (K.windowPort x p) = K.windowPort x p := by
  rcases x with ⟨c', r⟩ | u
  · refine K.loopSwap_slot ?_
    rintro ⟨rfl, rfl, -⟩
    exact h rfl
  · rfl

theorem uncutStep_windowPort (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (p : Fin N) :
    K.uncutStep N (K.windowPort x p) = K.windowPort (K.edge x) p.rev := by
  simp [uncutStep, windowPort, cableStep_port]

/-- Away from the loop, the edges between ports are those of the cable. -/
theorem loopStep_windowPort (hloop : K.edge (.inl (c, s)) = .inl (c, s + 1))
    {x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2} (h₀ : x ≠ .inl (c, s))
    (h₁ : x ≠ .inl (c, s + 1)) (p : Fin N) :
    K.loopStep c s N (K.windowPort x p) = K.windowPort (K.edge x) p.rev := by
  have h : K.edge x ≠ .inl (c, s + 1) := fun h => h₀ (by
    rw [← K.edge_edge x, h, ← hloop, K.edge_edge])
  rw [loopStep, K.loopSwap_windowPort h₁, uncutStep_windowPort, K.loopSwap_windowPort h]

theorem loopStep_inner (c' : Fin K.numCrossings) (r : Fin 4) (p j j' : Fin N)
    (h : (j : ℕ) + 1 = j') :
    K.loopStep c s N (.inl (.inl ((c', gridPos r (p, j)), r + 2))) =
      .inl (.inl ((c', gridPos r (p, j')), r)) := by
  have h₁ : K.loopSwap c s (.inl (.inl ((c', gridPos r (p, j)), r + 2))) =
      .inl (.inl ((c', gridPos r (p, j)), r + 2)) := K.loopSwap_slot fun ⟨_, _, h0⟩ => by
    rw [show gridPos r (p, j) = gridPos (r + 2) (p.rev, j.rev) by
      rw [gridPos_add_two, Fin.rev_rev, Fin.rev_rev], Equiv.symm_apply_apply] at h0
    simp [Fin.val_rev] at h0
    omega
  have h₂ : K.loopSwap c s (.inl (.inl ((c', gridPos r (p, j')), r))) =
      .inl (.inl ((c', gridPos r (p, j')), r)) := K.loopSwap_slot fun ⟨_, _, h0⟩ => by
    rw [Equiv.symm_apply_apply] at h0
    simp only at h0
    omega
  rw [loopStep, h₁]
  simp only [uncutStep, outerEquiv, Sum.map_inl, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Equiv.refl_symm, Equiv.sumEmpty_symm_apply, K.cableStep_inner' c' r p j j' h,
    Equiv.sumEmpty_apply_inl]
  exact h₂

theorem loopStep_end_left (hloop : K.edge (.inl (c, s)) = .inl (c, s + 1)) (p : Fin N) :
    K.loopStep c s N (K.windowEnd (Fin.castAdd N p)) = K.windowPort (.inl (c, s)) p := by
  have hne : s ≠ s + 1 := by clear * -; revert s; decide
  rw [loopStep, loopSwap_end, uncutStep_windowPort, ← hloop, K.edge_edge, Fin.rev_rev,
    K.loopSwap_windowPort (by simp [hne])]

theorem loopStep_end_right (q : Fin N) :
    K.loopStep c s N (K.windowEnd (Fin.natAdd N q)) = K.windowPort (.inl (c, s + 1)) q := by
  rw [loopStep, loopSwap_end', show K.uncutStep N (K.windowEnd (Fin.natAdd N q)) =
      K.windowEnd (Fin.natAdd N q).rev from rfl, PlanarMatching.rev_natAdd_self, loopSwap_end,
    Fin.rev_rev]

/-- The place of a crossing of the grid in the order of absorption. -/
def gridRank (pj : Fin N × Fin N) : ℕ := pj.2 * N + (N - 1 - pj.1)

theorem gridRank_lt (pj : Fin N × Fin N) : gridRank pj < N * N := by
  have := pj.2.isLt
  have : ((pj.2 : ℕ) + 1) * N ≤ N * N := Nat.mul_le_mul_right N this
  rw [Nat.succ_mul] at this
  have := pj.1.isLt
  simp only [gridRank]
  omega

theorem gridRank_eq_iff {k : ℕ} (pj : Fin N × Fin N) :
    gridRank pj = k ↔ (pj.2 : ℕ) = k / N ∧ (pj.1 : ℕ) = N - 1 - k % N := by
  have hN : 0 < N := pj.1.pos
  constructor
  · rintro rfl
    have hlt : N - 1 - (pj.1 : ℕ) < N := by omega
    have hd : gridRank pj / N = pj.2 := by
      simp only [gridRank]
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hm : gridRank pj % N = N - 1 - pj.1 := by
      simp only [gridRank]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hd, hm]
    omega
  · rintro ⟨h₁, h₂⟩
    have := Nat.div_add_mod' k N
    have := Nat.mod_lt k hN
    simp only [gridRank, h₁, h₂]
    omega

variable (c s) in
/-- The crossing of the grid of the kink absorbed at a time. -/
def absorbed (k : ℕ) (hk : k < N * N) : Fin K.numCrossings × Fin N × Fin N :=
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  (c, gridPos s (⟨N - 1 - k % N, by omega⟩, ⟨k / N, Nat.div_lt_of_lt_mul hk⟩))

variable (c s) in
/-- The crossings absorbed before a time. -/
def absorbedBefore (N k : ℕ) : Finset (Fin K.numCrossings × Fin N × Fin N) :=
  univ.filter fun x => x.1 = c ∧ gridRank ((gridPos s).symm x.2) < k

theorem mem_absorbedBefore {k : ℕ} (pj : Fin N × Fin N) :
    (c, gridPos s pj) ∈ K.absorbedBefore c s N k ↔ gridRank pj < k := by
  simp [absorbedBefore]

theorem absorbedBefore_succ {k : ℕ} (hk : k < N * N) :
    K.absorbedBefore c s N (k + 1) = insert (K.absorbed c s k hk) (K.absorbedBefore c s N k) := by
  ext ⟨c', ab⟩
  obtain ⟨pj, rfl⟩ := (gridPos s).surjective ab
  simp only [absorbedBefore, absorbed, mem_insert, mem_filter, mem_univ, true_and, Prod.mk.injEq,
    Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨rfl, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · exact .inr ⟨rfl, h'⟩
    · obtain ⟨h₁, h₂⟩ := (gridRank_eq_iff pj).1 h'
      exact .inl ⟨rfl, Prod.ext (Fin.ext h₂) (Fin.ext h₁)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩)
    · exact ⟨rfl, by rw [(gridRank_eq_iff _).2 ⟨rfl, rfl⟩]; omega⟩
    · exact ⟨rfl, by omega⟩

theorem gridRank_absorbed {k : ℕ} (hk : k < N * N) :
    gridRank ((gridPos s).symm (K.absorbed c s k hk).2) = k := by
  rw [gridRank_eq_iff]
  simp [absorbed]

theorem absorbed_notMem {k : ℕ} (hk : k < N * N) :
    K.absorbed c s k hk ∉ K.absorbedBefore c s N k := by
  rw [absorbed, mem_absorbedBefore, (gridRank_eq_iff _).2 ⟨rfl, rfl⟩]
  omega

theorem curlIndex_lt {k : ℕ} (hk : k < N * N) : BoxSum.curlIndex N k + 1 < N + N := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have := Nat.div_lt_of_lt_mul hk
  simp only [BoxSum.curlIndex]
  omega

variable (c s) in
/-- The edges after a number of crossings of the grid have moved into the box. -/
def windowEdge (N : ℕ) : ℕ → Equiv.Perm (K.WindowPoint N)
  | 0 => (K.loopStep_involutive (c := c) (s := s)).toPerm
  | k + 1 =>
    if hk : k < N * N then
      BoxSum.absorb (windowEdge N k) (K.absorbed c s k hk) s
        ⟨BoxSum.curlIndex N k, by have := curlIndex_lt hk; omega⟩
        ⟨BoxSum.curlIndex N k + 1, curlIndex_lt hk⟩
    else windowEdge N k

/-- What is known of the edges after `k` absorptions. -/
structure IsWindow (K : CutDiagram) (c : Fin K.numCrossings) (s : Fin 4)
    (z : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (N k : ℕ) : Prop where
  involutive : Function.Involutive (K.windowEdge c s N k)
  ne : ∀ v, K.windowEdge c s N k v ≠ v
  ready : ∀ P J : Fin N, k ≤ gridRank (P, J) →
    (∀ J' : Fin N, (J' : ℕ) + 1 = J → gridRank (P, J') < k) →
    ∀ i : Fin (N + N), (i : ℕ) = P + J →
      K.windowEdge c s N k (K.windowEnd i) = .inl (.inl ((c, gridPos s (P, J)), s))
  ready' : ∀ P J : Fin N, k ≤ gridRank (P, J) →
    (∀ P' : Fin N, (P : ℕ) + 1 = P' → gridRank (P', J) < k) →
    ∀ i : Fin (N + N), (i : ℕ) = P + J + 1 →
      K.windowEdge c s N k (K.windowEnd i) = .inl (.inl ((c, gridPos s (P, J)), s + 1))
  exit : ∀ P J : Fin N, (J : ℕ) + 1 = N → gridRank (P, J) < k →
    ∀ i : Fin (N + N), (i : ℕ) = P + N →
      K.windowEdge c s N k (K.windowEnd i) = K.windowPort (.inr 1) P
  exit' : ∀ P J : Fin N, (P : ℕ) = 0 → gridRank (P, J) < k →
    ∀ i : Fin (N + N), (i : ℕ) = J →
      K.windowEdge c s N k (K.windowEnd i) = K.windowPort z J
  rest : ∀ v w, K.loopStep c s N (.inl v) = .inl w →
    (∀ x q, v = .inl (x, q) → x ∉ K.absorbedBefore c s N k) →
    (∀ x q, w = .inl (x, q) → x ∉ K.absorbedBefore c s N k) →
      K.windowEdge c s N k (.inl v) = .inl w
  turn : ∀ x ∈ K.absorbedBefore c s N k,
    K.windowEdge c s N k (.inl (.inl (x, s))) = .inl (.inl (x, s + 3)) ∧
      K.windowEdge c s N k (.inl (.inl (x, s + 1))) = .inl (.inl (x, s + 2))

theorem isWindow_zero (hloop : K.edge (.inl (c, s)) = .inl (c, s + 1))
    (z : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) : IsWindow K c s z N 0 where
  involutive := K.loopStep_involutive
  ne := K.loopStep_ne
  ready P J _ h i hi := by
    have hJ : (J : ℕ) = 0 := by
      by_contra hJ
      exact Nat.not_lt_zero _ (h ⟨J - 1, by omega⟩ (by simp; omega))
    obtain rfl : i = Fin.castAdd N P := Fin.ext (by simp; omega)
    refine (K.loopStep_end_left hloop P).trans ?_
    simp [windowPort, outerEquiv, port, show J = ⟨0, P.pos⟩ from Fin.ext hJ]
  ready' P J _ h i hi := by
    have hP : (P : ℕ) + 1 = N := by
      by_contra hP
      exact Nat.not_lt_zero _ (h ⟨P + 1, by omega⟩ rfl)
    obtain rfl : i = Fin.natAdd N J := Fin.ext (by simp; omega)
    refine (K.loopStep_end_right J).trans ?_
    simp only [windowPort, outerEquiv, port, gridPos_add_one]
    simp [show Fin.rev ⟨0, J.pos⟩ = P from Fin.ext (by simp [Fin.val_rev]; omega)]
  exit _ _ _ h := absurd h (Nat.not_lt_zero _)
  exit' _ _ _ h := absurd h (Nat.not_lt_zero _)
  rest _ _ h _ _ := h
  turn x hx := by simp [absorbedBefore] at hx

/-- The neighbour behind a crossing along its line, or the second end. -/
theorem loopStep_behind (hloop : K.edge (.inl (c, s)) = .inl (c, s + 1))
    (hend : K.edge (.inr 1) = .inl (c, s + 2)) (P J : Fin N) :
    (∃ J' : Fin N, (J : ℕ) + 1 = J' ∧
      K.loopStep c s N (.inl (.inl ((c, gridPos s (P, J)), s + 2))) =
      .inl (.inl ((c, gridPos s (P, J')), s))) ∨
    (J : ℕ) + 1 = N ∧ K.loopStep c s N (.inl (.inl ((c, gridPos s (P, J)), s + 2))) =
      K.windowPort (.inr 1) P := by
  by_cases hJ : (J : ℕ) + 1 = N
  · refine .inr ⟨hJ, ?_⟩
    have hp : (.inl (.inl ((c, gridPos s (P, J)), s + 2)) : K.WindowPoint N) =
        K.windowPort (.inl (c, s + 2)) P.rev := by
      simp [windowPort, outerEquiv, port, gridPos_add_two,
        show Fin.rev ⟨0, P.pos⟩ = J from Fin.ext (by simp [Fin.val_rev]; omega)]
    have h2 : s + 2 ≠ s ∧ s + 2 ≠ s + 1 := by clear * -; revert s; decide
    rw [hp, K.loopStep_windowPort hloop (by simp [h2.1]) (by simp [h2.2]), ← hend, K.edge_edge,
      Fin.rev_rev]
  · exact .inl ⟨⟨J + 1, by omega⟩, rfl, K.loopStep_inner c s P J _ rfl⟩

/-- The neighbour beside a crossing on the line across, or the far side of the kink. -/
theorem loopStep_beside (hloop : K.edge (.inl (c, s)) = .inl (c, s + 1)) (P J : Fin N) :
    (∃ P' : Fin N, (P' : ℕ) + 1 = P ∧
      K.loopStep c s N (.inl (.inl ((c, gridPos s (P, J)), s + 3))) =
      .inl (.inl ((c, gridPos s (P', J)), s + 1))) ∨
    (P : ℕ) = 0 ∧ K.loopStep c s N (.inl (.inl ((c, gridPos s (P, J)), s + 3))) =
      K.windowPort (K.edge (.inl (c, s + 3))) J := by
  by_cases hP : (P : ℕ) = 0
  · refine .inr ⟨hP, ?_⟩
    have hp : (.inl (.inl ((c, gridPos s (P, J)), s + 3)) : K.WindowPoint N) =
        K.windowPort (.inl (c, s + 3)) J.rev := by
      simp [windowPort, outerEquiv, port, gridPos_add_three,
        show (⟨0, J.pos⟩ : Fin N) = P from Fin.ext hP.symm]
    have h3 : s + 3 ≠ s ∧ s + 3 ≠ s + 1 := by clear * -; revert s; decide
    rw [hp, K.loopStep_windowPort hloop (by simp [h3.1]) (by simp [h3.2]), Fin.rev_rev]
  · refine .inl ⟨⟨P - 1, by omega⟩, by simp; omega, ?_⟩
    have h := K.loopStep_inner (c := c) (s := s) c (s + 1) J P.rev
      (⟨P - 1, by omega⟩ : Fin N).rev (by simp only [Fin.val_rev]; omega)
    simpa only [gridPos_add_one, Fin.rev_rev, show s + 1 + 2 = s + 3 by rw [add_assoc]; rfl] using h

/-- Absorbing the next crossing keeps what is known of the edges. -/
theorem IsWindow.succ (hloop : K.edge (.inl (c, s)) = .inl (c, s + 1))
    (hend : K.edge (.inr 1) = .inl (c, s + 2)) {z : (Fin K.numCrossings × Fin 4) ⊕ Fin 2}
    (hz : K.edge (.inl (c, s + 3)) = z) (hzc : ∀ r, z ≠ .inl (c, r)) {k : ℕ} (hk : k < N * N)
    (h : IsWindow K c s z N k) : IsWindow K c s z N (k + 1) := by
  have hlt := curlIndex_lt hk
  have hne : (⟨BoxSum.curlIndex N k, by omega⟩ : Fin (N + N)) ≠
      ⟨BoxSum.curlIndex N k + 1, hlt⟩ := by simp
  set i₀ : Fin (N + N) := ⟨BoxSum.curlIndex N k, by omega⟩ with hi₀
  set i₁ : Fin (N + N) := ⟨BoxSum.curlIndex N k + 1, hlt⟩ with hi₁
  set f := K.windowEdge c s N k with hf
  have hmem := fun x => (absorbedBefore_succ K (c := c) (s := s) hk) ▸
    (mem_insert (a := x) (s := K.absorbedBefore c s N k) (b := K.absorbed c s k hk))
  obtain ⟨P₀, J₀, hx⟩ : ∃ P J, K.absorbed c s k hk = (c, gridPos s (P, J)) := ⟨_, _, rfl⟩
  have hrank : gridRank (P₀, J₀) = k := by
    have := congrArg (fun x => gridRank ((gridPos s).symm x.2)) hx
    simpa [K.gridRank_absorbed] using this.symm
  obtain ⟨hJ₀, hP₀⟩ := (gridRank_eq_iff _).1 hrank
  have hi : BoxSum.curlIndex N k = (P₀ : ℕ) + J₀ := by simp only [BoxSum.curlIndex] at *; omega
  have hrk : ∀ P J : Fin N, gridRank (P, J) = J * N + (N - 1 - P) := fun _ _ => rfl
  have hk₀ := hrk P₀ J₀
  set x := K.absorbed c s k hk with hxdef
  set E := BoxSum.exitSwap (Q := Fin N ⊕ Fin N) (n := 0) x s i₀ i₁
  have hstep : K.windowEdge c s N (k + 1) = BoxSum.absorb f x s i₀ i₁ := by
    rw [windowEdge, dif_pos hk]
  have hval : ∀ v, K.windowEdge c s N (k + 1) v = E (f (E v)) := fun v => by
    rw [hstep]
    show E (f (E⁻¹ v)) = _
    rw [Equiv.Perm.inv_def, E.symm_apply_eq.2 (BoxSum.exitSwap_involutive hne v).symm]
  obtain ⟨E_top, E_top', E_exit, E_exit'⟩ :=
    BoxSum.exitSwap_apply (Q := Fin N ⊕ Fin N) (n := 0) (c := x) (r := s) hne
  have E_slot : ∀ y q, y ≠ x → E (.inl (.inl (y, q))) = .inl (.inl (y, q)) := fun y q hy =>
    BoxSum.exitSwap_apply_of_ne (by simp) (by simp) (by simp [hy]) (by simp [hy])
  have E_box : ∀ v, E (.inl (.inr v)) = .inl (.inr v) := fun v =>
    BoxSum.exitSwap_apply_of_ne (by simp) (by simp) (by simp) (by simp)
  have E_end : ∀ j, j ≠ i₀ → j ≠ i₁ → E (K.windowEnd j) = K.windowEnd j := fun j h0 h1 =>
    BoxSum.exitSwap_apply_of_ne (by simp [windowEnd, h0]) (by simp [windowEnd, h1])
      (by simp [windowEnd]) (by simp [windowEnd])
  -- the two edges into the crossing
  have in₀ : f (K.windowEnd i₀) = .inl (.inl (x, s)) := by
    rw [hx]
    refine h.ready P₀ J₀ hrank.ge (fun J' hJ' => ?_) i₀ hi
    have : (J' : ℕ) * N + N = J₀ * N := by rw [← hJ', Nat.succ_mul]
    rw [hrk]
    omega
  have in₁ : f (K.windowEnd i₁) = .inl (.inl (x, s + 1)) := by
    rw [hx]
    refine h.ready' P₀ J₀ hrank.ge (fun P' hP' => ?_) i₁ (by simp [i₁, hi])
    rw [hrk] at *
    omega
  -- the ports outside the kink
  have hport : ∀ y : (Fin K.numCrossings × Fin 4) ⊕ Fin 2, (∀ r, y ≠ .inl (c, r)) →
      ∀ q : Fin N, ∃ w, K.windowPort y q = .inl w ∧
        ∀ x' r, w = .inl (x', r) → x'.1 ≠ c := by
    rintro (⟨c', r⟩ | u) hy q
    · exact ⟨_, rfl, fun x' r' h' => by
        simp only [outerEquiv, port, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.sumEmpty_apply_inl, Sum.inl.injEq, Prod.mk.injEq] at h'
        rw [← h'.1]
        exact fun hc => hy r (by rw [show c' = c from hc])⟩
    · exact ⟨_, rfl, fun x' r' h' => by
        simp [outerEquiv, port] at h'⟩
  have notMem : ∀ x' : Fin K.numCrossings × Fin N × Fin N, x'.1 ≠ c →
      x' ≠ x ∧ x' ∉ K.absorbedBefore c s N k := fun x' hx' =>
    ⟨fun e => hx' (by rw [e, hx]), fun e => hx' (mem_filter.1 e).2.1⟩
  have E_port : ∀ y : (Fin K.numCrossings × Fin 4) ⊕ Fin 2, (∀ r, y ≠ .inl (c, r)) → ∀ q : Fin N,
      E (K.windowPort y q) = K.windowPort y q := by
    intro y hy q
    obtain ⟨w, hw, hw'⟩ := hport y hy q
    rw [hw]
    rcases w with ⟨x', r⟩ | v
    exacts [E_slot _ _ (notMem x' (hw' x' r rfl)).1, E_box v]
  have hne1 : ∀ r, (.inr 1 : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) ≠ .inl (c, r) := by simp
  have x_not := K.absorbed_notMem (c := c) (s := s) hk
  have out₂ : ∀ w, K.loopStep c s N (.inl (.inl (x, s + 2))) = .inl w →
      (∀ x' q, w = .inl (x', q) → x' ∉ K.absorbedBefore c s N k) →
      f (.inl (.inl (x, s + 2))) = .inl w := fun w hw hw' =>
    h.rest (.inl (x, s + 2)) w hw (fun _ _ e => by cases e; exact x_not) hw'
  have out₃ : ∀ w, K.loopStep c s N (.inl (.inl (x, s + 3))) = .inl w →
      (∀ x' q, w = .inl (x', q) → x' ∉ K.absorbedBefore c s N k) →
      f (.inl (.inl (x, s + 3))) = .inl w := fun w hw hw' =>
    h.rest (.inl (x, s + 3)) w hw (fun _ _ e => by cases e; exact x_not) hw'
  have end_ne : ∀ {j y q}, y ≠ x → f (K.windowEnd j) = .inl (.inl (y, q)) →
      j ≠ i₀ ∧ j ≠ i₁ := fun hy hj =>
    ⟨fun e => hy (by
      rw [e, in₀] at hj; exact (congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj hj))).symm),
      fun e => hy (by
      rw [e, in₁] at hj; exact (congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj hj))).symm)⟩
  have gne : ∀ {P J : Fin N}, gridRank (P, J) ≠ k → (c, gridPos s (P, J)) ≠ x := fun hr e => by
    rw [hx, Prod.mk.injEq] at e
    exact hr (by rw [(gridPos s).injective e.2, hrank])
  refine
    { involutive := by rw [hstep]; exact BoxSum.absorb_involutive h.involutive _ _ _ _
      ne := by rw [hstep]; exact BoxSum.absorb_ne h.ne _ _ _ _
      ready := fun P J hPJ hpred j hj => ?_
      ready' := fun P J hPJ hpred j hj => ?_
      exit := fun P J hJ hPJ j hj => ?_
      exit' := fun P J hP hPJ j hj => ?_
      rest := fun v w hvw hv hw => ?_
      turn := fun y hy => ?_ }
  · rw [hval]
    have hy := gne (P := P) (J := J) (by omega)
    by_cases hnew : (P : ℕ) = P₀ ∧ (J : ℕ) = J₀ + 1
    · obtain rfl : P = P₀ := Fin.ext hnew.1
      obtain rfl : j = i₁ := Fin.ext (by simp [i₁, hi]; omega)
      rw [show K.windowEnd i₁ = .inr (.inr i₁) from rfl, E_top']
      rcases K.loopStep_behind hloop hend P J₀ with ⟨J', hJ', hw⟩ | ⟨hJ', -⟩
      · obtain rfl : J = J' := Fin.ext (by omega)
        rw [← hx] at hw
        rw [out₂ _ hw (fun x' q e => by
          cases e; rw [mem_absorbedBefore]; omega), E_slot _ _ hy]
      · omega
    · have hfj := h.ready P J (by omega) (fun J' hJ' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 (hpred J' hJ') with h' | h'
        · exact h'
        · obtain ⟨h₁, h₂⟩ := (gridRank_eq_iff _).1 h'
          exact absurd ⟨h₂.trans hP₀.symm, by simp only at h₁ hJ₀; omega⟩ hnew) j hj
      obtain ⟨n₀, n₁⟩ := end_ne hy hfj
      rw [E_end j n₀ n₁, hfj, E_slot _ _ hy]
  · rw [hval]
    have hy := gne (P := P) (J := J) (by omega)
    by_cases hnew : (J : ℕ) = J₀ ∧ (P : ℕ) + 1 = P₀
    · obtain rfl : J = J₀ := Fin.ext hnew.1
      obtain rfl : j = i₀ := Fin.ext (by simp [i₀, hi]; omega)
      rw [show K.windowEnd i₀ = .inr (.inr i₀) from rfl, E_top]
      rcases K.loopStep_beside hloop P₀ J with ⟨P', hP', hw⟩ | ⟨hP', -⟩
      · obtain rfl : P = P' := Fin.ext (by omega)
        rw [← hx] at hw
        rw [out₃ _ hw (fun x' q e => by
          cases e; rw [mem_absorbedBefore]; omega), E_slot _ _ hy]
      · omega
    · have hfj := h.ready' P J (by omega) (fun P' hP' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 (hpred P' hP') with h' | h'
        · exact h'
        · obtain ⟨h₁, h₂⟩ := (gridRank_eq_iff _).1 h'
          exact absurd ⟨h₁.trans hJ₀.symm, by simp only at h₂ hP₀; omega⟩ hnew) j hj
      obtain ⟨n₀, n₁⟩ := end_ne hy hfj
      rw [E_end j n₀ n₁, hfj, E_slot _ _ hy]
  · rw [hval]
    by_cases hnew : gridRank (P, J) = k
    · obtain ⟨h₁, h₂⟩ := (gridRank_eq_iff _).1 hnew
      obtain rfl : J = J₀ := Fin.ext (h₁.trans hJ₀.symm)
      obtain rfl : P = P₀ := Fin.ext (h₂.trans hP₀.symm)
      obtain rfl : j = i₁ := Fin.ext (by simp [i₁, hi]; omega)
      rw [show K.windowEnd i₁ = .inr (.inr i₁) from rfl, E_top']
      rcases K.loopStep_behind hloop hend P J with ⟨J', hJ', -⟩ | ⟨-, hw⟩
      · omega
      · obtain ⟨w, hw₀, hw'⟩ := hport (.inr 1) hne1 P
        rw [← hx, hw₀] at hw
        rw [out₂ _ hw (fun x' q e => (notMem x' (hw' x' q e)).2), ← hw₀, E_port _ hne1]
    · have hfj := h.exit P J hJ (by omega) j hj
      obtain ⟨w, hw₀, hw'⟩ := hport (.inr 1) hne1 P
      rw [E_end j (fun e => ?_) (fun e => ?_), hfj, E_port _ hne1]
      all_goals
        rw [e, hw₀] at hfj
        first
          | exact hw' x _ (Sum.inl.inj (in₀.symm.trans hfj)).symm (by rw [hx])
          | exact hw' x _ (Sum.inl.inj (in₁.symm.trans hfj)).symm (by rw [hx])
  · rw [hval]
    by_cases hnew : gridRank (P, J) = k
    · obtain ⟨h₁, h₂⟩ := (gridRank_eq_iff _).1 hnew
      obtain rfl : J = J₀ := Fin.ext (h₁.trans hJ₀.symm)
      obtain rfl : P = P₀ := Fin.ext (h₂.trans hP₀.symm)
      obtain rfl : j = i₀ := Fin.ext (by simp [i₀, hi]; omega)
      rw [show K.windowEnd i₀ = .inr (.inr i₀) from rfl, E_top]
      rcases K.loopStep_beside hloop P J with ⟨P', hP', -⟩ | ⟨-, hw⟩
      · omega
      · obtain ⟨w, hw₀, hw'⟩ := hport z hzc J
        rw [← hx, hz, hw₀] at hw
        rw [out₃ _ hw (fun x' q e => (notMem x' (hw' x' q e)).2), ← hw₀, E_port _ hzc]
    · have hfj := h.exit' P J hP (by omega) j hj
      obtain ⟨w, hw₀, hw'⟩ := hport z hzc J
      rw [E_end j (fun e => ?_) (fun e => ?_), hfj, E_port _ hzc]
      all_goals
        rw [e, hw₀] at hfj
        first
          | exact hw' x _ (Sum.inl.inj (in₀.symm.trans hfj)).symm (by rw [hx])
          | exact hw' x _ (Sum.inl.inj (in₁.symm.trans hfj)).symm (by rw [hx])
  · rw [hval]
    have key : ∀ u : ((Fin K.numCrossings × Fin N × Fin N) × Fin 4) ⊕ (Fin N ⊕ Fin N),
        (∀ x' q, u = .inl (x', q) → x' ∉ K.absorbedBefore c s N (k + 1)) →
        E (.inl u) = .inl u ∧ ∀ x' q, u = .inl (x', q) → x' ∉ K.absorbedBefore c s N k := by
      rintro (⟨x', q⟩ | v') hu
      · have := hu x' q rfl
        rw [hmem] at this
        push Not at this
        exact ⟨E_slot _ _ this.1, fun _ _ e => by cases e; exact this.2⟩
      · exact ⟨E_box v', fun _ _ e => nomatch e⟩
    obtain ⟨hv₁, hv₂⟩ := key v hv
    obtain ⟨hw₁, hw₂⟩ := key w hw
    rw [hv₁, h.rest v w hvw hv₂ hw₂, hw₁]
  · rw [hval, hval]
    have hEs : E (.inl (.inl (x, s))) = .inl (.inl (x, s)) ∧
        E (.inl (.inl (x, s + 1))) = .inl (.inl (x, s + 1)) := by
      obtain ⟨r32, r30, r31, r20, r21, r10⟩ := BoxSum.slot_ne s
      exact ⟨BoxSum.exitSwap_apply_of_ne (by simp) (by simp) (by simp [r30.symm])
        (by simp [r20.symm]), BoxSum.exitSwap_apply_of_ne (by simp) (by simp)
        (by simp [r31.symm]) (by simp [r21.symm])⟩
    rcases (hmem y).1 hy with rfl | hy'
    · rw [hEs.1, hEs.2, ← in₀, ← in₁, h.involutive, h.involutive]
      exact ⟨E_top, E_top'⟩
    · have hyx : y ≠ x := fun e => x_not (by rwa [e] at hy')
      obtain ⟨t₀, t₁⟩ := h.turn y hy'
      rw [E_slot _ _ hyx, E_slot _ _ hyx, t₀, t₁, E_slot _ _ hyx, E_slot _ _ hyx]
      exact ⟨rfl, rfl⟩

end Canon.CutDiagram
