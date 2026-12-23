/-
The arcs of a cut curve of the triangular cone of a pants pattern.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsItinerary

/-!
# A curve of the triangular cone is a cyclic sequence of arcs

Let `Q` be a pants pattern (`Surface.PantsPattern`) and let `x` be corner numbers on its
triangles which lie in the cone (no arc around the corner of a hole triangle between the loop
and the front side), are positive on the loops and satisfy the triangle inequalities in every
pair of pants.  An itinerary (`Surface.IsItineraryStep`) of the numbers `x` which starts on a
pants curve stays in one pair of pants until it reaches another of its curves, along the faces
`Surface.PantsPattern.arcFace` (`Surface.PantsPattern.exists_arc`).

This file cuts a closed itinerary, and with it a cut closed curve of a subset with these corner
numbers, at its states on the pants curves: it is a cyclic sequence of arcs, each of them in
one pair of pants, from one of its curves to another one, and consecutive arcs lie in pairs of
pants of different colours, on the two sides of a pants curve.  The numbers of turns of an arc
around its two curves are given by the ranks of its two end points
(`Surface.PantsPattern.exists_arc_turns`).

## Main statements

* `Surface.PantsPattern.exists_arcs_of_isItineraryStep`: the arcs of a periodic sequence of
  states which follows the itinerary steps.
* `Surface.IdealTriangulation.IsCutCurveOf.exists_arcs`: the arcs of a cut curve of a subset.
-/

open Set Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **The arcs of a closed itinerary of the triangular cone.**  Let `St` be a periodic sequence
of states which follows the itinerary steps of corner numbers `x` in the cone, positive on the
loops and triangular in every pair of pants.  Then the indices of the states on the loops are
an increasing sequence `J`, periodic with the sequence, and between `J κ` and `J (κ + 1)` the
states run through the faces `arcFace (pw κ) (iw κ) (nw κ) (rw κ) l` of an arc of the pair of
pants `pw κ`, from its curve at the port `iw κ` to its curve at another port `nw κ`, where the
next arc starts in a pair of pants of the other colour.  The numbers `rw κ` and `sw κ` of the
turns of the arc around its first curve and of its backward turns around its second curve are
given by the ranks of the states at its two ends. -/
theorem exists_arcs_of_isItineraryStep
    (hx : ∀ f j, x f j + x f (j + 1) = x (partner Q.side f j).1 (partner Q.side f j).2 +
      x (partner Q.side f j).1 ((partner Q.side f j).2 + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    {m : ℕ} (hm : 0 < m) {St : ℤ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ}
    (hper : ∀ j, St (j + m) = St j)
    (hstep : ∀ j, IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (St j) (St (j + 1)))
    (hrank : ∀ j, (St j).2.2 < x (St j).1 (St j).2.1 + x (St j).1 ((St j).2.1 + 1)) :
    ∃ (mw : ℕ) (J : ℤ → ℤ) (pw : ℤ → P) (iw nw : ℤ → Fin 3) (rw sw : ℤ → ℕ),
      0 < mw ∧ (∀ κ, J (κ + mw) = J κ + m) ∧ (∀ κ, pw (κ + mw) = pw κ) ∧
      (∀ κ, iw (κ + mw) = iw κ) ∧ (∀ κ, nw (κ + mw) = nw κ) ∧ (∀ κ, rw (κ + mw) = rw κ) ∧
      (∀ κ, sw (κ + mw) = sw κ) ∧
      (∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ)) ∧
      (∀ κ, (St (J κ)).2.1 = 1) ∧
      (∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
        (St (J κ + l)).1 = arcFace (pw κ) (iw κ) (nw κ) (rw κ) l) ∧
      (∀ κ, nw κ ≠ iw κ) ∧
      (∀ κ, Q.curve (pw (κ + 1)) (iw (κ + 1)) = Q.curve (pw κ) (nw κ)) ∧
      (∀ κ, Q.colour (pw (κ + 1)) = !Q.colour (pw κ)) ∧
      (∀ j, (Q.side (St j).1 (St j).2.1).isLeft → ∃ κ, J κ = j) ∧
      (∀ κ, rw κ =
        (if Q.colour (pw κ) then
          x (pw κ, .inr (iw κ)) 1 - 1 - (St (J κ)).2.2 + x (pw κ, .inl false) (-iw κ)
        else (St (J κ)).2.2 + x (pw κ, .inl false) (iw κ)) /
          x (pw κ, .inr (iw κ)) (if Q.colour (pw κ) then 1 else 2)) ∧
      ∀ κ, sw κ =
        (if Q.colour (pw κ) then (St (J (κ + 1))).2.2 + x (pw κ, .inl false) (-nw κ)
        else x (pw κ, .inr (nw κ)) 2 - 1 - (St (J (κ + 1))).2.2 +
            x (pw κ, .inl false) (nw κ)) /
          x (pw κ, .inr (nw κ)) (if Q.colour (pw κ) then 1 else 2) := by
  classical
  have hS2 : SideLeTwo Q.side := Q.sideLeTwo_side
  -- the indices of the states on the loops
  let A : Set ℤ := {j | (Q.side (St j).1 (St j).2.1).isLeft}
  have hAper : ∀ j, j ∈ A ↔ j + m ∈ A := fun j => by
    change (Q.side (St j).1 (St j).2.1).isLeft ↔
      (Q.side (St (j + m)).1 (St (j + m)).2.1).isLeft
    rw [hper]
  have hAne : A.Nonempty := by
    obtain ⟨L, B, hB0, hBstep, -, hBL⟩ := Q.exists_chain_inl hx hcone hpos htri (hrank 0)
    have h1 := IsItineraryStep.eq_of_chain hS2 hstep hB0 hBstep (L + 1) le_rfl
    refine ⟨0 + (L + 1 : ℕ), ?_⟩
    change (Q.side (St (0 + (L + 1 : ℕ))).1 (St (0 + (L + 1 : ℕ))).2.1).isLeft
    rw [← h1]
    exact hBL
  obtain ⟨mw, J, hmw, hJ, hJr, hJper⟩ :=
    Int.exists_strictMono_range_eq_of_periodic hm hAper hAne
  have hleft : ∀ κ, (Q.side (St (J κ)).1 (St (J κ)).2.1).isLeft := fun κ => by
    have h1 : J κ ∈ A := by
      rw [← hJr]
      exact mem_range_self κ
    exact h1
  have hStJ : ∀ κ, St (J (κ + mw)) = St (J κ) := fun κ => by rw [hJper, hper]
  -- the arc which starts at a state on a loop, as a function of the state
  have harc : ∀ (p : P) (j : Fin 3) (ρ : ℕ), ∃ (n : Fin 3) (r s : ℕ),
      ρ < x (p, .inr j) (if Q.colour p then 1 else 2) →
      ∃ B : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ, n ≠ j ∧ B 0 = ((p, .inr j), 1, ρ) ∧
        (∀ l < 4 * r + 4 * s + 3,
          IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (B l) (B (l + 1))) ∧
        (∀ l < 4 * r + 4 * s + 3, (B l).1 = arcFace p j n r l) ∧
        Q.side (B (4 * r + 4 * s + 3)).1 (B (4 * r + 4 * s + 3)).2.1 = .inl (Q.curve p n) ∧
        (∀ l, 0 < l → l < 4 * r + 4 * s + 3 → ¬ (Q.side (B l).1 (B l).2.1).isLeft) ∧
        r = (if Q.colour p then x (p, .inr j) 1 - 1 - ρ + x (p, .inl false) (-j)
          else ρ + x (p, .inl false) j) / x (p, .inr j) (if Q.colour p then 1 else 2) ∧
        s = (if Q.colour p then (B (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) (-n)
          else x (p, .inr n) 2 - 1 - (B (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) n) /
            x (p, .inr n) (if Q.colour p then 1 else 2) := by
    intro p j ρ
    by_cases hρ : ρ < x (p, .inr j) (if Q.colour p then 1 else 2)
    · obtain ⟨n, r, s, B, hB⟩ := Q.exists_arc_turns hx hcone hpos htri p j hρ
      exact ⟨n, r, s, fun _ => ⟨B, hB⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hρ⟩
  choose nF rF sF hF using harc
  let pG : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ → P := fun B => B.1.1
  let iG : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ → Fin 3 := fun B => Sum.elim (fun _ => 0) id B.1.2
  let nG : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ → Fin 3 := fun B => nF (pG B) (iG B) B.2.2
  let rG : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ → ℕ := fun B => rF (pG B) (iG B) B.2.2
  let sG : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ → ℕ := fun B => sF (pG B) (iG B) B.2.2
  -- the state at the start of an arc
  have hstart : ∀ κ, St (J κ) = ((pG (St (J κ)), .inr (iG (St (J κ)))), 1, (St (J κ)).2.2) ∧
      Q.side (St (J κ)).1 (St (J κ)).2.1 =
        .inl (Q.curve (pG (St (J κ))) (iG (St (J κ)))) := by
    intro κ
    obtain ⟨c, hc⟩ : ∃ c, Q.side (St (J κ)).1 (St (J κ)).2.1 = .inl c :=
      ⟨_, (Sum.inl_getLeft _ (hleft κ)).symm⟩
    obtain ⟨j, hf, ha, rfl⟩ := eq_of_side_eq_inl hc
    have hi : iG (St (J κ)) = j :=
      congrArg (fun g : P × (Bool ⊕ Fin 3) => Sum.elim (fun _ => (0 : Fin 3)) id g.2) hf
    subst hi
    exact ⟨Prod.ext hf (Prod.ext ha rfl), hc⟩
  have hρ : ∀ κ, (St (J κ)).2.2 <
      x (pG (St (J κ)), .inr (iG (St (J κ)))) (if Q.colour (pG (St (J κ))) then 1 else 2) := by
    intro κ
    have h1 := hrank (J κ)
    have hf : (St (J κ)).1 = (pG (St (J κ)), .inr (iG (St (J κ)))) :=
      congrArg Prod.fst (hstart κ).1
    have ha : (St (J κ)).2.1 = 1 :=
      congrArg (fun B : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ => B.2.1) (hstart κ).1
    rw [hf, ha] at h1
    have h0 := hcone (pG (St (J κ))) (iG (St (J κ)))
    have h12 : (1 : Fin 3) + 1 = 2 := rfl
    rw [h12] at h1
    cases hc : Q.colour (pG (St (J κ)))
    · rw [hc] at h0
      simp only [Bool.false_eq_true, if_false] at h0 ⊢
      omega
    · rw [hc] at h0
      simp only [if_true] at h0 ⊢
      omega
  -- the arc follows the states
  have hface : ∀ κ (l : ℕ), l < 4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 →
      (St (J κ + l)).1 =
        arcFace (pG (St (J κ))) (iG (St (J κ))) (nG (St (J κ))) (rG (St (J κ))) l := by
    intro κ l hl
    obtain ⟨B, -, hB0, hBs, hBf, -⟩ :=
      hF (pG (St (J κ))) (iG (St (J κ))) (St (J κ)).2.2 (hρ κ)
    rw [← IsItineraryStep.eq_of_chain hS2 hstep (hB0.trans (hstart κ).1.symm) hBs l hl.le]
    exact hBf l hl
  have hend : ∀ κ,
      Q.side (St (J κ + (4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 : ℕ))).1
        (St (J κ + (4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 : ℕ))).2.1 =
      .inl (Q.curve (pG (St (J κ))) (nG (St (J κ)))) := by
    intro κ
    obtain ⟨B, -, hB0, hBs, -, hBT, -⟩ :=
      hF (pG (St (J κ))) (iG (St (J κ))) (St (J κ)).2.2 (hρ κ)
    rw [← IsItineraryStep.eq_of_chain hS2 hstep (hB0.trans (hstart κ).1.symm) hBs _ le_rfl]
    exact hBT
  -- the states on the two sides of a loop lie in pairs of pants of different colours
  have hcol : ∀ j, (Q.side (St (j + 1)).1 (St (j + 1)).2.1).isLeft →
      Q.colour (St j).1.1 ≠ Q.colour (St (j + 1)).1.1 := by
    intro j hj
    obtain ⟨c, hc⟩ : ∃ c, Q.side (St (j + 1)).1 (St (j + 1)).2.1 = .inl c :=
      ⟨_, (Sum.inl_getLeft _ hj).symm⟩
    obtain ⟨b, r', -, hne, hs, -⟩ := hstep j
    rw [hc] at hs
    exact colour_ne_of_side_eq_inl hs.symm hc (Ne.symm hne)
  -- no state on a loop inside an arc
  have hmid : ∀ κ (l : ℕ), 0 < l → l < 4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 →
      J κ + l ∉ A := by
    intro κ l hl0 hl hmem
    obtain ⟨B, -, hB0, hBs, -, -, hBm, -⟩ :=
      hF (pG (St (J κ))) (iG (St (J κ))) (St (J κ)).2.2 (hρ κ)
    have h1 := hBm l hl0 hl
    rw [IsItineraryStep.eq_of_chain hS2 hstep (hB0.trans (hstart κ).1.symm) hBs l hl.le] at h1
    exact h1 hmem
  -- the next state on a loop is the end of the arc
  have hJsucc : ∀ κ, J (κ + 1) = J κ + (4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 : ℕ) := by
    intro κ
    have hlt : J κ < J (κ + 1) := hJ (lt_add_one κ)
    have hmemL : J κ + (4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 : ℕ) ∈ A := by
      change (Q.side (St _).1 (St _).2.1).isLeft
      rw [hend]
      rfl
    rw [← hJr] at hmemL
    obtain ⟨κ', hκ'⟩ := hmemL
    have hκκ' : κ < κ' := by
      rw [← hJ.lt_iff_lt, hκ']
      omega
    have hle : J (κ + 1) ≤ J κ + (4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 3 : ℕ) := by
      rw [← hκ']
      exact hJ.monotone (by omega)
    by_contra hne
    have hmem1 : J (κ + 1) ∈ A := by
      rw [← hJr]
      exact mem_range_self _
    have h6 : J κ + ((J (κ + 1) - J κ).toNat : ℤ) = J (κ + 1) := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    refine hmid κ (J (κ + 1) - J κ).toNat (by omega) (by omega) ?_
    rw [h6]
    exact hmem1
  refine ⟨mw, J, fun κ => pG (St (J κ)), fun κ => iG (St (J κ)), fun κ => nG (St (J κ)),
    fun κ => rG (St (J κ)), fun κ => sG (St (J κ)), hmw, hJper, fun κ => congrArg pG (hStJ κ),
    fun κ => congrArg iG (hStJ κ), fun κ => congrArg nG (hStJ κ), fun κ => congrArg rG (hStJ κ),
    fun κ => congrArg sG (hStJ κ), hJsucc, fun κ => ?_, hface, fun κ => ?_, fun κ => ?_,
    fun κ => ?_, fun j hj => ?_, fun κ => ?_, fun κ => ?_⟩
  · exact congrArg (fun B : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ => B.2.1) (hstart κ).1
  · obtain ⟨B, h1, -⟩ := hF (pG (St (J κ))) (iG (St (J κ))) (St (J κ)).2.2 (hρ κ)
    exact h1
  · have h1 := hend κ
    rw [← hJsucc κ] at h1
    exact Sum.inl.inj ((hstart (κ + 1)).2.symm.trans h1)
  · have h1 := hcol (J (κ + 1) - 1) (by rw [sub_add_cancel]; exact hleft (κ + 1))
    rw [sub_add_cancel] at h1
    have h3 := hface κ (4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 2) (by omega)
    have e : J κ + ((4 * rG (St (J κ)) + 4 * sG (St (J κ)) + 2 : ℕ) : ℤ) = J (κ + 1) - 1 := by
      rw [hJsucc]
      push_cast
      ring
    rw [e] at h3
    rw [h3, arcFace_fst] at h1
    change Q.colour (pG (St (J κ))) ≠ Q.colour (pG (St (J (κ + 1)))) at h1
    revert h1
    cases Q.colour (pG (St (J κ))) <;> cases Q.colour (pG (St (J (κ + 1)))) <;> simp
  · have h1 : j ∈ A := hj
    rw [← hJr] at h1
    exact h1
  · obtain ⟨B, -, -, -, -, -, -, hr, -⟩ :=
      hF (pG (St (J κ))) (iG (St (J κ))) (St (J κ)).2.2 (hρ κ)
    exact hr
  · obtain ⟨B, -, hB0, hBs, -, -, -, -, hs⟩ :=
      hF (pG (St (J κ))) (iG (St (J κ))) (St (J κ)).2.2 (hρ κ)
    rw [IsItineraryStep.eq_of_chain hS2 hstep (hB0.trans (hstart κ).1.symm) hBs _ le_rfl] at hs
    rw [hJsucc κ]
    exact hs

end PantsPattern

namespace IdealTriangulation

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S]
  {lam : IdealTriangulation S (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {C : Set S} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ}
  {f : ℤ → P × (Bool ⊕ Fin 3)} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **The arcs of a cut curve of the triangular cone.**  A cut curve of a subset whose corner
numbers lie in the cone and are triangular is a cyclic sequence of arcs: the arc `κ` starts at
the cut index `J κ`, on the curve at the port `iw κ` of the pair of pants `pw κ`, crosses the
faces `arcFace (pw κ) (iw κ) (nw κ) (rw κ) l` and ends on the curve at the port `nw κ`, where
the next arc starts in the pair of pants of the other colour.  The numbers `rw κ` and `sw κ` of
its turns around the first curve and of its backward turns around the second are given by the
ranks of its two end points. -/
theorem IsCutCurveOf.exists_arcs (h : lam.IsCutCurveOf C γ m t f a b y)
    (hside : lam.side = Q.side)
    (hx : ∀ g k, (C ∩ lam.edgeSet (lam.side g k)).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2)) :
    ∃ (mw : ℕ) (J : ℤ → ℤ) (pw : ℤ → P) (iw nw : ℤ → Fin 3) (rw sw : ℤ → ℕ),
      0 < mw ∧ (∀ κ, J (κ + mw) = J κ + m) ∧ (∀ κ, pw (κ + mw) = pw κ) ∧
      (∀ κ, iw (κ + mw) = iw κ) ∧ (∀ κ, nw (κ + mw) = nw κ) ∧ (∀ κ, rw (κ + mw) = rw κ) ∧
      (∀ κ, sw (κ + mw) = sw κ) ∧
      (∀ κ, J (κ + 1) = J κ + (4 * rw κ + 4 * sw κ + 3 : ℕ)) ∧
      (∀ κ, a (J κ) = 1) ∧
      (∀ κ (l : ℕ), l < 4 * rw κ + 4 * sw κ + 3 →
        f (J κ + l) = PantsPattern.arcFace (pw κ) (iw κ) (nw κ) (rw κ) l) ∧
      (∀ κ, nw κ ≠ iw κ) ∧
      (∀ κ, Q.curve (pw (κ + 1)) (iw (κ + 1)) = Q.curve (pw κ) (nw κ)) ∧
      (∀ κ, Q.colour (pw (κ + 1)) = !Q.colour (pw κ)) ∧
      (∀ j, (lam.side (f j) (a j)).isLeft → ∃ κ, J κ = j) ∧
      (∀ κ, rw κ =
        (if Q.colour (pw κ) then
          x (pw κ, .inr (iw κ)) 1 - 1 - (lam.cutState C t f a y (J κ)).2.2 +
            x (pw κ, .inl false) (-iw κ)
        else (lam.cutState C t f a y (J κ)).2.2 + x (pw κ, .inl false) (iw κ)) /
          x (pw κ, .inr (iw κ)) (if Q.colour (pw κ) then 1 else 2)) ∧
      ∀ κ, sw κ =
        (if Q.colour (pw κ) then
          (lam.cutState C t f a y (J (κ + 1))).2.2 + x (pw κ, .inl false) (-nw κ)
        else x (pw κ, .inr (nw κ)) 2 - 1 - (lam.cutState C t f a y (J (κ + 1))).2.2 +
            x (pw κ, .inl false) (nw κ)) /
          x (pw κ, .inr (nw κ)) (if Q.colour (pw κ) then 1 else 2) := by
  have hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1) := fun g k => by
    rw [ncard_sideParams, hx]
  have hNf : (fun g k => (lam.sideParams C g k).ncard) = fun g k => x g k + x g (k + 1) :=
    funext fun g => funext fun k => hN g k
  have hb : ∀ g k, ¬ IsBoundarySide lam.side g k := by
    rw [hside]
    exact Q.not_isBoundarySide_side
  have hx' : ∀ g k, x g k + x g (k + 1) =
      x (partner Q.side g k).1 (partner Q.side g k).2 +
        x (partner Q.side g k).1 ((partner Q.side g k).2 + 1) := by
    intro g k
    rw [← hN, ← hN, ← hside]
    exact (ncard_sideParams_partner hb C g k).symm
  have hstep : ∀ j, IsItineraryStep Q.side (fun g k => x g k + x g (k + 1))
      (lam.cutState C t f a y j) (lam.cutState C t f a y (j + 1)) := fun j => by
    have h1 := h.step j
    rw [hside, hNf] at h1
    exact h1
  have hper : ∀ j, lam.cutState C t f a y (j + m) = lam.cutState C t f a y j := fun j => by
    have h1 := h.cut.cutState_add_mul (C := C) j 1
    rwa [one_mul] at h1
  have hrank : ∀ j, (lam.cutState C t f a y j).2.2 <
      x (lam.cutState C t f a y j).1 (lam.cutState C t f a y j).2.1 +
        x (lam.cutState C t f a y j).1 ((lam.cutState C t f a y j).2.1 + 1) := fun j => by
    rw [← hN]
    exact h.cutState_lt j
  obtain ⟨mw, J, pw, iw, nw, rw', sw', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16⟩ :=
    Q.exists_arcs_of_isItineraryStep hx' hcone hpos htri h.cut.pos hper hstep hrank
  refine ⟨mw, J, pw, iw, nw, rw', sw', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    fun j hj => h14 j ?_, h15, h16⟩
  rw [← hside]
  exact hj

end IdealTriangulation

end Surface
