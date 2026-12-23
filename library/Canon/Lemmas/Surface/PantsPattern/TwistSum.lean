/-
The twist of a triangular system at a pants curve as a sum over its crossings of the curve.
-/
import Canon.Lemmas.Surface.PantsPattern.TriangularArc
import Canon.Lemmas.Surface.VertexSlide.RankSum

/-!
# The twist at a pants curve as a sum over the crossings

A system of cut curves whose corner numbers lie in the cone of a pants pattern is cut into arcs
at its crossings of the pants curves (`Surface.IdealTriangulation.IsCutCurveOf.exists_arcs`):
the arc `κ` makes `rw κ` turns around the curve on which it starts and `sw κ` backward turns
around the curve on which it ends, and these numbers are given by the ranks of its two end
points (`Surface.PantsPattern.exists_arc_turns`).

## Main results

* `Finset.sum_Ico_eq_sum_Ico_of_strictMono`: a sum over a period of the integers, of a function
  which vanishes off the values of a strictly increasing sequence with a period, is the sum over
  a period of the sequence.
* `Surface.IdealTriangulation.IsCutCurveOf.sum_Ico_turns_sub_eq`,
  `Surface.IdealTriangulation.IsCutCurveOf.sum_turns_sub_eq`: the sum over the crossings of a
  pants curve of `rw κ - sw (κ - 1)`, the turns of the arc after the crossing minus the
  backward turns of the arc before it, with the sign `+` for the crossings into the pair of
  pants of the colour `false`, is the front corner number at the curve in that pair of pants
  minus the one in the pair of pants of the colour `true`.  The crossing points have the ranks
  `0, …, n - 1` on the curve, once each
  (`Surface.IdealTriangulation.IsCutCurveOf.sum_rank_eq`), a crossing at the point of rank `ρ`
  contributes `(ρ + f) / n - (ρ + f') / n` whichever way it goes, and the numbers `(ρ + f) / n`
  add up to `f` (`Finset.sum_range_add_div`).
-/

open Set

noncomputable section

/-- A sum over a period of the integers, of a function which vanishes off the values of a
strictly increasing sequence with a period, is the sum over a period of the sequence. -/
theorem Finset.sum_Ico_eq_sum_Ico_of_strictMono {N : Type*} [AddCommMonoid N] {J : ℤ → ℤ}
    {mw M : ℕ} (hJs : StrictMono J) (hJ : ∀ κ, J (κ + mw) = J κ + M) (F : ℤ → N)
    (hF : ∀ j, (∀ κ, J κ ≠ j) → F j = 0) (κ₀ : ℤ) :
    ∑ j ∈ Finset.Ico (J κ₀) (J κ₀ + M), F j = ∑ κ ∈ Finset.Ico κ₀ (κ₀ + mw), F (J κ) := by
  rw [← Finset.sum_image (f := F) (g := J) (s := Finset.Ico κ₀ (κ₀ + mw))
    fun a _ b _ h => hJs.injective h]
  symm
  apply Finset.sum_subset
  · intro j hj
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Ico] at hκ ⊢
    exact ⟨hJs.monotone hκ.1, by rw [← hJ]; exact hJs hκ.2⟩
  · intro j hj hnj
    refine hF j fun κ hκ => hnj ?_
    rw [Finset.mem_Ico, ← hκ, ← hJ, hJs.le_iff_le, hJs.lt_iff_lt] at hj
    exact Finset.mem_image.2 ⟨κ, Finset.mem_Ico.2 hj, hκ⟩

namespace Surface

open IdealRealization

namespace IdealTriangulation

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S]
  {lam : IdealTriangulation S (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {C : Set S} {n : ℕ} {δ : Fin n → ℝ → S} {M : Fin n → ℕ} {T : Fin n → ℤ → ℝ}
  {G : Fin n → ℤ → P × (Bool ⊕ Fin 3)} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

open Classical in
/-- For cut curves which sweep out a subset `C` whose corner numbers lie in the cone, each cut
into arcs, and a period of the arcs of each curve starting anywhere: the sum over the crossings
of a pants curve of the number of turns of the arc after the crossing minus the number of
backward turns of the arc before it, with the sign `+` for the crossings into the pair of pants
of the colour `false`, is the front corner number at the curve in that pair of pants minus the
one in the pair of pants of the colour `true`. -/
theorem IsCutCurveOf.sum_Ico_turns_sub_eq
    (hcs : ∀ i, lam.IsCutCurveOf C (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    (hC : C = ⋃ i, range (δ i)) (hdisj : ∀ i i' s s', δ i s = δ i' s' → i = i')
    (hside : lam.side = Q.side)
    (hx : ∀ g k, (C ∩ lam.edgeSet (lam.side g k)).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    {mw : Fin n → ℕ} {J : Fin n → ℤ → ℤ} {pw : Fin n → ℤ → P} {iw nw : Fin n → ℤ → Fin 3}
    {rw sw : Fin n → ℤ → ℕ}
    (hJ : ∀ i κ, J i (κ + mw i) = J i κ + M i)
    (hJs : ∀ i κ, J i (κ + 1) = J i κ + (4 * rw i κ + 4 * sw i κ + 3 : ℕ))
    (ha : ∀ i κ, A i (J i κ) = 1)
    (hf : ∀ i κ, G i (J i κ) = (pw i κ, .inr (iw i κ)))
    (hcurve : ∀ i κ, Q.curve (pw i (κ + 1)) (iw i (κ + 1)) = Q.curve (pw i κ) (nw i κ))
    (hcol : ∀ i κ, Q.colour (pw i (κ + 1)) = !Q.colour (pw i κ))
    (hall : ∀ i j, (lam.side (G i j) (A i j)).isLeft → ∃ κ, J i κ = j)
    (hr : ∀ i κ, rw i κ =
      (if Q.colour (pw i κ) then
        x (pw i κ, .inr (iw i κ)) 1 - 1 - (lam.cutState C (T i) (G i) (A i) (Y i) (J i κ)).2.2 +
          x (pw i κ, .inl false) (-iw i κ)
      else (lam.cutState C (T i) (G i) (A i) (Y i) (J i κ)).2.2 +
          x (pw i κ, .inl false) (iw i κ)) /
        x (pw i κ, .inr (iw i κ)) (if Q.colour (pw i κ) then 1 else 2))
    (hs : ∀ i κ, sw i κ =
      (if Q.colour (pw i κ) then
        (lam.cutState C (T i) (G i) (A i) (Y i) (J i (κ + 1))).2.2 +
          x (pw i κ, .inl false) (-nw i κ)
      else x (pw i κ, .inr (nw i κ)) 2 - 1 -
          (lam.cutState C (T i) (G i) (A i) (Y i) (J i (κ + 1))).2.2 +
          x (pw i κ, .inl false) (nw i κ)) /
        x (pw i κ, .inr (nw i κ)) (if Q.colour (pw i κ) then 1 else 2))
    (κ₀ : Fin n → ℤ) {p p' : P} {i i' : Fin 3} (hp : Q.colour p = false)
    (hp' : Q.colour p' = true) (hc : Q.curve p i = Q.curve p' i') :
    ∑ i₀, ∑ κ ∈ Finset.Ico (κ₀ i₀) (κ₀ i₀ + mw i₀),
      (if (pw i₀ κ, iw i₀ κ) = (p, i) then (rw i₀ κ : ℤ) - sw i₀ (κ - 1)
      else if (pw i₀ κ, iw i₀ κ) = (p', i') then -((rw i₀ κ : ℤ) - sw i₀ (κ - 1)) else 0) =
      (x (p, .inl false) i : ℤ) - x (p', .inl false) (-i') := by
  have hb : ∀ g k, ¬ IsBoundarySide lam.side g k := by
    rw [hside]
    exact Q.not_isBoundarySide_side
  have hN : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1) := fun g k => by
    rw [ncard_sideParams, hx]
  have h1 : x (p, .inr i) 1 = 0 := by simpa [hp] using hcone p i
  have h2 : x (p', .inr i') 2 = 0 := by simpa [hp'] using hcone p' i'
  have hnpos : 0 < x (p, .inr i) 2 := by simpa [hp] using hpos p i
  have hside1 : lam.side (p', .inr i') 1 = lam.side (p, .inr i) 1 := by
    rw [hside]
    simp [PantsPattern.side, hc]
  -- the number of points on the curve, seen from its two pairs of pants
  have hn' : x (p', .inr i') 1 = x (p, .inr i) 2 := by
    have e1 := hx (p', .inr i') 1
    rw [hside1, hx (p, .inr i) 1, h1, zero_add] at e1
    have e3 : (1 : Fin 3) + 1 = 2 := rfl
    rw [e3] at e1
    rw [e1, h2, add_zero]
  have hNn : (lam.sideParams C (p, .inr i) 1).ncard = x (p, .inr i) 2 := by
    rw [hN, h1, zero_add]
    rfl
  have hpne : p' ≠ p := fun h => by
    rw [h, hp] at hp'
    exact Bool.false_ne_true hp'
  have hpart : partner lam.side (p, .inr i) 1 = ((p', .inr i'), 1) := by
    refine (eq_partner (hside ▸ Q.sideLeTwo_side) (fun h => hpne ?_) hside1).symm
    simpa using congrArg (fun z => z.1.1) h
  have hJsm : ∀ i₀, StrictMono (J i₀) := fun i₀ =>
    strictMono_int_of_lt_succ fun κ => by
      rw [hJs]
      omega
  -- the function of the rank which is summed
  let Φ : ℕ → ℤ := fun ρ =>
    (((ρ + x (p, .inl false) i) / x (p, .inr i) 2 : ℕ) : ℤ) -
      ((ρ + x (p', .inl false) (-i')) / x (p, .inr i) 2 : ℕ)
  have key := IsCutCurveOf.sum_rank_eq hb hcs hC hdisj (fun i₀ => J i₀ (κ₀ i₀)) (p, .inr i) 1 Φ
  rw [hNn, hpart] at key
  have hΦ : ∑ ρ ∈ Finset.range (x (p, .inr i) 2), Φ ρ =
      (x (p, .inl false) i : ℤ) - x (p', .inl false) (-i') := by
    simp only [Φ]
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, Finset.sum_range_add_div hnpos,
      Finset.sum_range_add_div hnpos]
  rw [← hΦ, ← key]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Finset.sum_Ico_eq_sum_Ico_of_strictMono (hJsm i₀) (hJ i₀) _ ?_ (κ₀ i₀)]
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [hf, ha]
    have hcol' := hcol i₀ (κ - 1)
    have hcur' := hcurve i₀ (κ - 1)
    have hs' := hs i₀ (κ - 1)
    rw [sub_add_cancel] at hcol' hcur' hs'
    by_cases hpi : (pw i₀ κ, iw i₀ κ) = (p, i)
    · -- an arc in the pair of pants of the colour `false`
      obtain ⟨e1, e2⟩ := Prod.mk.inj hpi
      have hc' : Q.colour (pw i₀ (κ - 1)) = Q.colour p' := by
        rw [e1, hp] at hcol'
        rw [hp']
        simpa using hcol'.symm
      obtain ⟨e3, e4⟩ := Q.curve_injective hc' (by rw [← hcur', e1, e2, hc])
      rw [if_pos hpi, if_pos (by rw [e1, e2]), hr i₀ κ, hs', e1, e2, e3, e4]
      simp only [hp, hp', Bool.false_eq_true, if_false, if_true, hn', Φ]
    · have hne : ¬ ((pw i₀ κ, (Sum.inr (iw i₀ κ) : Bool ⊕ Fin 3)), (1 : Fin 3)) =
          ((p, .inr i), 1) := fun h => hpi (by
        rw [show pw i₀ κ = p by simpa using congrArg (fun z => z.1.1) h,
          show iw i₀ κ = i by simpa using congrArg (fun z => z.1.2) h])
      rw [if_neg hpi, if_neg hne]
      by_cases hpi' : (pw i₀ κ, iw i₀ κ) = (p', i')
      · -- an arc in the pair of pants of the colour `true`
        obtain ⟨e1, e2⟩ := Prod.mk.inj hpi'
        have hc' : Q.colour (pw i₀ (κ - 1)) = Q.colour p := by
          rw [e1, hp'] at hcol'
          rw [hp]
          simpa using hcol'.symm
        obtain ⟨e3, e4⟩ := Q.curve_injective hc' (by rw [← hcur', e1, e2, hc])
        rw [if_pos hpi', if_pos (by rw [e1, e2]), hr i₀ κ, hs', e1, e2, e3, e4]
        simp only [hp, hp', Bool.false_eq_true, if_false, if_true, hn', Φ]
        ring
      · rw [if_neg hpi', if_neg]
        intro h
        exact hpi' (by
          rw [show pw i₀ κ = p' by simpa using congrArg (fun z => z.1.1) h,
            show iw i₀ κ = i' by simpa using congrArg (fun z => z.1.2) h])
  · intro j₁ hj₁
    have hleft : ∀ q l, (G i₀ j₁, A i₀ j₁) = ((q, (Sum.inr l : Bool ⊕ Fin 3)), (1 : Fin 3)) →
        False := fun q l h => by
      obtain ⟨κ, hκ⟩ := hall i₀ j₁ (by
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, hside]
        simp [PantsPattern.side])
      exact hj₁ κ hκ
    rw [if_neg fun h => hleft _ _ h, if_neg fun h => hleft _ _ h]

open Classical in
/-- For cut curves which sweep out a subset `C` whose corner numbers lie in the
cone, each cut into arcs: the sum over the crossings of a pants curve of the number of turns of
the arc after the crossing minus the number of backward turns of the arc before it, with the
sign `+` for the crossings into the pair of pants of the colour `false`, is the front corner
number at the curve in that pair of pants minus the one in the pair of pants of the colour
`true`. -/
theorem IsCutCurveOf.sum_turns_sub_eq
    (hcs : ∀ i, lam.IsCutCurveOf C (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    (hC : C = ⋃ i, range (δ i)) (hdisj : ∀ i i' s s', δ i s = δ i' s' → i = i')
    (hside : lam.side = Q.side)
    (hx : ∀ g k, (C ∩ lam.edgeSet (lam.side g k)).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    {mw : Fin n → ℕ} {J : Fin n → ℤ → ℤ} {pw : Fin n → ℤ → P} {iw nw : Fin n → ℤ → Fin 3}
    {rw sw : Fin n → ℤ → ℕ}
    (hJ : ∀ i κ, J i (κ + mw i) = J i κ + M i)
    (hJs : ∀ i κ, J i (κ + 1) = J i κ + (4 * rw i κ + 4 * sw i κ + 3 : ℕ))
    (ha : ∀ i κ, A i (J i κ) = 1)
    (hf : ∀ i κ, G i (J i κ) = (pw i κ, .inr (iw i κ)))
    (hcurve : ∀ i κ, Q.curve (pw i (κ + 1)) (iw i (κ + 1)) = Q.curve (pw i κ) (nw i κ))
    (hcol : ∀ i κ, Q.colour (pw i (κ + 1)) = !Q.colour (pw i κ))
    (hall : ∀ i j, (lam.side (G i j) (A i j)).isLeft → ∃ κ, J i κ = j)
    (hr : ∀ i κ, rw i κ =
      (if Q.colour (pw i κ) then
        x (pw i κ, .inr (iw i κ)) 1 - 1 - (lam.cutState C (T i) (G i) (A i) (Y i) (J i κ)).2.2 +
          x (pw i κ, .inl false) (-iw i κ)
      else (lam.cutState C (T i) (G i) (A i) (Y i) (J i κ)).2.2 +
          x (pw i κ, .inl false) (iw i κ)) /
        x (pw i κ, .inr (iw i κ)) (if Q.colour (pw i κ) then 1 else 2))
    (hs : ∀ i κ, sw i κ =
      (if Q.colour (pw i κ) then
        (lam.cutState C (T i) (G i) (A i) (Y i) (J i (κ + 1))).2.2 +
          x (pw i κ, .inl false) (-nw i κ)
      else x (pw i κ, .inr (nw i κ)) 2 - 1 -
          (lam.cutState C (T i) (G i) (A i) (Y i) (J i (κ + 1))).2.2 +
          x (pw i κ, .inl false) (nw i κ)) /
        x (pw i κ, .inr (nw i κ)) (if Q.colour (pw i κ) then 1 else 2))
    {p p' : P} {i i' : Fin 3} (hp : Q.colour p = false) (hp' : Q.colour p' = true)
    (hc : Q.curve p i = Q.curve p' i') :
    ∑ i₀, ∑ κ ∈ Finset.range (mw i₀),
      (if (pw i₀ κ, iw i₀ κ) = (p, i) then (rw i₀ κ : ℤ) - sw i₀ (κ - 1)
      else if (pw i₀ κ, iw i₀ κ) = (p', i') then -((rw i₀ κ : ℤ) - sw i₀ (κ - 1)) else 0) =
      (x (p, .inl false) i : ℤ) - x (p', .inl false) (-i') := by
  rw [← IsCutCurveOf.sum_Ico_turns_sub_eq hcs hC hdisj hside hx hcone hpos hJ hJs ha hf hcurve hcol
    hall hr hs (fun _ => 0) hp hp' hc]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp

end IdealTriangulation

end Surface
