import Canon.Lemmas.StateCircles.CableRails
import Canon.Lemmas.StateCircles.CableSkip
import Canon.Lemmas.StateCircles.SubDiagram

/-!
# The arcs of the smaller cable inside the larger one

In the setting of `Canon.Lemmas.StateCircles.CableSkip`, with the `k + 2` copies of the arc at
`d₀` cut and closed up by a pairing that joins the ends at `d₀` of the copies `j` and `j + 1`:
every arc of the closed-up `k`-th cable is an arc of the closed-up `(k + 2)`-th cable followed
straight across the crossings on the two copies.

* `StateCircles.Cable.exists_passes_embed`: the statement.
-/

namespace StateCircles

namespace Cable

open TemperleyLiebB Sum

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) {out : H → Bool}
  (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d) {k j : ℕ} (hj : j ≤ k)
  (d₀ : H) (κ : Fin (k + 2) ⊕ Fin (k + 2) → Fin (k + 2) ⊕ Fin (k + 2))

include h ho_ab hj in
/-- Along a row of a grid, the columns of the two copies are passed. -/
theorem passes_grid (d : H) (R : Fin (k + 2)) (S₂ : ℕ) :
    ∀ (S₁ : ℕ) (hS₁ : S₁ < k + 2) (h21 : S₂ ≤ S₁),
      (∀ c, S₂ ≤ c → c < S₁ →
        c = railPos t out k j (a d) ∨ c = railPos t out k j (a d) + 1) →
      Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j)) (d, R, ⟨S₁, hS₁⟩) (d, R, ⟨S₂, by omega⟩) := by
  intro S₁
  induction S₁ with
  | zero =>
    intro hS₁ h21 _
    obtain rfl : S₂ = 0 := by omega
    exact Passes.refl _ _ _ _ _
  | succ S₁ ih =>
    intro hS₁ h21 hcol
    by_cases e : S₂ = S₁ + 1
    · subst e
      exact Passes.refl _ _ _ _ _
    · have hne : (((d, R, ⟨S₁ + 1, hS₁⟩) : H × Fin (k + 2) × Fin (k + 2)).2.2 : ℕ) ≠ 0 :=
        Nat.succ_ne_zero S₁
      have e1 : strandPerm h (k + 2) (d, R, ⟨S₁ + 1, hS₁⟩) = (d, R, ⟨S₁, by omega⟩) :=
        strandPerm_of_ne_zero h (k + 2) d R _ hne
      have e2 : cutEdge α a b t out (k + 2) d₀ κ (d, R, ⟨S₁ + 1, hS₁⟩) =
          pairA a (k + 2) (pairB b (k + 2) (d, R, ⟨S₁, by omega⟩)) := by
        rw [cutEdge_of_ne_zero (k + 2) d₀ κ _ hne, ← e1, strandPerm_apply,
          pairA_pairB_pairA_pairB h]
      have hnot : cutEdge α a b t out (k + 2) d₀ κ (d, R, ⟨S₁ + 1, hS₁⟩) ∉
          Set.range (embed a t out k j) := by
        rw [e2, mem_range_embed hj, not_not, onRail_pairA h, onRail_pairB h ho_ab hj]
        exact Or.inr (hcol S₁ (by omega) (by omega))
      have hstep := Passes.step (a := pairA a (k + 2)) (b := pairB b (k + 2)) hnot
      rw [e2, pairA_pairB_pairA_pairB h] at hstep
      exact hstep.trans (ih (by omega) (by omega) fun c hc hc' => hcol c hc (by omega))

include h ho_ab hj in
/-- Arriving at the side of a grid on a row of the smaller cable, the strand goes on to the
first column of the smaller cable. -/
theorem passes_final (u : H × Fin (k + 2) × Fin (k + 2)) (x : H × Fin k × Fin k)
    (hx : (x.2.2 : ℕ) = 0)
    (hu : cutEdge α a b t out (k + 2) d₀ κ u =
      (x.1, skipTwo (railPos t out k j x.1) x.2.1, ⟨0, Nat.succ_pos _⟩)) :
    ∃ v, Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j)) u v ∧
      cutEdge α a b t out (k + 2) d₀ κ v = embed a t out k j x := by
  obtain ⟨d', r', s'⟩ := x
  have hk : 0 < k := r'.pos
  simp only at hx hu
  by_cases hp : 0 < railPos t out k j (a d')
  · refine ⟨u, Passes.refl _ _ _ _ _, ?_⟩
    rw [hu]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    show (0 : ℕ) = (skipTwo (railPos t out k j (a d')) s' : ℕ)
    rw [skipTwo_val, if_pos (by omega), hx]
  · have hp0 : railPos t out k j (a d') = 0 := by omega
    have hnot : cutEdge α a b t out (k + 2) d₀ κ u ∉ Set.range (embed a t out k j) := by
      rw [hu, mem_range_embed hj, not_not]
      exact Or.inr (Or.inl hp0.symm)
    have hstep := Passes.step (a := pairA a (k + 2)) (b := pairB b (k + 2)) hnot
    rw [hu] at hstep
    have e1 : pairA a (k + 2) (pairB b (k + 2)
        (d', skipTwo (railPos t out k j d') r', (⟨0, Nat.succ_pos _⟩ : Fin (k + 2)))) =
        (a (b d'), (skipTwo (railPos t out k j d') r').rev, ⟨k + 1, by omega⟩) := by
      refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      show (((⟨0, Nat.succ_pos _⟩ : Fin (k + 2)).rev : Fin (k + 2)) : ℕ) = k + 1
      rw [Fin.val_rev]
      show k + 2 - (0 + 1) = k + 1
      omega
    rw [e1] at hstep
    have hgrid := passes_grid h ho_ab hj d₀ κ (a (b d')) (skipTwo (railPos t out k j d') r').rev
      k (k + 1) (by omega) (by omega) (fun c hc hc' => by
        left
        rw [h.a_a, railPos_b h ho_ab hj, hp0]
        omega)
    refine ⟨_, hstep.trans hgrid, ?_⟩
    have hne : (((a (b d'), (skipTwo (railPos t out k j d') r').rev, ⟨k, by omega⟩) :
        H × Fin (k + 2) × Fin (k + 2)).2.2 : ℕ) ≠ 0 := by
      show k ≠ 0
      omega
    rw [cutEdge_of_ne_zero (k + 2) d₀ κ _ hne]
    have e2 : edge α a b t (k + 2)
        (a (b d'), (skipTwo (railPos t out k j d') r').rev, ⟨k, by omega⟩) =
        (a (b (a (b d'))), (skipTwo (railPos t out k j d') r').rev.rev,
          ⟨k + 2 - k, by omega⟩) := dif_neg hne
    rw [e2, ab_ab h, Fin.rev_rev]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    show k + 2 - k = (skipTwo (railPos t out k j (a d')) s' : ℕ)
    rw [skipTwo_val, hp0, if_neg (by omega), hx]
    omega

section Rails

variable {Q : ℕ} (hlast : (baseStrandPerm h ^ (Q - 1)) (a (b d₀)) = α d₀)
  (hinj : ∀ q q', q < Q → q' < Q →
    (baseStrandPerm h ^ q) (a (b d₀)) = (baseStrandPerm h ^ q') (a (b d₀)) → q = q')

include hj in
theorem railRow_rail (j₁ : Fin (k + 2)) (hj₁ : (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1) (i : ℕ) :
    RailRow t out k j (rail h (k + 2) out d₀ j₁ i) := by
  rw [railRow_iff hj]
  unfold rail
  simp only [strandIdx_strandIdx]
  exact hj₁

include hj in
theorem rail_notMem_range (j₁ : Fin (k + 2)) (hj₁ : (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1) (i : ℕ) :
    rail h (k + 2) out d₀ j₁ i ∉ Set.range (embed a t out k j) := by
  rw [mem_range_embed hj, not_not]
  exact Or.inl (railRow_rail h hj d₀ j₁ hj₁ i)

include ho_ab hj in
theorem pairA_pairB_rail_notMem_range (j₁ : Fin (k + 2))
    (hj₁ : (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1) (i : ℕ) :
    pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ i)) ∉
      Set.range (embed a t out k j) := by
  rw [mem_range_embed hj, not_not, onRail_pairA h, onRail_pairB h ho_ab hj]
  exact Or.inl (railRow_rail h hj d₀ j₁ hj₁ i)

include ho_α ho_ab hj hlast hinj in
/-- A copy of the strand is passed from its first dart on. -/
theorem passes_rail_forward (j₁ : Fin (k + 2)) (hj₁ : (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1) :
    ∀ i, i < Q * (k + 2) →
      Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j)) (rail h (k + 2) out d₀ j₁ 0)
        (rail h (k + 2) out d₀ j₁ i) := by
  intro i
  induction i with
  | zero => exact fun _ => Passes.refl _ _ _ _ _
  | succ i ih =>
    intro hi
    have e := cutEdge_rail h (k + 2) ho_α ho_ab d₀ hlast hinj κ j₁ i hi
    have hnot : cutEdge α a b t out (k + 2) d₀ κ (rail h (k + 2) out d₀ j₁ i) ∉
        Set.range (embed a t out k j) := by
      rw [e]
      exact pairA_pairB_rail_notMem_range h ho_ab hj d₀ j₁ hj₁ (i + 1)
    have hstep := Passes.step (a := pairA a (k + 2)) (b := pairB b (k + 2)) hnot
    rw [e, pairA_pairB_pairA_pairB h] at hstep
    exact (ih (by omega)).trans hstep

include ho_α ho_ab hj hlast hinj in
/-- A copy of the strand is passed backwards down to its first dart. -/
theorem passes_rail_backward (hκ : ∀ p, κ (κ p) = p) (j₁ : Fin (k + 2))
    (hj₁ : (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1) :
    ∀ i, i < Q * (k + 2) →
      Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j))
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ i)))
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ 0))) := by
  intro i
  induction i with
  | zero => exact fun _ => Passes.refl _ _ _ _ _
  | succ i ih =>
    intro hi
    have e := cutEdge_rail h (k + 2) ho_α ho_ab d₀ hlast hinj κ j₁ i hi
    have e' : cutEdge α a b t out (k + 2) d₀ κ
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ (i + 1)))) =
        rail h (k + 2) out d₀ j₁ i := by
      rw [← e]
      exact rewire_rewire (edge_edge h (k + 2)) (cutDart_injective h (k + 2) d₀)
        (fun p => ⟨p.swap, edge_cutDart h (k + 2) ho_α ho_ab d₀ p⟩) hκ _
    have hnot : cutEdge α a b t out (k + 2) d₀ κ
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ (i + 1)))) ∉
        Set.range (embed a t out k j) := by
      rw [e']
      exact rail_notMem_range h hj d₀ j₁ hj₁ i
    have hstep := Passes.step (a := pairA a (k + 2)) (b := pairB b (k + 2)) hnot
    rw [e'] at hstep
    exact hstep.trans (ih (by omega))

include ho_α ho_ab hj hlast hinj in
/-- Arriving at the far end of one of the two copies, the strand runs back along it, through the
cap, and along the other copy to its far end. -/
theorem passes_rails (hQ : 0 < Q) (hκ : ∀ p, κ (κ p) = p) (j₁ j₂ : Fin (k + 2))
    (hj₁ : (j₁ : ℕ) = j ∨ (j₁ : ℕ) = j + 1) (hj₂ : (j₂ : ℕ) = j ∨ (j₂ : ℕ) = j + 1)
    (hcap : κ (inl j₁) = inl j₂) (u : H × Fin (k + 2) × Fin (k + 2))
    (hu : cutEdge α a b t out (k + 2) d₀ κ u = cutDart α t out (k + 2) d₀ (inr j₁)) :
    Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j)) u (rail h (k + 2) out d₀ j₂ (Q * (k + 2) - 1)) ∧
      cutEdge α a b t out (k + 2) d₀ κ (rail h (k + 2) out d₀ j₂ (Q * (k + 2) - 1)) =
        cutDart α t out (k + 2) d₀ (κ (inr j₂)) := by
  have hn : Q * (k + 2) - 1 < Q * (k + 2) := by
    have : 0 < Q * (k + 2) := Nat.mul_pos hQ (Nat.succ_pos _)
    omega
  have hl₁ : rail h (k + 2) out d₀ j₁ (Q * (k + 2) - 1) = cutDart α t out (k + 2) d₀ (inr j₁) :=
    rail_last h (k + 2) d₀ hlast hQ j₁
  have hl₂ : rail h (k + 2) out d₀ j₂ (Q * (k + 2) - 1) = cutDart α t out (k + 2) d₀ (inr j₂) :=
    rail_last h (k + 2) d₀ hlast hQ j₂
  have hz₁ : pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ 0)) =
      cutDart α t out (k + 2) d₀ (inl j₁) := by
    rw [rail_zero h (k + 2) ho_ab, pairA_pairB_pairA_pairB h]
    rfl
  have hz₂ : pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₂ 0)) =
      cutDart α t out (k + 2) d₀ (inl j₂) := by
    rw [rail_zero h (k + 2) ho_ab, pairA_pairB_pairA_pairB h]
    rfl
  constructor
  · -- to the far end of the first copy
    have hnot : cutEdge α a b t out (k + 2) d₀ κ u ∉ Set.range (embed a t out k j) := by
      rw [hu, ← hl₁]
      exact rail_notMem_range h hj d₀ j₁ hj₁ _
    have hstep := Passes.step (a := pairA a (k + 2)) (b := pairB b (k + 2)) hnot
    rw [hu, ← hl₁] at hstep
    -- back along the first copy
    have hback := passes_rail_backward h ho_α ho_ab hj d₀ κ hlast hinj hκ j₁ hj₁ _ hn
    -- through the cap
    have ecap : cutEdge α a b t out (k + 2) d₀ κ
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ 0))) =
        pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₂ 0)) := by
      rw [hz₁, hz₂]
      exact (rewire_att _ (cutDart_injective h (k + 2) d₀) κ (inl j₁)).trans
        (congrArg (cutDart α t out (k + 2) d₀) hcap)
    have hnot' : cutEdge α a b t out (k + 2) d₀ κ
        (pairA a (k + 2) (pairB b (k + 2) (rail h (k + 2) out d₀ j₁ 0))) ∉
        Set.range (embed a t out k j) := by
      rw [ecap]
      exact pairA_pairB_rail_notMem_range h ho_ab hj d₀ j₂ hj₂ 0
    have hstep' := Passes.step (a := pairA a (k + 2)) (b := pairB b (k + 2)) hnot'
    rw [ecap, pairA_pairB_pairA_pairB h] at hstep'
    -- along the second copy
    have hfwd := passes_rail_forward h ho_α ho_ab hj d₀ κ hlast hinj j₂ hj₂ _ hn
    exact ((hstep.trans hback).trans hstep').trans hfwd
  · rw [hl₂]
    exact rewire_att _ (cutDart_injective h (k + 2) d₀) κ (inr j₂)

end Rails

section Return

variable {Q : ℕ} (hQ : 0 < Q) (hlast : (baseStrandPerm h ^ (Q - 1)) (a (b d₀)) = α d₀)
  (hinj : ∀ q q', q < Q → q' < Q →
    (baseStrandPerm h ^ q) (a (b d₀)) = (baseStrandPerm h ^ q') (a (b d₀)) → q = q')
  {up : Fin k → Fin (k + 2)} (hup : ∀ i, (up i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 2)
  {κ₀ : Fin k ⊕ Fin k → Fin k ⊕ Fin k} (hκ : ∀ p, κ (κ p) = p)
  (hcap : κ (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩)
  (hmid : ∀ x, κ (Sum.map up up x) ≠ inr ⟨j, by omega⟩ →
    κ (Sum.map up up x) ≠ inr ⟨j + 1, by omega⟩ → Sum.map up up (κ₀ x) = κ (Sum.map up up x))
  (hleft : ∀ x, κ (Sum.map up up x) = inr ⟨j, by omega⟩ →
    Sum.map up up (κ₀ x) = κ (inr ⟨j + 1, by omega⟩))
  (hright : ∀ x, κ (Sum.map up up x) = inr ⟨j + 1, by omega⟩ →
    Sum.map up up (κ₀ x) = κ (inr ⟨j, by omega⟩))

include ho_α ho_ab hQ hlast hinj hup hκ hcap hmid hleft hright in
/-- **The arcs of the smaller cable in the larger one.**  Every arc of the closed-up `k`-th cable
is an arc of the closed-up `(k + 2)`-th cable followed straight across crossings on the copies
`j` and `j + 1`. -/
theorem exists_passes_embed (x : H × Fin k × Fin k) :
    ∃ v, Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j)) (embed a t out k j x) v ∧
      cutEdge α a b t out (k + 2) d₀ κ v =
        embed a t out k j (cutEdge α a b t out k d₀ κ₀ x) := by
  obtain ⟨d, r, s⟩ := x
  have hk : 0 < k := r.pos
  have hs' := s.isLt
  have hsk := skipTwo_val (railPos t out k j (a d)) s
  by_cases hs : (s : ℕ) = 0
  · -- to the side of the grid
    have P1 : Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
        (Set.range (embed a t out k j)) (embed a t out k j (d, r, s))
        (d, skipTwo (railPos t out k j d) r, ⟨0, Nat.succ_pos _⟩) :=
      passes_grid h ho_ab hj d₀ κ d (skipTwo (railPos t out k j d) r) 0
        (skipTwo (railPos t out k j (a d)) s : ℕ) (skipTwo _ s).isLt (Nat.zero_le _)
        (fun c _ hc => by
          rw [hsk] at hc
          split_ifs at hc <;> omega)
    by_cases hcut : ∃ p, cutDart α t out k d₀ p = (d, r, s)
    · obtain ⟨p, hp⟩ := hcut
      have e0 : cutEdge α a b t out k d₀ κ₀ (d, r, s) = cutDart α t out k d₀ (κ₀ p) := by
        rw [← hp]
        exact rewire_att _ (cutDart_injective h k d₀) κ₀ p
      have ev : (d, skipTwo (railPos t out k j d) r, (⟨0, Nat.succ_pos _⟩ : Fin (k + 2))) =
          cutDart α t out (k + 2) d₀ (Sum.map up up p) := by
        rw [cutDart_map hj hup d₀ p, hp]
      rw [ev] at P1
      have eα : ∀ q, cutEdge α a b t out (k + 2) d₀ κ (cutDart α t out (k + 2) d₀ q) =
          cutDart α t out (k + 2) d₀ (κ q) :=
        fun q => rewire_att _ (cutDart_injective h (k + 2) d₀) κ q
      rw [e0]
      have hfin : ∀ u, cutEdge α a b t out (k + 2) d₀ κ u =
          cutDart α t out (k + 2) d₀ (Sum.map up up (κ₀ p)) →
          ∃ v, Passes (cutEdge α a b t out (k + 2) d₀ κ) (pairA a (k + 2)) (pairB b (k + 2))
              (Set.range (embed a t out k j)) u v ∧
            cutEdge α a b t out (k + 2) d₀ κ v =
              embed a t out k j (cutDart α t out k d₀ (κ₀ p)) := by
        intro u hu
        exact passes_final h ho_ab hj d₀ κ u _ (cutDart_snd_snd k d₀ _)
          (by rw [hu, cutDart_map hj hup])
      by_cases h1 : κ (Sum.map up up p) = inr ⟨j, by omega⟩
      · obtain ⟨P2, e2⟩ := passes_rails h ho_α ho_ab hj d₀ κ hlast hinj hQ hκ ⟨j, by omega⟩
          ⟨j + 1, by omega⟩ (Or.inl rfl) (Or.inr rfl) hcap _
          ((eα _).trans (congrArg (cutDart α t out (k + 2) d₀) h1))
        obtain ⟨v, P3, e3⟩ := hfin _
          (e2.trans (congrArg (cutDart α t out (k + 2) d₀) (hleft p h1).symm))
        exact ⟨v, (P1.trans P2).trans P3, e3⟩
      · by_cases h2 : κ (Sum.map up up p) = inr ⟨j + 1, by omega⟩
        · have hcap' : κ (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ := by rw [← hcap, hκ]
          obtain ⟨P2, e2⟩ := passes_rails h ho_α ho_ab hj d₀ κ hlast hinj hQ hκ
            ⟨j + 1, by omega⟩ ⟨j, by omega⟩ (Or.inr rfl) (Or.inl rfl) hcap' _
            ((eα _).trans (congrArg (cutDart α t out (k + 2) d₀) h2))
          obtain ⟨v, P3, e3⟩ := hfin _
            (e2.trans (congrArg (cutDart α t out (k + 2) d₀) (hright p h2).symm))
          exact ⟨v, (P1.trans P2).trans P3, e3⟩
        · obtain ⟨v, P3, e3⟩ := hfin _
            ((eα _).trans (congrArg (cutDart α t out (k + 2) d₀) (hmid p h1 h2).symm))
          exact ⟨v, P1.trans P3, e3⟩
    · -- an arc between two grids that is not cut
      have hcut' : ∀ p, cutDart α t out k d₀ p ≠ (d, r, s) := fun p hp => hcut ⟨p, hp⟩
      have e0 : cutEdge α a b t out k d₀ κ₀ (d, r, s) = (α d, flip α t k d r, s) :=
        (rewire_of_forall_ne _ κ₀ hcut').trans (dif_pos hs)
      have hcut2 : ∀ q, cutDart α t out (k + 2) d₀ q ≠
          (d, skipTwo (railPos t out k j d) r, ⟨0, Nat.succ_pos _⟩) := by
        rintro (i | i) e
        · have e1 : d₀ = d := congrArg Prod.fst e
          refine hcut' (inl (strandIdx t out k d₀ r)) ?_
          show (d₀, strandIdx t out k d₀ (strandIdx t out k d₀ r), (⟨0, _⟩ : Fin k)) = (d, r, s)
          rw [strandIdx_strandIdx, e1]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext hs.symm))
        · have e1 : α d₀ = d := congrArg Prod.fst e
          refine hcut' (inr (strandIdx t out k (α d₀) r)) ?_
          show (α d₀, strandIdx t out k (α d₀) (strandIdx t out k (α d₀) r), (⟨0, _⟩ : Fin k)) =
            (d, r, s)
          rw [strandIdx_strandIdx, e1]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext hs.symm))
      have e1 : cutEdge α a b t out (k + 2) d₀ κ
          (d, skipTwo (railPos t out k j d) r, ⟨0, Nat.succ_pos _⟩) =
          (α d, skipTwo (railPos t out k j (α d)) (flip α t k d r), ⟨0, Nat.succ_pos _⟩) := by
        have e2 : edge α a b t (k + 2)
            (d, skipTwo (railPos t out k j d) r, (⟨0, Nat.succ_pos _⟩ : Fin (k + 2))) =
            (α d, flip α t (k + 2) d (skipTwo (railPos t out k j d) r), ⟨0, Nat.succ_pos _⟩) :=
          dif_pos rfl
        rw [← flip_skipTwo ho_α hj, ← e2]
        exact rewire_of_forall_ne _ κ hcut2
      rw [e0]
      obtain ⟨v, P3, e3⟩ := passes_final h ho_ab hj d₀ κ _ (α d, flip α t k d r, s) hs e1
      exact ⟨v, P1.trans P3, e3⟩
  · -- an arc inside a grid
    have hcut' : ∀ p, cutDart α t out k d₀ p ≠ (d, r, s) := by
      intro p hp
      have e := cutDart_snd_snd (α := α) (t := t) (out := out) k d₀ p
      rw [hp] at e
      exact hs e
    have e0 : cutEdge α a b t out k d₀ κ₀ (d, r, s) = (a (b d), r.rev, ⟨k - s, by omega⟩) :=
      (rewire_of_forall_ne _ κ₀ hcut').trans (dif_neg hs)
    have hsk' := skipTwo_val (railPos t out k j (a d)) (⟨s - 1, by omega⟩ : Fin k)
    simp only at hsk'
    have P1 := passes_grid h ho_ab hj d₀ κ d (skipTwo (railPos t out k j d) r)
      ((skipTwo (railPos t out k j (a d)) (⟨s - 1, by omega⟩ : Fin k) : ℕ) + 1)
      (skipTwo (railPos t out k j (a d)) s : ℕ) (skipTwo _ s).isLt
      (by rw [hsk, hsk']; split_ifs <;> omega)
      (fun c hc hc' => by
        rw [hsk] at hc'
        rw [hsk'] at hc
        split_ifs at hc hc' <;> omega)
    refine ⟨_, P1, ?_⟩
    rw [e0]
    have hne : (((d, skipTwo (railPos t out k j d) r,
        ⟨(skipTwo (railPos t out k j (a d)) (⟨s - 1, by omega⟩ : Fin k) : ℕ) + 1, by
          rw [hsk']; split_ifs <;> omega⟩) : H × Fin (k + 2) × Fin (k + 2)).2.2 : ℕ) ≠ 0 :=
      Nat.succ_ne_zero _
    rw [cutEdge_of_ne_zero (k + 2) d₀ κ _ hne]
    have e2 : edge α a b t (k + 2) (d, skipTwo (railPos t out k j d) r,
        ⟨(skipTwo (railPos t out k j (a d)) (⟨s - 1, by omega⟩ : Fin k) : ℕ) + 1, by
          rw [hsk']; split_ifs <;> omega⟩) =
        (a (b d), (skipTwo (railPos t out k j d) r).rev,
          ⟨k + 2 - ((skipTwo (railPos t out k j (a d)) (⟨s - 1, by omega⟩ : Fin k) : ℕ) + 1), by
            omega⟩) := dif_neg hne
    rw [e2]
    show _ = (a (b d), skipTwo (railPos t out k j (a (b d))) r.rev,
      skipTwo (railPos t out k j (a (a (b d)))) ⟨k - s, by omega⟩)
    rw [h.a_a, railPos_ab h ho_ab hj, railPos_b h ho_ab hj, ← skipTwo_rev (railPos_le hj d)]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    show k + 2 - ((skipTwo (railPos t out k j (a d)) (⟨s - 1, by omega⟩ : Fin k) : ℕ) + 1) =
      (skipTwo (k - railPos t out k j (a d)) (⟨k - s, by omega⟩ : Fin k) : ℕ)
    have hle := railPos_le (t := t) (out := out) hj (a d)
    rw [hsk', skipTwo_val]
    simp only
    split_ifs <;> omega

end Return

end Cable

end StateCircles
