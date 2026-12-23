import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BigonChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.FirstMove

/-!
# Values of a second Reidemeister move at canonical colourings

A canonical colouring of a diagram with a bigon lies at one of the two mixed resolutions of the
new crossings, and off the bigon it gives a colouring of the straight one. Bar-Natan's map has
value zero unless this agrees with the colours before the move, and then a unit.

## Main results

* `ReidemeisterTwoData.colour_eq_of_formalEntry`,
  `ReidemeisterTwoData.isUnit_colourEntry_formalEntry`;
* `ReidemeisterTwoData.colour_unique`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterTwoData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D} {k' : PointColouring D'}

/-- A canonical colouring smooths the two new crossings differently. -/
theorem mem_crossingA_iff (hk' : IsCanonicalColour D' B' k') :
    M.crossingA ∈ B' ↔ M.crossingB ∉ B' := by
  have e₁ := hk'.edge (M.crossingA, M.s)
  have e₂ := hk'.edge (M.crossingA, M.s + 3)
  rw [M.edge_s] at e₁
  rw [M.edge_s_add_three] at e₂
  have na := hk'.ne M.crossingA
  have nb := hk'.ne M.crossingB
  have ha₁ := hk'.smoothPartner (M.crossingA, 0)
  have ha₂ := hk'.smoothPartner (M.crossingA, 2)
  have hb₁ := hk'.smoothPartner (M.crossingB, 0)
  have hb₂ := hk'.smoothPartner (M.crossingB, 2)
  rcases even_slot_eq M.s_even with ⟨hs, -⟩ | ⟨hs, -⟩ <;>
    rcases even_slot_eq M.t_even with ⟨ht, -⟩ | ⟨ht, -⟩ <;>
      rw [hs, ht] at e₁ e₂ <;>
        by_cases hA : M.crossingA ∈ B' <;> by_cases hB : M.crossingB ∈ B' <;>
          simp_all [UnorientedDiagram.smoothPartner]

/-- Off the bigon a canonical colouring colours the straight resolution. -/
theorem exists_straight_colouring (hk' : IsCanonicalColour D' B' k') :
    ∃ l, IsColoured D' (insert M.crossingB (B'.erase M.crossingA)) l ∧
      ∀ q, ¬ M.IsInnerPoint q → l q = k' q := by
  classical
  have hab := M.mem_crossingA_iff hk'
  by_cases hA : M.crossingA ∈ B'
  swap
  · refine ⟨k', ?_, fun _ _ => rfl⟩
    rw [Finset.erase_eq_of_notMem hA, Finset.insert_eq_of_mem (not_not.1 (mt hab.2 hA))]
    exact hk'.toIsColoured
  have hB := hab.1 hA
  have pa := (smoothPartner_even B' M.crossingA M.s_even).1 hA
  have pb := (smoothPartner_even B' M.crossingB M.t_even).2 hB
  set c₀ := k' (inl (M.crossingA, M.s + 1))
  let l : PointColouring D' := fun q => if M.IsInnerPoint q then c₀ else k' q
  have inner : ∀ x, M.IsInnerPoint (inl x) ↔ M.IsInner x := fun x => by simp [IsInnerPoint]
  refine ⟨l, ⟨fun x => ?_, fun x => ?_⟩, fun q hq => if_neg hq⟩
  · have hiff : M.IsInner (D'.edge x) ↔ M.IsInner x := by
      have step : ∀ w, M.IsInner w → M.IsInner (D'.edge w) := by
        rintro w (rfl | rfl | rfl | rfl) <;>
          simp [IsInner, M.edge_s, M.edge_s_add_three, M.edge_t, M.edge_t_add_one]
      exact ⟨fun h => D'.edge_edge x ▸ step _ h, step x⟩
    simp only [l, inner, hiff, hk'.edge x]
  · have la : ∀ u, l (inl (M.crossingA, u)) = c₀ := by
      intro u
      simp only [l, inner, M.isInner_crossingA_iff]
      have h := hk'.smoothPartner (M.crossingA, M.s + 2)
      rw [pa.2.2.1] at h
      rcases (by decide : ∀ s u : Fin 4, u = s ∨ u = s + 1 ∨ u = s + 2 ∨ u = s + 3) M.s u with
        rfl | rfl | rfl | rfl <;> split_ifs <;> simp_all [c₀]
    have lb : ∀ u, l (inl (M.crossingB, u)) = c₀ := by
      have e := hk'.edge (M.crossingA, M.s)
      rw [M.edge_s] at e
      have n₁ := hk'.ne_opposite (M.crossingA, M.s)
      have n₂ := hk'.ne_opposite (M.crossingB, M.t)
      have h₁ := hk'.smoothPartner (M.crossingA, M.s + 2)
      rw [pa.2.2.1] at h₁
      have h₂ := hk'.smoothPartner (M.crossingB, M.t + 2)
      rw [pb.2.2.1] at h₂
      simp only [UnorientedDiagram.opposite] at n₁ n₂
      have key : k' (inl (M.crossingB, M.t + 2)) = c₀ := by
        simp only [c₀]
        revert e n₁ n₂ h₁
        cases k' (inl (M.crossingB, M.t + 2)) <;> cases k' (inl (M.crossingA, M.s + 1)) <;>
          cases k' (inl (M.crossingA, M.s + 2)) <;> cases k' (inl (M.crossingA, M.s)) <;>
            cases k' (inl (M.crossingB, M.t)) <;> simp
      intro u
      simp only [l, inner, M.isInner_crossingB_iff]
      rcases (by decide : ∀ t u : Fin 4, u = t ∨ u = t + 1 ∨ u = t + 2 ∨ u = t + 3) M.t u with
        rfl | rfl | rfl | rfl <;> split_ifs <;> simp_all
    obtain ⟨c, u⟩ := x
    by_cases ha : c = M.crossingA
    · subst ha; exact (la _).trans (la u).symm
    by_cases hb : c = M.crossingB
    · subst hb; exact (lb _).trans (lb u).symm
    have hni : ∀ v, ¬ M.IsInner (c, v) := fun v => by simp [IsInner, ha, hb]
    rw [show D'.smoothPartner (insert M.crossingB (B'.erase M.crossingA)) (c, u) =
        D'.smoothPartner B' (c, u) from
      D'.toUnorientedDiagram.smoothPartner_of_iff (by simp [ha, hb])]
    have h := hk'.smoothPartner (c, u)
    have hp : D'.smoothPartner B' (c, u) = (c, (D'.smoothPartner B' (c, u)).2) := rfl
    rw [hp] at h ⊢
    simp only [l, inner, hni, if_false, h]

/-- A value other than zero makes the colours agree off the bigon. -/
theorem colour_eq_of_formalEntry (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    (h : colourEntry k k' (M.formalEntry ℤ hD hD' B B') ≠ 0) {p q}
    (hq : ¬ M.IsInnerPoint q)
    (hpq : markedCircle (M.identify p) (M.liftState B) = markedCircle q (M.liftState B)) :
    k' q = k p := by
  classical
  by_contra hne
  refine h ?_
  rw [M.liftState_eq] at hpq
  rw [formalEntry]
  split_ifs with hs ha
  · subst hs
    refine colourEntry_pointSurface_eq_zero hk hk' _ (p := p) (q := M.identify p) rfl fun e => ?_
    exact hne ((hk'.eq_of_closedCircleOf_eq (hD := hD')
      ((closedCircleOf_eq_iff hD' _ _).2 hpq)).symm.trans e.symm)
  · subst ha
    refine colourEntry_pointSurface_eq_zero hk hk' _ (p := p) (q := q) ⟨hpq, ?_⟩ (Ne.symm hne)
    exact fun e => hq ((M.markedCircle_small (Finset.mem_insert_self _ _)
      (by simp [M.old_ne_crossingB, M.crossingA_ne_crossingB.symm])).1 e)
  · exact map_zero _

theorem isUnit_colourEntry_formalEntry (hk : IsCanonicalColour D B k)
    (hk' : IsCanonicalColour D' B' k') (hold : ∀ x, k' (inl (M.old x.1, x.2)) = k (inl x))
    (hfree : ∀ i, ∃ q, ¬ M.IsInnerPoint q ∧ markedCircle (M.freeCircle i) (M.liftState B) =
      markedCircle q (M.liftState B) ∧ k' q = k (inr i)) :
    IsUnit (colourEntry k k' (M.formalEntry ℤ hD hD' B B')) := by
  classical
  have hab := M.mem_crossingA_iff hk'
  have hmem : ∀ c, M.old c ∈ B' ↔ c ∈ B := fun c => hk.mem_iff_mem hk' fun s => hold (c, s)
  have hlift : insert M.crossingB (B'.erase M.crossingA) = M.liftState B := by
    ext c
    by_cases ha : c = M.crossingA
    · subst ha; simp [M.crossingA_not_mem_liftState, M.crossingA_ne_crossingB]
    by_cases hb : c = M.crossingB
    · subst hb; simp [M.crossingB_mem_liftState]
    obtain ⟨c, rfl⟩ := M.exists_old_of_ne ha hb
    simp [M.old_mem_liftState, ha, hb, hmem]
  obtain ⟨l, hl, hlq⟩ := M.exists_straight_colouring hk'
  rw [hlift] at hl
  have on : ∀ {p q}, markedCircle p (M.liftState B) = markedCircle q (M.liftState B) →
      l p = l q := fun e =>
    hl.eq_of_closedCircleOf_eq (hD := hD') ((closedCircleOf_eq_iff hD' _ _).2 e)
  have hφ : ∀ p, l (M.identify p) = k p := by
    rintro (x | i)
    · refine (hlq _ ?_).trans (hold x)
      rintro ⟨y, hy, hy'⟩
      exact M.not_isInner_old x.1 x.2 (inl_injective hy ▸ hy')
    · obtain ⟨q, hq, hc, he⟩ := hfree i
      exact (on hc).trans ((hlq q hq).trans he)
  have hmark : ∀ q, ¬ M.IsInnerPoint q → ∀ p, markedCircle (M.identify p) (M.liftState B) =
      markedCircle q (M.liftState B) → k p = k' q :=
    fun q hq p e => ((hφ p).symm.trans (on e)).trans (hlq q hq)
  rw [formalEntry, ← M.liftState_eq]
  split_ifs with hs ha
  · refine isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured _ ?_
    rintro p q rfl
    obtain ⟨q', hq', hc⟩ := M.exists_not_inner_of_mem (M.identify p)
    have hB : M.crossingB ∈ M.liftState B := M.crossingB_mem_liftState B
    refine (hmark q' hq' p (hc _ hB).symm).trans ?_
    exact hk'.eq_of_closedCircleOf_eq (hD := hD')
      ((closedCircleOf_eq_iff hD' _ _).2 (hc B' (hs ▸ hB)))
  · refine isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured _ fun p q hR => ?_
    refine hmark q (fun hq => hR.2 ?_) p hR.1
    exact (M.markedCircle_small (ha ▸ Finset.mem_insert_self _ _)
      (ha ▸ by simp [M.old_ne_crossingB, M.crossingA_ne_crossingB.symm])).2 hq
  · exfalso
    by_cases hA : M.crossingA ∈ B'
    · refine ha ?_
      have hB : M.crossingB ∉ B' := hab.1 hA
      ext c
      by_cases hca : c = M.crossingA
      · subst hca; simp [hA]
      by_cases hcb : c = M.crossingB
      · subst hcb; simp [hB, M.crossingA_ne_crossingB.symm, M.old_ne_crossingB]
      obtain ⟨c, rfl⟩ := M.exists_old_of_ne hca hcb
      simp [hca, M.old_injective.eq_iff, hmem]
    · refine hs ?_
      rw [← hlift, Finset.erase_eq_of_notMem hA,
        Finset.insert_eq_of_mem (not_not.1 (mt hab.2 hA))]

/-- The colours off the bigon determine a canonical colouring. -/
theorem colour_unique (hk' : IsCanonicalColour D' B' k') {C : Finset (Fin D'.numCrossings)}
    {l : PointColouring D'} (hl : IsCanonicalColour D' C l)
    (e : ∀ q, ¬ M.IsInnerPoint q → k' q = l q) : k' = l := by
  funext q
  by_cases hq : M.IsInnerPoint q
  swap
  · exact e q hq
  obtain ⟨x, rfl, hx⟩ := hq
  have hopp : ¬ M.IsInner (D'.opposite x) := by
    have hs := M.s_even
    have ht := M.t_even
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [UnorientedDiagram.opposite, M.isInner_crossingA_iff, M.isInner_crossingB_iff,
        add_assoc]
  have h := e (inl (D'.opposite x)) fun ⟨y, hy, hy'⟩ => hopp (inl_injective hy ▸ hy')
  have h₁ := hk'.ne_opposite x
  have h₂ := hl.ne_opposite x
  rw [h] at h₁
  revert h₁ h₂
  cases k' (inl x) <;> cases l (inl x) <;> cases l (inl (D'.opposite x)) <;> simp

end Canon.LinkHomology.ReidemeisterTwoData
