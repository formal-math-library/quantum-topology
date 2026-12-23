import Canon.Other.Proofs.Lemmas.Knot.Erasure

/-!
# What the Reidemeister moves keep

Oriented crossings can be erased, a kink is positive exactly when its first slot is even, a
removable bigon has one crossing of each sign, and each move keeps the number of components. The
second and third moves and the framed first move keep the writhe as well.
-/

namespace Canon

open Equiv (swap)

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

theorem swap_pair_opposite {a b : Fin D.numCrossings} (hab : a ≠ b) (s t : Fin 4)
    (x : Fin D.numCrossings × Fin 4) :
    (swap (a, s + 2) (b, t) * swap (a, s) (b, t + 2)) (D.opposite x) =
      D.opposite ((swap (a, s + 2) (b, t) * swap (a, s) (b, t + 2)) x) := by
  obtain ⟨c, r⟩ := x
  by_cases hca : c = a
  · subst hca
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, opposite, Prod.mk.injEq, hab,
      true_and, false_and, if_false]
    split_ifs <;> simp_all [hab.symm] <;> revert r s t <;> decide
  · by_cases hcb : c = b
    · subst hcb
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, opposite, Prod.mk.injEq,
        hab.symm, true_and, false_and, if_false]
      split_ifs <;> simp_all [hab.symm] <;> revert r s t <;> decide
    · simp [Equiv.swap_apply_def, opposite, hca, hcb]

theorem triangleSlide_opposite {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (s t u : Fin 4) (x : Fin D.numCrossings × Fin 4) :
    D.triangleSlide a b c s t u (D.opposite x) = D.opposite (D.triangleSlide a b c s t u x) := by
  have h2 := swap_pair_opposite (D := D) hbc (t + 1) u
  have h3 := swap_pair_opposite (D := D) hca (u + 1) (s + 3)
  have e1 : ∀ r : Fin 4, r + 1 + 2 = r + 3 ∧ r + 3 + 2 = r + 1 := by decide
  simp only [e1] at h2 h3
  simp only [Equiv.Perm.mul_apply] at h2 h3
  have h1 := swap_pair_opposite (D := D) hab s t
  simp only [Equiv.Perm.mul_apply] at h1
  simp only [triangleSlide, Equiv.Perm.mul_apply, h3, h2, h1]

theorem IsReidemeisterOne.numComponents_eq (h : D.IsReidemeisterOne D') :
    D'.numComponents = D.numComponents := by
  obtain ⟨c, s, e, -, he⟩ := h
  exact he.numComponents_eq

theorem IsReidemeisterOne.numCrossings_eq (h : D.IsReidemeisterOne D') :
    D'.numCrossings + 1 = D.numCrossings := by
  obtain ⟨c, s, e, -, he⟩ := h
  simpa using he.numCrossings_add

theorem IsReidemeisterTwo.numComponents_eq (h : D.IsReidemeisterTwo D') :
    D'.numComponents = D.numComponents := by
  obtain ⟨c, d, s, t, e, -, he⟩ := h
  exact he.numComponents_eq

theorem IsReidemeisterTwo.numCrossings_eq (h : D.IsReidemeisterTwo D') :
    D'.numCrossings + 2 = D.numCrossings := by
  obtain ⟨c, d, s, t, e, hb, he⟩ := h
  simpa [Finset.card_pair hb.1] using he.numCrossings_add

theorem IsFramedReidemeisterOne.numComponents_eq (h : D.IsFramedReidemeisterOne D') :
    D'.numComponents = D.numComponents := by
  obtain ⟨c, d, s, t, e, -, -, -, -, -, he⟩ := h
  exact he.numComponents_eq

theorem IsFramedReidemeisterOne.numCrossings_eq (h : D.IsFramedReidemeisterOne D') :
    D'.numCrossings + 2 = D.numCrossings := by
  obtain ⟨c, d, s, t, e, hne, -, -, -, -, he⟩ := h
  simpa [Finset.card_pair hne] using he.numCrossings_add

theorem IsReidemeisterThree.numCrossings_eq (h : D.IsReidemeisterThree D') :
    D'.numCrossings = D.numCrossings := by
  obtain ⟨-, a, b, c, s, t, u, e, -⟩ := h
  simpa using (Fintype.card_congr e).symm

theorem IsReidemeisterThree.numComponents_eq (h : D.IsReidemeisterThree D') :
    D'.numComponents = D.numComponents := by
  obtain ⟨hfree, a, b, c, s, t, u, e, ⟨hab, hbc, hca, -⟩, hedge⟩ := h
  have hσ := triangleSlide_opposite (D := D) hab hbc hca s t u
  generalize D.triangleSlide a b c s t u = σ at hedge hσ
  have := numClassesUnder_congr (f := D.edge) (g := D.opposite) (f' := D'.edge)
    (g' := D'.opposite) (σ.trans (Equiv.prodCongr e (Equiv.refl _))) (fun x => hedge x)
    fun x => congrArg (Prod.map e id) (hσ x)
  rw [numComponents, numComponents, hfree, this]

section Kink

variable {c : Fin D.numCrossings} {s : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}

theorem IsKink.rel_slot (hk : D.IsKink c s) (r : Fin 4) :
    D.throughSetoid {c} (c, s) (c, r) := by
  have hp : ∀ q, D.throughSetoid {c} (c, q) (c, q + 2) := fun q =>
    .rel _ _ (Or.inr (by simp [passThrough, opposite]))
  have h1 : D.throughSetoid {c} (c, s) (c, s + 1) := .rel _ _ (Or.inl hk)
  have : r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3 := by clear hk h1; revert r s; decide
  rcases this with rfl | rfl | rfl | rfl
  · exact .refl _
  · exact h1
  · exact hp s
  · have e3 : s + 1 + 2 = s + 3 := by clear hk h1; revert s; decide
    exact .trans _ _ _ h1 (e3 ▸ hp (s + 1))

/-- The two outer ends of an erased kink are spliced into one edge. -/
theorem IsKink.edge_eq (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    {x y : Fin D'.numCrossings × Fin 4} (hx : D.edge (c, s + 2) = Prod.map e id x)
    (hy : D.edge (c, s + 3) = Prod.map e id y) : D'.edge x = y := by
  refine he.edge_eq (fun hxy => ?_) ?_
  · subst hxy
    have := D.edge.injective (hx.trans hy.symm)
    simp only [Prod.mk.injEq, true_and] at this
    revert this
    clear hk hx hy
    revert s; decide
  · refine .trans _ _ _ (.symm _ _ (.rel _ _ (Or.inl hx))) (.trans _ _ _ ?_ (.rel _ _ (Or.inl hy)))
    exact .trans _ _ _ (.symm _ _ (hk.rel_slot _)) (hk.rel_slot _)

/-- A kink on a circle without other crossings leaves a free circle behind. -/
theorem IsKink.numFreeCircles_of_loop (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    (hloop : D.edge (c, s + 2) = (c, s + 3)) : D'.numFreeCircles = D.numFreeCircles + 1 := by
  rw [he.numFreeCircles_eq]
  congr 1
  have hclosed : ∀ x y, D.throughSetoid {c} x y → (x.1 = c ↔ y.1 = c) := by
    have hstep : ∀ r, (D.edge (c, r)).1 = c := by
      intro r
      have : r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3 := by clear hk hloop; revert r s; decide
      rcases this with rfl | rfl | rfl | rfl
      · exact congrArg Prod.fst hk
      · rw [← hk, D.edge_edge]
      · exact congrArg Prod.fst hloop
      · rw [← hloop, D.edge_edge]
    intro x y hxy
    induction hxy with
    | rel x y r =>
      rcases r with rfl | rfl
      · obtain ⟨x1, x2⟩ := x
        refine ⟨fun h => h ▸ hstep x2, fun h => ?_⟩
        have h' := hstep (D.edge (x1, x2)).2
        rw [← h, Prod.mk.eta, D.edge_edge] at h'
        exact h'.trans h
      · by_cases h : x.1 = c <;> simp [passThrough, opposite, h]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨Quotient.mk _ (c, s), fun y hy => ?_⟩, ?_⟩
  · exact he.apply_not_mem y.1 (Finset.mem_singleton.2 ((hclosed _ _ (Quotient.exact hy)).1 rfl))
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | _ x => ?_
    by_cases hx : x.1 = c
    · exact Subtype.ext (Quotient.sound (.symm _ _ (hx ▸ hk.rel_slot x.2)))
    · obtain ⟨y, hy⟩ := (he.mem_range_map x).2 (by simpa using hx)
      exact absurd (congrArg (Quotient.mk _) hy.symm) (hq y)

/-- Otherwise the number of free circles stays. -/
theorem IsKink.numFreeCircles_eq (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    (hloop : D.edge (c, s + 2) ≠ (c, s + 3)) : D'.numFreeCircles = D.numFreeCircles := by
  have hout : (D.edge (c, s + 2)).1 ≠ c := by
    intro h
    obtain ⟨r, hr⟩ : ∃ r, D.edge (c, s + 2) = (c, r) := ⟨_, Prod.ext h rfl⟩
    have : r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3 := by
      clear hk hloop h hr; revert r s; decide
    rcases this with h' | h' | h' | h' <;> rw [h'] at hr
    · have hinj : (c, s + 2) = (c, s + 1) := by rw [← hk, ← hr, D.edge_edge]
      simp only [Prod.mk.injEq, true_and] at hinj
      revert hinj; clear hk hloop h hr h'; revert s; decide
    · have hinj := D.edge.injective (hr.trans hk.symm)
      simp only [Prod.mk.injEq, true_and] at hinj
      revert hinj; clear hk hloop h hr h'; revert s; decide
    · exact D.edge_ne _ hr
    · exact hloop hr
  obtain ⟨y, hy⟩ := (he.mem_range_map _).2 (by simpa using hout)
  rw [he.numFreeCircles_eq]
  suffices he.isStopAt.numLost D.edge = 0 by omega
  refine Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨q, hq⟩ => ?_⟩)
  induction q using Quotient.inductionOn with | _ x => ?_
  by_cases hx : x.1 = c
  · refine hq y (Quotient.sound ?_)
    exact .trans _ _ _ (.symm _ _ (hx ▸ hk.rel_slot x.2))
      (.trans _ _ _ (hk.rel_slot (s + 2)) (.rel _ _ (Or.inl hy.symm)))
  · obtain ⟨z, hz⟩ := (he.mem_range_map x).2 (by simpa using hx)
    exact hq z (congrArg (Quotient.mk _) hz.symm)

/-- The smoothing that does not split off the loop of a kink gives the circles of the diagram
without it; the other gives one circle more. -/
theorem IsKink.stateCircles_eq (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : ∀ x, x ∈ B' ↔ e x ∈ B) :
    D.stateCircles B =
      D'.stateCircles B' + if (c ∈ B ↔ (s : ℕ) % 2 = 0) then 0 else 1 := by
  classical
  have key : ∀ C : Finset (Fin D.numCrossings), (c ∈ C ↔ (s : ℕ) % 2 = 0) →
      (∀ x, x ∈ B' ↔ e x ∈ C) → D.stateCircles C = D'.stateCircles B' := by
    intro C hc hC
    let k : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x =>
      if x.1 = c then D.smoothPartner C x else x
    have H : IsStopAt (D.smoothPartner C) k (Prod.map e (id : Fin 4 → Fin 4)) :=
      { kept := fun y => by simp [k, show e y.1 ≠ c by simpa using he.apply_not_mem y.1]
        other := fun x hx => by
          have : x.1 = c := by simpa using mt (he.mem_range_map x).2 hx
          simp [k, this]
        map_kept := fun y => (he.mem_range_map _).2 (he.apply_not_mem y.1) }
    have pair : ∀ r, D.throughSetoid {c} (c, r) (D.smoothPartner C (c, r)) := fun r =>
      .trans _ _ _ (.symm _ _ (hk.rel_slot _)) (hk.rel_slot _)
    have outer : D.smoothPartner C (c, s + 1) = (c, s + 2) ∧
        D.smoothPartner C (c, s) = (c, s + 3) := by
      by_cases h : c ∈ C
      · have := hc.1 h
        simp only [smoothPartner, h, if_true, Prod.mk.injEq, true_and]
        revert this; clear hk hc pair; revert s; decide
      · have := mt hc.2 h
        simp only [smoothPartner, h, if_false, Prod.mk.injEq, true_and]
        revert this; clear hk hc pair; revert s; decide
    refine he.numClassesUnder_eq (D.smoothPartner_involutive C) (D.smoothPartner_ne C)
      (D'.smoothPartner_involutive B').injective H (le_antisymm ?_ ?_) fun y => ?_
    · refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · obtain ⟨x1, x2⟩ := x
        by_cases hx : x1 = c
        · subst hx; simpa [k] using pair x2
        · simp only [k, hx, if_false]; exact .refl _
    · have hstep : ∀ r, generatedSetoid D.edge k (c, s) (c, r) := by
        have h1 : generatedSetoid D.edge k (c, s) (c, s + 1) := .rel _ _ (Or.inl hk)
        have h2 : generatedSetoid D.edge k (c, s + 1) (c, s + 2) :=
          .rel _ _ (Or.inr (by simp [k, outer.1]))
        intro r
        have : r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3 := by
          clear hk hc outer pair H h1 h2; revert r s; decide
        rcases this with rfl | rfl | rfl | rfl
        exacts [.refl _, h1, .trans _ _ _ h1 h2, .rel _ _ (Or.inr (by simp [k, outer.2]))]
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · obtain ⟨x1, x2⟩ := x
        by_cases hx : x1 = c
        · subst hx
          rw [show D.passThrough {x1} (x1, x2) = (x1, x2 + 2) by simp [passThrough, opposite]]
          exact .trans _ _ _ (.symm _ _ (hstep _)) (hstep _)
        · simp [passThrough, hx]
    · simp [smoothPartner, hC y.1]
  by_cases h : c ∈ B ↔ (s : ℕ) % 2 = 0
  · simp [h, key B h hB]
  · rw [if_neg h]
    let C := if c ∈ B then B.erase c else insert c B
    have hCc : c ∈ C ↔ c ∉ B := by by_cases hb : c ∈ B <;> simp [C, hb]
    have hCd : ∀ d, d ≠ c → (d ∈ B ↔ d ∈ C) := fun d hd => by
      by_cases hb : c ∈ B <;> simp [C, hb, hd]
    have hC : ∀ x, x ∈ B' ↔ e x ∈ C := fun x =>
      (hB x).trans (hCd _ (by simpa using he.apply_not_mem x))
    rw [← key C (by rw [hCc]; tauto) hC,
      ← D.stateCircles_add_one_eq (c := c) hCd (by rw [hCc]; tauto) ?_]
    intro hr
    -- in this state the loop is a circle by itself
    have pair : D.smoothPartner B (c, s) = (c, s + 1) ∧ D.smoothPartner B (c, s + 1) = (c, s) := by
      by_cases hb : c ∈ B
      · have : (s : ℕ) % 2 ≠ 0 := fun hs => h (iff_of_true hb hs)
        simp only [smoothPartner, hb, if_true, Prod.mk.injEq, true_and]
        revert this; clear hk h key C hCc hCd hC hr; revert s; decide
      · have : (s : ℕ) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
          exacts [hs, absurd (iff_of_false hb (by omega)) h]
        simp only [smoothPartner, hb, if_false, Prod.mk.injEq, true_and]
        revert this; clear hk h key C hCc hCd hC hr; revert s; decide
    have hk' : D.edge (c, s + 1) = (c, s) := by rw [← hk, D.edge_edge]
    have closed : ∀ x y, D.stateSetoid B x y →
        ((x = (c, s) ∨ x = (c, s + 1)) ↔ (y = (c, s) ∨ y = (c, s + 1))) := by
      intro x y hxy
      induction hxy with
      | rel x y r =>
        rcases r with rfl | rfl
        · constructor
          · rintro (rfl | rfl)
            exacts [Or.inr hk, Or.inl hk']
          · rintro (hx | hx)
            · exact Or.inr (D.edge.injective (hx.trans hk'.symm))
            · exact Or.inl (D.edge.injective (hx.trans hk.symm))
        · constructor
          · rintro (rfl | rfl)
            exacts [Or.inr pair.1, Or.inl pair.2]
          · rintro (hx | hx)
            · exact Or.inr ((D.smoothPartner_involutive B).injective (hx.trans pair.2.symm))
            · exact Or.inl ((D.smoothPartner_involutive B).injective (hx.trans pair.1.symm))
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    have := closed _ _ hr
    simp only [Prod.mk.injEq, true_and] at this
    revert this; clear hk h key pair C hCc hCd hC hr hk' closed; revert s; decide

end Kink

end UnorientedDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram}

/-- Any set of crossings of an oriented diagram can be erased, the others keeping their signs. -/
theorem exists_isErasure (D : LinkDiagram) (S : Finset (Fin D.numCrossings)) :
    ∃ (D' : LinkDiagram) (e : Fin D'.numCrossings → Fin D.numCrossings),
      D.IsErasure S D'.toUnorientedDiagram e ∧ ∀ x, D'.isPositive x = D.isPositive (e x) := by
  obtain ⟨U, e, he⟩ := UnorientedDiagram.exists_isErasure D.toUnorientedDiagram S
  exact ⟨⟨U, fun c => D.isPositive (e c), fun x =>
    he.isStopAt.colour_exit he.map_injective D.edge_edge D.edge_ne
      D.opposite_involutive D.opposite_ne D.isOutgoing_edge D.isOutgoing_opposite
      (U.edge_ne x) (he.rel x)⟩, e, he, fun _ => rfl⟩

theorem writhe_eq_add_sum {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsErasure S D'.toUnorientedDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    D.writhe = D'.writhe + ∑ c ∈ S, D.sign c := by
  classical
  have hS : Sᶜ = Finset.univ.image e := by
    ext c
    simpa [eq_comm] using (h.mem_range c).symm
  rw [writhe, writhe, ← Finset.sum_compl_add_sum S, hS,
    Finset.sum_image fun x _ y _ hxy => h.injective hxy]
  simp [sign, hsign]

theorem isPositive_of_isKink {c : Fin D.numCrossings} {s : Fin 4} (h : D.IsKink c s) :
    D.isPositive c = decide ((s : ℕ) % 2 = 0) := by
  have := D.isOutgoing_edge (c, s)
  rw [h] at this
  simp only [isOutgoing] at this
  clear h
  revert this
  generalize D.isPositive c = p
  revert s p; decide

theorem isPositive_of_isBigon {c d : Fin D.numCrossings} {s t : Fin 4} (h : D.IsBigon c d s t) :
    D.isPositive d = !D.isPositive c := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have e1 := D.isOutgoing_edge (c, s)
  have e2 := D.isOutgoing_edge (c, s + 3)
  rw [h1] at e1
  rw [h2] at e2
  simp only [isOutgoing] at e1 e2
  revert e1 e2 h3
  clear h1 h2
  generalize D.isPositive c = p
  generalize D.isPositive d = q
  revert s t p q; decide

theorem IsReidemeisterOne.writhe_eq (h : D.IsReidemeisterOne D') :
    D.writhe = D'.writhe + 1 ∨ D.writhe = D'.writhe - 1 := by
  obtain ⟨c, s, e, -, he, hsign⟩ := h
  rw [writhe_eq_add_sum he hsign, Finset.sum_singleton, sign]
  split_ifs <;> omega

theorem IsReidemeisterTwo.writhe_eq (h : D.IsReidemeisterTwo D') : D.writhe = D'.writhe := by
  obtain ⟨c, d, s, t, e, hb, he, hsign⟩ := h
  rw [writhe_eq_add_sum he hsign, Finset.sum_pair hb.1, sign, sign, isPositive_of_isBigon hb]
  cases D.isPositive c <;> simp

theorem IsFramedReidemeisterOne.writhe_eq (h : D.IsFramedReidemeisterOne D') :
    D.writhe = D'.writhe := by
  obtain ⟨c, d, s, t, e, hne, hc, hd, -, hpar, he, hsign⟩ := h
  rw [writhe_eq_add_sum he hsign, Finset.sum_pair hne, sign, sign, isPositive_of_isKink hc,
    isPositive_of_isKink hd]
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with ht | ht <;> simp_all

theorem IsReidemeisterThree.writhe_eq (h : D.IsReidemeisterThree D') : D.writhe = D'.writhe := by
  obtain ⟨-, a, b, c, s, t, u, e, -, hsign, -⟩ := h
  exact Fintype.sum_equiv e _ _ fun x => by simp [sign, hsign]

theorem IsReidemeisterOne.toUnoriented (h : D.IsReidemeisterOne D') :
    D.toUnorientedDiagram.IsReidemeisterOne D'.toUnorientedDiagram := by
  obtain ⟨c, s, e, hk, he, -⟩ := h
  exact ⟨c, s, e, hk, he⟩

theorem IsReidemeisterTwo.toUnoriented (h : D.IsReidemeisterTwo D') :
    D.toUnorientedDiagram.IsReidemeisterTwo D'.toUnorientedDiagram := by
  obtain ⟨c, d, s, t, e, hk, he, -⟩ := h
  exact ⟨c, d, s, t, e, hk, he⟩

theorem IsFramedReidemeisterOne.toUnoriented (h : D.IsFramedReidemeisterOne D') :
    D.toUnorientedDiagram.IsFramedReidemeisterOne D'.toUnorientedDiagram := by
  obtain ⟨c, d, s, t, e, h1, h2, h3, h4, h5, he, -⟩ := h
  exact ⟨c, d, s, t, e, h1, h2, h3, h4, h5, he⟩

theorem IsReidemeisterThree.toUnoriented (h : D.IsReidemeisterThree D') :
    D.toUnorientedDiagram.IsReidemeisterThree D'.toUnorientedDiagram := by
  obtain ⟨hfree, a, b, c, s, t, u, e, ht, -, hedge⟩ := h
  exact ⟨hfree, a, b, c, s, t, u, e, ht, hedge⟩

/-- Moves of oriented diagrams are moves of the diagrams without directions. -/
theorem ReidemeisterEquiv.toUnoriented (h : D.ReidemeisterEquiv D') :
    D.toUnorientedDiagram.ReidemeisterEquiv D'.toUnorientedDiagram := by
  induction h with
  | rel D D' h =>
    rcases h with h | ⟨D₁, D₂, h₁, h₂, hp₁, hp₂, h⟩
    · exact .rel _ _ (.inl h.toUnoriented)
    · refine .rel _ _ (.inr ⟨_, _, h₁.toUnoriented, h₂.toUnoriented, hp₁, hp₂, h.imp ?_ ?_⟩) <;>
        exact Or.imp (·.toUnoriented) (Or.imp (·.toUnoriented) (·.toUnoriented))
  | refl D => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end LinkDiagram

end Canon
