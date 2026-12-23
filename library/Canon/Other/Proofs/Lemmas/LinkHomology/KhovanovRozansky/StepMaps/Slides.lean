import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.NamedReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.SlotNames

/-!
# Replacements of relabellings and slides

A bijection of the slots that keeps edges and directions, and is a renumbering at the crossings
outside a set, gives a replacement prescribed with that set and the given sides inside. This gives
the replacements of relabellings and of third moves.

## Main results

* `exists_isMadeBy_relabel`, `exists_isMove_three`, `exists_isMove_mirrorThree`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- A slide gives a prescribed replacement whose marks follow it. -/
theorem exists_isPrescribed_of_slide
    (τ : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4)
    (circle : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (hedge : ∀ y, τ (D.edge y) = D'.edge (τ y))
    (hout : ∀ y, D'.isOutgoing (τ y) = D.isOutgoing y)
    (S : Finset (Fin D.numCrossings)) (old : Fin D.numCrossings → Fin D'.numCrossings)
    (hold : ∀ c, c ∉ S → ∀ k, τ (c, k) = (old c, k))
    (hpos : ∀ c, c ∉ S → D'.isPositive (old c) = D.isPositive c)
    (sides : List (Fin D.numCrossings × Fin 4)) (hsides : ∀ y, IsSideEnd sides y → y.1 ∈ S) :
    ∃ L : DiagramMatching D D',
      L.IsPrescribed S old (fun i z => z = .inr (circle i)) (sides.map .inl)
        ((sides.map τ).map .inl) 0 0 ∧
      ∀ x m m' l, m' ∈ L.marks m → L.marking.slotVariable x = MvPolynomial.X m →
        L.marking'.slotVariable (τ x) = MvPolynomial.X l → m' = l := by
  let φ : {x // D'.isOutgoing x = true} ≃ {x // D.isOutgoing x = true} :=
    τ.symm.subtypeEquiv fun y => by rw [← hout, Equiv.apply_symm_apply]
  let N := slotNames sides
  let N' := N.comap φ circle.symm
  have hmark : ∀ y, Equiv.sumCongr φ circle.symm (markAt D' (τ y)) = markAt D y := fun y => by
    by_cases h : D.isOutgoing y = true
    · rw [markAt_of_isOutgoing h, markAt_of_isOutgoing ((hout y).trans h)]
      simp [φ]
    · have h' : D.isOutgoing (D.edge y) = true := by simpa [D.isOutgoing_edge] using h
      rw [← markAt_edge D y, ← markAt_edge D' (τ y), ← hedge, markAt_of_isOutgoing h',
        markAt_of_isOutgoing ((hout _).trans h')]
      simp [φ]
  have hslot : ∀ y, N'.slotName (τ y) = N.slotName y := fun y => by
    simp only [MarkNames.slotName, N', MarkNames.comap, hout, hmark]
  have hinj : ∀ {a a' c'}, a ∉ S ∧ old a = c' → a' ∉ S ∧ old a' = c' → a = a' := by
    rintro a a' _ ⟨ha, rfl⟩ ⟨ha', he⟩
    exact congrArg Prod.fst (τ.injective ((hold a ha 0).trans
      ((congrArg (fun d => (d, (0 : Fin 4))) he.symm).trans (hold a' ha' 0).symm)))
  let R : NamedReplacement D D' (SlotName D sides) (SlotName D sides) :=
    { names := N
      names' := N'
      common := outerSlotNames sides
      crossings := pequivOfRelation (fun c c' => c ∉ S ∧ old c = c')
        (fun h h' => h.2.symm.trans h'.2) hinj
      isPositive_eq := fun c c' h => by
        obtain ⟨hc, rfl⟩ := (mem_pequivOfRelation _ _).1 h
        exact hpos c hc
      slot_eq := fun c c' h k => by
        obtain ⟨hc, rfl⟩ := (mem_pequivOfRelation _ _).1 h
        rw [← hold c hc k, hslot, mem_outerSlotNames]
        refine ⟨rfl, ?_⟩
        have hns : ¬ IsSideEnd sides (c, k) := fun hs => hc (hsides _ hs)
        rw [slotName_of_not_side sides hns]
        exact hns }
  have hinner : ∀ a b, ¬ R.IsInnerArc a b := by
    rintro a b ⟨hab, hno⟩
    have houter : IsOuterName sides a ∧ IsOuterName sides b := by
      rcases (slotNames_isArc sides).1 hab with ⟨y, hy, ha, hb⟩ | ⟨f, rfl, rfl⟩
      swap
      · exact ⟨trivial, trivial⟩
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at ha hb
      refine ⟨?_, ?_⟩
      · show ¬ IsSideEnd sides a.1
        rwa [ha, isSideEnd_edge]
      · show ¬ IsSideEnd sides b.1
        rwa [hb]
    exact hno a b ((mem_outerSlotNames sides).2 ⟨rfl, houter.1⟩)
      ((mem_outerSlotNames sides).2 ⟨rfl, houter.2⟩) ((N.comap_isArc _ _ a b).2 hab)
  have hinner' : ∀ a b, ¬ R.symm.IsInnerArc a b := by
    rintro a b ⟨hab, hno⟩
    refine hinner a b ⟨(N.comap_isArc _ _ a b).1 hab, fun a' b' ha hb _ => ?_⟩
    obtain ⟨rfl, ha'⟩ := (mem_outerSlotNames sides).1 ha
    obtain ⟨rfl, hb'⟩ := (mem_outerSlotNames sides).1 hb
    exact hno a' b'
      ((PEquiv.mem_iff_mem _).2 ((mem_outerSlotNames sides).2 ⟨rfl, ha'⟩))
      ((PEquiv.mem_iff_mem _).2 ((mem_outerSlotNames sides).2 ⟨rfl, hb'⟩))
      ((N.comap_isArc _ _ a' b').1 hab)
  have houter : ∀ {a}, (outerSlotNames sides) a ≠ none → IsOuterName sides a := fun h => by
    rwa [ne_eq, outerSlotNames_eq_none, not_not] at h
  refine ⟨R.toLocal, R.isPrescribed
    (fun c c' => mem_pequivOfRelation (R := fun c c' => c ∉ S ∧ old c = c')
      (fun h h' => h.2.symm.trans h'.2) hinj) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨∅, rfl, fun a b => ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h (hinner a b)⟩⟩
    ⟨∅, rfl, fun a b => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun h => absurd h (hinner' a b)⟩⟩, R.follows τ fun x a' h => ?_⟩
  · intro i a a' ha h
    obtain ⟨rfl, -⟩ := (mem_outerSlotNames sides).1 h
    refine ⟨_, rfl, ?_⟩
    show (Equiv.sumCongr φ circle.symm).symm (N.owner a') = _
    rw [ha]
    rfl
  · exact R.hasDistinctBoundary
      (fun y y' _ _ hc he => eq_of_slotName_eq sides (houter hc) he)
      (fun y a b _ h => absurd h (hinner a b)) fun a b c h => absurd h (hinner a b)
  · refine R.symm.hasDistinctBoundary (fun y y' _ _ hc he => ?_)
      (fun y a b _ h => absurd h (hinner' a b)) fun a b c h => absurd h (hinner' a b)
    obtain ⟨w, rfl⟩ := τ.surjective y
    obtain ⟨w', rfl⟩ := τ.surjective y'
    change N'.slotName (τ w) = N'.slotName (τ w') at he
    have hc' : outerSlotNames sides (N'.slotName (τ w)) ≠ none := by
      rw [← outerSlotNames_symm sides]; exact hc
    rw [hslot] at hc' he
    rw [hslot] at he
    exact congrArg τ (eq_of_slotName_eq sides (houter hc') he)
  · exact fun a => (outerSlotNames_eq_none sides).trans (exists_side_slotName sides).symm
  · intro a
    show (outerSlotNames sides).symm a = none ↔ _
    rw [outerSlotNames_symm, outerSlotNames_eq_none, ← exists_side_slotName]
    have key : ∀ w, N'.owner a = markAt D' (τ w) ↔ N.owner a = markAt D w := fun w => by
      rw [← hmark w]
      exact Equiv.symm_apply_eq _
    simp only [List.mem_map, exists_exists_and_eq_and, pointMark, Sum.elim_inl]
    exact exists_congr fun w => and_congr_right fun _ => (key w).symm
  · exact fun z hz a b => eq_of_owner_side sides hz
  · intro z hz a b ha hb
    simp only [List.mem_map, exists_exists_and_eq_and] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have key : ∀ {c}, N'.owner c = markAt D' (τ w) → N.owner c = markAt D w := fun hc => by
      rw [← hmark w]
      exact (Equiv.symm_apply_eq _).1 hc
    exact eq_of_owner_side sides (List.mem_map_of_mem hw) (key ha) (key hb)
  · obtain ⟨rfl, -⟩ := (mem_outerSlotNames sides).1 h
    exact hslot x

/-- A relabelling has a replacement with nothing inside. -/
theorem exists_isMadeBy_relabel (M : D.Relabelling D') :
    ∃ L : DiagramMatching D D', L.IsMadeBy (.relabel M) := by
  obtain ⟨L, hL, -⟩ := exists_isPrescribed_of_slide (M.crossing.prodCongr (Equiv.refl _)) M.circle
    (fun y => M.edge_eq y) (fun y => by simp [LinkDiagram.isOutgoing, M.isPositive_eq]) ∅
    M.crossing (fun c _ k => rfl) (fun c _ => M.isPositive_eq c) []
    (fun y h => by simp [IsSideEnd] at h)
  exact ⟨L, hL⟩

section Triangle

variable (M : ReidemeisterThreeData D D')

/-- The slide of a third move as a bijection of the slots. -/
def slideEquiv : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
  (if (M.s : ℕ) % 2 = 1 then
    D.triangleSlide M.crossingA M.crossingB M.crossingC M.s M.t M.u
  else D.triangleSlide M.crossingC M.crossingB M.crossingA M.u (M.t + 3) M.s).trans
    (((Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)).prodCongr
      (Equiv.refl _))

lemma slideEquiv_apply (x : Fin D.numCrossings × Fin 4) :
    slideEquiv M x = slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x := by
  by_cases h : (M.s : ℕ) % 2 = 1
  · simp only [slideEquiv, slidSlot, ReidemeisterThreeData.crossingA,
      ReidemeisterThreeData.crossingB, ReidemeisterThreeData.crossingC, if_pos h,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, finCongr_apply]
  · simp only [slideEquiv, slidSlot, ReidemeisterThreeData.crossingA,
      ReidemeisterThreeData.crossingB, ReidemeisterThreeData.crossingC, if_neg h,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, finCongr_apply]

lemma triangleSlide_apply_of_ne {a b c : Fin D.numCrossings} (s t u : Fin 4)
    {d : Fin D.numCrossings} (ha : d ≠ a) (hb : d ≠ b) (hc : d ≠ c) (k : Fin 4) :
    D.triangleSlide a b c s t u (d, k) = (d, k) := by
  simp [UnorientedDiagram.triangleSlide, Equiv.swap_apply_def, ha, hb, hc]

/-- Along three sides a slide keeps the directions. -/
lemma isOutgoing_triangleSlide {a b c : Fin D.numCrossings} {s t u : Fin 4}
    (hab : D.edge (a, s) = (b, t)) (hbc : D.edge (b, t + 1) = (c, u))
    (hca : D.edge (c, u + 1) = (a, s + 3)) (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (D.triangleSlide a b c s t u x) = D.isOutgoing x := by
  have h₁ := congrArg D.isOutgoing hab
  have h₂ := congrArg D.isOutgoing hbc
  have h₃ := congrArg D.isOutgoing hca
  rw [D.isOutgoing_edge] at h₁ h₂ h₃
  have h2 : ∀ (d : Fin D.numCrossings) (k : Fin 4),
      D.isOutgoing (d, k + 2) = !D.isOutgoing (d, k) := fun d k => D.isOutgoing_opposite (d, k)
  have ht : D.isOutgoing (b, t + 3) = !D.isOutgoing (b, t + 1) := by
    rw [← h2, show t + 1 + 2 = t + 3 by rw [add_assoc]; rfl]
  have hu : D.isOutgoing (c, u + 3) = !D.isOutgoing (c, u + 1) := by
    rw [← h2, show u + 1 + 2 = u + 3 by rw [add_assoc]; rfl]
  have hs : D.isOutgoing (a, s + 1) = !D.isOutgoing (a, s + 3) := by
    rw [← h2, show s + 3 + 2 = s + 1 by rw [add_assoc]; rfl]
  have key : ∀ (p q y : Fin D.numCrossings × Fin 4), D.isOutgoing p = D.isOutgoing q →
      D.isOutgoing (Equiv.swap p q y) = D.isOutgoing y := fun p q y h => by
    rw [Equiv.swap_apply_def]
    split_ifs with hp hq
    exacts [hp ▸ h.symm, hq ▸ h, rfl]
  simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply]
  rw [key, key, key, key, key, key] <;> simp_all

/-- A slide keeps the directions of the slots. -/
lemma isOutgoing_slideEquiv (x : Fin D.numCrossings × Fin 4) :
    D'.isOutgoing (slideEquiv M x) = D.isOutgoing x := by
  have hab : D.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
  have hbc : D.edge (M.crossingB, M.t + cornerTurn M.s) = (M.crossingC, M.u) := M.edge_bc
  have hca : D.edge (M.crossingC, M.u + cornerTurn M.s) =
      (M.crossingA, M.s - cornerTurn M.s) := M.edge_ca
  simp only [slideEquiv, Equiv.trans_apply]
  set y := (if (M.s : ℕ) % 2 = 1 then
    D.triangleSlide M.crossingA M.crossingB M.crossingC M.s M.t M.u
  else D.triangleSlide M.crossingC M.crossingB M.crossingA M.u (M.t + 3) M.s) x with hy
  have hkeep : D.isOutgoing y = D.isOutgoing x := by
    rw [hy]
    split
    · rename_i hs
      rw [cornerTurn, if_pos hs] at hbc hca
      exact isOutgoing_triangleSlide hab hbc
        (by rw [show M.s + 3 = M.s - 1 from (by decide : ∀ r : Fin 4, r + 3 = r - 1) _]
            exact hca) x
    · rename_i hs
      rw [cornerTurn, if_neg hs] at hbc hca
      refine isOutgoing_triangleSlide (D := D) ?_ ?_ ?_ x
      · rw [← hbc]; exact D.edge_edge _
      · rw [show M.t + 3 + 1 = M.t from (by decide : ∀ r : Fin 4, r + 3 + 1 = r) _]
        exact (congrArg D.edge hab.symm).trans (D.edge_edge _)
      · rw [show M.s + 1 = M.s - 3 from (by decide : ∀ r : Fin 4, r + 1 = r - 3) _]
        exact (congrArg D.edge hca.symm).trans (D.edge_edge _)
  rw [← hkeep]
  show ![false, D'.isPositive _, true, !D'.isPositive _] y.2 = _
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Equiv.trans_apply, finCongr_apply]
  rw [show D'.isPositive (Fin.cast M.numCrossings_eq (Equiv.swap M.crossingA M.crossingB y.1)) =
    D.isPositive y.1 from M.isPositive_eq y.1]
  rfl

lemma slideEquiv_apply_of_not_mem {c : Fin D.numCrossings}
    (hc : c ∉ ({M.crossingA, M.crossingB, M.crossingC} : Finset _)) (k : Fin 4) :
    slideEquiv M (c, k) = (M.samePlace c, k) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  simp only [slideEquiv, Equiv.trans_apply]
  split
  · rw [triangleSlide_apply_of_ne _ _ _ hc.1 hc.2.1 hc.2.2]
    simp [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1, ReidemeisterThreeData.samePlace]
  · rw [triangleSlide_apply_of_ne _ _ _ hc.2.2 hc.2.1 hc.1]
    simp [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1, ReidemeisterThreeData.samePlace]

/-- A crossing outside the triangle keeps its sign. -/
lemma isPositive_samePlace {c : Fin D.numCrossings}
    (hc : c ∉ ({M.crossingA, M.crossingB, M.crossingC} : Finset _)) :
    D'.isPositive (M.samePlace c) = D.isPositive c := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have h := M.isPositive_eq c
  erw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1] at h
  exact h

/-- The sides of the triangle lie between its crossings. -/
lemma fst_mem_of_side {y : Fin D.numCrossings × Fin 4}
    (h : IsSideEnd [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
      (M.crossingC, M.u + cornerTurn M.s)] y) :
    y.1 ∈ ({M.crossingA, M.crossingB, M.crossingC} : Finset _) := by
  have hab : D.edge (M.crossingA, M.s) = (M.crossingB, M.t) := M.edge_ab
  have hbc : D.edge (M.crossingB, M.t + cornerTurn M.s) = (M.crossingC, M.u) := M.edge_bc
  have hca : D.edge (M.crossingC, M.u + cornerTurn M.s) =
      (M.crossingA, M.s - cornerTurn M.s) := M.edge_ca
  rcases h with h | h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl <;> simp
  · rw [← D.edge_edge y]
    rcases h with h | h | h <;> rw [h] <;> simp [hab, hbc, hca]

end Triangle

/-- A third move in the first configuration has a replacement. -/
theorem exists_isMove_three (M : ReidemeisterThreeData D D') :
    ∃ L : DiagramMatching D D', L.IsMove (.three M) := by
  obtain ⟨L, hL, hfollow⟩ := exists_isPrescribed_of_slide (slideEquiv M)
    (finCongr M.numFreeCircles_eq)
    (fun y => by simp only [slideEquiv_apply]; exact M.edge_eq y) (isOutgoing_slideEquiv M)
    {M.crossingA, M.crossingB, M.crossingC} M.samePlace
    (fun c hc k => slideEquiv_apply_of_not_mem M hc k)
    (fun c hc => isPositive_samePlace M hc)
    _ fun y hy => fst_mem_of_side M hy
  refine ⟨L, ?_, fun x m m' l hm hx hl => hfollow x m m' l hm hx ?_⟩
  · simpa only [ReidemeisterMove.newSides, ReidemeisterMove.oldSides,
      funext (slideEquiv_apply M), finCongr_apply] using hL
  · exact (congrArg L.marking'.slotVariable (slideEquiv_apply M x)).trans hl

/-- A third move in the second configuration has a replacement. -/
theorem exists_isMove_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror) :
    ∃ L : DiagramMatching D D', L.IsMove (.mirrorThree M) := by
  let k : Fin D.numCrossings → Fin 4 := fun c => if D.isPositive c then 3 else 1
  let k' : Fin D'.numCrossings → Fin 4 := fun c => if D'.isPositive c then 3 else 1
  let ρ : Fin D.numCrossings × Fin 4 ≃ Fin D.numCrossings × Fin 4 := D.rotateSlots k
  let ρ' : Fin D'.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 := D'.rotateSlots k'
  let σ : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
    slideEquiv (D := D.mirror) (D' := D'.mirror) M
  let τ : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
    ρ.symm.trans (σ.trans ρ')
  have hout : ∀ (E : LinkDiagram) (z : Fin E.numCrossings × Fin 4),
      E.isOutgoing (E.rotateSlots (fun c => if E.isPositive c then 3 else 1) z) =
        E.mirror.isOutgoing z := fun E z => by
    obtain ⟨c, s⟩ := z
    show ![false, E.isPositive c, true, !E.isPositive c] (s + if E.isPositive c then 3 else 1) =
      ![false, !E.isPositive c, true, !(!E.isPositive c)] s
    generalize E.isPositive c = p
    revert p s
    decide
  have hρ : ∀ x, ρ (ρ.symm x) = x := ρ.apply_symm_apply
  have hedge : ∀ y, τ (D.edge y) = D'.edge (τ y) := fun y => by
    have h : D.mirror.edge (ρ.symm y) = ρ.symm (D.edge y) :=
      congrArg (fun z => ρ.symm (D.edge z)) (hρ y)
    show ρ' (σ (ρ.symm (D.edge y))) = D'.edge (ρ' (σ (ρ.symm y)))
    rw [← h]
    have hs : ∀ z, σ z = slidSlot M.numCrossings_eq M.three_le M.s M.t M.u z :=
      slideEquiv_apply (D := D.mirror) (D' := D'.mirror) M
    exact ((congrArg ρ' ((hs _).trans (M.edge_eq _))).trans (Equiv.apply_symm_apply _ _)).trans
      (congrArg (fun z => D'.edge (ρ' z)) (hs _).symm)
  obtain ⟨L, hL, hfollow⟩ := exists_isPrescribed_of_slide τ
    (finCongr M.numFreeCircles_eq) hedge
    (fun y => by
      conv_rhs => rw [← hρ y]
      show D'.isOutgoing (ρ' (σ (ρ.symm y))) = D.isOutgoing (ρ (ρ.symm y))
      exact ((hout D' _).trans (isOutgoing_slideEquiv (D := D.mirror) (D' := D'.mirror) M _)).trans
        (hout D _).symm)
    {(M.crossingA : Fin D.numCrossings), M.crossingB, M.crossingC} M.samePlace
    (fun c hc j => by
      show ρ' (σ (c, j - k c)) = _
      rw [show σ (c, j - k c) = (M.samePlace c, j - k c) from
        slideEquiv_apply_of_not_mem (D := D.mirror) (D' := D'.mirror) M hc _]
      have hp : D'.isPositive (M.samePlace c) = D.isPositive c :=
        Bool.not_inj (isPositive_samePlace (D := D.mirror) (D' := D'.mirror) M hc)
      refine Prod.ext rfl ?_
      show j - (if D.isPositive c then 3 else 1) +
        (if D'.isPositive (M.samePlace c) then 3 else 1 : Fin 4) = j
      rw [hp]
      exact sub_add_cancel _ _)
    (fun c hc => Bool.not_inj (isPositive_samePlace (D := D.mirror) (D' := D'.mirror) M hc))
    ([(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
      (M.crossingC, M.u + cornerTurn M.s)].map ρ)
    (fun y hy => fst_mem_of_side (D := D.mirror) (D' := D'.mirror) M (y := ρ.symm y) (by
      have hmem : ∀ z, (z ∈ List.map ρ [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
          (M.crossingC, M.u + cornerTurn M.s)]) → ρ.symm z ∈
          ([(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
            (M.crossingC, M.u + cornerTurn M.s)] : List (Fin D.numCrossings × Fin 4)) :=
              fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        rwa [Equiv.symm_apply_apply]
      rcases hy with h | h
      · exact .inl (hmem _ h)
      · refine .inr ?_
        show ρ.symm (D.edge (ρ (ρ.symm y))) ∈ _
        rw [hρ]
        exact hmem _ h))
  refine ⟨L, ?_, fun x m m' l hm hx hl => hfollow (ρ x) m m' l hm hx ?_⟩
  · have hτ : ∀ z, τ (ρ z) = ρ' (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u z) := fun z => by
      show ρ' (σ (ρ.symm (ρ z))) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg ρ' (slideEquiv_apply (D := D.mirror) (D' := D'.mirror) M z)
    have e : (List.map ρ [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
        (M.crossingC, M.u + cornerTurn M.s)]).map τ = (ReidemeisterMove.mirrorThree M).newSides :=
      List.map_map.trans (List.map_congr_left fun z _ => hτ z)
    exact (congrArg (fun l : List (Fin D'.numCrossings × Fin 4) =>
      L.IsPrescribed {(M.crossingA : Fin D.numCrossings), M.crossingB,
      M.crossingC} M.samePlace (fun i z => z = .inr (finCongr M.numFreeCircles_eq i))
      ((List.map ρ [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
        (M.crossingC, M.u + cornerTurn M.s)]).map .inl) (l.map .inl) 0 0) e).mp hL
  · show L.marking'.slotVariable (ρ' (σ (ρ.symm (ρ x)))) = _
    rw [Equiv.symm_apply_apply,
      show σ x = _ from slideEquiv_apply (D := D.mirror) (D' := D'.mirror) M x]
    exact hl

end Canon.LinkHomology.KhovanovRozansky
