import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CutMatch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SignedBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleMatch

/-!
# The edges of a triangle and of the slid one

The states of a triangle fall into two layers by the smoothing of the third corner. The layer
without a small circle is the same for the slid triangle with the first two corners exchanged,
with the signs of the renumbering. After cancelling the square in the other layer one middle
state is left, and the two codes have the same map between it and the layer, in either direction.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan CategoryTheory Triangle

variable {b : ℕ} {O : Type} [Fintype O] [LinearOrder O] {D D' : UnorientedVirtualTangleDiagram b}
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place} {ε : Bool}
  {σ τ : Finset (Fin D.numCrossings)} {k : Type*} [CommRing k]

/-- The crossings of a corner state smoothed to `1`. -/
def triangleState (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4) (i : Bool)
    (q : Bool × Bool) : Finset (Fin D.numCrossings) :=
  (Finset.univ.filter fun j => corners i q j = decide ((base j : ℕ) % 2 = 0)).map v

theorem mem_triangleState {i : Bool} {q : Bool × Bool} {j : Fin 3} :
    v j ∈ triangleState v base i q ↔ corners i q j = decide ((base j : ℕ) % 2 = 0) := by
  simp [triangleState]

theorem readsState_triangleState (i : Bool) (q : Bool × Bool) :
    ReadsState v base (triangleState v base i q) (corners i q) := fun j => by
  rw [mem_triangleState]
  cases corners i q j <;> simp
  omega

/-- A triangle and its slid one, whose first two corners change places along a renumbering. -/
structure IsTriangleMove (ε : Bool) (o : O ↪ Fin D.numCrossings) (o' : O ↪ Fin D'.numCrossings)
    (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4) (v' : Fin 3 ↪ Fin D'.numCrossings)
    (base' : Fin 3 → Fin 4) (F : D.Place ≃ D'.Place)
    (ρ : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop where
  slide : IsTriangleSlide ε o o' v base v' base' F
  first : (base 0 : ℕ) % 2 = 0 ∧ (base' 0 : ℕ) % 2 = 0
  second : (base 1 : ℕ) % 2 = 1 ∧ (base' 1 : ℕ) % 2 = 1
  third : (base' 2 : ℕ) % 2 = (base 2 : ℕ) % 2
  map_corner : ∀ j, ρ (v j) = v' (![1, 0, 2] j)

namespace IsTriangleMove

variable {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (hm : IsTriangleMove ε o o' v base v' base' F ρ)

include hm

omit [Fintype O] [LinearOrder O] in
theorem symm : IsTriangleMove ε o' o v' base' v base F.symm ρ.symm where
  slide := hm.slide.symm
  first := hm.first.symm
  second := hm.second.symm
  third := hm.third.symm
  map_corner j := by
    rw [Equiv.symm_apply_eq, hm.map_corner]
    fin_cases j <;> rfl

omit [Fintype O] [LinearOrder O] in
theorem not_mem (i : Bool) (q : Bool × Bool) (a : O) : o a ∉ triangleState v base i q := fun h =>
  (hm.slide.frame.exists_outer_iff _).1 ⟨a, rfl⟩
    (Finset.map_subset_map.2 (Finset.subset_univ _) h)

omit [Fintype O] [LinearOrder O] in
theorem not_mem' (i : Bool) (q : Bool × Bool) (a : O) : o' a ∉ triangleState v' base' i q :=
  hm.symm.not_mem i q a

omit [Fintype O] [LinearOrder O] in
/-- Membership of the corners. -/
theorem mem_iff {i : Bool} {q : Bool × Bool} :
    (v 0 ∈ triangleState v base i q ↔ q.1 = true) ∧
      (v 1 ∈ triangleState v base i q ↔ q.2 = true) ∧
      (v 2 ∈ triangleState v base i q ↔ i = decide ((base 2 : ℕ) % 2 = 0)) := by
  simp only [mem_triangleState, hm.first.1, hm.second.1]
  refine ⟨?_, ?_, Iff.rfl⟩ <;> simp [corners]

omit [Fintype O] [LinearOrder O] in
/-- A layer state goes to that of the exchanged corners. -/
theorem map_triangleState (q : Bool × Bool) :
    (triangleState v base true q).map ρ.toEmbedding = triangleState v' base' true q.swap := by
  simp only [triangleState, Finset.map_map]
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hm.map_corner]
  have key : ∀ j, (corners true q j = decide ((base j : ℕ) % 2 = 0) ↔
      corners true q.swap (![1, 0, 2] j) = decide ((base' (![1, 0, 2] j) : ℕ) % 2 = 0)) := by
    intro j
    obtain ⟨s, t⟩ := q
    fin_cases j <;>
      simp [corners, hm.first.1, hm.first.2, hm.second.1, hm.second.2, hm.third]
  have hπ : ∀ j : Fin 3, ![(1 : Fin 3), 0, 2] (![1, 0, 2] j) = j := by decide
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, (key j).1 hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, (key _).2 (by rwa [hπ j]), by rw [hπ j]⟩

omit [LinearOrder O] in
/-- The matched states of a layer. -/
theorem layerEquiv (q : Bool × Bool) :
    PlaceEquiv o o' (triangleState v base true q) (triangleState v' base' true q.swap)
      (F ∘ toExit ε v base (corners true q)) (F.symm ∘ toExit ε v' base' (corners true q.swap)) :=
  hm.slide.placeEquiv (hm.not_mem _ _) (hm.not_mem' _ _) (readsState_triangleState _ _)
    (readsState_triangleState _ _) (matches_layer q)

omit [LinearOrder O] in
/-- The matched middle states. -/
theorem middleEquiv :
    PlaceEquiv o o' (triangleState v base false (true, false))
      (triangleState v' base' false (true, false))
      (F ∘ toExit ε v base (corners false (true, false)))
      (F.symm ∘ toExit ε v' base' (corners false (true, false))) :=
  hm.slide.placeEquiv (hm.not_mem _ _) (hm.not_mem' _ _) (readsState_triangleState _ _)
    (readsState_triangleState _ _) matches_middle

theorem isCut_opened {i : Bool} {q : Bool × Bool} {j : Fin 3}
    (h : corners i q = fun l => decide (l = j)) :
    IsCut o (triangleState v base false (false, true)) (triangleState v base i q)
      (cornerPlace ε v base (0, 0)) (toExit ε v base (corners i q)) := by
  rw [h]
  refine hm.slide.frame.isCut ?_ (h ▸ readsState_triangleState i q)
  have := readsState_triangleState (v := v) (base := base) false (false, true)
  rwa [show corners false (false, true) = fun _ => false by decide] at this

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The blocks of matched layer states, with the sign of the inverted pairs. -/
noncomputable def layerIso (k : Type*) [CommRing k] (q : Bool × Bool) :
    blockStates o k hD (triangleState v base true q) ≅
      blockStates o' k hD' (triangleState v' base' true q.swap) :=
  (hm.layerEquiv q).localMatch.signedIso hD hD' k (invertedPairs ρ (triangleState v base true q))

omit [Fintype O] [LinearOrder O] in
theorem triangleState_inj {i : Bool} {q q' : Bool × Bool}
    (h : triangleState v base i q = triangleState v base i q') : q = q' := by
  have h₀ := (hm.mem_iff (i := i) (q := q)).1
  have h₁ := (hm.mem_iff (i := i) (q := q)).2.1
  rw [h] at h₀ h₁
  exact Prod.ext (Bool.eq_iff_iff.2 (h₀.symm.trans hm.mem_iff.1))
    (Bool.eq_iff_iff.2 (h₁.symm.trans hm.mem_iff.2.1))

omit hm [Fintype O] [LinearOrder O] in
theorem exists_changed_corner {q q' : Bool × Bool}
    (h : triangleState v base true q ⋖ triangleState v base true q') :
    ∃ j : Fin 3, j ≠ 2 ∧ triangleState v base true q' \ triangleState v base true q = {v j} ∧
      ∀ l, corners true q' l = xor (corners true q l) (decide (l = j)) := by
  obtain ⟨x, hx, e⟩ := Finset.covBy_iff_exists_insert.1 h
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (e ▸ Finset.mem_insert_self x _)
  have hl : ∀ l, v l ∈ triangleState v base true q' ↔ l = j ∨ v l ∈ triangleState v base true q :=
    fun l => by rw [← e, Finset.mem_insert, v.injective.eq_iff]
  refine ⟨j, fun hj => hx ?_, by rw [← e, Finset.insert_sdiff_cancel hx], fun l => ?_⟩
  · subst hj
    exact mem_triangleState.2 (mem_triangleState.1 ((hl 2).2 (.inl rfl)) :)
  · have hl' := hl l
    rw [mem_triangleState, mem_triangleState] at hl'
    rw [mem_triangleState] at hx
    by_cases hlj : l = j
    · subst hlj
      simp only [true_or, iff_true] at hl'
      rw [hl']
      simpa using (Bool.eq_not.2 (Ne.symm hx)).trans (by simp)
    · simp only [hlj, false_or] at hl'
      simp only [hlj, decide_false, Bool.xor_false]
      revert hl'
      cases corners true q l <;> cases corners true q' l <;>
        cases decide ((base l : ℕ) % 2 = 0) <;> simp

omit hm [Fintype O] [LinearOrder O] in
theorem even_invertedPairs {σ τ : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (h : σ ⋖ τ) (hc : τ \ σ = {c}) :
    Even (invertedPairs ρ σ + ((σ.map ρ.toEmbedding).filter fun l => l < ρ c).card +
      ((σ.filter fun l => l < c).card + invertedPairs ρ τ)) := by
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  obtain rfl : a = c := Finset.singleton_injective ((Finset.insert_sdiff_cancel ha).symm.trans hc)
  exact even_invertedPairs_insert ρ ha

omit hm [Fintype O] [LinearOrder O] in
theorem covBy_map {σ τ : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings} (h : σ ⋖ τ)
    (hc : τ \ σ = {c}) :
    σ.map ρ.toEmbedding ⋖ τ.map ρ.toEmbedding ∧
      τ.map ρ.toEmbedding \ σ.map ρ.toEmbedding = {ρ c} := by
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  obtain rfl : a = c := Finset.singleton_injective ((Finset.insert_sdiff_cancel ha).symm.trans hc)
  have ha' : ρ a ∉ σ.map ρ.toEmbedding := by simpa using ha
  rw [Finset.map_insert]
  exact ⟨Finset.covBy_insert ha', Finset.insert_sdiff_cancel ha'⟩

/-- The layers of the two codes agree. -/
theorem blockEntry_comp_layerIso (q q' : Bool × Bool) :
    blockEntry o k hD (triangleState v base true q) (triangleState v base true q') ≫
        (hm.layerIso hD hD' k q').hom =
      (hm.layerIso hD hD' k q).hom ≫
        blockEntry o' k hD' (triangleState v' base' true q.swap)
          (triangleState v' base' true q'.swap) := by
  by_cases hq : q = q'
  · subst hq
    exact (hm.layerEquiv q).localMatch.blockEntry_comp_signedIso hD hD' _
  have hne : triangleState v base true q ≠ triangleState v base true q' := fun h =>
    hq (hm.triangleState_inj h)
  have hne' : triangleState v' base' true q.swap ≠ triangleState v' base' true q'.swap := fun h =>
    hq (Prod.swap_injective (hm.symm.triangleState_inj h))
  by_cases hcov : triangleState v base true q ⋖ triangleState v base true q'
  · obtain ⟨j, hj, hd, hflip⟩ := exists_changed_corner hcov
    obtain ⟨hcov', hd'⟩ := covBy_map (ρ := ρ) hcov hd
    have heven := even_invertedPairs (ρ := ρ) hcov hd
    rw [hm.map_triangleState] at heven
    rw [hm.map_triangleState, hm.map_triangleState] at hcov' hd'
    have hπ : ![(1 : Fin 3), 0, 2] j = 1 - j :=
      (by decide : ∀ j : Fin 3, j ≠ 2 → ![(1 : Fin 3), 0, 2] j = 1 - j) j hj
    rw [blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) hcov hd,
      blockEntry_covBy hD' (hm.not_mem' _ _) (hm.not_mem' _ _) hcov' hd']
    rw [hm.map_corner, hπ] at hd'
    refine LocalMatch.diagonal_comp_signedIso _ hD hD' _ _ _ _ _ (fun B => ?_) fun B =>
      IsTriangleSlide.stateSaddle_comp_iso₀ (R := k) hm.slide (hm.not_mem _ q)
        (hm.not_mem' _ q.swap) (hm.not_mem _ q') (hm.not_mem' _ q'.swap)
        (readsState_triangleState _ q) (readsState_triangleState _ q')
        (readsState_triangleState _ q.swap) (readsState_triangleState _ q'.swap)
        (edgeMatches_layer q q' j hj hflip) hd hd' hD hD'
        (joinState_covBy_of_local (hm.not_mem _ _) hcov B)
        (joinState_covBy_of_local (hm.not_mem' _ _) hcov' B)
    rw [Nat.even_iff] at heven ⊢
    omega
  · have hcov' : ¬triangleState v' base' true q.swap ⋖ triangleState v' base' true q'.swap :=
      fun h => hcov (by
        obtain ⟨j, -, hd, -⟩ := exists_changed_corner h
        have h' := (covBy_map (ρ := ρ.symm) h hd).1
        rwa [hm.symm.map_triangleState, hm.symm.map_triangleState, Prod.swap_swap,
          Prod.swap_swap] at h')
    have h₀ := blockEntry_eq_zero (o := o) (k := k) hD (hm.not_mem _ _) (hm.not_mem _ _) hne hcov
    have h₁ := blockEntry_eq_zero (o := o') (k := k) hD' (hm.not_mem' _ _) (hm.not_mem' _ _) hne'
      hcov'
    exact ((congrArg (· ≫ _) h₀).trans Limits.zero_comp).trans
      ((congrArg (_ ≫ ·) h₁).trans Limits.comp_zero).symm

omit hm hD hD' [Fintype O] [LinearOrder O] in
/-- Changing one corner smooths one more crossing to `1`. -/
theorem covBy_triangleState {i i' : Bool} {q q' : Bool × Bool} {j : Fin 3}
    (h : ∀ l ≠ j, corners i' q' l = corners i q l) (hj : v j ∉ triangleState v base i q)
    (hj' : v j ∈ triangleState v base i' q') :
    triangleState v base i q ⋖ triangleState v base i' q' ∧
      triangleState v base i' q' \ triangleState v base i q = {v j} := by
  have e : triangleState v base i' q' = insert (v j) (triangleState v base i q) := by
    ext x
    rw [Finset.mem_insert]
    by_cases hx : ∃ l, v l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [v.injective.eq_iff]
      by_cases hl : l = j
      · subst hl
        simp [hj']
      · rw [mem_triangleState, mem_triangleState, h l hl]
        simp [hl]
    · have hn : ∀ i q, x ∉ triangleState v base i q := fun i q hm' => hx (by
        obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hm'
        exact ⟨l, rfl⟩)
      exact iff_of_false (hn _ _) fun h' => h'.elim (fun e => hx ⟨j, e.symm⟩) (hn _ _)
  rw [e]
  exact ⟨Finset.covBy_insert hj, Finset.insert_sdiff_cancel hj⟩

omit hD hD' [Fintype O] [LinearOrder O] in
/-- An edge between the layers changes the third corner only. -/
theorem eq_of_covBy_layers {i : Bool} {q q' : Bool × Bool}
    (h : triangleState v base i q ⋖ triangleState v base (!i) q') : q = q' := by
  obtain ⟨x, hx, e⟩ := Finset.covBy_iff_exists_insert.1 h
  have hmem : ∀ y, y ∈ triangleState v base (!i) q' ↔ y = x ∨ y ∈ triangleState v base i q :=
    fun y => by rw [← e, Finset.mem_insert]
  have h2 := hmem (v 2)
  rw [hm.mem_iff.2.2, hm.mem_iff.2.2] at h2
  obtain rfl : v 2 = x := by
    by_contra hne
    simp only [hne, false_or] at h2
    revert h2
    cases i <;> cases decide ((base 2 : ℕ) % 2 = 0) <;> simp
  have h0 := hmem (v 0)
  have h1 := hmem (v 1)
  simp only [v.injective.eq_iff, hm.mem_iff.1, hm.mem_iff.2.1,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, false_or] at h0 h1
  exact Prod.ext (Bool.eq_iff_iff.2 h0.symm) (Bool.eq_iff_iff.2 h1.symm)

omit hD hD' [Fintype O] [LinearOrder O] in
theorem toExit_map {S S' : Fin 3 → Bool} (h : Maps Triangle.slide S S') (T : Fin 3 → Bool)
    (x : D.Place) :
    toExit ε v' base' T ((F ∘ toExit ε v base S) x) = (F ∘ toExit ε v base S) x := by
  by_cases hx : ∃ s, cornerPlace ε v base s = x
  · obtain ⟨s, rfl⟩ := hx
    rw [Function.comp_apply, toExit_cornerPlace, hm.slide.map_corner, toExit_cornerPlace,
      exit_of_isOut T (isOut_slide.2 (h s).1)]
  · rw [Function.comp_apply, toExit_of_forall_ne S (not_exists.1 hx),
      toExit_of_forall_ne T (hm.slide.forall_ne_map (not_exists.1 hx))]

omit hD hD' in
/-- The cuts of the small circle at the three corners. -/
theorem isCuts :
    IsCut o (triangleState v base false (false, true)) (triangleState v base false (true, true))
        (cornerPlace ε v base (0, 0)) (toExit ε v base (corners false (true, true))) ∧
      IsCut o (triangleState v base false (false, true)) (triangleState v base false (false, false))
        (cornerPlace ε v base (0, 0)) (toExit ε v base (corners false (false, false))) ∧
      IsCut o (triangleState v base false (false, true)) (triangleState v base true (false, true))
        (cornerPlace ε v base (0, 0)) (toExit ε v base (corners true (false, true))) :=
  ⟨hm.isCut_opened opened_corners.1, hm.isCut_opened opened_corners.2.1,
    hm.isCut_opened opened_corners.2.2⟩

omit hD hD' [LinearOrder O] in
/-- The match of the outward state with the slid states that open one of the first corners. -/
theorem openedEquiv {q : Bool × Bool}
    (h : Matches (corners true (true, false)) (corners false q)) :
    PlaceEquiv o o' (triangleState v base true (true, false)) (triangleState v' base' false q)
      (F ∘ toExit ε v base (corners true (true, false)))
      (F.symm ∘ toExit ε v' base' (corners false q)) :=
  hm.slide.placeEquiv (hm.not_mem _ _) (hm.not_mem' _ _) (readsState_triangleState _ _)
    (readsState_triangleState _ _) h

/-- Through the slid state that opens the third corner one reaches those that open the others. -/
theorem layerEquiv_trans_cut {q : Bool × Bool} {φ : D'.Place → D'.Place}
    (h : Matches (corners true (true, false)) (corners false q))
    (hc : IsCut o' (triangleState v' base' false (false, true)) (triangleState v' base' false q)
      (cornerPlace ε v' base' (0, 0)) φ) (B : Finset O) :
    (hm.layerEquiv (true, false)).localMatch.iso₀ (k := k) hD hD' B ≪≫
        (hc.placeEquiv hm.symm.isCuts.2.2 (hm.not_mem' _ _) (hm.not_mem' _ _)).localMatch.iso₀
          hD' hD' B =
      (hm.openedEquiv h).localMatch.iso₀ hD hD' B :=
  PlaceEquiv.iso₀_trans _ _ _ (fun x => by
    rw [hm.toExit_map (matches_layer (true, false)).1]) hD hD' hD' B

omit hD hD' [Fintype O] [LinearOrder O] in
theorem covBys_even (h2 : (base 2 : ℕ) % 2 = 0) :
    (triangleState v base false (true, false) ⋖ triangleState v base true (true, false) ∧
      triangleState v base true (true, false) \ triangleState v base false (true, false) = {v 2}) ∧
    (triangleState v base false (true, false) ⋖ triangleState v base false (true, true) ∧
      triangleState v base false (true, true) \ triangleState v base false (true, false) = {v 1}) ∧
    (triangleState v base false (false, true) ⋖ triangleState v base true (false, true) ∧
      triangleState v base true (false, true) \ triangleState v base false (false, true) = {v 2}) ∧
    triangleState v base false (true, false) = {v 0} ∧
      triangleState v base false (false, true) = {v 1} := by
  refine ⟨covBy_triangleState (by decide) ?_ ?_, covBy_triangleState (by decide) ?_ ?_,
    covBy_triangleState (by decide) ?_ ?_, ?_, ?_⟩
  any_goals simp [hm.mem_iff, h2]
  all_goals
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, triangleState,
      Fin.exists_fin_succ, corners]
    simp [hm.first.1, hm.second.1, h2, eq_comm]

omit hD hD' [Fintype O] [LinearOrder O] in
theorem covBys_odd (h2 : (base 2 : ℕ) % 2 = 1) :
    (triangleState v base true (true, false) ⋖ triangleState v base false (true, false) ∧
      triangleState v base false (true, false) \ triangleState v base true (true, false) = {v 2}) ∧
    (triangleState v base false (false, false) ⋖ triangleState v base false (true, false) ∧
      triangleState v base false (true, false) \ triangleState v base false (false, false) =
        {v 0}) ∧
    (triangleState v base true (false, true) ⋖ triangleState v base false (false, true) ∧
      triangleState v base false (false, true) \ triangleState v base true (false, true) = {v 2}) ∧
    triangleState v base true (true, false) = {v 0} ∧
      triangleState v base true (false, true) = {v 1} ∧
      triangleState v base false (false, false) = {v 2} := by
  refine ⟨covBy_triangleState (by decide) ?_ ?_, covBy_triangleState (by decide) ?_ ?_,
    covBy_triangleState (by decide) ?_ ?_, ?_, ?_, ?_⟩
  any_goals simp [hm.mem_iff, h2]
  all_goals
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, triangleState,
      Fin.exists_fin_succ, corners]
    simp [hm.first.1, hm.second.1, h2, eq_comm]

/-- The two ways from the middle state into the other layer, exchanged by the slide. -/
theorem middle_saddle_even (h2 : (base 2 : ℕ) % 2 = 0) (B : Finset O) :
    localSaddle k hD (hm.not_mem _ _) (hm.covBys_even h2).1.1 B ≫
        ((hm.layerEquiv (true, false)).localMatch.iso₀ (k := k) hD hD' B).hom =
      (hm.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).hom ≫
        localSaddle k hD' (hm.not_mem' _ _)
          (hm.symm.covBys_even (hm.third.trans h2)).2.1.1 B ≫
          ((hm.symm.isCuts.1.placeEquiv hm.symm.isCuts.2.2 (hm.not_mem' _ _)
            (hm.not_mem' _ _)).localMatch.iso₀ (k := k) hD' hD' B).inv := by
  have e := hm.layerEquiv_trans_cut (k := k) hD hD' matches_opened.1 hm.symm.isCuts.1 B
  rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, ← Iso.trans_hom, e]
  exact IsTriangleSlide.stateSaddle_comp_iso₀ (R := k) hm.slide (hm.not_mem _ _)
    (hm.not_mem' _ _) (hm.not_mem _ _) (hm.not_mem' _ _) (readsState_triangleState _ _)
    (readsState_triangleState _ _) (readsState_triangleState _ _) (readsState_triangleState _ _)
    edgeMatches_into.1 (hm.covBys_even h2).1.2 (hm.symm.covBys_even (hm.third.trans h2)).2.1.2
    hD hD' (joinState_covBy_of_local (hm.not_mem _ _) (hm.covBys_even h2).1.1 B)
    (joinState_covBy_of_local (hm.not_mem' _ _) (hm.symm.covBys_even (hm.third.trans h2)).2.1.1 B)

/-- The two ways from the other layer into the middle state, exchanged by the slide. -/
theorem middle_saddle_odd (h2 : (base 2 : ℕ) % 2 = 1) (B : Finset O) :
    localSaddle k hD (hm.not_mem _ _) (hm.covBys_odd h2).1.1 B ≫
        (hm.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).hom =
      ((hm.layerEquiv (true, false)).localMatch.iso₀ (k := k) hD hD' B).hom ≫
        ((hm.symm.isCuts.2.1.placeEquiv hm.symm.isCuts.2.2 (hm.not_mem' _ _)
            (hm.not_mem' _ _)).localMatch.iso₀ (k := k) hD' hD' B).hom ≫
          localSaddle k hD' (hm.not_mem' _ _)
            (hm.symm.covBys_odd (hm.third.trans h2)).2.1.1 B := by
  have e := hm.layerEquiv_trans_cut (k := k) hD hD' matches_opened.2 hm.symm.isCuts.2.1 B
  rw [← Category.assoc, ← Iso.trans_hom, e]
  exact IsTriangleSlide.stateSaddle_comp_iso₀ (R := k) hm.slide (hm.not_mem _ _)
    (hm.not_mem' _ _) (hm.not_mem _ _) (hm.not_mem' _ _) (readsState_triangleState _ _)
    (readsState_triangleState _ _) (readsState_triangleState _ _) (readsState_triangleState _ _)
    edgeMatches_into.2 (hm.covBys_odd h2).1.2 (hm.symm.covBys_odd (hm.third.trans h2)).2.1.2
    hD hD' (joinState_covBy_of_local (hm.not_mem _ _) (hm.covBys_odd h2).1.1 B)
    (joinState_covBy_of_local (hm.not_mem' _ _) (hm.symm.covBys_odd (hm.third.trans h2)).2.1.1 B)

omit hD' in
/-- The map from the middle state into the other layer that is left after cancelling the square. -/
noncomputable def intoLayer (k : Type*) [CommRing k] (q : Bool × Bool) :
    blockStates o k hD (triangleState v base false (true, false)) ⟶
      blockStates o k hD (triangleState v base true q) :=
  blockEntry o k hD (triangleState v base false (true, false)) (triangleState v base true q) -
    blockEntry o k hD (triangleState v base false (true, false))
        (triangleState v base false (true, true)) ≫
      (hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).cupBlock k hD
          ((triangleState v base false (false, true)).filter fun l => l < v 0).card ≫
        blockEntry o k hD (triangleState v base false (false, true)) (triangleState v base true q)

omit hD' in
/-- The map from the other layer into the middle state that is left after cancelling the square. -/
noncomputable def fromLayer (k : Type*) [CommRing k] (q : Bool × Bool) :
    blockStates o k hD (triangleState v base true q) ⟶
      blockStates o k hD (triangleState v base false (true, false)) :=
  blockEntry o k hD (triangleState v base true q) (triangleState v base false (true, false)) -
    blockEntry o k hD (triangleState v base true q) (triangleState v base false (false, true)) ≫
      (hm.isCuts.2.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).capBlock k hD
          ((triangleState v base false (false, false)).filter fun l => l < v 1).card ≫
        blockEntry o k hD (triangleState v base false (false, false))
          (triangleState v base false (true, false))

omit hD' in
theorem blockEntry_layers_eq_zero {i : Bool} {q q' : Bool × Bool}
    (h : q ≠ q') :
    blockEntry o k hD (triangleState v base i q) (triangleState v base (!i) q') = 0 :=
  blockEntry_eq_zero hD (hm.not_mem _ _) (hm.not_mem _ _) (fun e => h (by
    have h₀ := (hm.mem_iff (i := i) (q := q)).1
    have h₁ := (hm.mem_iff (i := i) (q := q)).2.1
    rw [e] at h₀ h₁
    exact Prod.ext (Bool.eq_iff_iff.2 (h₀.symm.trans hm.mem_iff.1))
      (Bool.eq_iff_iff.2 (h₁.symm.trans hm.mem_iff.2.1))))
    fun e => h (hm.eq_of_covBy_layers e)

omit hD' in
theorem blockEntry_into_eq_zero {q q' : Bool × Bool} (h : q ≠ q') :
    blockEntry o k hD (triangleState v base false q) (triangleState v base true q') = 0 :=
  hm.blockEntry_layers_eq_zero hD (i := false) h

omit hD' in
theorem blockEntry_from_eq_zero {q q' : Bool × Bool} (h : q ≠ q') :
    blockEntry o k hD (triangleState v base true q) (triangleState v base false q') = 0 :=
  hm.blockEntry_layers_eq_zero hD (i := true) h

omit hD' in
theorem intoLayer_eq (h2 : (base 2 : ℕ) % 2 = 0) :
    hm.intoLayer hD k (true, false) = Mat_.diagonal (fun B : Finset O =>
        ((-1) ^ (B.card + (({v 0} : Finset _).filter fun l => l < v 2).card) : k) •
          localSaddle k hD (hm.not_mem _ _) (hm.covBys_even h2).1.1 B) ∧
    hm.intoLayer hD k (false, true) = Mat_.diagonal (fun B : Finset O =>
        ((-1) ^ (B.card + (({v 1} : Finset _).filter fun l => l < v 2).card) : k) •
          (localSaddle k hD (hm.not_mem _ _) (hm.covBys_even h2).2.1.1 B ≫
            ((hm.isCuts.1.placeEquiv hm.isCuts.2.2 (hm.not_mem _ _)
              (hm.not_mem _ _)).localMatch.iso₀ (k := k) hD hD B).inv)) ∧
    ∀ q, q ≠ (true, false) → q ≠ (false, true) → hm.intoLayer hD k q = 0 := by
  obtain ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩, ⟨c₃, d₃⟩, eM, eC⟩ := hm.covBys_even h2
  refine ⟨?_, ?_, fun q hq hq' => ?_⟩
  · rw [intoLayer, hm.blockEntry_into_eq_zero hD
      (show ((false, true) : Bool × Bool) ≠ (true, false) by decide),
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₁ d₁]
    simp only [Limits.comp_zero, sub_zero, eM]
  · rw [intoLayer, hm.blockEntry_into_eq_zero hD
      (show ((true, false) : Bool × Bool) ≠ (false, true) by decide),
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₂ d₂,
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₃ d₃, LocalMatch.cupBlock,
      Mat_.diagonal_comp_diagonal, Mat_.diagonal_comp_diagonal, ← Mat_.diagonal_zero,
      Mat_.diagonal_sub]
    refine congrArg Mat_.diagonal (funext fun B => ?_)
    rw [neg_one_pow_smul_comp₃, zero_sub, ← neg_smul, ← IsCut.cup_comp_stateSaddle hm.isCuts.1
      hm.isCuts.2.2 (hm.not_mem _ _) (hm.not_mem _ _) (hm.not_mem _ _) hD d₃
      c₃ (joinState_covBy_of_local (hm.not_mem _ _) c₃ B)]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [neg_eq_neg_one_mul, ← pow_succ']
    refine neg_one_pow_congr ?_
    have hne : (v 0 : ℕ) ≠ v 1 := fun e => by simpa using v.injective (Fin.ext e)
    simp only [Nat.even_iff, eM, eC, Finset.filter_singleton, Fin.lt_def]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
  · rw [intoLayer, hm.blockEntry_into_eq_zero hD (Ne.symm hq),
      hm.blockEntry_into_eq_zero hD (Ne.symm hq')]
    simp

omit hD' in
theorem fromLayer_eq (h2 : (base 2 : ℕ) % 2 = 1) :
    hm.fromLayer hD k (true, false) = Mat_.diagonal (fun B : Finset O =>
        ((-1) ^ (B.card + (({v 0} : Finset _).filter fun l => l < v 2).card) : k) •
          localSaddle k hD (hm.not_mem _ _) (hm.covBys_odd h2).1.1 B) ∧
    hm.fromLayer hD k (false, true) = Mat_.diagonal (fun B : Finset O =>
        ((-1) ^ (B.card + (({v 2} : Finset _).filter fun l => l < v 0).card) : k) •
          (((hm.isCuts.2.1.placeEquiv hm.isCuts.2.2 (hm.not_mem _ _)
              (hm.not_mem _ _)).localMatch.iso₀ (k := k) hD hD B).hom ≫
            localSaddle k hD (hm.not_mem _ _) (hm.covBys_odd h2).2.1.1 B)) ∧
    ∀ q, q ≠ (true, false) → q ≠ (false, true) → hm.fromLayer hD k q = 0 := by
  obtain ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩, ⟨c₃, d₃⟩, eA, eW, eO⟩ := hm.covBys_odd h2
  refine ⟨?_, ?_, fun q hq hq' => ?_⟩
  · rw [fromLayer, hm.blockEntry_from_eq_zero hD
      (show ((true, false) : Bool × Bool) ≠ (false, true) by decide),
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₁ d₁]
    simp only [Limits.zero_comp, sub_zero, eA]
  · rw [fromLayer, hm.blockEntry_from_eq_zero hD
      (show ((false, true) : Bool × Bool) ≠ (true, false) by decide),
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₂ d₂,
      blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₃ d₃, LocalMatch.capBlock,
      Mat_.diagonal_comp_diagonal, Mat_.diagonal_comp_diagonal, ← Mat_.diagonal_zero,
      Mat_.diagonal_sub]
    refine congrArg Mat_.diagonal (funext fun B => ?_)
    rw [neg_one_pow_smul_comp₃', zero_sub, ← neg_smul, ← IsCut.stateSaddle_comp_cap hm.isCuts.2.1
      hm.isCuts.2.2 (hm.not_mem _ _) (hm.not_mem _ _) (hm.not_mem _ _) hD d₃
      c₃ (joinState_covBy_of_local (hm.not_mem _ _) c₃ B)]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [neg_eq_neg_one_mul, ← pow_succ']
    refine neg_one_pow_congr ?_
    have hne : (v 1 : ℕ) ≠ v 2 := fun e => by simpa using v.injective (Fin.ext e)
    simp only [Nat.even_iff, eW, eO, Finset.filter_singleton, Fin.lt_def]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
  · rw [fromLayer, hm.blockEntry_from_eq_zero hD hq,
      hm.blockEntry_from_eq_zero hD hq']
    simp

/-- The blocks of the middle states, with the sign that the numberings ask for. -/
noncomputable def middleIso (k : Type*) [CommRing k] :
    blockStates o k hD (triangleState v base false (true, false)) ≅
      blockStates o' k hD' (triangleState v' base' false (true, false)) :=
  hm.middleEquiv.localMatch.signedIso hD hD' k
    (if (base 2 : ℕ) % 2 = 0 then 0
    else (({v 0} : Finset _).filter fun l => l < v 2).card +
      (({v' 2} : Finset _).filter fun l => l < v' 0).card)

omit hm hD hD' [Fintype O] [LinearOrder O] in
theorem invertedPairs_singleton (x : Fin D.numCrossings) : invertedPairs ρ {x} = 0 := by
  simp [invertedPairs]

omit hm hD hD' [Fintype O] [LinearOrder O] in
theorem even_invertedPairs_singleton {x : Fin D.numCrossings} {τ : Finset (Fin D.numCrossings)}
    {σ : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings} (hσ : σ = {x}) (h : σ ⋖ τ)
    (hc : τ \ σ = {c}) :
    Even ((({ρ x} : Finset _).filter fun l => l < ρ c).card +
      ((({x} : Finset _).filter fun l => l < c).card + invertedPairs ρ τ)) := by
  have e := even_invertedPairs (ρ := ρ) h hc
  subst hσ
  rwa [invertedPairs_singleton, Finset.map_singleton, zero_add, Equiv.coe_toEmbedding] at e

/-- The two codes have the same map from the middle state into the other layer. -/
theorem middleIso_comp_intoLayer (h2 : (base 2 : ℕ) % 2 = 0) (q : Bool × Bool) :
    hm.intoLayer hD k q ≫ (hm.layerIso hD hD' k q).hom =
      (hm.middleIso hD hD' k).hom ≫ hm.symm.intoLayer hD' k q.swap := by
  have h2' := hm.third.trans h2
  obtain ⟨⟨c₁, d₁⟩, -, ⟨c₃, d₃⟩, eM, eC⟩ := hm.covBys_even h2
  obtain ⟨hP, hQ, h0⟩ := hm.intoLayer_eq hD (k := k) h2
  obtain ⟨hP', hQ', h0'⟩ := hm.symm.intoLayer_eq hD' (k := k) h2'
  by_cases hq : q = (true, false)
  · subst hq
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (show hm.symm.intoLayer hD' k (true, false).swap = _ from hQ')).symm
    rw [hP, layerIso, middleIso]
    refine LocalMatch.diagonal_comp_signedIso _ hD hD' _ _ _ _ _ (fun B => ?_) fun B =>
      hm.middle_saddle_even hD hD' h2 B
    have e := even_invertedPairs_singleton (ρ := ρ) eM c₁ d₁
    simp only [hm.map_corner, Matrix.cons_val_zero, Matrix.cons_val] at e
    rw [Nat.even_iff] at e ⊢
    simp only [h2, if_true]
    omega
  by_cases hq' : q = (false, true)
  · subst hq'
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (show hm.symm.intoLayer hD' k (false, true).swap = _ from hP')).symm
    rw [hQ, layerIso, middleIso]
    refine LocalMatch.diagonal_comp_signedIso _ hD hD' _ _ _ _ _ (fun B => ?_) fun B => ?_
    · have e := even_invertedPairs_singleton (ρ := ρ) eC c₃ d₃
      simp only [hm.map_corner, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at e
      rw [Nat.even_iff] at e ⊢
      simp only [h2, if_true]
      omega
    · have e := hm.symm.middle_saddle_even (k := k) hD' hD h2' B
      have eL := (hm.layerEquiv (false, true)).iso₀_symm (k := k) hD hD' B
      have eM' := hm.middleEquiv.iso₀_symm (k := k) hD hD' B
      rw [show ((hm.symm.layerEquiv (true, false)).localMatch.iso₀ (k := k) hD' hD B) = _ from eL,
        show (hm.symm.middleEquiv.localMatch.iso₀ (k := k) hD' hD B) = _ from eM'] at e
      rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.symm_hom, Iso.eq_inv_comp] at e
      exact e.symm
  · have hs : q.swap ≠ (true, false) ∧ q.swap ≠ (false, true) :=
      ⟨fun e => hq' (Prod.swap_injective e), fun e => hq (Prod.swap_injective e)⟩
    rw [h0 q hq hq', h0' _ hs.1 hs.2]
    exact Limits.zero_comp.trans Limits.comp_zero.symm

/-- The two codes have the same map from the other layer into the middle state. -/
theorem fromLayer_comp_middleIso (h2 : (base 2 : ℕ) % 2 = 1) (q : Bool × Bool) :
    hm.fromLayer hD k q ≫ (hm.middleIso hD hD' k).hom =
      (hm.layerIso hD hD' k q).hom ≫ hm.symm.fromLayer hD' k q.swap := by
  have h2' := hm.third.trans h2
  obtain ⟨-, -, -, eA, eW, -⟩ := hm.covBys_odd h2
  obtain ⟨hP, hQ, h0⟩ := hm.fromLayer_eq hD (k := k) h2
  obtain ⟨hP', hQ', h0'⟩ := hm.symm.fromLayer_eq hD' (k := k) h2'
  have hne : (v' 0 : ℕ) ≠ v' 2 := fun e => by simpa using v'.injective (Fin.ext e)
  have hne' : (v 0 : ℕ) ≠ v 2 := fun e => by simpa using v.injective (Fin.ext e)
  by_cases hq : q = (true, false)
  · subst hq
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (show hm.symm.fromLayer hD' k (true, false).swap = _ from hQ')).symm
    rw [hP, layerIso, middleIso]
    refine LocalMatch.diagonal_comp_signedIso _ hD hD' _ _ _ _ _ (fun B => ?_) fun B =>
      hm.middle_saddle_odd hD hD' h2 B
    rw [eA, invertedPairs_singleton, Nat.even_iff]
    simp only [h2, one_ne_zero, if_false]
    omega
  by_cases hq' : q = (false, true)
  · subst hq'
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (show hm.symm.fromLayer hD' k (false, true).swap = _ from hP')).symm
    rw [hQ, layerIso, middleIso]
    refine LocalMatch.diagonal_comp_signedIso _ hD hD' _ _ _ _ _ (fun B => ?_) fun B => ?_
    · rw [eW, invertedPairs_singleton, Nat.even_iff]
      simp only [h2, one_ne_zero, if_false, Finset.filter_singleton, Fin.lt_def]
      split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
    · have e := hm.symm.middle_saddle_odd (k := k) hD' hD h2' B
      have eL := (hm.layerEquiv (false, true)).iso₀_symm (k := k) hD hD' B
      have eM' := hm.middleEquiv.iso₀_symm (k := k) hD hD' B
      rw [show ((hm.symm.layerEquiv (true, false)).localMatch.iso₀ (k := k) hD' hD B) = _ from eL,
        show (hm.symm.middleEquiv.localMatch.iso₀ (k := k) hD' hD B) = _ from eM'] at e
      rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.symm_hom, Iso.eq_inv_comp] at e
      exact e.symm
  · have hs : q.swap ≠ (true, false) ∧ q.swap ≠ (false, true) :=
      ⟨fun e => hq' (Prod.swap_injective e), fun e => hq (Prod.swap_injective e)⟩
    rw [h0 q hq hq', h0' _ hs.1 hs.2]
    exact Limits.zero_comp.trans Limits.comp_zero.symm

end IsTriangleMove

end Canon.UnorientedVirtualTangleDiagram
