import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal

/-!
# Colours of a sliced diagram from labels of its code

Labels of the slots and free circles of the code of a closed sliced diagram that are kept along
every strand are the colours of the diagram: some diagram with these colours gives it back when
the colours are forgotten, has them at its crossings and uses every label of a free circle.

## Main result

* `Canon.SlicedTangle.exists_redirect_eq`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

universe u

variable {κ : Type u} {α : Type*}

/-- A line with the colour `v j` at its point `j`. -/
def colouredLine (v : ℕ → α) (t : List (TangleEnd κ)) : List (TangleEnd α) :=
  t.mapIdx fun j a => (v j, a.2)

theorem colouredLine_split {v : ℕ → α} {l m r : List (TangleEnd κ)} :
    colouredLine v (l ++ (m ++ r)) = colouredLine v l ++
      (colouredLine (fun j => v (j + l.length)) m ++
        colouredLine (fun j => v (j + m.length + l.length)) r) := by
  simp [colouredLine, List.mapIdx_append]

theorem colouredLine_congr {v v' : ℕ → α} {t : List (TangleEnd κ)}
    (h : ∀ j < t.length, v j = v' j) : colouredLine v t = colouredLine v' t :=
  List.ext_getElem (by simp [colouredLine]) fun j hj _ => by
    simp only [colouredLine, List.getElem_mapIdx]
    rw [h j (by simpa [colouredLine] using hj)]

theorem map_redirectEnd_colouredLine (v : ℕ → α) (t : List (TangleEnd Unit)) :
    (colouredLine v t).map (redirectEnd (fun _ => ()) fun _ => false) = t :=
  List.ext_getElem (by simp [colouredLine]) fun j _ _ => by simp [colouredLine, redirectEnd]

/-- The labels of the slots and of the points of a line, as one map on the places of a partial
code. -/
def placeLabel (F : ℕ → Fin 4 → α) (v : ℕ → α) {c n : ℕ} :
    (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕ Fin n) → α :=
  Sum.elim (fun x => F x.1 x.2) (Sum.elim (fun i => i.elim0) fun j => v j)

/-- The labels are kept by the pairing of a partial code. -/
def RespectsPairing (F : ℕ → Fin 4 → α) (v : ℕ → α) {t : List (TangleEnd κ)}
    (p : PartialCode [] t) : Prop :=
  ∀ x, placeLabel (κ := κ) F v (p.2.2.2.1 x) = placeLabel (κ := κ) F v x

theorem placeLabel_sideEquiv_symm (F : ℕ → Fin 4 → α) (v : ℕ → α) {c : ℕ}
    (l m r : List (TangleEnd κ))
    (y : (Fin c × Fin 4 ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕
      (Fin l.length ⊕ Fin r.length))) ⊕ Fin m.length) :
    placeLabel (κ := κ) F v ((sideEquiv l m r).symm y) =
      Sum.elim (Sum.elim (fun x : Fin c × Fin 4 => F x.1 x.2)
          (Sum.elim (fun i : Fin ([] : List (TangleEnd κ)).length => i.elim0)
            (Sum.elim (fun i : Fin l.length => v i)
              fun i : Fin r.length => v (l.length + m.length + i))))
        (fun i : Fin m.length => v (l.length + i)) y := by
  rcases y with (y | y | y | y) | y
  · rfl
  · exact y.elim0
  all_goals simp [placeLabel, sideEquiv, splitEquiv, add_assoc]

theorem exists_redirect_addCrossing {F : ℕ → Fin 4 → α} (hF : ∀ i q, F i (q + 2) = F i q)
    (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool)
    (p : PartialCode [] (l ++ ([a, b] ++ r))) (v : ℕ → α)
    (h : RespectsPairing F v (p.addCrossing l r a b o)) :
    let v₀ : ℕ → α := fun j =>
      if j = l.length then v (l.length + 1) else if j = l.length + 1 then v l.length else v j
    RespectsPairing F v₀ p ∧
      (F p.1 1, F p.1 0) =
        if o then (v (l.length + 1), v l.length) else (v l.length, v (l.length + 1)) := by
  intro v₀
  obtain ⟨c, sgn, m, σ⟩ := p
  set e := (sideEquiv (A := Fin (c + 1) × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [b, a] r).trans (crossingEquiv (firstSlot a b o))
  let Λ := fun y => placeLabel (κ := κ) F v (e.symm y)
  have hΛ : ∀ y, Λ (((σ.relabel (sideEquiv l [a, b] r).symm fun _ => rfl).sum
      (Pairing.fresh (![b.2, a.2] : Fin 2 → Bool))).1 y) = Λ y := fun y => by
    have := h (e.symm y)
    change placeLabel (κ := κ) F v (e.symm _) = _ at this
    rwa [show e (e.symm y) = y from e.apply_symm_apply y] at this
  have hup : ∀ j : Fin 2, F c (![2, 1] j - firstSlot a b o) = v (l.length + j.1) := fun j => by
    have := hΛ (Sum.inr (Sum.inr j))
    simp only [Λ, e, Equiv.symm_trans_apply] at this
    change placeLabel (κ := κ) F v ((sideEquiv l [b, a] r).symm (Sum.inl (Sum.inl
      (Fin.last c, ![2, 1] j - firstSlot a b o)))) =
        placeLabel (κ := κ) F v ((sideEquiv l [b, a] r).symm (Sum.inr j)) at this
    rw [placeLabel_sideEquiv_symm, placeLabel_sideEquiv_symm] at this
    exact this
  have hlow : ∀ j : Fin 2, F c (![3, 0] j - firstSlot a b o) = v₀ (l.length + j.1) := fun j => by
    have h2 : ![3, 0] j - firstSlot a b o + 2 = ![2, 1] j.rev - firstSlot a b o := by
      generalize firstSlot a b o = k
      revert j k
      decide
    rw [← hF, h2, hup]
    fin_cases j <;> simp [v₀]
  refine ⟨fun x => ?_, ?_⟩
  · have key : ∀ z, Λ (Sum.inl z) =
        placeLabel (κ := κ) F v₀ ((sideEquiv l [a, b] r).symm z) := by
      intro z
      simp only [Λ, e, Equiv.symm_trans_apply]
      rcases z with (⟨i, q⟩ | y | y | y) | j
      · rfl
      · exact y.elim0
      · simp only [crossingEquiv, Equiv.coe_fn_symm_mk, placeLabel_sideEquiv_symm, Sum.elim_inl,
          Sum.elim_inr]
        simp [v₀, y.2.ne, (Nat.lt_succ_of_lt y.2).ne]
      · simp only [crossingEquiv, Equiv.coe_fn_symm_mk, placeLabel_sideEquiv_symm, Sum.elim_inl,
          Sum.elim_inr]
        simp [v₀, show l.length + 2 + y.1 ≠ l.length by omega,
          show l.length + 2 + y.1 ≠ l.length + 1 by omega]
      · simp only [crossingEquiv, Equiv.coe_fn_symm_mk, placeLabel_sideEquiv_symm, Sum.elim_inl,
          Sum.elim_inr]
        exact hlow j
    obtain ⟨z, rfl⟩ := (sideEquiv l [a, b] r).symm.surjective x
    have := hΛ (Sum.inl z)
    change Λ (Sum.inl _) = _ at this
    rw [key, key] at this
    simpa [Pairing.relabel] using this
  · obtain ⟨p, x⟩ := a
    obtain ⟨q, y⟩ := b
    have hu := hup 0
    have hu' := hup 1
    have hl := hlow 0
    have hl' := hlow 1
    cases x <;> cases y <;> cases o <;>
      simp [firstSlot, v₀] at hu hu' hl hl' ⊢ <;> constructor <;> assumption

theorem exists_redirect_addCup {F : ℕ → Fin 4 → α} (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : PartialCode [] (l ++ ([] ++ r))) (v : ℕ → α)
    (h : RespectsPairing F v (p.addCup l r a)) :
    RespectsPairing F (fun j => if j < l.length then v j else v (j + 2)) p ∧
      v (l.length + 1) = v l.length := by
  set v₀ : ℕ → α := fun j => if j < l.length then v j else v (j + 2)
  obtain ⟨c, sgn, m, σ⟩ := p
  set e := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [a, a.flip] r).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let Λ := fun y => placeLabel (κ := κ) F v (e.symm y)
  have hΛ : ∀ y, Λ ((((σ.relabel (sideEquiv l [] r).symm fun _ => rfl).relabel
        (Equiv.sumEmpty _ (Fin 0)).symm fun _ => rfl).sum
      (Pairing.fresh fun _ : Fin 1 => !a.2)).1 y) = Λ y := fun y => by
    have := h (e.symm y)
    change placeLabel (κ := κ) F v (e.symm _) = _ at this
    rwa [show e (e.symm y) = y from e.apply_symm_apply y] at this
  refine ⟨fun x => ?_, ?_⟩
  · have key : ∀ z, Λ (Sum.inl z) =
        placeLabel (κ := κ) F v₀ ((sideEquiv l [] r).symm (Sum.inl z)) := by
      intro z
      simp only [Λ, e, Equiv.symm_trans_apply]
      rcases z with ⟨i, q⟩ | y | y | y
      · rfl
      · exact y.elim0
      · simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm,
          Equiv.refl_apply, placeLabel_sideEquiv_symm, Sum.elim_inl, Sum.elim_inr]
        simp [v₀]
      · simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm,
          Equiv.refl_apply, placeLabel_sideEquiv_symm, Sum.elim_inl, Sum.elim_inr]
        simp [v₀, add_right_comm]
    obtain ⟨z, rfl⟩ := (sideEquiv l [] r).symm.surjective x
    rcases z with z | j
    · have := hΛ (Sum.inl z)
      change Λ (Sum.inl _) = _ at this
      rw [key, key] at this
      change placeLabel (κ := κ) F v₀ (σ.1 _) = _
      rcases hw : sideEquiv l [] r (σ.1 ((sideEquiv l [] r).symm (Sum.inl z))) with w | w
      · rw [show σ.1 ((sideEquiv l [] r).symm (Sum.inl z)) = (sideEquiv l [] r).symm (Sum.inl w) by
          rw [← hw, Equiv.symm_apply_apply]]
        simpa [Pairing.relabel, hw] using this
      · exact w.elim0
    · exact j.elim0
  · have := hΛ (Sum.inr (Sum.inl 0))
    simp only [Λ, e, Equiv.symm_trans_apply] at this
    change placeLabel (κ := κ) F v ((sideEquiv l [a, a.flip] r).symm (Sum.inr (1 : Fin 2))) =
      placeLabel (κ := κ) F v ((sideEquiv l [a, a.flip] r).symm (Sum.inr (0 : Fin 2))) at this
    rwa [placeLabel_sideEquiv_symm, placeLabel_sideEquiv_symm] at this

theorem exists_redirect_addCap {F : ℕ → Fin 4 → α} (G : ℕ → α) (l r : List (TangleEnd κ))
    (a : TangleEnd κ) (p : PartialCode [] (l ++ ([a, a.flip] ++ r))) (v : ℕ → α)
    (h : RespectsPairing F v (p.addCap l r a)) :
    ∃ γ, RespectsPairing F
        (fun j => if j < l.length then v j else if j < l.length + 2 then γ else v (j - 2)) p ∧
      ((p.addCap l r a).2.2.1 = p.2.2.1 ∨
        (p.addCap l r a).2.2.1 = p.2.2.1 + 1 ∧ γ = G p.2.2.1) := by
  obtain ⟨c, sgn, m, σ⟩ := p
  set τ := σ.relabel (sideEquiv l [a, a.flip] r).symm fun _ => rfl
  let Λ := fun z => placeLabel (κ := κ) F v
    ((sideEquiv (A := Fin c × Fin 4) l [] r).symm (Sum.inl z))
  have hΛ : ∀ z, Λ (τ.contractFun z) = Λ z := fun z => by
    have := h ((sideEquiv l [] r).symm (Sum.inl z))
    change placeLabel (κ := κ) F v (((sideEquiv l [] r).trans (Equiv.sumEmpty _ (Fin 0))).symm
      (τ.contractFun ((Equiv.sumEmpty _ (Fin 0))
        (sideEquiv l [] r ((sideEquiv l [] r).symm (Sum.inl z)))))) = _ at this
    rwa [Equiv.apply_symm_apply] at this
  let γ := Sum.elim Λ (fun _ => G m) (τ.1 (Sum.inr 0))
  have hrev : (0 : Fin 2).rev = 1 ∧ (1 : Fin 2).rev = 0 := by decide
  have hmid : ∀ i : Fin 2, Sum.elim Λ (fun _ => G m) (τ.1 (Sum.inr i)) = γ := fun i => by
    match i with
    | 0 => rfl
    | 1 =>
      rcases h0 : τ.1 (Sum.inr 0) with z | j
      · rcases h1 : τ.1 (Sum.inr 1) with z' | j
        · have hz : τ.1 (Sum.inl z) = Sum.inr 0 := by rw [← h0, τ.2.1]
          have := hΛ z
          simp only [Pairing.contractFun, hz, hrev.1, h1, Sum.elim_inl] at this
          simpa [γ, h0] using this
        · have hj := τ.2.1 (Sum.inr 1)
          rw [h1] at hj
          match j with
          | 0 => simp [h0] at hj
          | 1 => have := τ.2.2 (Sum.inr 1); rw [h1] at this; simp at this
      · match j with
        | 0 => have := τ.2.2 (Sum.inr 0); rw [h0] at this; simp at this
        | 1 =>
          have hj := τ.2.1 (Sum.inr 0)
          rw [h0] at hj
          simp [γ, h0, hj]
  set v₀ : ℕ → α := fun j =>
    if j < l.length then v j else if j < l.length + 2 then γ else v (j - 2)
  refine ⟨γ, fun x => ?_, ?_⟩
  · have key : ∀ z : _ ⊕ Fin [a, a.flip].length,
        placeLabel (κ := κ) F v₀ ((sideEquiv (A := Fin c × Fin 4) l [a, a.flip] r).symm z) =
          Sum.elim Λ (fun _ => γ) z := by
      rintro ((⟨i, q⟩ | y | y | y) | j)
      · rfl
      · exact y.elim0
      · simp only [Sum.elim_inl, Sum.elim_inr, Λ, placeLabel_sideEquiv_symm]
        simp [v₀]
      · simp only [Sum.elim_inl, Sum.elim_inr, Λ, placeLabel_sideEquiv_symm]
        simp [v₀, show ¬ l.length + 2 + y.1 < l.length by omega,
          show l.length + 2 + y.1 - 2 = l.length + y.1 by omega]
      · rw [placeLabel_sideEquiv_symm]
        have := j.2
        simp [v₀]
        intro h'
        simp at this
        omega
    obtain ⟨z, rfl⟩ := (sideEquiv l [a, a.flip] r).symm.surjective x
    change placeLabel (κ := κ) F v₀ (σ.1 _) = _
    have : σ.1 ((sideEquiv l [a, a.flip] r).symm z) =
        (sideEquiv l [a, a.flip] r).symm (τ.1 z) := by simp [τ, Pairing.relabel]
    rw [this, key, key]
    rcases z with z | i
    · rcases hz : τ.1 (Sum.inl z) with w | i
      · have := hΛ z
        simp only [Pairing.contractFun, hz] at this
        simpa using this
      · have hi : τ.1 (Sum.inr i) = Sum.inl z := by rw [← hz, τ.2.1]
        have := hmid i
        rw [hi] at this
        simpa using this.symm
    · have := hmid i
      rcases hi : τ.1 (Sum.inr i) with w | j <;> rw [hi] at this <;> simp at this ⊢
      exact this
  · by_cases hj : τ.joins
    · refine Or.inr ⟨show m + (if τ.joins then 1 else 0) = m + 1 by simp [hj], ?_⟩
      rcases h0 : τ.1 (Sum.inr 0) with z | j
      · simp [Pairing.joins, h0] at hj
      · simp [γ, h0]
    · exact Or.inl (show m + (if τ.joins then 1 else 0) = m by simp [hj])

/-- Labels of the final places of a word that are kept along the strands colour the word. -/
theorem exists_coloured_word (F : ℕ → Fin 4 → α) (hF : ∀ i q, F i (q + 2) = F i q) (G : ℕ → α)
    (v₁ : ℕ → α) :
    ∀ {t : List (TangleEnd Unit)} (w : List (Slice Unit (NoCoupon Unit))) (h : IsPath t w [])
      (p : PartialCode [] t), RespectsPairing F v₁ (PartialCode.addWord w h p) →
      ∃ (v : ℕ → α) (w' : List (Slice α (NoCoupon α))), IsPath (colouredLine v t) w' [] ∧
        w'.map (Slice.redirect (fun _ => ()) fun _ => false) = w ∧ RespectsPairing F v p ∧
        w'.filterMap Slice.crossingLabels =
          (List.range (w.filterMap Slice.crossingLabels).length).map
            (fun k => (F (p.1 + k) 1, F (p.1 + k) 0)) ∧
        ∀ j, p.2.2.1 ≤ j → j < (PartialCode.addWord w h p).2.2.1 →
          ∃ x ∈ w', ∃ e ∈ x.src ++ x.tgt, e.1 = G j
  | _, [], h, p, hv => by
    cases h
    exact ⟨v₁, [], rfl, rfl, hv, rfl, fun j h₁ h₂ => absurd h₁ (not_le.2 h₂)⟩
  | _, ⟨l, .crossing a b o, r⟩ :: w, ⟨h₁, h₂⟩, p, hv => by
    cases h₁
    obtain ⟨v, w', hw, hmap, hres, hlab, hocc⟩ :=
      exists_coloured_word F hF G v₁ w h₂ (p.addCrossing l r a b o) hv
    obtain ⟨hres₀, hF₀⟩ := exists_redirect_addCrossing hF l r a b o p v hres
    refine ⟨_, ⟨colouredLine v l, .crossing (v (l.length + 1), a.2) (v l.length, b.2) o,
      colouredLine (fun j => v (j + 2 + l.length)) r⟩ :: w', ⟨?_, ?_⟩, ?_, hres₀, ?_, ?_⟩
    · refine Eq.trans ?_ (colouredLine_split (l := l) (m := [a, b]) (r := r)).symm
      refine congrArg₂ (· ++ ·) (colouredLine_congr fun j hj => by
        simp [hj.ne, (Nat.lt_succ_of_lt hj).ne]) (congrArg₂ (· ++ ·) ?_
        (colouredLine_congr fun j _ => ?_))
      · simp [colouredLine, Generator.src, add_comm 1]
      · simp [show j + 2 + l.length ≠ l.length + 1 by omega]
    · refine Eq.mpr (congrArg (IsPath · w' []) ?_) hw
      refine Eq.trans ?_ (colouredLine_split (v := v) (l := l) (m := [b, a]) (r := r)).symm
      simp [Slice.tgt, Generator.tgt, colouredLine, add_comm 1]
    · simp [Slice.redirect, Generator.redirect, redirectEnd, map_redirectEnd_colouredLine, hmap]
    · obtain ⟨c, sgn, m, σ⟩ := p
      rw [List.filterMap_cons_some (b := if o then (v (l.length + 1), v l.length)
        else (v l.length, v (l.length + 1))) (by cases o <;> rfl), hlab, ← hF₀,
        List.filterMap_cons_some (b := if o then (a.1, b.1) else (b.1, a.1)) (by cases o <;> rfl),
        List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def, PartialCode.addCrossing, add_assoc, add_comm 1]
    · intro j h₁ h₂
      obtain ⟨x, hx, hxj⟩ := hocc j h₁ h₂
      exact ⟨x, List.mem_cons_of_mem _ hx, hxj⟩
  | _, ⟨l, .cup a, r⟩ :: w, ⟨h₁, h₂⟩, p, hv => by
    cases h₁
    obtain ⟨v, w', hw, hmap, hres, hlab, hocc⟩ :=
      exists_coloured_word F hF G v₁ w h₂ (p.addCup l r a) hv
    obtain ⟨hres₀, hpair⟩ := exists_redirect_addCup l r a p v hres
    refine ⟨_, ⟨colouredLine v l, .cup (v l.length, a.2),
      colouredLine (fun j => v (j + 2 + l.length)) r⟩ :: w', ⟨?_, ?_⟩, ?_, hres₀, ?_, ?_⟩
    · refine Eq.trans ?_ (colouredLine_split (l := l) (m := []) (r := r)).symm
      refine congrArg₂ (· ++ ·) (colouredLine_congr fun j hj => by simp [hj])
        (colouredLine_congr fun j _ => by simp [add_right_comm])
    · refine Eq.mpr (congrArg (IsPath · w' []) ?_) hw
      refine Eq.trans ?_ (colouredLine_split (v := v) (l := l) (m := [a, a.flip]) (r := r)).symm
      simp [Slice.tgt, Generator.tgt, colouredLine, TangleEnd.flip, hpair, add_comm 1]
    · simp [Slice.redirect, Generator.redirect, redirectEnd, map_redirectEnd_colouredLine, hmap]
    · rw [List.filterMap_cons_none rfl, List.filterMap_cons_none rfl, hlab]
      rfl
    · intro j h₁ h₂
      obtain ⟨x, hx, hxj⟩ := hocc j h₁ h₂
      exact ⟨x, List.mem_cons_of_mem _ hx, hxj⟩
  | _, ⟨l, .cap a, r⟩ :: w, ⟨h₁, h₂⟩, p, hv => by
    cases h₁
    obtain ⟨v, w', hw, hmap, hres, hlab, hocc⟩ :=
      exists_coloured_word F hF G v₁ w h₂ (p.addCap l r a) hv
    obtain ⟨γ, hres₀, hfree⟩ := exists_redirect_addCap G l r a p v hres
    refine ⟨_, ⟨colouredLine v l, .cap (γ, a.2),
      colouredLine (fun j => v (j + l.length)) r⟩ :: w', ⟨?_, ?_⟩, ?_, hres₀, ?_, ?_⟩
    · refine Eq.trans ?_ (colouredLine_split (l := l) (m := [a, a.flip]) (r := r)).symm
      refine congrArg₂ (· ++ ·) (colouredLine_congr fun j hj => by simp [hj])
        (congrArg₂ (· ++ ·) ?_ (colouredLine_congr fun j _ => ?_))
      · simp [colouredLine, Generator.src, TangleEnd.flip, add_comm 1]
      · simp [show ¬ j + 2 + l.length < l.length by omega,
          show ¬ j + 2 + l.length < l.length + 2 by omega,
          show j + 2 + l.length - 2 = j + l.length by omega]
    · refine Eq.mpr (congrArg (IsPath · w' []) ?_) hw
      refine Eq.trans ?_ (colouredLine_split (v := v) (l := l) (m := []) (r := r)).symm
      simp [Slice.tgt, Generator.tgt, colouredLine]
    · simp [Slice.redirect, Generator.redirect, redirectEnd, map_redirectEnd_colouredLine, hmap]
    · rw [List.filterMap_cons_none rfl, List.filterMap_cons_none rfl, hlab]
      rfl
    · intro j h₁ h₂
      by_cases hj : (p.addCap l r a).2.2.1 ≤ j
      · obtain ⟨x, hx, hxj⟩ := hocc j hj h₂
        exact ⟨x, List.mem_cons_of_mem _ hx, hxj⟩
      · obtain ⟨he, rfl⟩ | he := hfree.symm
        · exact ⟨_, List.mem_cons_self .., (G p.2.2.1, a.2), by simp [Slice.src, Generator.src],
            congrArg G (show p.2.2.1 = j by omega)⟩
        · omega
  | _, ⟨_, .coupon box, _⟩ :: _, _, _, _ => nomatch box

/-- Labels of the slots of the code of a closed diagram that are the same at both ends of each edge
and at opposite slots, with labels of its free circles, are colours of the diagram. -/
theorem exists_redirect_eq [Inhabited α] (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (f : Fin d.linkDiagram.numCrossings × Fin 4 → α) (g : Fin d.linkDiagram.numFreeCircles → α)
    (hedge : ∀ x, f (d.linkDiagram.edge x) = f x) (hopp : ∀ c q, f (c, q + 2) = f (c, q)) :
    ∃ d₁ : SlicedTangle α (NoCoupon α) [] [], d₁.redirect (fun _ => ()) (fun _ => false) = d ∧
      (∀ c, d₁.crossingLabels[c.1]? = some (f (c, 1), f (c, 0))) ∧
      ∀ j, ∃ x ∈ d₁.slices, ∃ e ∈ x.src ++ x.tgt, e.1 = g j := by
  suffices key : ∀ D : VirtualTangleDiagram _, D = d.code →
      ∀ (f : Fin D.toLinkDiagram.numCrossings × Fin 4 → α)
        (g : Fin D.toLinkDiagram.numFreeCircles → α),
      (∀ x, f (D.toLinkDiagram.edge x) = f x) → (∀ c q, f (c, q + 2) = f (c, q)) →
      ∃ d₁ : SlicedTangle α (NoCoupon α) [] [],
        d₁.redirect (fun _ => ()) (fun _ => false) = d ∧
        (∀ c : Fin D.toLinkDiagram.numCrossings,
          d₁.crossingLabels[c.1]? = some (f (c, 1), f (c, 0))) ∧
        ∀ j, ∃ x ∈ d₁.slices, ∃ e ∈ x.src ++ x.tgt, e.1 = g j from key _ rfl f g hedge hopp
  intro D hD f g hedge hopp
  obtain ⟨p, hp⟩ : ∃ p, p = (PartialCode.initial ([] : List (TangleEnd Unit))).addWord d.slices
    d.isPath := ⟨_, rfl⟩
  obtain ⟨c, sgn, m, σ⟩ := p
  obtain rfl : D = _ := hD.trans (by rw [code, ← hp])
  let F : ℕ → Fin 4 → α := fun i q => if h : i < c then f (⟨i, h⟩, q) else default
  let G : ℕ → α := fun j => if h : j < m then g ⟨j, h⟩ else default
  have hv : RespectsPairing F (fun _ => default)
      ((PartialCode.initial ([] : List (TangleEnd Unit))).addWord d.slices d.isPath) := by
    rw [← hp]
    rintro (⟨i, q⟩ | y | y)
    · have := hedge (i, q)
      change f ((Equiv.sumEmpty _ (Fin 0)) (Sum.map _root_.id (stripBoundaryEquiv 0 0)
        (σ.1 (Sum.inl (i, q))))) = _ at this
      show placeLabel (κ := Unit) F _ (σ.1 _) = _
      revert this
      rcases σ.1 (Sum.inl (i, q)) with y | y | y <;> intro this
      · show F y.1.1 y.2 = F i.1 q
        simp only [F, dif_pos y.1.2, dif_pos i.2]
        exact this
      · exact y.elim0
      · exact y.elim0
    · exact y.elim0
    · exact y.elim0
  obtain ⟨v, w', hw, hmap, -, hlab, hocc⟩ := exists_coloured_word F (fun i q => by
    by_cases h : i < c
    · simpa [F, h] using hopp ⟨i, h⟩ q
    · simp [F, h]) G (fun _ => default) d.slices d.isPath (PartialCode.initial []) hv
  refine ⟨⟨w', hw⟩, SlicedTangle.ext hmap, fun i => ?_, fun j => ?_⟩
  · have hc : c = (d.slices.filterMap Slice.crossingLabels).length := by
      have := d.length_crossingLabels
      rw [linkDiagram, code, ← hp] at this
      exact this.symm
    have hi : i.1 < c := i.2
    show (w'.filterMap Slice.crossingLabels)[i.1]? = _
    rw [hlab, List.getElem?_map, List.getElem?_range (by rw [← hc]; exact hi)]
    simp [F, PartialCode.initial, hi]
    exact ⟨rfl, rfl⟩
  · have hj : j.1 < m := j.2
    obtain ⟨x, hx, e, he, hej⟩ := hocc j.1 (Nat.zero_le _) (by rw [← hp]; exact hj)
    exact ⟨x, hx, e, he, hej.trans (dif_pos hj)⟩

end SlicedTangle

end Canon
