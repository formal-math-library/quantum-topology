/-
Amalgamated orders of the vertices of a complex with two ends.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex
import Mathlib.Data.Prod.Lex

/-!
# An order extending those of two ends

Two numbered sets of vertices of a complex have a common numbering of all the vertices that
increases on both when their orders agree on the vertices they share.

## Main results

* `exists_perm_amalgam`: the numbering.
-/

namespace ShortProofs.TuraevViroExtended

/-- **A numbering that increases on both ends**: the first keeps its order, the second is read in
the order of `σ`, and the two agree on the common vertices. -/
theorem exists_perm_amalgam {n n' n'' m : ℕ} {src : Fin n → Fin m} (hsrc : StrictMono src)
    {tgt : Fin n' → Fin m} (htgt : StrictMono tgt) (σ : Fin n' ≃ Fin n'')
    (hagree : ∀ b b', tgt b ∈ Set.range src → tgt b' ∈ Set.range src → b < b' → σ b < σ b') :
    ∃ f : Fin m ≃ Fin m, StrictMono (f ∘ src) ∧ StrictMono (f ∘ tgt ∘ σ.symm) := by
  classical
  let Z := Finset.univ.filter fun x => x ∈ Set.range src ∧ x ∈ Set.range tgt
  let kS : Fin n → ℕ := fun a => (Z.filter (· < src a)).card
  let kT : Fin n' → ℕ := fun b =>
    ((Finset.univ.filter fun b' => tgt b' ∈ Z ∧ σ b' < σ b).image tgt).card
  let key : Fin m → ℕ ×ₗ ℕ ×ₗ ℕ := fun x =>
    if hS : ∃ a, src a = x then
      if x ∈ Z then toLex (kS hS.choose, toLex (2, 0))
      else toLex (kS hS.choose, toLex (0, hS.choose.val))
    else if hT : ∃ b, tgt b = x then toLex (kT hT.choose, toLex (1, (σ hT.choose).val))
    else toLex (m + 1, toLex (0, x.val))
  have hord : ∀ {b b'}, tgt b ∈ Z → tgt b' ∈ Z → (b < b' ↔ σ b < σ b') := fun {b b'} hb hb' => by
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    refine ⟨hagree b b' hb.1 hb'.1, fun h => ?_⟩
    rcases lt_trichotomy b b' with h' | rfl | h'
    exacts [h', absurd h (lt_irrefl _), absurd h (lt_asymm (hagree b' b hb'.1 hb.1 h'))]
  have hcommon : ∀ {a b}, src a = tgt b → kS a = kT b := fun {a b} e => by
    have hb : tgt b ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, e⟩, b, rfl⟩
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hlt⟩
      obtain ⟨b', rfl⟩ : z ∈ Set.range tgt := (Finset.mem_filter.1 hz).2.2
      exact ⟨b', ⟨hz, (hord hz hb).1 (htgt.lt_iff_lt.1 (e ▸ hlt))⟩, rfl⟩
    · rintro ⟨b', ⟨hz, hlt⟩, rfl⟩
      exact ⟨hz, e ▸ htgt ((hord hz hb).2 hlt)⟩
  have hS : ∀ a, key (src a) = if src a ∈ Z then toLex (kS a, toLex (2, 0))
      else toLex (kS a, toLex (0, a.val)) := fun a => by
    have h : ∃ a', src a' = src a := ⟨a, rfl⟩
    simp only [key, dif_pos h, hsrc.injective h.choose_spec]
  have hT : ∀ b, key (tgt b) = if tgt b ∈ Z then toLex (kT b, toLex (2, 0))
      else toLex (kT b, toLex (1, (σ b).val)) := fun b => by
    by_cases hb : tgt b ∈ Z
    · obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hb).2.1
      rw [if_pos hb, ← ha, hS, if_pos (ha.symm ▸ hb), hcommon ha]
    · have hno : ¬∃ a, src a = tgt b := fun ⟨a, ha⟩ =>
        hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, ha⟩, b, rfl⟩)
      have h : ∃ b', tgt b' = tgt b := ⟨b, rfl⟩
      simp only [key, dif_neg hno, dif_pos h, htgt.injective h.choose_spec, if_neg hb]
  have hlt : ∀ {k k' t t' i i' : ℕ}, k < k' ∨ k = k' ∧ (t < t' ∨ t = t' ∧ i < i') →
      (toLex (k, toLex (t, i)) : ℕ ×ₗ ℕ ×ₗ ℕ) < toLex (k', toLex (t', i')) := fun h => by
    simpa [Prod.Lex.toLex_lt_toLex] using h
  have hmonoS : ∀ a a', a < a' → key (src a) < key (src a') := fun a a' h => by
    have hle : kS a ≤ kS a' := Finset.card_le_card fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans (hsrc h)⟩
    rw [hS, hS]
    by_cases ha : src a ∈ Z
    · have hne : kS a < kS a' := Finset.card_lt_card <| Finset.ssubset_iff_of_subset (fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans (hsrc h)⟩) |>.2 ⟨src a, Finset.mem_filter.2 ⟨ha, hsrc h⟩,
          fun hz => lt_irrefl _ (Finset.mem_filter.1 hz).2⟩
      rw [if_pos ha]
      split_ifs <;> exact hlt (Or.inl hne)
    · rw [if_neg ha]
      split_ifs
      · exact hlt (hle.lt_or_eq.imp id fun e => ⟨e, Or.inl (by norm_num)⟩)
      · exact hlt (hle.lt_or_eq.imp id fun e => ⟨e, Or.inr ⟨rfl, h⟩⟩)
  have hmonoT : ∀ b b', σ b < σ b' → key (tgt b) < key (tgt b') := fun b b' h => by
    have hsub : ((Finset.univ.filter fun c => tgt c ∈ Z ∧ σ c < σ b).image tgt) ⊆
        (Finset.univ.filter fun c => tgt c ∈ Z ∧ σ c < σ b').image tgt :=
      Finset.image_subset_image fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.1, hz.2.2.trans h⟩
    rw [hT, hT]
    by_cases hb : tgt b ∈ Z
    · have hne : kT b < kT b' := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).2
        ⟨tgt b, Finset.mem_image_of_mem tgt (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, h⟩),
          fun hz => by
            obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 hz
            obtain rfl := htgt.injective hcb
            exact lt_irrefl _ (Finset.mem_filter.1 hc).2.2⟩
      rw [if_pos hb]
      split_ifs <;> exact hlt (Or.inl hne)
    · rw [if_neg hb]
      split_ifs
      · exact hlt ((Finset.card_le_card hsub).lt_or_eq.imp id fun e =>
          ⟨e, Or.inl (by norm_num)⟩)
      · exact hlt ((Finset.card_le_card hsub).lt_or_eq.imp id fun e => ⟨e, Or.inr ⟨rfl, h⟩⟩)
  have hinj : Function.Injective key := by
    have hbound : ∀ s : Finset (Fin m), s.card ≠ m + 1 := fun s => by
      have := s.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    have hSS : ∀ a a', key (src a) = key (src a') → a = a' := fun a a' e => by
      rcases lt_trichotomy a a' with h | h | h
      exacts [absurd e (hmonoS _ _ h).ne, h, absurd e (hmonoS _ _ h).ne']
    have hTT : ∀ b b', key (tgt b) = key (tgt b') → b = b' := fun b b' e => by
      rcases lt_trichotomy (σ b) (σ b') with h | h | h
      exacts [absurd e (hmonoT _ _ h).ne, σ.injective h, absurd e (hmonoT _ _ h).ne']
    have hinner : ∀ x, x ∉ Set.range src → x ∉ Set.range tgt →
        key x = toLex (m + 1, toLex (0, x.val)) := fun x h₁ h₂ => by
      have h₁' : ¬∃ a, src a = x := h₁
      have h₂' : ¬∃ b, tgt b = x := h₂
      simp only [key, dif_neg h₁', dif_neg h₂']
    intro x y e
    by_cases hxS : x ∈ Set.range src <;> by_cases hyS : y ∈ Set.range src
    · obtain ⟨a, rfl⟩ := hxS
      obtain ⟨a', rfl⟩ := hyS
      rw [hSS a a' e]
    all_goals by_cases hxT : x ∈ Set.range tgt <;> by_cases hyT : y ∈ Set.range tgt
    all_goals try
      (obtain ⟨b, rfl⟩ := hxT
       obtain ⟨b', rfl⟩ := hyT
       rw [hTT b b' e])
    all_goals try
      (rw [hinner x hxS hxT, hinner y hyS hyT] at e
       exact Fin.ext (by simpa using e))
    all_goals exfalso
    all_goals first
      | (obtain ⟨a, rfl⟩ := hxS
         obtain ⟨b, rfl⟩ := hyT
         have hb : tgt b ∉ Z := fun h => hyS (Finset.mem_filter.1 h).2.1
         have ha : src a ∉ Z := fun h => hxT (Finset.mem_filter.1 h).2.2
         rw [hS, hT, if_neg hb, if_neg ha] at e
         simp at e)
      | (obtain ⟨b, rfl⟩ := hxT
         obtain ⟨a, rfl⟩ := hyS
         have hb : tgt b ∉ Z := fun h => hxS (Finset.mem_filter.1 h).2.1
         have ha : src a ∉ Z := fun h => hyT (Finset.mem_filter.1 h).2.2
         rw [hS, hT, if_neg hb, if_neg ha] at e
         simp at e)
      | (obtain ⟨a, rfl⟩ := hxS
         rw [hinner y hyS hyT, hS] at e
         split_ifs at e <;> simp [kS, hbound] at e)
      | (obtain ⟨a, rfl⟩ := hyS
         rw [hinner x hxS hxT, hS] at e
         split_ifs at e <;> simp [kS, (hbound _).symm] at e)
      | (obtain ⟨b, rfl⟩ := hxT
         rw [hinner y hyS hyT, hT] at e
         split_ifs at e <;> simp [kT, hbound] at e)
      | (obtain ⟨b, rfl⟩ := hyT
         rw [hinner x hxS hxT, hT] at e
         split_ifs at e <;> simp [kT, (hbound _).symm] at e)
  obtain ⟨f, hf⟩ := DefectTQFT.exists_perm_strictMono key hinj
  refine ⟨f, fun a a' h => hf _ _ (hmonoS a a' h), fun i j h => hf _ _ (hmonoT _ _ ?_)⟩
  rw [σ.apply_symm_apply, σ.apply_symm_apply]
  exact h

end ShortProofs.TuraevViroExtended
