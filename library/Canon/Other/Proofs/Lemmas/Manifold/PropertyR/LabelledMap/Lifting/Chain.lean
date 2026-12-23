import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Shift

/-!
# The descent of a failing type

A failing type which switches is derived, onto the labels where it rises or onto those where it
falls, until its switches of each direction have one parity. The chosen class of one direction of
the last type is kept all the way: for any labels whose edges out end in it there is a failing type
on more labels which follows the last type off them. All these types keep the periods common to
the parity and the first type.

## Main results

* `Canon.LabelledGraph.Follows.derive`: following is passed on to the derived types.
* `Canon.LabelledGraph.Fails.exists_pure`: the descent.
-/

open Finset Function

namespace Canon

namespace LabelledGraph

variable {V : Type*} {m : ℕ} [NeZero m] {Γ : LabelledGraph V m} {τ σ : ZMod m → Bool}
  {P M : Finset (ZMod m)} {i j : ZMod m} {s : ℤˣ} {a : Bool}

/-- Among all switches, the neighbour of a switch switches the other way. -/
theorem eq_not_of_neighbour (hP : switchSet τ ⊆ P) (hne : P.Nonempty) (hi : Switches τ i)
    (hj : Switches τ (neighbour P s i)) : τ (neighbour P s i) = !τ i := by
  have h := side_eq_side_neighbour hP hne s i
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [eq_not_of_switches hj] at h
    simp [h]
  · simp [eq_not_of_switches hi] at h
    cases hv : τ i <;> simpa [hv] using h

/-- Next to an up switch of a followed type, the down switches are those of the type followed. -/
theorem Follows.neighbour_eq (hf : Follows τ σ M) (hi : i ∈ upSet τ) (hiσ : i ∈ upSet σ)
    (hj : neighbour (M ∪ switchSet σ) s i ∉ M) :
    neighbour (switchSet τ) s i = neighbour (M ∪ switchSet σ) s i := by
  have hmem : ∀ k, k ∈ M ∪ switchSet σ ↔ k ∈ M ∨ Switches σ k := by simp
  have hτne : (switchSet τ).Nonempty := ⟨i, mem_switchSet.2 (mem_upSet.1 hi).1⟩
  have hσne : (M ∪ switchSet σ).Nonempty :=
    ⟨i, mem_union_right _ (mem_switchSet.2 (mem_upSet.1 hiσ).1)⟩
  obtain ⟨n, hn, hnP, hlt⟩ := exists_firstPoint_eq hσne s (i + ((s : ℤ) : ZMod m))
  set nb := neighbour (M ∪ switchSet σ) s i with hnb
  have hnb' : nb = i + ((s : ℤ) : ZMod m) + n * ((s : ℤ) : ZMod m) := hn
  have hsw : Switches σ nb := ((hmem nb).1 (neighbour_mem hσne s i)).resolve_left hj
  have hdσ : nb ∈ downSet σ := mem_downSet.2 ⟨hsw, by
    rw [eq_not_of_neighbour subset_union_right hσne (mem_upSet.1 hiσ).1 hsw,
      (mem_upSet.1 hiσ).2]
    rfl⟩
  have hdτ := hf.mem_downSet_of_mem nb hj hdσ
  -- before it the type followed has at most down switches, so none
  have hprior : ∀ k < n, i + ((s : ℤ) : ZMod m) + k * ((s : ℤ) : ZMod m) ∉ upSet τ := by
    intro k hk hup
    have hk' := hlt k hk
    rw [hmem, not_or] at hk'
    exact hk'.2 (mem_upSet.1 (hf.mem_upSet_of_mem _ hk'.1 hup)).1
  obtain ⟨p, hp, hpP, hplt⟩ := exists_firstPoint_eq hτne s (i + ((s : ℤ) : ZMod m))
  have hpn : p ≤ n := by
    by_contra hnp
    exact hplt n (by omega) (mem_switchSet.2 (hnb' ▸ (mem_downSet.1 hdτ).1))
  rcases hpn.eq_or_lt with rfl | hpn
  · exact hp.trans hnb'.symm
  exfalso
  set j := i + ((s : ℤ) : ZMod m) + p * ((s : ℤ) : ZMod m) with hj'
  have hjd : j ∈ downSet τ := mem_downSet.2 ⟨mem_switchSet.1 hpP,
    Bool.eq_false_iff.2 fun h => hprior p hpn (mem_upSet.2 ⟨mem_switchSet.1 hpP, h⟩)⟩
  obtain ⟨l, hl, hlP, hllt⟩ := exists_firstPoint_eq hτne s (j + ((s : ℤ) : ZMod m))
  have hshift : ∀ l : ℕ, j + ((s : ℤ) : ZMod m) + l * ((s : ℤ) : ZMod m) =
      i + ((s : ℤ) : ZMod m) + (p + 1 + l : ℕ) * ((s : ℤ) : ZMod m) := fun l => by
    rw [hj']; push_cast; ring
  have hln : p + 1 + l ≤ n := by
    by_contra hnp
    refine hllt (n - (p + 1)) (by omega) (mem_switchSet.2 ?_)
    rw [hshift, show p + 1 + (n - (p + 1)) = n by omega, ← hnb']
    exact (mem_downSet.1 hdτ).1
  have hlt' : τ (j + ((s : ℤ) : ZMod m) + l * ((s : ℤ) : ZMod m)) = true := by
    have := eq_not_of_neighbour (s := s) (i := j) (subset_refl _) hτne (mem_downSet.1 hjd).1
      (mem_switchSet.1 (neighbour_mem hτne s j))
    rw [(mem_downSet.1 hjd).2] at this
    rw [← hl]
    exact this
  rcases hln.eq_or_lt with hln | hln
  · rw [hshift, hln, ← hnb', (mem_downSet.1 hdτ).2] at hlt'
    exact Bool.false_ne_true hlt'
  · refine hprior _ hln (mem_upSet.2 ?_)
    rw [← hshift]
    exact ⟨mem_switchSet.1 hlP, hlt'⟩

/-- Following passes to the derived types. -/
theorem Follows.derive (hf : Follows τ σ M) (hM : M.Nonempty) (hne : (upSet τ).Nonempty) :
    Follows (Γ.derive τ (upSet τ) a) (Γ.derive σ (upSet σ ∪ M) a) M := by
  set τ' := Γ.derive τ (upSet τ) a
  set σ' := Γ.derive σ (upSet σ ∪ M) a
  have hPσ : upSet σ ∪ M ∪ switchSet σ = M ∪ switchSet σ := by
    ext k
    simp only [mem_union, mem_upSet, mem_switchSet]
    tauto
  have hPτ : upSet τ ∪ switchSet τ = switchSet τ :=
    union_eq_right.2 fun k hk => mem_switchSet.2 (mem_upSet.1 hk).1
  have hτS : ∀ k, Switches τ' k → k ∈ upSet τ := fun k =>
    mem_of_switches_derive hne (subset_refl _)
  have hσS : ∀ k, Switches σ' k → k ∈ upSet σ ∪ M := fun k =>
    mem_of_switches_derive (hM.mono subset_union_right) subset_union_left
  have hside : ∀ k ∈ upSet σ, ∀ t : ℤˣ, σ (side t k) = decide (t = 1) := fun k hk t => by
    rw [side_eq_of_switches (mem_upSet.1 hk).1, (mem_upSet.1 hk).2]
    rcases Int.units_eq_one_or t with rfl | rfl <;> decide
  have hplain : ∀ k ∈ upSet σ, ∀ t, neighbour (M ∪ switchSet σ) t k ∈ M →
      σ' (side t k) = decide (t = 1) := fun k hk t ht => by
    show Γ.derive σ _ a _ = _
    rw [derive_side (hside k hk t), hPσ, if_pos (mem_union_right _ ht), hside k hk t]
  have heq : ∀ k ∉ M, k ∈ upSet τ → ∀ t, neighbour (M ∪ switchSet σ) t k ∉ M →
      σ' (side t k) = τ' (side t k) := fun k hkM hk t ht => by
    have hkσ := hf.mem_upSet_of_mem k hkM hk
    have hτside : τ (side t k) = decide (t = 1) := by
      rw [side_eq_of_switches (mem_upSet.1 hk).1, (mem_upSet.1 hk).2]
      rcases Int.units_eq_one_or t with rfl | rfl <;> decide
    have hswne : ∀ {ρ : ZMod m → Bool}, k ∈ upSet ρ → (switchSet ρ).Nonempty := fun h =>
      ⟨k, mem_switchSet.2 (mem_upSet.1 h).1⟩
    have hdown : ∀ {ρ : ZMod m → Bool} {Q : Finset (ZMod m)}, switchSet ρ ⊆ Q → k ∈ upSet ρ →
        neighbour Q t k ∉ upSet ρ := fun hQ hkρ hmem => by
      have := eq_not_of_neighbour hQ ((hswne hkρ).mono hQ) (mem_upSet.1 hkρ).1
        (mem_upSet.1 hmem).1
      rw [(mem_upSet.1 hmem).2, (mem_upSet.1 hkρ).2] at this
      exact Bool.noConfusion this
    show Γ.derive σ _ a _ = Γ.derive τ _ a _
    rw [derive_side (hside k hkσ t), derive_side hτside, hPσ, hPτ,
      if_neg (fun h => (mem_union.1 h).elim (hdown subset_union_right hkσ) ht),
      if_neg (hdown (subset_refl _) hk), hf.neighbour_eq hk hkσ ht]
  have hup : ∀ k ∉ M, Switches σ' k → k ∈ upSet σ := fun k hkM hk =>
    (mem_union.1 (hσS k hk)).resolve_right hkM
  refine ⟨fun k hkM hk => ?_, fun k hkM hk => ?_, fun k hkM hk hnk => ?_⟩
  · obtain ⟨hks, hkt⟩ := mem_upSet.1 hk
    have hkτ := hτS k hks
    have hkσ := hf.mem_upSet_of_mem k hkM hkτ
    have hv : ∀ t : ℤˣ, σ' (side t k) = decide (t = 1) := fun t => by
      by_cases ht : neighbour (M ∪ switchSet σ) t k ∈ M
      · exact hplain k hkσ t ht
      · rw [heq k hkM hkτ t ht, side_eq_of_switches hks, hkt]
        rcases Int.units_eq_one_or t with rfl | rfl <;> decide
    have h1 := hv 1
    have h2 := hv (-1)
    simp only [side_one, decide_true] at h1
    simp [side_neg_one] at h2
    exact mem_upSet.2 ⟨by simp [Switches, h1, h2], h1⟩
  · obtain ⟨hks, hkv⟩ := mem_downSet.1 hk
    have hkσ := hup k hkM hks
    have hnot : ∀ t : ℤˣ, neighbour (M ∪ switchSet σ) t k ∉ M := fun t ht => by
      have := hplain k hkσ t ht
      rw [side_eq_of_switches hks, hkv] at this
      rcases Int.units_eq_one_or t with rfl | rfl <;> simp at this
    have hkτ : k ∈ upSet τ := by
      by_contra hn
      obtain ⟨t, ht⟩ := hf.extremal k hkM hkσ hn
      exact hnot t ht
    have h1 := heq k hkM hkτ 1 (hnot 1)
    have h2 := heq k hkM hkτ (-1) (hnot (-1))
    simp only [side_one, side_neg_one, eq_not_of_switches hks, hkv] at h1 h2
    exact mem_downSet.2 ⟨by simp [Switches, ← h1, ← h2], h1.symm⟩
  · obtain ⟨hks, hkv⟩ := mem_upSet.1 hk
    have hkσ := hup k hkM hks
    obtain ⟨t, ht⟩ : ∃ t, neighbour (M ∪ switchSet σ) t k ∈ M := by
      by_contra! hnot
      have hkτ : k ∈ upSet τ := by
        by_contra hn
        obtain ⟨t, ht⟩ := hf.extremal k hkM hkσ hn
        exact hnot t ht
      have h1 := heq k hkM hkτ 1 (hnot 1)
      have h2 := heq k hkM hkτ (-1) (hnot (-1))
      simp only [side_one, side_neg_one, eq_not_of_switches hks, hkv] at h1 h2
      exact hnk (mem_upSet.2 ⟨by simp [Switches, ← h1, ← h2], h1.symm⟩)
    have hsub : M ∪ switchSet σ' ⊆ M ∪ switchSet σ := fun l hl =>
      (mem_union.1 hl).elim (mem_union_left _) fun h => (mem_union.1 (hσS l
        (mem_switchSet.1 h))).elim (fun h => mem_union_right _ (mem_switchSet.2
          (mem_upSet.1 h).1)) (mem_union_left _)
    refine ⟨t, ?_⟩
    rw [neighbour, firstPoint_eq_of_subset (hM.mono subset_union_left) hsub
      (mem_union_left _ ht)]
    exact ht

omit [NeZero m] in
/-- Negating a type exchanges the directions of its switches. -/
theorem upSet_not [NeZero m] : upSet (fun i => !τ i) = downSet τ := by
  ext i
  simp [Switches]

/-- A type which switches rises somewhere. -/
theorem upSet_nonempty (h : (switchSet τ).Nonempty) : (upSet τ).Nonempty := by
  obtain ⟨i, hi⟩ := h
  have hj : Switches τ (neighbour (switchSet τ) 1 i) :=
    mem_switchSet.1 (neighbour_mem ⟨i, hi⟩ 1 i)
  cases hv : τ i
  · exact ⟨_, mem_upSet.2 ⟨hj, by
      rw [eq_not_of_neighbour (subset_refl _) ⟨i, hi⟩ (mem_switchSet.1 hi) hj, hv]; rfl⟩⟩
  · exact ⟨i, mem_upSet.2 ⟨mem_switchSet.1 hi, hv⟩⟩

variable [Fintype V] {G : Type*} [Fintype G]

/-- What the descent from a type `τ` gives. -/
private def Descends (Γ : LabelledGraph V m) (G : Type*) [Fintype G]
    (Q : Finset (ZMod m) → Prop) (τ : ZMod m → Bool) : Prop :=
  ∃ (b : Bool) (τ₁ : ZMod m → Bool) (p q : Bool), (upSet τ₁).Nonempty ∧
    upSet τ₁ ⊆ upSet (fun i => b == τ i) ∧ (∀ i ∈ upSet τ₁, Γ.parity i = p) ∧
    (∀ i ∈ downSet τ₁, Γ.parity i = q) ∧ Q (upSet τ₁) ∧
    (∀ c, Periodic Γ.parity c → Periodic τ c → Periodic τ₁ c) ∧
    ∀ M : Finset (ZMod m), M.Nonempty →
      (∀ d : GraphDart V m, d.2 ∈ M → (Γ.edge d).2 ∈ M ∨ (Γ.edge d).2 ∈ upSet τ₁) →
      ∀ σ S, Γ.Fails G σ S → M ⊆ S → Follows (fun i => b == τ i) σ M →
        ∃ σ₁ S₁, Γ.Fails G σ₁ S₁ ∧ M ⊆ S₁ ∧ Follows τ₁ σ₁ M ∧
          ∀ c, Periodic Γ.parity c → Periodic τ c → Periodic σ c →
            (∀ i, i + c ∈ M ↔ i ∈ M) → Periodic σ₁ c

/-- A descent from the negative of a type is one from the type. -/
private theorem Descends.of_not {Q : Finset (ZMod m) → Prop}
    (h : Descends Γ G Q fun i => !τ i) : Descends Γ G Q τ := by
  obtain ⟨b, τ₁, p, q, h1, h2, hp, hq, hQ, hper, hrest⟩ := h
  have hb : (fun i => (!b) == τ i) = fun i => b == (fun j => !τ j) i := by
    funext i
    cases b <;> simp
  refine ⟨!b, τ₁, p, q, h1, by rwa [hb], hp, hq, hQ,
    fun c hpar hτ => hper c hpar (hτ.comp (!·)), fun M hM hexit σ S hσ hMS hf => ?_⟩
  obtain ⟨σ₁, S₁, hσ₁, hMS₁, hf₁, hper₁⟩ := hrest M hM hexit σ S hσ hMS (hb ▸ hf)
  exact ⟨σ₁, S₁, hσ₁, hMS₁, hf₁, fun c hpar hτ => hper₁ c hpar (hτ.comp (!·))⟩

open scoped Classical in
/-- A type with down switches of both parities descends onto its up switches. -/
private theorem descends_of_mixed {Q : Finset (ZMod m) → Prop} {L : Finset (ZMod m)}
    (h : Γ.Fails G τ L) (hup : (upSet τ).Nonempty)
    (hmix : ¬ ∃ q, ∀ i ∈ downSet τ, Γ.parity i = q)
    (ih : ∀ L' : Finset (ZMod m), L'.card < L.card → ∀ τ', Γ.Fails G τ' L' →
      (switchSet τ').Nonempty → Descends Γ G Q τ') : Descends Γ G Q τ := by
  push Not at hmix
  obtain ⟨d₁, hd₁, hp₁⟩ := hmix true
  obtain ⟨d₂, hd₂, hp₂⟩ := hmix false
  have hne : (switchSet τ).Nonempty := ⟨d₁, mem_switchSet.2 (mem_downSet.1 hd₁).1⟩
  have hUL : upSet τ ⊆ L := fun i hi => h.switches_mem i (mem_upSet.1 hi).1
  have hdU : ∀ d ∈ downSet τ, d ∉ upSet τ := fun d hd hm =>
    Bool.false_ne_true ((mem_downSet.1 hd).2.symm.trans (mem_upSet.1 hm).2)
  have hf' : Γ.Fails G (Γ.derive τ (upSet τ) true) (upSet τ) :=
    h.derive hUL hup (subset_refl _) fun _ hd => .inr hd
  have hsw : (switchSet (Γ.derive τ (upSet τ) true)).Nonempty := by
    refine nonempty_iff_ne_empty.2 fun he => ?_
    have := eq_of_forall_not_switches (τ := Γ.derive τ (upSet τ) true)
      (fun i hi => by simpa [he] using mem_switchSet.2 hi) d₁ d₂
    rw [(derive_of_mem_downSet hd₁ (hdU d₁ hd₁)).1,
      (derive_of_mem_downSet hd₂ (hdU d₂ hd₂)).1] at this
    revert this hp₁ hp₂
    cases Γ.parity d₁ <;> cases Γ.parity d₂ <;> simp
  have hlt : (upSet τ).card < L.card := card_lt_card ((ssubset_iff_of_subset hUL).2
    ⟨d₁, h.switches_mem d₁ (mem_downSet.1 hd₁).1, hdU d₁ hd₁⟩)
  obtain ⟨b, τ₁, p, q, h1, h2, hp, hq, hQ, hper, hrest⟩ := ih _ hlt _ hf' hsw
  have hb : (fun i => b == Γ.derive τ (upSet τ) true i) = Γ.derive τ (upSet τ) b := by
    funext i
    cases b
    · rw [show false = !true from rfl, derive_not hne]
      cases Γ.derive τ (upSet τ) true i <;> rfl
    · simp
  rw [hb] at h2 hrest
  have htrue : (fun i => true == τ i) = τ := by funext i; simp
  have hsub : upSet τ₁ ⊆ upSet τ := fun i hi =>
    mem_of_switches_derive hup (subset_refl _) (mem_upSet.1 (h2 hi)).1
  have hperD : ∀ c, Periodic Γ.parity c → Periodic τ c →
      Periodic (Γ.derive τ (upSet τ) true) c := fun c hpar hc =>
    periodic_derive hpar hc (add_mem_upSet hc) true
  refine ⟨true, τ₁, p, q, h1, by rw [htrue]; exact hsub, hp, hq, hQ,
    fun c hpar hc => hper c hpar (hperD c hpar hc), fun M hM hexit σ S hσ hMS hf => ?_⟩
  rw [htrue] at hf
  have hfail : Γ.Fails G (Γ.derive σ (upSet σ ∪ M) b) (upSet σ ∪ M) :=
    hσ.derive (union_subset (fun i hi => hσ.switches_mem i (mem_upSet.1 hi).1) hMS)
      (hM.mono subset_union_right) subset_union_left fun d hd => by
      refine (mem_union.1 hd).elim Or.inr fun hdM => Or.inl ?_
      by_cases he : (Γ.edge d).2 ∈ M
      · exact mem_union_right _ he
      · exact mem_union_left _ (hf.mem_upSet_of_mem _ he
          (hsub ((hexit d hdM).resolve_left he)))
  obtain ⟨σ₁, S₁, h₁, h₂, h₃, h₄⟩ :=
    hrest M hM hexit _ _ hfail subset_union_right (hf.derive hM hup)
  refine ⟨σ₁, S₁, h₁, h₂, h₃, fun c hpar hc hσc hMc => h₄ c hpar (hperD c hpar hc)
    (periodic_derive hpar hσc (fun i => ?_) b) hMc⟩
  rw [mem_union, mem_union, add_mem_upSet hσc, hMc]

/-- **The descent.** If a type which switches fails, then there is a type whose up switches and
whose down switches each have one parity, the up switches having a property which one of the two
classes of any failing type has, such that for any labels whose edges out end at its up switches
some failing type on more labels follows it off them. -/
theorem Fails.exists_pure {Q : Finset (ZMod m) → Prop}
    (hQ : ∀ σ S, Γ.Fails G σ S → (switchSet σ).Nonempty → Q (upSet σ) ∨ Q (downSet σ))
    {L : Finset (ZMod m)} (h : Γ.Fails G τ L) (hτ : (switchSet τ).Nonempty) :
    ∃ (τ₁ : ZMod m → Bool) (p q : Bool), (upSet τ₁).Nonempty ∧ upSet τ₁ ⊆ L ∧
      (∀ i ∈ upSet τ₁, Γ.parity i = p) ∧ (∀ i ∈ downSet τ₁, Γ.parity i = q) ∧ Q (upSet τ₁) ∧
      (∀ c, Periodic Γ.parity c → Periodic τ c → Periodic τ₁ c) ∧
      ∀ M ⊆ L, M.Nonempty →
        (∀ d : GraphDart V m, d.2 ∈ M → (Γ.edge d).2 ∈ M ∨ (Γ.edge d).2 ∈ upSet τ₁) →
        ∃ σ S, Γ.Fails G σ S ∧ M ⊆ S ∧ Follows τ₁ σ M ∧ ∀ c, Periodic Γ.parity c →
          Periodic τ c → (∀ i, i + c ∈ M ↔ i ∈ M) → Periodic σ c := by
  classical
  have main : ∀ (k : ℕ) (L : Finset (ZMod m)), L.card = k → ∀ τ, Γ.Fails G τ L →
      (switchSet τ).Nonempty → Descends Γ G Q τ := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro L hL τ h hτ
    have hτ' : (switchSet fun i => !τ i).Nonempty := by
      simpa [switchSet, switches_not_iff] using hτ
    by_cases hD : ∃ q, ∀ i ∈ downSet τ, Γ.parity i = q
    swap
    · exact descends_of_mixed h (upSet_nonempty hτ) hD fun L' hlt τ' =>
        ih _ (hL ▸ hlt) L' rfl τ'
    by_cases hU : ∃ p, ∀ i ∈ upSet τ, Γ.parity i = p
    swap
    · refine Descends.of_not (descends_of_mixed h.not (upSet_nonempty hτ') ?_ fun L' hlt τ' =>
        ih _ (hL ▸ hlt) L' rfl τ')
      simpa [← upSet_not] using hU
    obtain ⟨p, hp⟩ := hU
    obtain ⟨q, hq⟩ := hD
    have htrue : (fun i => true == τ i) = τ := by funext i; simp
    have hfalse : (fun i => false == τ i) = fun i => !τ i := by funext i; simp
    rcases hQ τ L h hτ with hQ' | hQ'
    · exact ⟨true, τ, p, q, upSet_nonempty hτ, by rw [htrue], hp, hq, hQ', fun _ _ hc => hc,
        fun M _ _ σ S hσ hMS hf => ⟨σ, S, hσ, hMS, htrue ▸ hf, fun _ _ _ hc _ => hc⟩⟩
    · exact ⟨false, fun i => !τ i, q, p, upSet_nonempty hτ', by rw [hfalse],
        by rwa [upSet_not], by simpa [← upSet_not] using hp, by rwa [upSet_not],
        fun _ _ hc => hc.comp (!·),
        fun M _ _ σ S hσ hMS hf => ⟨σ, S, hσ, hMS, hfalse ▸ hf, fun _ _ _ hc _ => hc⟩⟩
  obtain ⟨b, τ₁, p, q, h1, h2, hp, hq, hQ', hper, hrest⟩ := main _ L rfl τ h hτ
  have hb : Γ.Fails G (fun i => b == τ i) L := by
    cases b
    · convert h.not using 1
      simp
    · simpa using h
  refine ⟨τ₁, p, q, h1, fun i hi => hb.switches_mem i (mem_upSet.1 (h2 hi)).1, hp, hq, hQ', hper,
    fun M hML hM hexit => ?_⟩
  obtain ⟨σ, S, hσ, hMS, hf, hσp⟩ := hrest M hM hexit _ L hb hML (Follows.refl _ M)
  exact ⟨σ, S, hσ, hMS, hf, fun c hpar hc hMc => hσp c hpar hc (hc.comp (b == ·)) hMc⟩

end LabelledGraph

end Canon
