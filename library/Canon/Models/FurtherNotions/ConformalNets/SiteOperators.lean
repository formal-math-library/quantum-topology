/-
Operators on a part of the sites of a configuration space.
-/
import Canon.Lemmas.ConformalNet.PairNet

/-!
# Operators on a part of the sites

The finite subsets of a set of sites are configurations, and an operator on their `ℓ²` acts on a
part of the sites alone when it neither changes the others nor depends on them. Operators on
disjoint parts commute. An operator on the configurations of an interval acts on pairs of
configurations from the left and, transposed, from the right.

## Main definitions

* `FurtherNotions.SiteNet.IsOn`: operators that act on a part of the sites alone.
* `FurtherNotions.SiteNet.splitLeft`, `FurtherNotions.SiteNet.splitRight`: a pair of configurations is one
  on a part of the sites of its first, or second, member and one on the rest.
-/

open GroupVonNeumann VonNeumannAlgebra VonNeumannAlgebra.EllTwo ConformalNet.PairNet

noncomputable section

namespace FurtherNotions.SiteNet

open scoped Classical

/-! ### Operators on a part of the sites -/

section IsOn

variable {U Y P Q : Type} (m : Y ≃ Finset U)

/-- Two configurations contain the same sites of a set. -/
def AgreeOn (V : Set U) (s t : Y) : Prop := ∀ p ∈ V, (p ∈ m s ↔ p ∈ m t)

/-- The operator changes the sites of `V` only and does not depend on the others. -/
structure IsOn (V : Set U) (z : GroupL2 Y →L[ℂ] GroupL2 Y) : Prop where
  /-- The other sites stay. -/
  agree : ∀ s t, entry z s t ≠ 0 → AgreeOn m Vᶜ s t
  /-- They do not matter. -/
  eq : ∀ s t s' t', AgreeOn m Vᶜ s t → AgreeOn m Vᶜ s' t' → AgreeOn m V s s' →
    AgreeOn m V t t' → entry z s t = entry z s' t'

variable {m} {V W : Set U} {z w : GroupL2 Y →L[ℂ] GroupL2 Y}

theorem exists_glue (m : Y ≃ Finset U) (V : Set U) (s t : Y) :
    ∃ q, AgreeOn m V q s ∧ AgreeOn m Vᶜ q t := by
  refine ⟨m.symm ((m s).filter (· ∈ V) ∪ (m t).filter (· ∉ V)), fun p hp => ?_, fun p hp => ?_⟩
  · simp [hp]
  · simp [show p ∉ V from hp]

theorem IsOn.mono (hz : IsOn m V z) (h : V ⊆ W) : IsOn m W z where
  agree s t hst p hp := hz.agree s t hst p fun hV => hp (h hV)
  eq s t s' t' h1 h2 h3 h4 := by
    by_cases hst : AgreeOn m Vᶜ s t
    · refine hz.eq s t s' t' hst (fun p hp => ?_) (fun p hp => h3 p (h hp)) fun p hp => h4 p (h hp)
      by_cases hW : p ∈ W
      · exact (h3 p hW).symm.trans ((hst p hp).trans (h4 p hW))
      · exact h2 p hW
    · rw [not_ne_iff.1 (mt (hz.agree s t) hst), not_ne_iff.1 (mt (hz.agree s' t') fun h' =>
        hst fun p hp => ?_)]
      by_cases hW : p ∈ W
      · exact (h3 p hW).trans ((h' p hp).trans (h4 p hW).symm)
      · exact h1 p hW

theorem IsOn.star (hz : IsOn m V z) : IsOn m V (star z) where
  agree s t hst p hp := (hz.agree t s (fun h => hst (by rw [entry_star, h, map_zero])) p hp).symm
  eq s t s' t' h1 h2 h3 h4 := by
    rw [entry_star, entry_star, hz.eq t s t' s' (fun p hp => (h1 p hp).symm)
      (fun p hp => (h2 p hp).symm) h4 h3]

theorem IsOn.inter (hz : IsOn m V z) (hz' : IsOn m W z) : IsOn m (V ∩ W) z where
  agree s t hst p hp := by
    by_cases hV : p ∈ V
    · exact hz'.agree s t hst p fun hW => hp ⟨hV, hW⟩
    · exact hz.agree s t hst p hV
  eq s t s' t' h1 h2 h3 h4 := by
    obtain ⟨a, ha, ha'⟩ := exists_glue m V s s'
    obtain ⟨b, hb, hb'⟩ := exists_glue m V t t'
    refine (hz.eq s t a b (fun p hp => h1 p fun h => hp h.1) (fun p hp => ?_)
      (fun p hp => (ha p hp).symm) fun p hp => (hb p hp).symm).trans
      (hz'.eq a b s' t' (fun p hp => ?_) (fun p hp => h2 p fun h => hp h.2) (fun p hp => ?_)
        fun p hp => ?_)
    · exact (ha' p hp).trans ((h2 p fun h => hp h.1).trans (hb' p hp).symm)
    · by_cases hV : p ∈ V
      · exact (ha p hV).trans ((h1 p fun h => hp h.2).trans (hb p hV).symm)
      · exact (ha' p hV).trans ((h2 p fun h => hp h.2).trans (hb' p hV).symm)
    · by_cases hV : p ∈ V
      · exact (ha p hV).trans (h3 p ⟨hV, hp⟩)
      · exact ha' p hV
    · by_cases hV : p ∈ V
      · exact (hb p hV).trans (h4 p ⟨hV, hp⟩)
      · exact hb' p hV

/-- A coefficient of a product of operators on disjoint sets of sites. -/
theorem IsOn.entry_mul (hz : IsOn m V z) (hw : IsOn m W w) (h : Disjoint V W) {s t q : Y}
    (hq : AgreeOn m V q t) (hq' : AgreeOn m Vᶜ q s) :
    entry (z * w) s t = entry z s q * entry w q t := by
  refine (hasSum_entry_mul z w s t).unique (hasSum_single q fun r hr => ?_)
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  refine hr (m.injective (Finset.ext fun p => ?_))
  by_cases hV : p ∈ V
  · exact (hw.agree r t h2 p (Set.disjoint_left.1 h hV)).trans (hq p hV).symm
  · exact (hz.agree s r h1 p hV).symm.trans (hq' p hV).symm

/-- Operators on disjoint sets of sites commute. -/
theorem IsOn.mul_comm (hz : IsOn m V z) (hw : IsOn m W w) (h : Disjoint V W) : z * w = w * z := by
  refine ext_entry fun s t => ?_
  obtain ⟨q, hq, hq'⟩ := exists_glue m V t s
  obtain ⟨r, hr, hr'⟩ := exists_glue m W t s
  rw [hz.entry_mul hw h hq hq', hw.entry_mul hz h.symm hr hr', _root_.mul_comm (entry w s r)]
  by_cases hst : AgreeOn m (V ∪ W)ᶜ s t
  · have h1 : entry z s q = entry z r t := by
      refine hz.eq s q r t (fun p hp => (hq' p hp).symm) (fun p hp => ?_) (fun p hp => ?_) hq
      · by_cases hW : p ∈ W
        · exact hr p hW
        · exact (hr' p hW).trans (hst p fun h => h.elim hp hW)
      · exact (hr' p (Set.disjoint_left.1 h hp)).symm
    have h2 : entry w q t = entry w s r := by
      refine hw.eq q t s r (fun p hp => ?_) (fun p hp => (hr' p hp).symm) (fun p hp => ?_)
        fun p hp => (hr p hp).symm
      · by_cases hV : p ∈ V
        · exact hq p hV
        · exact (hq' p hV).trans (hst p fun h => h.elim hV hp)
      · exact hq' p (Set.disjoint_right.1 h hp)
    rw [h1, h2]
  · have h1 : entry z s q * entry w q t = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      exact hst fun p hp => (hz.agree s q h1 p fun h => hp (.inl h)).trans
        (hw.agree q t h2 p fun h => hp (.inr h))
    have h2 : entry z r t * entry w s r = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      exact hst fun p hp => (hw.agree s r h2 p fun h => hp (.inr h)).trans
        (hz.agree r t h1 p fun h => hp (.inl h))
    rw [h1, h2]

/-- An operator that changes no site and depends on none is a scalar. -/
theorem IsOn.exists_eq_smul_one (hz : IsOn m ∅ z) : ∃ c : ℂ, z = c • 1 := by
  refine ⟨entry z (m.symm ∅) (m.symm ∅), ext_entry fun s t => ?_⟩
  rw [entry_smul, entry_one]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl, mul_one]
    exact hz.eq _ _ _ _ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (by simp [AgreeOn])
      (by simp [AgreeOn])
  · rw [if_neg hst, mul_zero]
    by_contra hne
    exact hst (m.injective (Finset.ext fun p => hz.agree s t hne p (by simp)))

/-- The operators on one factor are those on its sites. -/
theorem isOn_amp (e : P × Q ≃ Y) (h1 : ∀ s t, AgreeOn m V s t → (e.symm s).1 = (e.symm t).1)
    (h2 : ∀ s t, (e.symm s).2 = (e.symm t).2 ↔ AgreeOn m Vᶜ s t)
    (x : GroupL2 P →L[ℂ] GroupL2 P) : IsOn m V (amp e x) where
  agree s t hst := by
    rw [entry_amp] at hst
    exact (h2 s t).1 (by_contra fun h => hst (if_neg h))
  eq s t s' t' hst hst' hs ht := by
    rw [entry_amp, entry_amp, if_pos ((h2 s t).2 hst), if_pos ((h2 s' t').2 hst'), h1 s s' hs,
      h1 t t' ht]

/-- What commutes with the operators on one factor acts on the other sites. -/
theorem isOn_of_commute [Nonempty P] (e : P × Q ≃ Y)
    (h1 : ∀ s t, (e.symm s).1 = (e.symm t).1 ↔ AgreeOn m V s t)
    (h2 : ∀ s t, AgreeOn m Vᶜ s t → (e.symm s).2 = (e.symm t).2)
    (hz : ∀ x, amp e x * z = z * amp e x) : IsOn m Vᶜ z := by
  obtain ⟨y, rfl⟩ := exists_amp_swap_eq e z hz
  refine isOn_amp _ h2 (fun s t => ?_) y
  rw [compl_compl]
  exact h1 s t

end IsOn

/-! ### The two actions of an interval -/

section Actions

variable {S T : Type}

/-- Pairs of configurations are configurations of the doubled set of sites. -/
def doubled (T : Type) : Finset T × Finset T ≃ Finset (T ⊕ T) := Finset.sumEquiv.symm.toEquiv

/-- The sites of both copies that lie over a set. -/
def over (V : Set T) : Set (T ⊕ T) := {p | p.elim id id ∈ V}

theorem inl_mem_doubled (s : Finset T × Finset T) (a : T) : Sum.inl a ∈ doubled T s ↔ a ∈ s.1 :=
  Finset.inl_mem_disjSum

theorem inr_mem_doubled (s : Finset T × Finset T) (a : T) : Sum.inr a ∈ doubled T s ↔ a ∈ s.2 :=
  Finset.inr_mem_disjSum

/-- The first configuration is split along an injection. -/
def splitLeft (φ : S → T) (hφ : Function.Injective φ) :
    Finset S × (Finset {p : T // p ∉ Set.range φ} × Finset T) ≃ Finset T × Finset T :=
  (Equiv.prodAssoc _ _ _).symm.trans ((split φ hφ).prodCongr (Equiv.refl _))

/-- The second configuration is split along an injection. -/
def splitRight (φ : S → T) (hφ : Function.Injective φ) :
    Finset S × (Finset {p : T // p ∉ Set.range φ} × Finset T) ≃ Finset T × Finset T :=
  (splitLeft φ hφ).trans (Equiv.prodComm _ _)

theorem pull_eq_iff (φ : S → T) (hφ : Function.Injective φ) (s t : Finset T) :
    pull φ hφ s = pull φ hφ t ↔ ∀ a, φ a ∈ s ↔ φ a ∈ t := by
  simp [pull, Finset.ext_iff]

theorem splitLeft_fst (φ : S → T) (hφ : Function.Injective φ) (s t : Finset T × Finset T) :
    ((splitLeft φ hφ).symm s).1 = ((splitLeft φ hφ).symm t).1 ↔
      AgreeOn (doubled T) (Sum.inl '' Set.range φ) s t := by
  refine (pull_eq_iff φ hφ s.1 t.1).trans ⟨?_, fun h a => ?_⟩
  · rintro h _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [inl_mem_doubled, inl_mem_doubled, h]
  · simpa only [inl_mem_doubled] using h _ ⟨_, ⟨a, rfl⟩, rfl⟩

theorem splitLeft_snd (φ : S → T) (hφ : Function.Injective φ) (s t : Finset T × Finset T) :
    ((splitLeft φ hφ).symm s).2 = ((splitLeft φ hφ).symm t).2 ↔
      AgreeOn (doubled T) (Sum.inl '' Set.range φ)ᶜ s t := by
  refine Prod.ext_iff.trans (((split_symm_snd_eq_iff φ hφ s.1 t.1).and Iff.rfl).trans
    ⟨?_, fun h => ⟨fun p hp => ?_, ?_⟩⟩)
  · rintro ⟨h, h'⟩ (p | p) hp
    · rw [inl_mem_doubled, inl_mem_doubled]
      exact h p fun hp' => hp ⟨p, hp', rfl⟩
    · rw [inr_mem_doubled, inr_mem_doubled]
      exact Finset.ext_iff.1 h' p
  · simpa only [inl_mem_doubled] using h (Sum.inl p) (by simpa using hp)
  · refine Finset.ext fun p => show p ∈ s.2 ↔ p ∈ t.2 from ?_
    simpa only [inr_mem_doubled] using h (Sum.inr p) (by simp)

theorem splitRight_fst (φ : S → T) (hφ : Function.Injective φ) (s t : Finset T × Finset T) :
    ((splitRight φ hφ).symm s).1 = ((splitRight φ hφ).symm t).1 ↔
      AgreeOn (doubled T) (Sum.inr '' Set.range φ) s t := by
  refine (pull_eq_iff φ hφ s.2 t.2).trans ⟨?_, fun h a => ?_⟩
  · rintro h _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [inr_mem_doubled, inr_mem_doubled, h]
  · simpa only [inr_mem_doubled] using h _ ⟨_, ⟨a, rfl⟩, rfl⟩

theorem splitRight_snd (φ : S → T) (hφ : Function.Injective φ) (s t : Finset T × Finset T) :
    ((splitRight φ hφ).symm s).2 = ((splitRight φ hφ).symm t).2 ↔
      AgreeOn (doubled T) (Sum.inr '' Set.range φ)ᶜ s t := by
  refine Prod.ext_iff.trans (((split_symm_snd_eq_iff φ hφ s.2 t.2).and Iff.rfl).trans
    ⟨?_, fun h => ⟨fun p hp => ?_, ?_⟩⟩)
  · rintro ⟨h, h'⟩ (p | p) hp
    · rw [inl_mem_doubled, inl_mem_doubled]
      exact Finset.ext_iff.1 h' p
    · rw [inr_mem_doubled, inr_mem_doubled]
      exact h p fun hp' => hp ⟨p, hp', rfl⟩
  · simpa only [inr_mem_doubled] using h (Sum.inr p) (by simpa using hp)
  · refine Finset.ext fun p => show p ∈ s.1 ↔ p ∈ t.1 from ?_
    simpa only [inl_mem_doubled] using h (Sum.inl p) (by simp)

/-- An operator on one factor of the first configuration acts from the left. -/
theorem amp_splitLeft (φ : S → T) (hφ : Function.Injective φ)
    (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S)) :
    amp (Equiv.refl _) (amp (split φ hφ) x) = amp (splitLeft φ hφ) x := by
  refine ext_entry fun s t => ?_
  rw [entry_amp, entry_amp, entry_amp, ← ite_and]
  exact if_congr (and_comm.trans (Prod.ext_iff (x := ((splitLeft φ hφ).symm s).2)
    (y := ((splitLeft φ hφ).symm t).2)).symm) rfl rfl

/-- An operator on one factor of the second configuration acts from the right. -/
theorem amp_splitRight (φ : S → T) (hφ : Function.Injective φ)
    (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S)) :
    amp (Equiv.prodComm _ _) (transpose (conj _) (amp (split φ hφ) x)) =
      amp (splitRight φ hφ) (transpose (conj _) x) := by
  refine ext_entry fun s t => ?_
  rw [entry_amp, entry_transpose, entry_amp, entry_amp, entry_transpose, ← ite_and]
  exact if_congr ((and_comm.trans (eq_comm.and Iff.rfl)).trans
    (Prod.ext_iff (x := ((splitRight φ hφ).symm s).2)
      (y := ((splitRight φ hφ).symm t).2)).symm) rfl rfl

end Actions

end FurtherNotions.SiteNet
