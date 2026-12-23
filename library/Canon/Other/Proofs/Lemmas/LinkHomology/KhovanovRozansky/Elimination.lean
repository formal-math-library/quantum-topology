import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Koszul
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.Ideal.Span

/-!
# Eliminating the rows of a Koszul factorization

Fix a set of rows `S₀`. Row `i` has the leading entry `ℓ i`: `a i` for `i ∈ S₀` and `b i`
otherwise. If the potential is zero and the leading entries form a regular sequence generating
the ideal `J`, the cohomology of the factorization is `R ⧸ J`, read off at the basis vector of
`S₀`: a cycle is a boundary exactly if this coefficient lies in `J`, and some cycle has the
coefficient `1` modulo `J`.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (S₀ : Finset (Fin m))

/-- The leading entry of a row: `a` in `S₀`, `b` outside. -/
def leadingEntry (i : Fin m) : R := if i ∈ S₀ then a i else b i

/-- The ideal of the leading entries of some rows. -/
def leadingIdeal (P : Finset (Fin m)) : Ideal R := Ideal.span (leadingEntry a b S₀ '' P)

/-- The differential of the rows in `A` alone. -/
def partialDifferential (A : Finset (Fin m)) :
    (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R) :=
  koszulDifferential (A.piecewise a 0) (A.piecewise b 0)

variable {a b S₀}

lemma partialDifferential_apply (A : Finset (Fin m)) (f : Finset (Fin m) → R)
    (S : Finset (Fin m)) :
    partialDifferential a b A f S = ∑ i ∈ A, koszulTerm a b i f S := by
  rw [partialDifferential, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ A) (fun i hi => ?_) fun i hi =>
    ?_).symm
  · have hi' : i ∉ A := (Finset.mem_sdiff.1 hi).2
    simp [koszulTerm, hi']
  · simp [koszulTerm, hi]

lemma partialDifferential_univ :
    partialDifferential a b Finset.univ = koszulDifferential a b := by
  simp [partialDifferential]

lemma partialDifferential_insert {A : Finset (Fin m)} {i : Fin m} (hi : i ∉ A)
    (f : Finset (Fin m) → R) (S : Finset (Fin m)) :
    partialDifferential a b (insert i A) f S = partialDifferential a b A f S +
      koszulSign S i * (if i ∈ S then a i else b i) * f (symmDiff S {i}) := by
  rw [partialDifferential_apply, partialDifferential_apply, Finset.sum_insert hi, add_comm]
  rfl

lemma partialDifferential_sq (A : Finset (Fin m)) (f : Finset (Fin m) → R) :
    partialDifferential a b A (partialDifferential a b A f) = (∑ i ∈ A, a i * b i) • f := by
  rw [partialDifferential, koszulDifferential_sq]
  congr 1
  refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ A) (fun i hi => ?_) fun i hi =>
    ?_).symm
  · simp [(Finset.mem_sdiff.1 hi).2]
  · simp [hi]

variable (S₀) in
/-- The chain lies in `I` at every basis vector that differs from `S₀` only in rows of `A`. -/
def LiesIn (A : Finset (Fin m)) (I : Ideal R) (f : Finset (Fin m) → R) : Prop :=
  ∀ S, symmDiff S S₀ ⊆ A → f S ∈ I

variable (a b S₀) in
/-- The cohomology of the rows in `A` modulo `I` is `R ⧸ J`, read at `S₀`. -/
structure Eliminates (A : Finset (Fin m)) (I J : Ideal R) : Prop where
  le : I ≤ J
  leading_mem : ∀ i ∈ A, leadingEntry a b S₀ i ∈ J
  exists_preimage : ∀ z, LiesIn S₀ A I (partialDifferential a b A z) → z S₀ ∈ J →
    ∃ w, LiesIn S₀ A I (z - partialDifferential a b A w)
  exists_generator : ∃ ξ, LiesIn S₀ A I (partialDifferential a b A ξ) ∧ ξ S₀ - 1 ∈ J

lemma eliminates_empty (I : Ideal R) : Eliminates a b S₀ ∅ I I where
  le := le_rfl
  leading_mem := by simp
  exists_preimage z _ hz := ⟨0, fun S hS => by
    rw [Finset.subset_empty, ← Finset.bot_eq_empty, symmDiff_eq_bot] at hS
    simpa [hS] using hz⟩
  exists_generator := ⟨1, fun S _ => by simp [partialDifferential_apply], by simp⟩

lemma mem_iff_of_symmDiff_subset {A : Finset (Fin m)} {S : Finset (Fin m)} {i : Fin m}
    (hS : symmDiff S S₀ ⊆ A) (hi : i ∉ A) : i ∈ S ↔ i ∈ S₀ := by
  by_contra h
  exact hi (hS (Finset.mem_symmDiff.2 (by tauto)))

lemma symmDiff_subset_cases {A : Finset (Fin m)} {S : Finset (Fin m)} {i : Fin m}
    (hS : symmDiff S S₀ ⊆ insert i A) :
    symmDiff S S₀ ⊆ A ∨ symmDiff (symmDiff S {i}) S₀ ⊆ A := by
  by_cases hi : i ∈ symmDiff S S₀
  · refine .inr fun r hr => ?_
    rw [symmDiff_right_comm, Finset.mem_symmDiff, Finset.mem_singleton] at hr
    rcases hr with ⟨hr, hne⟩ | ⟨rfl, hr⟩
    · exact (Finset.mem_insert.1 (hS hr)).resolve_left hne
    · exact absurd hi hr
  · exact .inl fun r hr => (Finset.mem_insert.1 (hS hr)).resolve_left fun h => hi (h ▸ hr)

/-- The chain `p` on one side of a row and `g`, with the sign of that row, on the other. -/
def pairChain (S₀ : Finset (Fin m)) (i : Fin m) (p g : Finset (Fin m) → R)
    (S : Finset (Fin m)) : R :=
  if i ∈ S ↔ i ∈ S₀ then p S else koszulSign S i * g (symmDiff S {i})

lemma koszulSign_mul_self (S : Finset (Fin m)) (i : Fin m) :
    (koszulSign S i : R) * koszulSign S i = 1 := by
  rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

lemma partialDifferential_pairChain {A : Finset (Fin m)} {i : Fin m} (hi : i ∉ A)
    (p g : Finset (Fin m) → R) {S : Finset (Fin m)} (hS : symmDiff S S₀ ⊆ A) :
    partialDifferential a b (insert i A) (pairChain S₀ i p g) S =
      partialDifferential a b A p S + leadingEntry a b S₀ i * g S := by
  have hmem := mem_iff_of_symmDiff_subset hS hi
  rw [partialDifferential_insert hi, partialDifferential_apply, partialDifferential_apply]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) ?_
  · have hki : i ≠ k := fun h => hi (h ▸ hk)
    simp [koszulTerm, pairChain, Finset.mem_symmDiff, hki, hmem]
  · have hflip : ¬ (i ∈ symmDiff S {i} ↔ i ∈ S₀) := by
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, not_true, and_false, true_and, false_or]
      tauto
    rw [pairChain, if_neg hflip, koszulSign_symmDiff, if_neg (lt_irrefl i), one_mul,
      symmDiff_symmDiff_cancel_right, leadingEntry]
    simp only [hmem]
    linear_combination (if i ∈ S₀ then a i else b i) * g S * koszulSign_mul_self (R := R) S i

/-- If the chain and its differential lie in `I` on one side of a row with a regular leading
entry, the chain lies in `I` on the other side too. -/
lemma liesIn_insert_of_side {A : Finset (Fin m)} {I : Ideal R} {i : Fin m} (hi : i ∉ A)
    (hreg : ∀ x, leadingEntry a b S₀ i * x ∈ I → x ∈ I) {u : Finset (Fin m) → R}
    (hu : LiesIn S₀ A I u) (hdu : LiesIn S₀ A I (partialDifferential a b (insert i A) u)) :
    LiesIn S₀ (insert i A) I u := by
  intro T hT
  rcases symmDiff_subset_cases hT with h | h
  · exact hu T h
  · have hS := hdu _ h
    have hmem := mem_iff_of_symmDiff_subset h hi
    rw [partialDifferential_insert hi, symmDiff_symmDiff_cancel_right, partialDifferential_apply]
      at hS
    have hsum : ∑ k ∈ A, koszulTerm a b k u (symmDiff T {i}) ∈ I := sum_mem fun k hk => by
      refine Ideal.mul_mem_left _ _ (hu _ fun r hr => ?_)
      rw [symmDiff_right_comm, Finset.mem_symmDiff, Finset.mem_singleton] at hr
      rcases hr with ⟨hr, -⟩ | ⟨rfl, -⟩
      exacts [h hr, hk]
    have h' := (Submodule.add_mem_iff_right I hsum).1 hS
    refine hreg _ ?_
    rw [leadingEntry]
    simp only [hmem] at h'
    convert Ideal.mul_mem_left I (koszulSign (symmDiff T {i}) i) h' using 1
    linear_combination -(if i ∈ S₀ then a i else b i) * u T *
      koszulSign_mul_self (R := R) (symmDiff T {i}) i

lemma Eliminates.insert_row {A : Finset (Fin m)} {I J : Ideal R} {i : Fin m} (hi : i ∉ A)
    (hreg : ∀ x, leadingEntry a b S₀ i * x ∈ I → x ∈ I)
    (hq : ∑ k ∈ insert i A, a k * b k ∈ I)
    (H : Eliminates a b S₀ A (I ⊔ Ideal.span {leadingEntry a b S₀ i}) J) :
    Eliminates a b S₀ (insert i A) I J := by
  set ℓ := leadingEntry a b S₀ i
  set d := partialDifferential a b (insert i A)
  have hsq : ∀ f, LiesIn S₀ (insert i A) I (d (d f)) := fun f S _ => by
    rw [partialDifferential_sq, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hq
  have hmono : ∀ {f}, LiesIn S₀ (insert i A) I f → LiesIn S₀ A I f :=
    fun h S hS => h S (hS.trans (Finset.subset_insert i A))
  have hdiv : ∀ {f}, LiesIn S₀ A (I ⊔ Ideal.span {ℓ}) f →
      ∃ g : Finset (Fin m) → R, ∀ S, symmDiff S S₀ ⊆ A → f S - ℓ * g S ∈ I := by
    intro f hf
    have h : ∀ S, ∃ g, symmDiff S S₀ ⊆ A → f S - ℓ * g ∈ I := fun S => by
      by_cases hS : symmDiff S S₀ ⊆ A
      · obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hf S hS)
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hy
        exact ⟨g, fun _ => by rwa [← hxy, mul_comm ℓ g, add_sub_cancel_right]⟩
      · exact ⟨0, fun h => absurd h hS⟩
    choose g hg using h
    exact ⟨g, hg⟩
  refine ⟨le_sup_left.trans H.le, fun k hk => ?_, fun z hz hz₀ => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hk with rfl | hk
    · exact H.le (le_sup_right (a := I) (Ideal.mem_span_singleton_self ℓ))
    · exact H.leading_mem k hk
  · have hz' : LiesIn S₀ A (I ⊔ Ideal.span {ℓ}) (partialDifferential a b A z) := fun S hS => by
      have h := hmono hz S hS
      rw [partialDifferential_insert hi] at h
      have hℓ : koszulSign S i * (if i ∈ S then a i else b i) * z (symmDiff S {i}) ∈
          I ⊔ Ideal.span {ℓ} := by
        simp only [mem_iff_of_symmDiff_subset hS hi]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (le_sup_right (a := I) (Ideal.mem_span_singleton_self ℓ)))
      exact (Submodule.add_mem_iff_left _ hℓ).1 (le_sup_left (b := Ideal.span {ℓ}) h)
    obtain ⟨w, hw⟩ := H.exists_preimage z hz' hz₀
    obtain ⟨g, hg⟩ := hdiv hw
    refine ⟨pairChain S₀ i w g, liesIn_insert_of_side hi hreg (fun S hS => ?_) fun S hS => ?_⟩
    · rw [Pi.sub_apply, partialDifferential_pairChain hi w g hS, ← sub_sub]
      exact hg S hS
    · rw [map_sub, Pi.sub_apply]
      exact sub_mem (hmono hz S hS) (hmono (hsq _) S hS)
  · obtain ⟨ξ, hξ, hξ₀⟩ := H.exists_generator
    obtain ⟨g, hg⟩ := hdiv hξ
    refine ⟨pairChain S₀ i ξ (-g),
      liesIn_insert_of_side hi hreg (fun S hS => ?_) (hmono (hsq _)), ?_⟩
    · rw [partialDifferential_pairChain hi ξ _ hS]
      simpa [sub_eq_add_neg] using hg S hS
    · rwa [pairChain, if_pos Iff.rfl]

variable (a b S₀) in
/-- Each leading entry in the list, read from the end, is regular modulo those after it. -/
inductive IsRegularOrder : List (Fin m) → Prop
  | nil : IsRegularOrder []
  | cons {i : Fin m} {L : List (Fin m)} : IsRegularOrder L → i ∉ L →
      (∀ x, leadingEntry a b S₀ i * x ∈ leadingIdeal a b S₀ L.toFinset →
        x ∈ leadingIdeal a b S₀ L.toFinset) → IsRegularOrder (i :: L)

lemma leadingIdeal_insert (P : Finset (Fin m)) (i : Fin m) :
    leadingIdeal a b S₀ (insert i P) =
      leadingIdeal a b S₀ P ⊔ Ideal.span {leadingEntry a b S₀ i} := by
  rw [leadingIdeal, leadingIdeal, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert,
    sup_comm]

lemma leadingEntry_mul_mem (P : Finset (Fin m)) {i : Fin m} (hi : i ∈ P) :
    a i * b i ∈ leadingIdeal a b S₀ P := by
  have h : leadingEntry a b S₀ i ∈ leadingIdeal a b S₀ P :=
    Ideal.subset_span ⟨i, hi, rfl⟩
  rw [leadingEntry] at h
  split at h
  exacts [Ideal.mul_mem_right _ _ h, Ideal.mul_mem_left _ _ h]

/-- With potential zero a regular order eliminates all its rows. -/
lemma Eliminates.of_isRegularOrder (hab : ∑ i, a i * b i = 0) {L : List (Fin m)}
    (hL : IsRegularOrder a b S₀ L) {J : Ideal R}
    (H : Eliminates a b S₀ L.toFinsetᶜ (leadingIdeal a b S₀ L.toFinset) J) :
    Eliminates a b S₀ Finset.univ ⊥ J := by
  induction hL with
  | nil => simpa [leadingIdeal] using H
  | @cons i L _ hi hreg ih =>
    refine ih ?_
    rw [List.toFinset_cons, leadingIdeal_insert] at H
    have hc : L.toFinsetᶜ = insert i (insert i L.toFinset)ᶜ := by
      rw [Finset.compl_insert, Finset.insert_erase (by simpa using hi)]
    rw [hc]
    refine H.insert_row (by simp) hreg ?_
    rw [← hc]
    have h := Finset.sum_add_sum_compl L.toFinset fun k => a k * b k
    rw [hab] at h
    rw [eq_neg_of_add_eq_zero_right h]
    exact neg_mem (sum_mem fun k hk => leadingEntry_mul_mem _ hk)

/-- The cohomology of a factorization with a regular order of all rows. -/
theorem eliminates_univ (hab : ∑ i, a i * b i = 0) {L : List (Fin m)}
    (hL : IsRegularOrder a b S₀ L) (hall : ∀ i, i ∈ L) :
    Eliminates a b S₀ Finset.univ ⊥ (leadingIdeal a b S₀ Finset.univ) := by
  have hu : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by simpa using hall i
  refine .of_isRegularOrder hab hL ?_
  rw [hu, Finset.compl_univ]
  exact eliminates_empty _

/-- A cycle is a boundary exactly if its coefficient at `S₀` lies in `J`. -/
theorem Eliminates.mem_range_iff {J : Ideal R} (H : Eliminates a b S₀ Finset.univ ⊥ J)
    {z : Finset (Fin m) → R} (hz : koszulDifferential a b z = 0) :
    z ∈ LinearMap.range (koszulDifferential a b) ↔ z S₀ ∈ J := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [← partialDifferential_univ, partialDifferential_apply]
    exact sum_mem fun i hi => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (H.leading_mem i hi))
  · intro hz₀
    obtain ⟨w, hw⟩ := H.exists_preimage z (by
      intro S _
      rw [partialDifferential_univ, hz]
      exact zero_mem ⊥) hz₀
    refine ⟨w, funext fun S => ?_⟩
    have h := hw S (Finset.subset_univ _)
    rw [Ideal.mem_bot, partialDifferential_univ, Pi.sub_apply, sub_eq_zero] at h
    exact h.symm

/-- Some cycle has the coefficient `1` at `S₀` modulo `J`. -/
theorem Eliminates.exists_cycle {J : Ideal R} (H : Eliminates a b S₀ Finset.univ ⊥ J) :
    ∃ ξ, koszulDifferential a b ξ = 0 ∧ ξ S₀ - 1 ∈ J := by
  obtain ⟨ξ, hξ, hξ₀⟩ := H.exists_generator
  refine ⟨ξ, funext fun S => ?_, hξ₀⟩
  rw [← partialDifferential_univ]
  exact Ideal.mem_bot.1 (hξ S (Finset.subset_univ _))

end Canon.LinkHomology.KhovanovRozansky
