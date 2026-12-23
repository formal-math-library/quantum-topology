import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Weyl

open CochainComplex

namespace Koszul

variable {n : ℕ} {M : Type*} [AddCommGroup M] {S G : Type*} [CommRing S] [AddCommGroup G]
  [Module S G] {P : Type*} [CommRing P] [Module P M] {x : Fin n → P} {κ : Fin n → ℕ}
  {η : Fin n → S} {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

namespace IsSymbol

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

/-- The symbols of products. -/
theorem prod_smul (l : Fin n → ℕ) (s : Finset (Fin n)) : ∀ {m : ℤ} {a : M},
    a ∈ K (m + ∑ i ∈ s, ((l i * κ i : ℕ) : ℤ)) → (∏ i ∈ s, x i ^ l i) • a ∈ K m ∧
      σ m ((∏ i ∈ s, x i ^ l i) • a) =
        (∏ i ∈ s, η i ^ l i) • σ (m + ∑ i ∈ s, ((l i * κ i : ℕ) : ℤ)) a := by
  induction s using Finset.induction_on with
  | empty => intro m a ha; simpa using ha
  | insert i s hi ih =>
    intro m a ha
    have h1 : m + ∑ j ∈ insert i s, ((l j * κ j : ℕ) : ℤ) =
        m + ∑ j ∈ s, ((l j * κ j : ℕ) : ℤ) + (l i * κ i : ℕ) := by
      rw [Finset.sum_insert hi]
      ring
    rw [h1] at ha ⊢
    obtain ⟨h2, h3⟩ := ih ((h.pow l).apply_mem ha)
    have h4 : (∏ j ∈ insert i s, x j ^ l j) • a = (∏ j ∈ s, x j ^ l j) • x i ^ l i • a := by
      rw [Finset.prod_insert hi, mul_comm, mul_smul]
    refine ⟨h4 ▸ h2, ?_⟩
    rw [h4, h3, (h.pow l).symbol_apply ha, smul_smul, Finset.prod_insert hi, mul_comm]

/-- All components have a bounded degree. -/
theorem exists_forall_mem (a : Finset (Fin n) → M) (b : ℤ) :
    ∃ m ≥ b, ∀ t, a t ∈ K (shift κ m t) := by
  choose f hf using h.exists_mem
  obtain ⟨m, hm⟩ := (Set.finite_range fun t => f (a t)).bddAbove
  refine ⟨max b m, le_max_left _ _, fun t => h.monotone ?_ (hf _)⟩
  exact ((hm ⟨t, rfl⟩).trans (le_max_right b m)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _))

/-- A cochain may be lowered as far as an element of the ideal of the operators fixes the
symbols. -/
theorem exists_sub_mem_of_le {b m : ℤ} (hm : b ≤ m) {s : S} (hs : s ∈ Ideal.span (Set.range η))
    (hsσ : ∀ l > b, ∀ a ∈ K l, s • σ l a = σ l a) {a : Finset (Fin n) → M}
    (ha : ∀ t, a t ∈ K (shift κ m t)) (h0 : ∀ t, smulDeriv x a t ∈ K (shift κ b t)) :
    ∃ c : Finset (Fin n) → M, (a Finset.univ = 0 → smulDeriv x c Finset.univ = 0) ∧
      ∀ t, a t - smulDeriv x c t ∈ K (shift κ b t) := by
  induction m, hm using Int.leInduction generalizing a with
  | base => exact ⟨0, fun _ => by simp, fun t => by simpa using ha t⟩
  | succ m hm ih =>
    obtain ⟨c, hc, h1⟩ := h.exists_sub_mem_of_smul_eq hs (fun l hl => hsσ l (by omega)) ha fun t =>
      h.monotone (by simp only [shift]; omega) (h0 t)
    rw [add_sub_cancel_right] at h1
    obtain ⟨c', hc', hc0, h2⟩ : ∃ c' : Finset (Fin n) → M, (∀ t, c' t = 0 ∨ c' t = c t) ∧
        (a Finset.univ = 0 → smulDeriv x c' Finset.univ = 0) ∧
          ∀ t, a t - smulDeriv x c' t ∈ K (shift κ m t) := by
      by_cases hu : a Finset.univ = 0
      · obtain ⟨c', hc', hc0, h2⟩ := exists_smulDeriv_univ_eq_zero x c
        refine ⟨c', hc', fun _ => hc0, fun t => ?_⟩
        obtain rfl | ht := eq_or_ne t Finset.univ
        · rw [hu, hc0, sub_zero]
          exact zero_mem _
        · rw [h2 t ht]
          exact h1 t
      · exact ⟨c, fun _ => .inr rfl, fun h => absurd h hu, h1⟩
    obtain ⟨c₂, hc₂, h3⟩ := ih (a := a - smulDeriv x c') h2 fun t => by
      rw [map_sub, smulDeriv_smulDeriv, sub_zero]
      exact h0 t
    refine ⟨c' + c₂, fun hu => ?_, fun t => ?_⟩
    · rw [map_add, Pi.add_apply, hc0 hu, hc₂, add_zero]
      rw [Pi.sub_apply, hu, hc0 hu, sub_zero]
    · rw [map_add, Pi.add_apply, ← sub_sub]
      exact h3 t

/-- **A high power kills the cohomology below the top.** -/
theorem exists_forall_raise_mem_range [IsNoetherianRing S] [Module.Finite S G] {b : ℤ}
    (hb : ∀ m > b, ∀ a ∈ K m,
      σ m a ∈ Ideal.span (Set.range η) • (⊤ : Submodule S G)) {q : ℤ}
    (hq : ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (shift κ q t)) → smulDeriv x a = 0 →
      a ∈ LinearMap.range (smulDeriv (G := M) x)) :
    ∃ k, ∀ w : Finset (Fin n) → M, smulDeriv (fun j => x j ^ (1 + k)) w = 0 →
      w Finset.univ = 0 → raise x (fun _ => k) w ∈ LinearMap.range (smulDeriv (G := M) x) := by
  have hd (k : ℕ) (c : Finset (Fin n) → M) : smulDeriv x (raise x (fun _ => k) c) =
      raise x (fun _ => k) (smulDeriv (fun j => x j ^ (1 + k)) c) := by
    simpa only [pow_one] using smulDeriv_raise x (fun _ => 1) (fun _ => k) c
  have h1 (r : ℕ) : ∃ k, ∀ w : Finset (Fin n) → M,
      (∀ t, w t ∈ K (shift (fun i => (1 + k) * κ i) (q + r) t)) →
      smulDeriv (fun j => x j ^ (1 + k)) w = 0 → w Finset.univ = 0 →
        raise x (fun _ => k) w ∈ LinearMap.range (smulDeriv (G := M) x) := by
    induction r with
    | zero =>
      refine ⟨0, fun w hw h0 _ => ?_⟩
      have h2 : raise x (fun _ => 0) w = w := funext fun t => by simp [raise_apply]
      rw [h2]
      exact hq w (by simpa using hw) (by simpa using h0)
    | succ r ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := exists_raise_mem_range (G := G) η (1 + k)
      refine ⟨k + l, fun w hw h0 hu => ?_⟩
      have h0' : σ (shift (fun i => (1 + (k + l)) * κ i) (q + (r + 1 : ℕ)) Finset.univ) 0 = 0 :=
        (h.symbol_eq_zero_iff (zero_mem _)).2 (zero_mem _)
      have h2 (m : ℤ) (t : Finset (Fin n)) : shift (fun i => (1 + (k + l)) * κ i) m t =
          shift (fun i => (1 + k) * κ i) m t + ∑ i ∈ tᶜ, ((l * κ i : ℕ) : ℤ) := by
        rw [shift, shift, add_assoc m, ← Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        push_cast
        ring
      have h3 (t : Finset (Fin n)) := h.prod_smul (fun _ => l) tᶜ (h2 _ t ▸ hw t)
      let g (t : Finset (Fin n)) : G :=
        σ (shift (fun i => (1 + (k + l)) * κ i) (q + (r + 1 : ℕ)) t) (w t)
      obtain ⟨g', hg'⟩ := hl g (by
        funext t
        rw [add_assoc]
        refine ((h.pow fun _ => 1 + (k + l)).symbol_smulDeriv hw t).symm.trans ?_
        rw [h0]
        exact (h.symbol_eq_zero_iff (zero_mem _)).2 (zero_mem _)) (by
        change σ _ (w Finset.univ) = 0
        rw [hu, h0'])
      obtain ⟨c, hc, h4⟩ := (h.pow fun _ => 1 + k).exists_sub_mem (m := q + (r + 1 : ℕ))
        (a := raise x (fun _ => l) w) (fun t => (h3 t).1) (g := g') fun t => by
          rw [hg']
          refine (h3 t).2.trans ?_
          rw [raise_apply, ← h2]
      obtain ⟨c', hc', hc0, h5⟩ := exists_smulDeriv_univ_eq_zero (fun j => x j ^ (1 + k)) c
      have hu' : raise x (fun _ => l) w Finset.univ = 0 := by rw [raise_apply, hu, smul_zero]
      have h6 := hk (raise x (fun _ => l) w - smulDeriv (fun j => x j ^ (1 + k)) c') (fun t => by
        obtain rfl | ht := eq_or_ne t Finset.univ
        · rw [Pi.sub_apply, hu', hc0, sub_zero]
          exact zero_mem _
        · rw [Pi.sub_apply, h5 t ht]
          exact h.monotone (by simp only [shift]; omega) (h4 t)) (by
        rw [map_sub, smulDeriv_smulDeriv, sub_zero, smulDeriv_raise x (fun _ => 1 + k), add_assoc,
          h0, map_zero]) (by rw [Pi.sub_apply, hu', hc0, sub_zero])
      have h7 : raise x (fun _ => k) (raise x (fun _ => l) w) = raise x (fun _ => k + l) w := by
        funext t
        simp only [raise_apply, smul_smul, ← Finset.prod_mul_distrib, ← pow_add]
      rw [map_sub, ← hd, h7] at h6
      simpa using add_mem h6
        (LinearMap.mem_range_self (smulDeriv (G := M) x) (raise x (fun _ => k) c'))
  obtain ⟨k, hk⟩ := h1 (b - q).toNat
  refine ⟨k, fun w hw hu => ?_⟩
  obtain ⟨s, hs, hsσ⟩ := h.exists_smul_symbol_eq hb fun _ => 1 + k
  obtain ⟨m, hm, hwm⟩ := (h.pow fun _ => 1 + k).exists_forall_mem w b
  obtain ⟨c, hc, h2⟩ := (h.pow fun _ => 1 + k).exists_sub_mem_of_le hm hs hsσ hwm fun t => by
    rw [hw]
    exact zero_mem _
  have h3 := hk (w - smulDeriv (fun j => x j ^ (1 + k)) c)
    (fun t => h.monotone (by simp only [shift]; omega) (h2 t))
    (by rw [map_sub, hw, smulDeriv_smulDeriv, sub_zero]) (by
      rw [Pi.sub_apply, hu, hc hu, sub_zero])
  rw [map_sub, ← hd] at h3
  simpa using add_mem h3 (LinearMap.mem_range_self (smulDeriv (G := M) x) (raise x (fun _ => k) c))

end IsSymbol

end Koszul
