import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Symbol

open CochainComplex

namespace Koszul

variable {n : ℕ} {M : Type*} [AddCommGroup M] {S G : Type*} [CommRing S] [AddCommGroup G]
  [Module S G] {P : Type*} [CommRing P] [Module P M] {x : Fin n → P} {κ : Fin n → ℕ}
  {η : Fin n → S} {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- A cochain may be changed so that its coboundary has no component of the top degree. -/
theorem exists_smulDeriv_univ_eq_zero (x : Fin n → P) (c : Finset (Fin n) → M) :
    ∃ c' : Finset (Fin n) → M, (∀ t, c' t = 0 ∨ c' t = c t) ∧ smulDeriv x c' Finset.univ = 0 ∧
      ∀ t, t ≠ Finset.univ → smulDeriv x c' t = smulDeriv x c t := by
  refine ⟨fun t => if t.card + 1 = n then 0 else c t, fun t => by simp only; split_ifs <;> simp,
    ?_, fun t ht => ?_⟩
  · rw [smulDeriv_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_pos (by rw [Finset.card_erase_add_one hi, Finset.card_fin]), smul_zero, smul_zero]
  · rw [smulDeriv_apply, smulDeriv_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg]
    rw [Finset.card_erase_add_one hi]
    exact fun h => ht ((Finset.card_eq_iff_eq_univ t).1 (h.trans (Fintype.card_fin n).symm))

namespace IsSymbol

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

/-- The same filtration for powers of the operators. -/
theorem pow (ν : Fin n → ℕ) : IsSymbol (fun i a => x i ^ ν i • a) (fun i => ν i * κ i)
    (fun i => η i ^ ν i) K 𝒢 σ := by
  have h1 (i : Fin n) (k : ℕ) : ∀ (m : ℤ) (a : M), a ∈ K (m + (k * κ i : ℕ)) →
      x i ^ k • a ∈ K m ∧ σ m (x i ^ k • a) = η i ^ k • σ (m + (k * κ i : ℕ)) a := by
    induction k with
    | zero => intro m a ha; simpa using ha
    | succ k ih =>
      intro m a ha
      have h2 : m + ((k + 1) * κ i : ℕ) = m + (k * κ i : ℕ) + κ i := by push_cast; ring
      rw [h2] at ha ⊢
      obtain ⟨h3, h4⟩ := ih m _ (h.apply_mem ha)
      rw [pow_succ, pow_succ, mul_smul, mul_smul, h4, h.symbol_apply ha]
      exact ⟨h3, rfl⟩
  exact ⟨h.monotone, h.exists_mem, fun ha => (h1 _ _ _ _ ha).1, h.isInternal, h.symbol_mem,
    h.exists_symbol_eq, h.symbol_add, h.symbol_eq_zero_iff, fun ha => (h1 _ _ _ _ ha).2⟩

/-- **Above the degrees of the quotient** by the operators an element of the ideal of any powers
fixes all symbols. -/
theorem exists_smul_symbol_eq [IsNoetherianRing S] [Module.Finite S G] {b : ℤ}
    (hb : ∀ m > b, ∀ a ∈ K m,
      σ m a ∈ Ideal.span (Set.range η) • (⊤ : Submodule S G)) (ν : Fin n → ℕ) :
    ∃ s ∈ Ideal.span (Set.range fun i => η i ^ ν i), ∀ m > b, ∀ a ∈ K m, s • σ m a = σ m a := by
  set J := Ideal.span (Set.range η)
  let T := Submodule.span S {g | ∃ m > b, ∃ a ∈ K m, σ m a = g}
  obtain ⟨p, hp, hp', hpη⟩ := h.exists_component
  have h1 {m : ℤ} (hm : b < m) (g : G) : p m g ∈ T := by
    obtain ⟨a, ha, hg⟩ := h.exists_symbol_eq (hp m g)
    exact Submodule.subset_span ⟨m, hm, a, ha, hg⟩
  have h2 (g : G) (hg : g ∈ J • (⊤ : Submodule S G)) : ∀ m > b, p m g ∈ J • T := by
    refine Submodule.smul_induction_on hg (fun r hr g _ => ?_) fun g g' h h' m hm => ?_
    · induction hr using Submodule.span_induction generalizing g with
      | mem r hr =>
        obtain ⟨i, rfl⟩ := hr
        intro m hm
        rw [hpη]
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i))
          (h1 (by omega) g)
      | zero => intro m _; rw [zero_smul, map_zero]; exact zero_mem _
      | add r s _ _ hr hs =>
        intro m hm
        rw [add_smul, map_add]
        exact add_mem (hr g trivial m hm) (hs g trivial m hm)
      | smul c r _ hr =>
        intro m hm
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact hr (c • g) trivial m hm
    · rw [map_add]
      exact add_mem (h m hm) (h' m hm)
  have h3 : T ≤ J • T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, a, ha, rfl⟩
    have h4 := h2 _ (hb m hm a ha) m hm
    rwa [hp' _ _ (h.symbol_mem ha)] at h4
  obtain ⟨s, hs, hsT⟩ := exists_smul_eq (IsNoetherian.noetherian T) (IsNoetherian.noetherian J)
    (J' := Ideal.span (Set.range fun i => η i ^ ν i)) (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨ν i, Ideal.subset_span (Set.mem_range_self i)⟩)) h3
  exact ⟨s, hs, fun m hm a ha => hsT _ (Submodule.subset_span ⟨m, hm, a, ha, rfl⟩)⟩

/-- **A cochain whose coboundary has a lower degree** is, up to a coboundary, of lower degree, if an
element of the ideal of the operators fixes the symbols. -/
theorem exists_sub_mem_of_smul_eq {m : ℤ} {s : S} (hs : s ∈ Ideal.span (Set.range η))
    (hsσ : ∀ l ≥ m, ∀ a ∈ K l, s • σ l a = σ l a) {a : Finset (Fin n) → M}
    (ha : ∀ t, a t ∈ K (shift κ m t)) (h0 : ∀ t, smulDeriv x a t ∈ K (shift κ (m - 1) t)) :
    ∃ c : Finset (Fin n) → M, (∀ t, c t ∈ K (shift κ m t)) ∧
      ∀ t, a t - smulDeriv x c t ∈ K (shift κ (m - 1) t) := by
  have h1 : (fun t => σ (shift κ m t) (a t)) ∈ LinearMap.ker (smulDeriv (G := G) η) := by
    refine LinearMap.mem_ker.2 (funext fun t => ?_)
    rw [← h.symbol_smulDeriv ha]
    refine (h.symbol_eq_zero_iff (h.smulDeriv_mem ha t)).2 ?_
    convert h0 t using 2
    simp only [shift]
    ring
  have h2 : s • (fun t => σ (shift κ m t) (a t)) = fun t => σ (shift κ m t) (a t) :=
    funext fun t => hsσ _ (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)) _ (ha t)
  obtain ⟨g, hg⟩ := span_smul_ker_le η (h2 ▸ Submodule.smul_mem_smul hs h1)
  exact h.exists_sub_mem ha fun t => (congrFun hg t).symm

end IsSymbol

end Koszul
