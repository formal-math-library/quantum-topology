import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Limit
import Canon.Other.Proofs.Lemmas.LinearAlgebra.QuantumTerm

/-!
# Quantum terms near `A = -1`

A quantum term with no argument `0` below is continuous in the parameter at `A = -1`, where its
quantum integers are their arguments. So a banded family with coefficients in sums of such terms
acts in the limit as a map that acts by their values at `-1`.

## Main results

* `Canon.QuantumTerm.actsInLimit`
-/

noncomputable section

open MvPolynomial Finset Filter Topology

namespace Canon.QuantumTerm

variable {ι κ : Type*} [Fintype ι]

/-- A quantum integer at `A ^ 2` is continuous in `A` away from zero. -/
theorem exists_continuousAt_qInt {a : ℂ} (ha : a ≠ 0) (d : ℤ) :
    ∃ F : ℂ → ℂ, ContinuousAt F a ∧ ∀ u : ℂˣ, F u = qInt (u ^ 2) d := by
  refine ⟨fun x => if 0 ≤ d then ∑ i ∈ range d.natAbs, (x ^ 2) ^ ((d.natAbs : ℤ) - 1 - 2 * i)
    else -∑ i ∈ range d.natAbs, (x ^ 2) ^ ((d.natAbs : ℤ) - 1 - 2 * i), ?_, fun u => ?_⟩
  · have h : ∀ n : ℕ, ContinuousAt
        (fun x : ℂ => ∑ i ∈ range n, (x ^ 2) ^ ((n : ℤ) - 1 - 2 * i)) a := fun n =>
      tendsto_finsetSum _ fun i _ =>
        (continuousAt_id.pow 2).zpow₀ _ (.inl (pow_ne_zero 2 ha))
    split_ifs
    exacts [h _, (h _).neg]
  · simp [qInt, qNat, Units.val_zpow_eq_zpow_val]

/-- A sum of quantum terms without `0` below is continuous at `-1`. -/
theorem exists_continuousAt_evalList (σ : ι → ℤ) : ∀ l : List (QuantumTerm ι),
    (∀ u ∈ l, ∀ f ∈ u.down, AffineForm.eval σ f ≠ 0) →
    ∃ F : ℂ → ℂ, ContinuousAt F (-1) ∧ ∀ u : ℂˣ, F u = evalList u σ l
  | [], _ => ⟨0, continuousAt_const, fun u => by simp [evalList]⟩
  | t :: l, h => by
    obtain ⟨G, hG, hG'⟩ := exists_continuousAt_evalList σ l fun u hu =>
        h u (List.mem_cons_of_mem _ hu)
    have hp : ∀ l : List (AffineForm ι), ∃ F : ℂ → ℂ, ContinuousAt F (-1) ∧
        ∀ u : ℂˣ, F u = qProduct u σ l := fun l => by
      induction l with
      | nil => exact ⟨1, continuousAt_const, fun u => by simp [qProduct]⟩
      | cons f l ih =>
        obtain ⟨G, hG, hG'⟩ := ih
        obtain ⟨F, hF, hF'⟩ := exists_continuousAt_qInt (neg_ne_zero.2 one_ne_zero)
          (AffineForm.eval σ f)
        exact ⟨fun x => F x * G x, hF.mul hG, fun u => by simp [qProduct, hF', hG']⟩
    obtain ⟨U, hU, hU'⟩ := hp t.up
    obtain ⟨D, hD, hD'⟩ := hp t.down
    have hD0 : D (-1) ≠ 0 := by
      have hne : qProduct (-1 : ℂˣ) σ t.down ≠ 0 := by
        simp only [qProduct, ne_eq, List.prod_eq_zero_iff, List.mem_map, not_exists, not_and]
        intro f hf
        rw [neg_one_sq, qInt]
        have := h t List.mem_cons_self f hf
        split_ifs <;> simp [qNat, this]
      rwa [← hD' (-1), Units.val_neg, Units.val_one] at hne
    refine ⟨fun x => t.scalar * x ^ AffineForm.eval σ t.exp * U x / D x + G x, ?_, fun u => ?_⟩
    · exact ((((continuousAt_zpow₀ (-1) _ (.inl (neg_ne_zero.2 one_ne_zero))).const_mul _).mul
        hU).div hD hD0).add hG
    · simp [evalList, eval, hU', hD', hG', Units.val_zpow_eq_zpow_val]

/-- A banded family with sums of quantum terms as coefficients acts in the limit at `-1` as a map
that acts by their values there. -/
theorem actsInLimit [Fintype κ] {T : BandedFamily ι κ}
    {c : (ι → ℤ) → κ → κ → List (QuantumTerm ι)} {σ : ι → ℤ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {e : (ι → ℤ) → κ → W} {f : W →ₗ[ℂ] W}
    (hT : ∀ A : ℂˣ, (A : ℂ) ^ 4 ≠ 1 →
      (∀ s ∈ T.shifts, ∀ l l', ∀ u ∈ c s l l', ∀ f ∈ u.down,
        qInt (A ^ 2) (AffineForm.eval σ f) ≠ 0) →
      aeval (BandedFamily.point (A : ℂ) σ) T.den ≠ 0 ∧
        ∀ s ∈ T.shifts, ∀ l l', T.coeff (A : ℂ) σ s l l' = evalList A σ (c s l l'))
    (hc : ∀ s ∈ T.shifts, ∀ l l', ∀ u ∈ c s l l', ∀ f ∈ u.down, AffineForm.eval σ f ≠ 0)
    (hf : ∀ l, f (e σ l) = ∑ s ∈ T.shifts, ∑ l', evalList (-1 : ℂˣ) σ (c s l l') • e (σ + s) l') :
    T.ActsInLimit (-1) e f σ := by
  classical
  have hev : ∀ᶠ A in 𝓝[≠] (-1 : ℂ), ∃ u : ℂˣ, (u : ℂ) = A ∧ (u : ℂ) ^ 4 ≠ 1 ∧
      ∀ s ∈ T.shifts, ∀ l l', ∀ t ∈ c s l l', ∀ f ∈ t.down,
        qInt (u ^ 2) (AffineForm.eval σ f) ≠ 0 := by
    have h4 : ∀ᶠ A in 𝓝[≠] (-1 : ℂ), A ∉ ({1, Complex.I, -Complex.I} : Set ℂ) := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      refine IsOpen.eventually_mem (Set.toFinite _).isClosed.isOpen_compl ?_
      show ¬(-1 : ℂ) ∈ ({1, Complex.I, -Complex.I} : Set ℂ)
      norm_num [Complex.ext_iff]
    have hq : ∀ᶠ A in 𝓝 (-1 : ℂ), ∀ s ∈ T.shifts, ∀ p : κ × κ, ∀ t ∈ c s p.1 p.2, ∀ f ∈ t.down,
        ∀ u : ℂˣ, (u : ℂ) = A → qInt (u ^ 2) (AffineForm.eval σ f) ≠ 0 := by
      refine (Finset.eventually_all _).2 fun s hs => eventually_all.2 fun p =>
        (eventually_all_finite (List.finite_toSet _)).2 fun t ht =>
          (eventually_all_finite (List.finite_toSet _)).2 fun f hf => ?_
      obtain ⟨F, hF, hF'⟩ := exists_continuousAt_qInt (neg_ne_zero.2 one_ne_zero)
        (AffineForm.eval σ f)
      have h0 : F (-1) ≠ 0 := by
        rw [← Units.val_one, ← Units.val_neg, hF', neg_one_sq, qInt]
        have := hc s hs p.1 p.2 t ht f hf
        split_ifs <;> simp [qNat, this]
      exact (hF.eventually_ne h0).mono fun A hA u hu => by rwa [← hu, hF'] at hA
    filter_upwards [h4, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (continuousAt_id.eventually_ne
        (neg_ne_zero.2 (one_ne_zero (α := ℂ)))), eventually_nhdsWithin_of_eventually_nhds hq]
      with A h1 h2 h3 h5
    refine ⟨Units.mk0 A h3, rfl, fun h => ?_, fun s hs l l' t ht f hf =>
      h5 s hs (l, l') t ht f hf _ rfl⟩
    have e : (A - 1) * (A + 1) * ((A - Complex.I) * (A + Complex.I)) = 0 := by
      simp only [Units.val_mk0] at h
      linear_combination h - (A ^ 2 - 1) * Complex.I_mul_I
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at e
    rcases e with (e | e) | e | e
    exacts [h1.1 e, h2 e, h1.2.1 e, h1.2.2 e]
  refine ⟨hev.mono fun A ⟨u, hu, h1, h2⟩ => hu ▸ (hT u h1 h2).1,
    fun s l l' => evalList (-1 : ℂˣ) σ (c s l l'), fun s hs l l' => ?_, hf⟩
  obtain ⟨F, hF, hF'⟩ := exists_continuousAt_evalList σ (c s l l') (hc s hs l l')
  dsimp only
  rw [← hF', Units.val_neg, Units.val_one]
  exact (hF.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hev.mono fun A ⟨u, hu, h1, h2⟩ => by rw [← hu, hF', ← (hT u h1 h2).2 s hs l l'])

end Canon.QuantumTerm

end
