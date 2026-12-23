import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BlockGauge
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar

/-!
# The signed torsion of a block from two monomials

When the torsion of the faces of a block is one sign times one monomial times a function at all
characters off the walls, and with the sign of the real torsion it is a known sign times some
monomial times that function on a dense set of them, the two signs agree and the monomials are the
same. So the sign of the real torsion of the block times its torsion at a character is the known
sign times the monomial, moved by the gauge of the arcs, times the function.

## Main results

* `Canon.eq_of_eventually_mul_exp_eq`
* `Canon.mul_eq_mul_exp_of_dense`
* `Canon.exists_mul_eq_mul_exp_add`
-/

noncomputable section

open Set Topology Complex Filter

namespace Canon

variable {m : ℕ}

/-- Two monomials that agree near a point have equal coefficients and exponents. -/
theorem eq_of_eventually_mul_exp_eq {a b : ℂ} (ha : a ≠ 0) {k k' : Fin m → ℤ} {u₀ : Fin m → ℂ}
    (h : ∀ᶠ u in 𝓝 u₀, a * exp (∑ i, (k i : ℂ) * u i) = b * exp (∑ i, (k' i : ℂ) * u i)) :
    a = b ∧ k = k' := by
  have hk : k = k' := by
    funext j
    have hline : Tendsto (fun t : ℝ => u₀ + Pi.single j (t : ℂ)) (𝓝[>] 0) (𝓝 u₀) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : Continuous fun t : ℝ => u₀ + Pi.single j (t : ℂ) :=
        continuous_const.add ((continuous_single j).comp continuous_ofReal)
      simpa using hc.tendsto 0
    obtain ⟨t, ht, hpos : 0 < t⟩ := ((hline.eventually h).and self_mem_nhdsWithin).exists
    have h₀ := h.self_of_nhds
    have hsum : ∀ k : Fin m → ℤ, ∑ i, (k i : ℂ) * (u₀ + Pi.single j (t : ℂ) : Fin m → ℂ) i =
        ∑ i, (k i : ℂ) * u₀ i + ((k j * t : ℝ) : ℂ) := fun k => by
      simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
    simp only [hsum, exp_add, ← mul_assoc] at ht
    rw [h₀] at ht
    have hb : b * exp (∑ i, (k' i : ℂ) * u₀ i) ≠ 0 := h₀ ▸ mul_ne_zero ha (exp_ne_zero _)
    have hexp := mul_left_cancel₀ hb ht
    rw [← ofReal_exp, ← ofReal_exp] at hexp
    exact_mod_cast mul_right_cancel₀ hpos.ne' (Real.exp_injective (ofReal_injective hexp))
  refine ⟨?_, hk⟩
  subst hk
  exact mul_right_cancel₀ (exp_ne_zero _) h.self_of_nhds

/-- A sign times a quantity that is one sign times the monomial of `k` times `f`, and with the first
sign some monomial times `f` on a dense set, is that of `k` times the constant found there. -/
theorem mul_eq_mul_exp_of_dense {f : (Fin m → ℂ) → ℂ}
    {G D : Set (Fin m → ℂ)} (hf : ContinuousOn f G) (hG : IsOpen G) (hD : Dense D)
    {Acy : (Fin m → ℂ) → Prop}
    {T : (Fin m → ℂ) → ℂ} {ε : ℤˣ} {s δ : ℂ} {k k' : Fin m → ℤ} (hs : s ≠ 0)
    (hA : ∀ u ∈ G, (Acy u ↔ f u ≠ 0) ∧
      (Acy u → T u = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u))
    (hB : ∀ u ∈ G, u ∈ D → Acy u → s * T u = δ * exp (∑ i, (k' i : ℂ) * u i) * f u)
    {u₀ : Fin m → ℂ} (h₀ : u₀ ∈ G) (hAcy : Acy u₀) :
    s * T u₀ = δ * exp (∑ i, (k i : ℂ) * u₀ i) * f u₀ := by
  set N := G ∩ {u | f u ≠ 0}
  have hN : IsOpen N := hf.isOpen_inter_preimage hG isOpen_ne
  have hmem : u₀ ∈ N := ⟨h₀, (hA u₀ h₀).1.1 hAcy⟩
  have heq : EqOn (fun u => s * ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i))
      (fun u => δ * exp (∑ i, (k' i : ℂ) * u i)) (N ∩ D) := fun u ⟨⟨hu, hfu⟩, huD⟩ =>
    mul_right_cancel₀ hfu (by
      have hac := (hA u hu).1.2 hfu
      have := hB u hu huD hac
      rw [(hA u hu).2 hac] at this
      linear_combination this)
  have hnhds : ∀ᶠ u in 𝓝 u₀, s * ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) =
      δ * exp (∑ i, (k' i : ℂ) * u i) := by
    filter_upwards [hN.mem_nhds hmem] with u hu
    exact heq.closure (by fun_prop) (by fun_prop) (hD.open_subset_closure_inter hN hu)
  obtain ⟨h₁, rfl⟩ := eq_of_eventually_mul_exp_eq (mul_ne_zero hs (Int.cast_ne_zero.2
    ε.ne_zero)) hnhds
  rw [(hA u₀ h₀).2 hAcy, ← h₁]
  ring

/-- With a gauge: a quantity that is the character of `2 S` times the signed one is the constant
times the monomial of `k + 2 S` times `f` where it is defined, and otherwise `f` vanishes. -/
theorem exists_mul_eq_mul_exp_add {f : (Fin m → ℂ) → ℂ}
    (hf : ContinuousOn f {u | ∀ i, exp (2 * u i) ≠ 1})
    {D : Set (Fin m → ℂ)} (hD : Dense D) {Acy : (Fin m → ℂ) → Prop} {T : (Fin m → ℂ) → ℂ}
    {ε : ℤˣ} {t : ℝ} (ht : t ≠ 0) {δ : ℂ} {k k' S : Fin m → ℤ}
    (hA : ∀ u, (∀ i, exp (2 * u i) ≠ 1) → (Acy u ↔ f u ≠ 0) ∧
      (Acy u → T u = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u))
    (hB : ∀ u ∈ D, (∀ i, exp (2 * u i) ≠ 1) → Acy u →
      ((SignType.sign t : ℤ) : ℂ) * T u = δ * exp (∑ i, (k' i : ℂ) * u i) * f u)
    {u₀ : Fin m → ℂ} (hu₀ : ∀ i, exp (2 * u₀ i) ≠ 1) {p : Prop} {q : p → ℂ} (hiff : p ↔ Acy u₀)
    (hq : ∀ h, q h = exp (2 * ∑ i, (S i : ℂ) * u₀ i) * (((SignType.sign t : ℤ) : ℂ) * T u₀)) :
    (¬p ∧ f u₀ = 0) ∨ ∃ h : p, q h = δ * exp (∑ i, ((k + 2 • S) i : ℂ) * u₀ i) * f u₀ := by
  by_cases h₀ : f u₀ = 0
  · exact .inl ⟨fun h => (hA u₀ hu₀).1.1 (hiff.1 h) h₀, h₀⟩
  have hac := (hA u₀ hu₀).1.2 h₀
  refine .inr ⟨hiff.2 hac, ?_⟩
  have hs : ((SignType.sign t : ℤ) : ℂ) ≠ 0 := by
    rcases lt_or_gt_of_ne ht with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  have hG : IsOpen {u : Fin m → ℂ | ∀ i, exp (2 * u i) ≠ 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
      (continuous_exp.comp (continuous_const.mul (continuous_apply i))) continuous_const
  rw [hq, mul_eq_mul_exp_of_dense hf hG hD hs (fun u hu => hA u hu)
    (fun u hu huD => hB u huD hu) hu₀ hac]
  have hexp : ∑ i, ((k + 2 • S) i : ℂ) * u₀ i =
      2 * ∑ i, (S i : ℂ) * u₀ i + ∑ i, (k i : ℂ) * u₀ i := by
    simp [two_mul, add_mul, Finset.sum_add_distrib]
    ring
  rw [hexp, exp_add]
  ring

end Canon

end
