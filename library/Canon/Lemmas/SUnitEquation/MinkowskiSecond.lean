/-
Minkowski's second theorem, in a weak form, for the lattice of `S`-integral points.
-/
import Canon.Lemmas.SUnitEquation.Chain
import Canon.Lemmas.SUnitEquation.Flag
import Canon.Lemmas.SUnitEquation.Minkowski

/-!
# Minkowski's second theorem, weak form

For a minimal chain of a box `A` with successive minima `μ 0 ≤ μ 1 ≤ …`, the product
`(∏ μ k) ^ s * ∏ A v i`, with `s` the number of places, is bounded by a constant that depends on
the forms only.  This follows from Minkowski's first theorem and flag domination: at each place
put the forms in the order given by flag domination along the chain, and multiply the bound of
the `j`-th form by a small constant times `μ j`.  A non-zero `S`-integral point of the new box,
in the span of the first `k + 1` points of the chain and not of the first `k`, would have all
its forms of the first `k + 1` places of the order small with respect to `μ k`, hence all its
forms, against the minimality of `μ k`.  So the new box has no non-zero point, and its volume is
below the constant of Minkowski's first theorem.

## Main results

* `SUnitEquation.exists_prod_mu_le_of_forall_exists_ne_zero_inBox`: the bound, from the
  conclusion of Minkowski's first theorem.
* `SUnitEquation.exists_prod_mu_le`: the bound.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Minkowski's second theorem, weak form, from the first.**  If every box of volume at least
`C₁` contains a non-zero `S`-integral point, then `(∏ μ k) ^ s * ∏ A v i` is bounded, over all
boxes `A` and all their minimal chains, `s` being the number of places. -/
theorem exists_prod_mu_le_of_forall_exists_ne_zero_inBox (L : Place K S → Matrix ι ι ℤ)
    (hL : ∀ v, (L v).det ≠ 0) {C₁ : ℝ}
    (hC₁ : ∀ A : Place K S → ι → ℝ, (∀ v i, 0 < A v i) → C₁ ≤ ∏ v, ∏ i, A v i →
      ∃ x : ι → K, x ≠ 0 ∧ InBox L A 1 x) :
    ∃ C₂ : ℝ, ∀ A : Place K S → ι → ℝ, (∀ v i, 0 < A v i) → ∀ c : MinimalChain L A,
      (∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i ≤ C₂ := by
  classical
  -- a constant above the constants of flag domination at all places
  set F : ℝ := ((Fintype.card ι - 1).factorial : ℝ) ^ ∑ v : Place K S, v.mult with hF
  have hfac : (1 : ℝ) ≤ ((Fintype.card ι - 1).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have hF1 : 1 ≤ F := one_le_pow₀ hfac
  have hFv : ∀ v : Place K S, ((Fintype.card ι - 1).factorial : ℝ) ^ v.mult ≤ F := fun v =>
    pow_le_pow_right₀ hfac
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
  set lam : ℝ := (2 * F)⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  have hFlam : F * lam = 1 / 2 := by
    rw [hlam]
    field_simp
  refine ⟨C₁ / (lam ^ Fintype.card ι) ^ Fintype.card (Place K S), fun A hA c => ?_⟩
  have hμ : ∀ k, 0 < c.mu k := c.mu_pos hL hA
  -- the order of the forms at each place, and the rescaled box
  choose τ hτ using fun v => exists_equiv_forall_formAbv_le L v c.pt (A v) (hA v)
  set A' : Place K S → ι → ℝ := fun v i => lam * c.mu ((τ v).symm i) * A v i with hA'
  have hA'pos : ∀ v i, 0 < A' v i := fun v i => mul_pos (mul_pos hlam0 (hμ _)) (hA v i)
  have hvol : ∏ v, ∏ i, A' v i = (lam ^ Fintype.card ι) ^ Fintype.card (Place K S) *
      ((∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i) := by
    have h1 : ∀ v, ∏ i, A' v i = lam ^ Fintype.card ι * (∏ k, c.mu k) * ∏ i, A v i := fun v => by
      simp only [hA', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [Equiv.prod_comp (τ v).symm c.mu]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  -- the rescaled box contains no non-zero point
  have hno : ¬∃ x : ι → K, x ≠ 0 ∧ InBox L A' 1 x := by
    rintro ⟨x, hx0, hxint, hxbox⟩
    -- the least level of the flag of the chain that contains `x`
    have hex : ∃ k, x ∈ c.flag k := ⟨Fintype.card ι, by
      rw [c.flag_card]
      exact Submodule.mem_top⟩
    obtain ⟨k, hxk, hkmin⟩ : ∃ k, x ∈ c.flag k ∧ ∀ k' < k, x ∉ c.flag k' :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k' hk' => Nat.find_min hex hk'⟩
    have hkM : k ≤ Fintype.card ι := by
      by_contra h
      refine hkmin _ (not_le.1 h) ?_
      rw [c.flag_card]
      exact Submodule.mem_top
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [c.flag_zero] at hxk
      exact hx0 ((Submodule.mem_bot K).1 hxk)
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hk₀ : k₀ < Fintype.card ι := hkM
    -- the place and the form where the gauge of `x` in the box `A` is attained
    have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hx0 (funext fun i => h.elim i)
    have : Nonempty (Place K S) := ⟨Sum.inl (Classical.arbitrary _)⟩
    obtain ⟨⟨v₀, i₀⟩, -, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Place K S × ι)) (fun p => formAbv L p.1 p.2 x / A p.1 p.2)
      Finset.univ_nonempty
    have hbox : InBox L A (formAbv L v₀ i₀ x / A v₀ i₀) x :=
      ⟨hxint, fun v i => (div_le_iff₀ (hA v i)).1 (hmax (v, i) (Finset.mem_univ _))⟩
    have hμt : c.mu ⟨k₀, hk₀⟩ ≤ formAbv L v₀ i₀ x / A v₀ i₀ :=
      c.le_of_notMem ⟨k₀, hk₀⟩ x _ hbox (hkmin k₀ (Nat.lt_succ_self _))
    -- flag domination at this place
    have hdom := hτ v₀ (k₀ + 1) x hxk (lam * c.mu ⟨k₀, hk₀⟩) (mul_nonneg hlam0.le (hμ _).le)
      (fun j hj => by
        have h1 := hxbox v₀ (τ v₀ j)
        simp only [hA', one_mul, Equiv.symm_apply_apply] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (c.mu_mono (show j ≤ ⟨k₀, hk₀⟩ from Nat.lt_succ_iff.1 hj)) hlam0.le) (hA _ _).le)) i₀
    have h2 : formAbv L v₀ i₀ x / A v₀ i₀ ≤
        ((Fintype.card ι - 1).factorial : ℝ) ^ v₀.mult * (lam * c.mu ⟨k₀, hk₀⟩) :=
      (div_le_iff₀ (hA v₀ i₀)).2 hdom
    have h3 : ((Fintype.card ι - 1).factorial : ℝ) ^ v₀.mult * (lam * c.mu ⟨k₀, hk₀⟩) ≤
        F * (lam * c.mu ⟨k₀, hk₀⟩) :=
      mul_le_mul_of_nonneg_right (hFv v₀) (mul_nonneg hlam0.le (hμ _).le)
    have h4 : F * (lam * c.mu ⟨k₀, hk₀⟩) = c.mu ⟨k₀, hk₀⟩ / 2 := by
      rw [← mul_assoc, hFlam]
      ring
    linarith [hμ ⟨k₀, hk₀⟩]
  have hlt : ∏ v, ∏ i, A' v i < C₁ := lt_of_not_ge fun h => hno (hC₁ A' hA'pos h)
  rw [hvol] at hlt
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Minkowski's second theorem, weak form.**  For the forms `L` there is a constant `C₂` such
that `(∏ μ k) ^ s * ∏ A v i ≤ C₂` for every box `A` and every minimal chain of it, `s` being the
number of places. -/
theorem exists_prod_mu_le (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0) :
    ∃ C₂ : ℝ, ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) → ∀ c : MinimalChain L A,
      (∏ k, c.mu k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i ≤ C₂ :=
  let ⟨_, h⟩ := exists_ne_zero_inBox L hL
  exists_prod_mu_le_of_forall_exists_ne_zero_inBox L hL h

end SUnitEquation
