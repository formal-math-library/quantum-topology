import Canon.Lemmas.SUnitEquation.Roth.Induction
import Canon.Lemmas.NumberTheory.Roth.RootHeight

/-!
# Roth's lemma at points of a number field

Roth's lemma for a polynomial with integer coefficients at a point with coordinates in a number
field `K`: `Roth.not_weightedOrderGE_translate`. It is the abstract form of the lemma
(`SUnitEquation.exists_weight_le_coeff_translate_ne_zero`) for the integers with the usual
absolute value and the field `K`; the hypothesis on polynomials in one variable is the bound
`Polynomial.mulHeight₁_pow_rootMultiplicity_le` for the height of a multiple root.
-/

open Finsupp

namespace MvPolynomial

/-- Translations commute with renaming the variables. -/
theorem translate_rename {σ τ R : Type*} [CommRing R] (g : σ → τ) (ξ : τ → R)
    (Q : MvPolynomial σ R) : translate ξ (rename g Q) = rename g (translate (ξ ∘ g) Q) := by
  have h : (translate ξ).comp (rename g) = (rename g).comp (translate (ξ ∘ g)) := by
    refine algHom_ext fun i => ?_
    simp [translate]
  exact congrArg (fun f => f Q) h

/-- The `ℓ¹`-norm of a polynomial with integer coefficients bounded by `B` and degree at most
`ρ h` in the variable `h` is at most `2 ^ (∑ h, ρ h) * B`. -/
theorem lOneNorm_le_two_pow_mul {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) (ρ : Fin m → ℕ)
    (hdeg : ∀ h, degreeOf h Q ≤ ρ h) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ γ, |((coeff γ Q : ℤ) : ℝ)| ≤ B) :
    lOneNorm (normRingSeminorm ℤ) Q ≤ 2 ^ (∑ h, ρ h) * B := by
  classical
  have hbox : Q.support ⊆ Finset.Iic (equivFunOnFinite.symm ρ) := by
    intro L hL
    rw [Finset.mem_Iic]
    intro h
    exact (monomial_le_degreeOf h hL).trans (hdeg h)
  have hcard : (Finset.Iic (equivFunOnFinite.symm ρ)).card ≤ 2 ^ ∑ h, ρ h := by
    rw [Finsupp.card_Iic, ← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod' fun i _ => ?_).trans
      (Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
        fun i _ _ => Nat.one_le_two_pow)
    rw [Nat.card_Iic]
    exact Nat.lt_two_pow_self
  calc lOneNorm (normRingSeminorm ℤ) Q
      = ∑ L ∈ Q.support, (normRingSeminorm ℤ) (coeff L Q) := rfl
    _ ≤ ∑ _L ∈ Q.support, B := Finset.sum_le_sum fun L _ => by
        have h1 : (normRingSeminorm ℤ) (coeff L Q) = |((coeff L Q : ℤ) : ℝ)| :=
          Int.norm_eq_abs _
        rw [h1]
        exact hB L
    _ = Q.support.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (∑ h, ρ h) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact_mod_cast (Finset.card_le_card hbox).trans hcard

end MvPolynomial

namespace Roth

open MvPolynomial

/-- The hypothesis on polynomials in one variable of the abstract form of Roth's lemma, for
the integers and a point `x` of a number field `K`, with `lam = log H(x) / [K : ℚ]`. -/
theorem mul_log_mulHeight₁_div_le {K : Type*} [Field K] [NumberField K] (x : K)
    (w : Polynomial ℤ) (hw : w ≠ 0) (μ : ℕ)
    (h : (Polynomial.X - Polynomial.C x) ^ μ ∣ w.map (Int.castRingHom K)) :
    μ * (Real.log (Height.mulHeight₁ x) / Module.finrank ℚ K) ≤
      2 * Real.log (Polynomial.lOneNorm (normRingSeminorm ℤ) w) + 4 * w.natDegree := by
  set d : ℕ := Module.finrank ℚ K with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set B : ℝ := Polynomial.lOneNorm (normRingSeminorm ℤ) w with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun e _ => apply_nonneg (normRingSeminorm ℤ) (w.coeff e)
  have hcoeff : ∀ i, |((w.coeff i : ℤ) : ℝ)| ≤ B := by
    intro i
    by_cases hi : i ∈ w.support
    · have h1 := Finset.single_le_sum (f := fun e => (normRingSeminorm ℤ) (w.coeff e))
        (fun e _ => apply_nonneg _ _) hi
      have h2 : (normRingSeminorm ℤ) (w.coeff i) = |((w.coeff i : ℤ) : ℝ)| := Int.norm_eq_abs _
      rw [← h2]
      exact h1
    · rw [Polynomial.notMem_support_iff.1 hi, Int.cast_zero, abs_zero]
      exact hB0
  have hB1 : 1 ≤ B := by
    obtain ⟨i, hi⟩ : ∃ i, w.coeff i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw (Polynomial.ext fun i => by simpa using hcon i)
    refine le_trans ?_ (hcoeff i)
    have h1 : (1 : ℤ) ≤ |w.coeff i| := Int.one_le_abs hi
    exact_mod_cast h1
  have hwK : w.map (Int.castRingHom K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hw
  have hμ : μ ≤ Polynomial.rootMultiplicity x (w.map (Int.castRingHom K)) :=
    (Polynomial.le_rootMultiplicity_iff hwK).2 h
  have hH1 : 1 ≤ Height.mulHeight₁ x := Height.one_le_mulHeight₁ x
  have hRB := Polynomial.mulHeight₁_pow_rootMultiplicity_le w hw x B hcoeff
  have h1 : Height.mulHeight₁ x ^ μ ≤ (Real.sqrt (w.natDegree + 1) * B) ^ d :=
    (pow_le_pow_right₀ hH1 hμ).trans hRB
  have hn0 : (0 : ℝ) ≤ w.natDegree := Nat.cast_nonneg _
  have hsq : 0 < Real.sqrt (w.natDegree + 1) := Real.sqrt_pos.2 (by linarith)
  have h2 : (μ : ℝ) * Real.log (Height.mulHeight₁ x) ≤
      d * (Real.log (w.natDegree + 1) / 2 + Real.log B) := by
    have h3 := Real.log_le_log (pow_pos (by linarith) μ) h1
    rw [Real.log_pow, Real.log_pow, Real.log_mul hsq.ne' (by linarith),
      Real.log_sqrt (by linarith)] at h3
    exact h3
  have h4 : Real.log ((w.natDegree : ℝ) + 1) ≤ w.natDegree := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (w.natDegree : ℝ) + 1 by linarith)
    linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have h5 : (μ : ℝ) * Real.log (Height.mulHeight₁ x) ≤
      d * (2 * Real.log B + 4 * w.natDegree) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hd0.le)
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hd0]
  linarith

/-- The usual absolute value of the integers, as a ring seminorm, is at least `1` on the
non-zero integers. -/
theorem one_le_normRingSeminorm_int (a : ℤ) (ha : a ≠ 0) : 1 ≤ (normRingSeminorm ℤ) a := by
  have h1 : (normRingSeminorm ℤ) a = |((a : ℤ) : ℝ)| := Int.norm_eq_abs _
  rw [h1]
  exact_mod_cast Int.one_le_abs ha

/-- The logarithm of the `ℓ¹`-norm of a non-zero polynomial with integer coefficients bounded
by `B` and of degree at most `ρ h` in the variable `h`. -/
theorem log_lOneNorm_le {m : ℕ} (G : MvPolynomial (Fin m) ℤ) (hG : G ≠ 0) (ρ : Fin m → ℕ)
    (hdeg : ∀ h, degreeOf h G ≤ ρ h) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ γ, |((coeff γ G : ℤ) : ℝ)| ≤ B) :
    Real.log (lOneNorm (normRingSeminorm ℤ) G) ≤ (∑ h, (ρ h : ℝ)) + Real.log B := by
  have hnorm := lOneNorm_le_two_pow_mul G ρ hdeg (by linarith) hB
  have hnorm1 : 1 ≤ lOneNorm (normRingSeminorm ℤ) G :=
    one_le_lOneNorm one_le_normRingSeminorm_int hG
  have h1 := Real.log_le_log (by linarith) hnorm
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : ((∑ h, ρ h : ℕ) : ℝ) = ∑ h, (ρ h : ℝ) := by push_cast; rfl
  rw [h4] at h1
  have h5 : (0 : ℝ) ≤ ∑ h, (ρ h : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h6 : (∑ h, (ρ h : ℝ)) * Real.log 2 ≤ ∑ h, (ρ h : ℝ) := by
    calc (∑ h, (ρ h : ℝ)) * Real.log 2 ≤ (∑ h, (ρ h : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h2 h5
      _ = ∑ h, (ρ h : ℝ) := mul_one _
  linarith

/-- Degrees that decrease by a factor `σ ≤ 1` are largest at the first variable. -/
theorem le_of_forall_succ_le_mul {m : ℕ} {σ : ℝ} (hσ : σ ≤ 1) (r : Fin m → ℕ)
    (hrr : ∀ h h' : Fin m, (h : ℕ) + 1 = h' → (r h' : ℝ) ≤ σ * r h) (h h₀ : Fin m)
    (h0 : (h₀ : ℕ) = 0) : (r h : ℝ) ≤ r h₀ := by
  obtain ⟨i, hi⟩ := h
  induction i with
  | zero =>
    have : (⟨0, hi⟩ : Fin m) = h₀ := Fin.ext h0.symm
    rw [this]
  | succ i ih =>
    have h1 := hrr ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
    have h2 := ih (by omega)
    have h3 : (0 : ℝ) ≤ r ⟨i, by omega⟩ := Nat.cast_nonneg _
    have h4 : σ * (r ⟨i, by omega⟩ : ℝ) ≤ 1 * r ⟨i, by omega⟩ :=
      mul_le_mul_of_nonneg_right hσ h3
    linarith

/-- (RP) **Roth's lemma** for a polynomial with integer coefficients at a point with coordinates
in a number field `K`. For `m` variables and `ε > 0` there are `σ < 1` and `C` such that a
non-zero `F` of degree at most `r h` in the variable `h`, `r (h + 1) ≤ σ * r h`, with
coefficients bounded by `B`, has index less than `ε` at every point `ξ` with
`C * (log B + r 0) ≤ r h * log (H (ξ h))` for all `h`. -/
theorem not_weightedOrderGE_translate (K : Type*) [Field K] [NumberField K] (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (r : Fin m → ℕ), (∀ h, 0 < r h) →
        (∀ h h' : Fin m, (h : ℕ) + 1 = h' → (r h' : ℝ) ≤ σ * r h) →
        ∀ (F : MvPolynomial (Fin m) ℤ), F ≠ 0 → (∀ h, F.degreeOf h ≤ r h) →
        ∀ B : ℝ, 1 ≤ B → (∀ γ, |((F.coeff γ : ℤ) : ℝ)| ≤ B) →
        ∀ ξ : Fin m → K,
        (∀ h h₀ : Fin m, (h₀ : ℕ) = 0 →
          C * (Real.log B + r h₀) ≤ r h * Real.log (Height.mulHeight₁ (ξ h))) →
        ¬ MvPolynomial.WeightedOrderGE (fun h => 1 / (r h : ℝ))
          (MvPolynomial.translate ξ (MvPolynomial.map (Int.castRingHom K) F)) ε := by
  set d : ℕ := Module.finrank ℚ K with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set η : ℝ := min (ε / (6 * m + 1)) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hηε : 3 * m * η < ε := by
    have h1 : η ≤ ε / (6 * m + 1) := min_le_left _ _
    have h2 : 3 * m * η ≤ 3 * m * (ε / (6 * m + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 3 * m * (ε / (6 * m + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  set ω : ℝ := η ^ 2 ^ m with hω_def
  have hω : 0 < ω := pow_pos hη _
  have hω1 : ω < 1 := by
    have h1 : ω ≤ η ^ 1 := pow_le_pow_of_le_one hη.le (by linarith) Nat.one_le_two_pow
    rw [pow_one] at h1
    linarith
  set M : ℝ := 4 * (1 + m + 4 * m ^ 2) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨ω, hω, hω1, M * d / ω, by positivity, ?_⟩
  intro r hr hrr F hF hdeg B hB1 hB ξ hht hW
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  -- the reindexed data: the abstract lemma wants increasing degrees
  have hrev : Function.Injective (Fin.rev : Fin m → Fin m) := Fin.rev_injective
  have hdeg' : ∀ k, degreeOf k (rename Fin.rev F) ≤ r (Fin.rev k) := fun k => by
    have h1 := degreeOf_rename_of_injective (p := F) hrev (Fin.rev k)
    rw [Fin.rev_rev] at h1
    rw [h1]
    exact hdeg _
  have hcoeff' : ∀ γ, |((coeff γ (rename Fin.rev F) : ℤ) : ℝ)| ≤ B := fun γ => by
    have h1 : γ = (γ.mapDomain Fin.rev).mapDomain Fin.rev := by
      rw [← mapDomain_comp]
      have : (Fin.rev ∘ Fin.rev : Fin m → Fin m) = id := funext fun i => Fin.rev_rev i
      rw [this, mapDomain_id]
    rw [h1, coeff_rename_mapDomain _ hrev]
    exact hB _
  have hsumrev : ∑ k : Fin m, (r (Fin.rev k) : ℝ) = ∑ h : Fin m, (r h : ℝ) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun k => rfl
  have hne' : rename Fin.rev F ≠ 0 := fun h0 =>
    hF (rename_injective _ hrev (h0.trans (map_zero _).symm))
  have hht' : ∀ k : Fin m, 4 * (Real.log (lOneNorm (normRingSeminorm ℤ) (rename Fin.rev F)) +
      4 * m * ∑ k' : Fin m, (r (Fin.rev k') : ℝ)) ≤
        ω * r (Fin.rev k) * (Real.log (Height.mulHeight₁ (ξ (Fin.rev k))) / d) := by
    intro k
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact k.elim0
    set h₀ : Fin m := ⟨0, hm⟩ with hh₀
    have hr0 : (1 : ℝ) ≤ r h₀ := by exact_mod_cast hr h₀
    have hsum : ∑ h : Fin m, (r h : ℝ) ≤ m * r h₀ := by
      calc ∑ h : Fin m, (r h : ℝ) ≤ ∑ _h : Fin m, (r h₀ : ℝ) :=
            Finset.sum_le_sum fun h _ => le_of_forall_succ_le_mul hω1.le r hrr h h₀ rfl
        _ = m * r h₀ := by simp
    have hlog := log_lOneNorm_le (rename Fin.rev F) hne' (fun k => r (Fin.rev k)) hdeg' hB1
      hcoeff'
    rw [hsumrev] at hlog ⊢
    have hmain := hht (Fin.rev k) h₀ rfl
    rw [div_mul_eq_mul_div, div_le_iff₀ hω] at hmain
    have h6 : ω * r (Fin.rev k) * (Real.log (Height.mulHeight₁ (ξ (Fin.rev k))) / d) =
        r (Fin.rev k) * Real.log (Height.mulHeight₁ (ξ (Fin.rev k))) * ω / d := by ring
    rw [h6, le_div_iff₀ hd0]
    have h8 : 4 * (m : ℝ) * ∑ h, (r h : ℝ) ≤ 4 * m * (m * r h₀) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h9 : 0 ≤ (m : ℝ) * Real.log B := by positivity
    have h10 : 0 ≤ (m : ℝ) ^ 2 * Real.log B := by positivity
    have h7 : 4 * (Real.log (lOneNorm (normRingSeminorm ℤ) (rename Fin.rev F)) +
        4 * m * ∑ h, (r h : ℝ)) ≤ M * (Real.log B + r h₀) := by
      rw [hM]
      linarith
    calc 4 * (Real.log (lOneNorm (normRingSeminorm ℤ) (rename Fin.rev F)) +
          4 * m * ∑ h, (r h : ℝ)) * d ≤ M * (Real.log B + r h₀) * d :=
          mul_le_mul_of_nonneg_right h7 hd0.le
      _ = M * d * (Real.log B + r h₀) := by ring
      _ ≤ r (Fin.rev k) * Real.log (Height.mulHeight₁ (ξ (Fin.rev k))) * ω := hmain
  obtain ⟨s, hs, hc⟩ := SUnitEquation.exists_weight_le_coeff_translate_ne_zero
    (normRingSeminorm ℤ) (le_of_eq (norm_one (α := ℤ))) one_le_normRingSeminorm_int
    (Int.castRingHom K) (RingHom.injective_int _) (le_refl (4 : ℝ)) m
    (fun k => ξ (Fin.rev k))
    (fun k => Real.log (Height.mulHeight₁ (ξ (Fin.rev k))) / d)
    (fun k w hw μ hdvd => mul_log_mulHeight₁_div_le (ξ (Fin.rev k)) w hw μ hdvd)
    hη hω (le_refl _) (fun k => r (Fin.rev k)) (fun k => hr _)
    (fun k k' hk => hrr (Fin.rev k') (Fin.rev k) (by
      have h1 := k.isLt
      have h2 := k'.isLt
      simp only [Fin.val_rev]
      omega))
    (rename Fin.rev F) hne' hdeg' hht'
  -- back to the original order of the variables
  have hc' : coeff (s.mapDomain Fin.rev) (translate ξ (map (Int.castRingHom K) F)) ≠ 0 := by
    have h1 : translate (fun k => ξ (Fin.rev k)) (map (Int.castRingHom K) (rename Fin.rev F)) =
        rename Fin.rev (translate ξ (map (Int.castRingHom K) F)) := by
      have h0 : (fun k => ξ (Fin.rev k)) ∘ Fin.rev = ξ := funext fun k => by
        simp only [Function.comp_apply, Fin.rev_rev]
      rw [map_rename, translate_rename, h0]
    rw [h1] at hc
    have h2 : s = (s.mapDomain Fin.rev).mapDomain Fin.rev := by
      rw [← mapDomain_comp]
      have : (Fin.rev ∘ Fin.rev : Fin m → Fin m) = id := funext fun i => Fin.rev_rev i
      rw [this, mapDomain_id]
    rw [h2, coeff_rename_mapDomain _ hrev] at hc
    exact hc
  have hwt : weight (fun h => 1 / (r h : ℝ)) (s.mapDomain Fin.rev) =
      weight (fun k => (1 : ℝ) / r (Fin.rev k)) s := by
    rw [weight_eq_sum, weight_eq_sum]
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_).symm
    have h1 : (s.mapDomain Fin.rev) (Fin.rev k) = s k := mapDomain_apply hrev s k
    simp only [Fin.revPerm_apply, h1]
  have h3 := hW _ (MvPolynomial.mem_support_iff.2 hc')
  rw [hwt] at h3
  linarith

end Roth
