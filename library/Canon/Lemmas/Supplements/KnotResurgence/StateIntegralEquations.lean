/-
The linear q-difference equations of the state integral of a datum.
-/
import Canon.KnotResurgence.QDifference
import Canon.KnotResurgence.StateIntegral
import Canon.Lemmas.Supplements.KnotResurgence.Continuation

/-!
# The linear q-difference equations of the state integral

The solutions of the linear q-difference equations of the state integral along a line are the common
solutions, in the sense of `QDifference.IsSolution`, of all equations that the state integral
satisfies wherever it has the values in the equation.

## Main results

* `Supplements.mem_qDifferenceSolutions_iff`
-/

noncomputable section

open Complex LaurentPolynomial

open scoped Real

namespace Supplements

open QDifference (IsSolution coefficientAt)

/-- The value of a Laurent polynomial as a sum of monomials. -/
theorem exists_eval₂_eq (p : ℤ[T;T⁻¹]) : ∃ (κ : Type) (_ : Fintype κ) (c k : κ → ℤ), ∀ q : ℂˣ,
    eval₂ (Int.castRingHom ℂ) q p = ∑ i, c i * (q : ℂ) ^ k i := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' h h' =>
    obtain ⟨κ, _, c, k, h⟩ := h
    obtain ⟨κ', _, c', k', h'⟩ := h'
    exact ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim k k', fun q => by simp [h, h']⟩
  | C_mul_T n a => exact ⟨Unit, inferInstance, fun _ => a, fun _ => n, fun q => by simp⟩

/-- A coefficient of a q-difference equation as a sum of monomials. -/
theorem exists_coefficientAt_eq (p : ℤ[T;T⁻¹][T;T⁻¹]) :
    ∃ (κ : Type) (_ : Fintype κ) (c k j : κ → ℤ), ∀ q x : ℂˣ,
      coefficientAt q x p = ∑ i, c i * (q : ℂ) ^ k i * (x : ℂ) ^ j i := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' h h' =>
    obtain ⟨κ, _, c, k, j, h⟩ := h
    obtain ⟨κ', _, c', k', j', h'⟩ := h'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim k k', Sum.elim j j', fun q x => ?_⟩
    rw [coefficientAt, map_add, ← coefficientAt, ← coefficientAt, h, h']
    simp
  | C_mul_T n a =>
    obtain ⟨κ, _, c, k, h⟩ := exists_eval₂_eq a
    refine ⟨κ, inferInstance, c, k, fun _ => n, fun q x => ?_⟩
    rw [coefficientAt, map_mul, eval₂_C, eval₂_T, h, Finset.sum_mul]
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {e : ι → ℤ} {q : ℂˣ}
  {y : ℤ → ℂ}

/-- The state integral has one value at most. -/
theorem eq_of_hasReducedValue {b s s' : ℂ} {l m : ι → ℤ} (h : D.HasReducedValue b l m s)
    (h' : D.HasReducedValue b l m s') : s = s' :=
  mul_left_cancel₀ (exp_ne_zero _) (StateIntegral.IsContinued.unique h.2 h'.2)

/-- An equation of the state integral with any finite index set. -/
theorem sum_eq_zero_of_mem (hy : y ∈ D.qDifferenceSolutions e (q : ℂ)) {κ : Type*} [Fintype κ]
    {c k j s : κ → ℤ} (h : ∀ (τ : UpperHalfPlane) (b : ℂ) (l m : ℤ) (v : κ → ℂ), b * b = τ →
      (∀ i, D.HasReducedValue b ((l + s i) • e) (m • e) (v i)) →
        ∑ i, c i * exp (2 * π * I * τ) ^ (k i + j i * l) * v i = 0) (l : ℤ) :
    ∑ i, c i * (q : ℂ) ^ (k i + j i * l) * y (l + s i) = 0 := by
  let f := Fintype.equivFin κ
  rw [← f.symm.sum_comp]
  refine hy _ (c ∘ f.symm) (k ∘ f.symm) (j ∘ f.symm) (s ∘ f.symm) (fun τ b l m v hb hv => ?_) l
  rw [← h τ b l m (v ∘ f) hb fun i => by simpa using hv (f i), ← f.symm.sum_comp]
  simp [Function.Periodic.qParam]

/-- **The solutions of the linear q-difference equations of the state integral** are the common
solutions of all equations that the state integral satisfies wherever it has the values in them. -/
theorem mem_qDifferenceSolutions_iff : y ∈ D.qDifferenceSolutions e (q : ℂ) ↔
    ∀ (r : ℕ) (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]),
      (∀ (τ : UpperHalfPlane) (b : ℂ) (p : ℂˣ), b * b = τ → (p : ℂ) = exp (2 * π * I * τ) →
        ∀ (l m : ℤ) (v : Fin (r + 1) → ℂ),
          (∀ j : Fin (r + 1), D.HasReducedValue b ((l + j) • e) (m • e) (v j)) →
            ∑ j, coefficientAt p (p ^ l) (a j) * v j = 0) → IsSolution a q y := by
  constructor
  · intro hy r a h m
    choose κ _ c k j hc using fun t => exists_coefficientAt_eq (a t)
    have key (p : ℂˣ) (l : ℤ) (v : Fin (r + 1) → ℂ) : ∑ t, coefficientAt p (p ^ l) (a t) * v t =
        ∑ i : Σ t, Option (κ t), ((i.2.elim 0 (c i.1) : ℤ) : ℂ) *
          (p : ℂ) ^ (i.2.elim 0 (k i.1) + i.2.elim 0 (j i.1) * l) * v i.1 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hc, Fintype.sum_option, Finset.sum_mul]
      simp only [Option.elim_none, Option.elim_some, Int.cast_zero, zero_mul, zero_add,
        Units.val_zpow_eq_zpow_val]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zpow_mul, mul_assoc (c t i : ℂ), ← zpow_add₀ p.ne_zero, mul_comm l]
    rw [key q m fun t => y (m + t)]
    refine sum_eq_zero_of_mem hy (s := fun i : Σ t, Option (κ t) => ((i.1 : ℕ) : ℤ))
      (fun τ b l m v hb hv => ?_) m
    have hv' (i : Σ t, Option (κ t)) : v i = v ⟨i.1, none⟩ :=
      eq_of_hasReducedValue (hv i) (hv ⟨i.1, none⟩)
    rw [← h τ b (Units.mk0 _ (exp_ne_zero _)) hb rfl l m (fun t => v ⟨t, none⟩)
      fun t => hv ⟨t, none⟩, key]
    exact Finset.sum_congr rfl fun i _ => by rw [hv' i]; rfl
  · intro hy n c k j s h l
    rcases isEmpty_or_nonempty (Fin n) with h₀ | h₀
    · simp
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min s
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max s
    let t (i : Fin n) : Fin ((s i₁ - s i₀).toNat + 1) :=
      ⟨(s i - s i₀).toNat, by have := hi₀ i; have := hi₁ i; lia⟩
    have ht (i : Fin n) : s i = s i₀ + (t i : ℕ) := by
      have := hi₀ i
      simp only [t]
      lia
    let a (u : Fin ((s i₁ - s i₀).toNat + 1)) : ℤ[T;T⁻¹][T;T⁻¹] :=
      ∑ i with t i = u, C (C (c i) * T (k i - j i * s i₀)) * T (j i)
    have key (p : ℂˣ) (l : ℤ) (v : Fin ((s i₁ - s i₀).toNat + 1) → ℂ) :
        ∑ u, coefficientAt p (p ^ (l + s i₀)) (a u) * v u =
          ∑ i, c i * (p : ℂ) ^ (k i + j i * l) * v (t i) := by
      rw [← Finset.sum_fiberwise _ t]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [coefficientAt, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, map_mul, eval₂_C, eval₂_T, eval₂_C_mul_T,
        show k i + j i * l = k i - j i * s i₀ + (l + s i₀) * j i by ring, zpow_add₀ p.ne_zero,
        ← mul_assoc, ← zpow_mul]
      simp
    have := hy _ a (fun τ b p hb hp l m v hv => ?_) (l + s i₀)
    · rw [key q l fun u => y (l + s i₀ + u)] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [ht, add_assoc]
    · have h₁ := key p (l - s i₀) v
      rw [sub_add_cancel] at h₁
      refine h₁.trans ?_
      have h₂ := h τ b (l - s i₀) m (v ∘ t) hb fun i => by
        have h₃ : l - s i₀ + s i = l + (t i : ℕ) := by
          have := ht i
          lia
        rw [h₃]
        exact hv (t i)
      simpa [Function.Periodic.qParam, hp] using h₂

end Supplements

end
