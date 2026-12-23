import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Averages of characters over a compact group

A character of a representation with scalar commutant satisfies
`∫ χ (g x g⁻¹ y) = χ x χ y / d` and `∫ χ b χ (b⁻¹ y) = χ y / d` for an invariant probability
measure. So a combination of such characters, scaled by `χ x₁ ⋯ χ xₛ / d ^ (s + 2h)`, is bounded
at one by its supremum on the products of conjugates of the `xᵢ` and `h` commutators.

## Main definitions

* `Canon.IsAveragingCharacter`

## Main results

* `Canon.isAveragingCharacter_trace`, `Canon.IsAveragingCharacter.pi`
* `Canon.norm_sum_mul_prod_le`
-/

open MeasureTheory

namespace Canon

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A continuous function of value `d` at one with the averaging identities of the character of
a representation of dimension `d` with scalar commutant; multiples by `-1` and zero are allowed. -/
structure IsAveragingCharacter (μ : Measure G) (χ : G → ℂ) (d : ℂ) : Prop where
  continuous : Continuous χ
  map_one : χ 1 = d
  integral_conj : ∀ x y : G, ∫ g, χ (g * x * g⁻¹ * y) ∂μ = χ x * χ y / d
  integral_mul_inv : ∀ y : G, ∫ b, χ b * χ (b⁻¹ * y) ∂μ = χ y / d

section Trace

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] {d : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℂ}

omit [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
theorem integrable_of_continuous_compactSpace {f : G → ℂ} (hf : Continuous f) : Integrable f μ := by
  simpa using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

/-- The average of `ρ g X ρ g⁻¹` is the scalar of trace `X`. -/
theorem integral_conj_entry (hρ : Continuous ρ) (hd : 0 < d)
    (hirr : ∀ A, (∀ g, Commute A (ρ g)) → ∃ c : ℂ, A = c • 1)
    (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ∫ g, (ρ g * X * ρ g⁻¹) i j ∂μ = if i = j then X.trace / d else 0 := by
  classical
  have hc : ∀ i j, Integrable (fun g => (ρ g * X * ρ g⁻¹) i j) μ := fun i j =>
    integrable_of_continuous_compactSpace (Continuous.matrix_elem
      ((hρ.matrix_mul continuous_const).matrix_mul (hρ.comp continuous_inv)) i j)
  let A : Matrix (Fin d) (Fin d) ℂ := .of fun i j => ∫ g, (ρ g * X * ρ g⁻¹) i j ∂μ
  have hA : ∀ g, Commute A (ρ g) := fun h => by
    ext i k
    have e1 : (A * ρ h) i k = ∫ g, (ρ g * X * ρ g⁻¹ * ρ h) i k ∂μ := by
      simp only [A, Matrix.mul_apply, Matrix.of_apply, ← integral_mul_const]
      rw [integral_finsetSum _ fun l _ => ?_]
      simpa [Matrix.mul_apply] using (hc i l).mul_const (ρ h l k)
    have e2 : (ρ h * A) i k = ∫ g, (ρ h * (ρ g * X * ρ g⁻¹)) i k ∂μ := by
      simp only [A, Matrix.mul_apply, Matrix.of_apply, ← integral_const_mul]
      rw [integral_finsetSum _ fun l _ => ?_]
      simpa [Matrix.mul_apply] using (hc l k).const_mul (ρ h i l)
    rw [e1, e2, ← integral_mul_left_eq_self (fun g => (ρ g * X * ρ g⁻¹ * ρ h) i k) h]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [_root_.mul_inv_rev, map_mul, mul_assoc]
    rw [← map_mul ρ h⁻¹ h, inv_mul_cancel, ρ.map_one, mul_one]
  obtain ⟨c, hAc⟩ := hirr A hA
  have htr : ∑ l, A l l = X.trace := by
    simp only [A, Matrix.of_apply]
    rw [← integral_finsetSum _ fun l _ => by simpa using hc l l]
    have : ∀ g, ∑ l, (ρ g * X * ρ g⁻¹) l l = X.trace := fun g => by
      show (ρ g * X * ρ g⁻¹).trace = X.trace
      rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, ρ.map_one, one_mul]
    simp [this]
  have hc' : c = X.trace / d := by
    rw [eq_div_iff (by exact_mod_cast hd.ne'), ← htr, hAc]
    simp [mul_comm]
  show A i j = _
  rw [hAc, hc', Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The trace of a representation with scalar commutant is an averaging character. -/
theorem isAveragingCharacter_trace (hρ : Continuous ρ) (hd : 0 < d)
    (hirr : ∀ A, (∀ g, Commute A (ρ g)) → ∃ c : ℂ, A = c • 1) :
    IsAveragingCharacter μ (fun g => (ρ g).trace) (d : ℂ) where
  continuous := hρ.matrix_trace
  map_one := by simp
  integral_conj x y := by
    have hint : ∀ i l, Integrable (fun g => (ρ g * ρ x * ρ g⁻¹) i l * ρ y l i) μ := fun i l =>
      (integrable_of_continuous_compactSpace (Continuous.matrix_elem
        ((hρ.matrix_mul continuous_const).matrix_mul (hρ.comp continuous_inv)) i l)).mul_const _
    simp only [map_mul, Matrix.trace, Matrix.diag_apply]
    simp_rw [Matrix.mul_apply (N := ρ y)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hint i l]
    simp_rw [integral_finsetSum _ fun l _ => hint _ l, integral_mul_const,
      integral_conj_entry hρ hd hirr, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Matrix.trace, Matrix.diag_apply]
    rw [← Finset.mul_sum, div_mul_eq_mul_div]
  integral_mul_inv y := by
    have hint : ∀ i k l : Fin d, Integrable (fun b => ρ b i i * ρ b⁻¹ k l * ρ y l k) μ :=
      fun i k l => (integrable_of_continuous_compactSpace ((hρ.matrix_elem i i).mul
        ((hρ.comp continuous_inv).matrix_elem k l))).mul_const _
    have e : ∀ i k l : Fin d,
        ∫ b, ρ b i i * ρ b⁻¹ k l ∂μ = if i = l ∧ i = k then (d : ℂ)⁻¹ else 0 := by
      intro i k l
      have := integral_conj_entry hρ hd hirr (μ := μ) (Matrix.single i k (1 : ℂ)) i l
      have e' : ∀ b, (ρ b * Matrix.single i k (1 : ℂ) * ρ b⁻¹) i l = ρ b i i * ρ b⁻¹ k l := by
        intro b
        rw [Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hm => ?_) (by simp)]
        · rw [Matrix.mul_single_apply_same, mul_one]
        · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hm, zero_mul]
      simp only [e'] at this
      rw [this]
      rcases eq_or_ne i k with rfl | hik
      · simp [Matrix.trace_single_eq_same]
      · simp [Matrix.trace_single_eq_of_ne _ _ _ hik, hik]
    simp only [map_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul, ← mul_assoc]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_finsetSum _ fun i _ => hint i k l]
    simp_rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hint i _ l,
      integral_finsetSum _ fun i _ => hint i _ _, integral_mul_const, e, ite_mul, zero_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hl => Finset.sum_eq_zero fun i _ =>
        if_neg fun h => hl (h.1.symm.trans h.2)) (by simp),
      Finset.sum_eq_single k (fun i _ hi => if_neg fun h => hi h.1) (by simp), if_pos ⟨rfl, rfl⟩,
      inv_mul_eq_div]

end Trace

theorem IsAveragingCharacter.neg {μ : Measure G} {χ : G → ℂ} {d : ℂ}
    (h : IsAveragingCharacter μ χ d) : IsAveragingCharacter μ (-χ) (-d) where
  continuous := h.continuous.neg
  map_one := by simp [h.map_one]
  integral_conj x y := by
    simp only [Pi.neg_apply, integral_neg, h.integral_conj]
    ring
  integral_mul_inv y := by
    simp only [Pi.neg_apply, neg_mul_neg, h.integral_mul_inv]
    ring

theorem IsAveragingCharacter.zero (μ : Measure G) :
    IsAveragingCharacter μ (fun _ => 0) 0 where
  continuous := continuous_const
  map_one := rfl
  integral_conj x y := by simp
  integral_mul_inv y := by simp

/-- The product of averaging characters of finitely many groups is one of their product. -/
theorem IsAveragingCharacter.pi {κ : Type*} [Fintype κ] {H : κ → Type*} [∀ j, Group (H j)]
    [∀ j, TopologicalSpace (H j)] [∀ j, MeasurableSpace (H j)] {μ : ∀ j, Measure (H j)}
    [∀ j, SigmaFinite (μ j)] {χ : ∀ j, H j → ℂ} {d : κ → ℂ}
    (h : ∀ j, IsAveragingCharacter (μ j) (χ j) (d j)) :
    IsAveragingCharacter (Measure.pi μ) (fun g => ∏ j, χ j (g j)) (∏ j, d j) where
  continuous := continuous_finsetProd _ fun j _ => (h j).continuous.comp (continuous_apply j)
  map_one := by simp [(h _).map_one]
  integral_conj x y := by
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [integral_fintype_prod_eq_prod (f := fun j g => χ j (g * x j * g⁻¹ * y j))]
    simp_rw [(h _).integral_conj, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  integral_mul_inv y := by
    simp only [Pi.mul_apply, Pi.inv_apply, ← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod (f := fun j b => χ j b * χ j (b⁻¹ * y j))]
    simp_rw [(h _).integral_mul_inv, Finset.prod_div_distrib]

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ]

/-- A combination of averaging characters scaled by their values at the `xᵢ` is bounded by its
supremum on products of conjugates of the `xᵢ` and commutators. -/
theorem norm_sum_mul_prod_le {N : Type*} {F : Finset N} {χ : N → G → ℂ} {d : N → ℂ}
    (hχ : ∀ v ∈ F, IsAveragingCharacter μ (χ v) (d v)) {C : ℝ} :
    ∀ (s h : ℕ) (x : Fin s → G) (c : N → ℂ) (y : G),
      (∀ (g : Fin s → G) (a b : Fin h → G), ‖∑ v ∈ F, c v * χ v
        ((List.ofFn fun i => g i * x i * (g i)⁻¹).prod *
          (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * y)‖ ≤ C) →
      ‖∑ v ∈ F, c v * (∏ i, χ v (x i)) / (d v) ^ (s + 2 * h) * χ v y‖ ≤ C := by
  intro s
  induction s with
  | zero =>
    intro h
    induction h with
    | zero => exact fun x c y hb => by simpa using hb ![] ![] ![]
    | succ h ih =>
      intro x c y hb
      have key : ∀ (c : N → ℂ) (z : G), ‖∑ v ∈ F, c v / (d v) ^ 2 * χ v z‖ ≤
          ⨆ p : G × G, ‖∑ v ∈ F, c v * χ v (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * z)‖ := by
        intro c z
        have hcont : ∀ v ∈ F, Continuous fun p : G × G =>
            χ v (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * z) := fun v hv =>
          (hχ v hv).continuous.comp (by fun_prop)
        have hbdd : BddAbove (Set.range fun p : G × G =>
            ‖∑ v ∈ F, c v * χ v (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * z)‖) := (isCompact_range
          (continuous_finsetSum _ fun v hv => continuous_const.mul (hcont v hv)).norm).bddAbove
        have hia : ∀ b, ∀ v ∈ F, Integrable (fun a => c v * χ v (a * b * a⁻¹ * (b⁻¹ * z))) μ :=
          fun b v hv => (integrable_of_continuous_compactSpace
            ((hχ v hv).continuous.comp (by fun_prop))).const_mul _
        have hib : ∀ v ∈ F, Integrable (fun b => c v * (χ v b * χ v (b⁻¹ * z) / d v)) μ :=
          fun v hv => (((integrable_of_continuous_compactSpace ((hχ v hv).continuous.mul
            ((hχ v hv).continuous.comp (by fun_prop : Continuous fun b : G => b⁻¹ * z)))).div_const
              _).const_mul _)
        have e : ∑ v ∈ F, c v / (d v) ^ 2 * χ v z =
            ∫ b, ∫ a, ∑ v ∈ F, c v * χ v (a * b * a⁻¹ * b⁻¹ * z) ∂μ ∂μ := by
          have e1 : ∀ b, ∫ a, ∑ v ∈ F, c v * χ v (a * b * a⁻¹ * b⁻¹ * z) ∂μ =
              ∑ v ∈ F, c v * (χ v b * χ v (b⁻¹ * z) / d v) := fun b => by
            simp only [mul_assoc _ b⁻¹ z]
            rw [integral_finsetSum _ (hia b)]
            exact Finset.sum_congr rfl fun v hv => by
              rw [integral_const_mul, (hχ v hv).integral_conj]
          simp only [e1]
          rw [integral_finsetSum _ hib]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [integral_const_mul, integral_div, (hχ v hv).integral_mul_inv]
          ring
        rw [e]
        refine (norm_integral_le_of_norm_le_const (.of_forall fun b =>
          norm_integral_le_of_norm_le_const (.of_forall fun a => le_ciSup hbdd (a, b)))).trans ?_
        simp
      have := ih x (fun v => c v / (d v) ^ 2) y fun g a b => by
        refine (le_of_eq_of_le rfl (key c _)).trans (ciSup_le fun p => ?_)
        simpa [List.ofFn_succ, mul_assoc] using hb g (Fin.cons p.1 a) (Fin.cons p.2 b)
      refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun v _ => ?_)) this
      rw [show 0 + 2 * (h + 1) = 2 + (0 + 2 * h) by ring, pow_add]
      ring
  | succ s ih =>
    intro h x c y hb
    let c' : N → ℂ := fun v => c v * χ v (x 0) / d v
    have := ih h (Fin.tail x) c' y fun g a b => by
      set z := (List.ofFn fun i => g i * Fin.tail x i * (g i)⁻¹).prod *
        (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * y
      have e : ∑ v ∈ F, c' v * χ v z =
          ∫ g₀, ∑ v ∈ F, c v * χ v (g₀ * x 0 * g₀⁻¹ * z) ∂μ := by
        have hint : ∀ v ∈ F, Integrable (fun g₀ => c v * χ v (g₀ * x 0 * g₀⁻¹ * z)) μ :=
          fun v hv => (integrable_of_continuous_compactSpace
            ((hχ v hv).continuous.comp (by fun_prop))).const_mul _
        rw [integral_finsetSum _ hint]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [integral_const_mul, (hχ v hv).integral_conj]
        ring
      rw [e]
      refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun g₀ => ?_)).trans (by simp)
      simpa [z, List.ofFn_succ, Fin.tail, mul_assoc] using hb (Fin.cons g₀ g) a b
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun v _ => ?_)) this
    rw [Fin.prod_univ_succ, show s + 1 + 2 * h = 1 + (s + 2 * h) by ring, pow_add, pow_one]
    simp only [c', Fin.tail]
    ring

end Canon
