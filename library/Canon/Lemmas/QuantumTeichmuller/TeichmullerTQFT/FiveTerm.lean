/-
The local five-term identity of the tetrahedral weights.
-/
import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Edges
import Canon.QuantumTeichmuller.PartitionFunction

/-!
# The local five-term identity

For the five tetrahedra of a shaped 3-2 move the product of the weights of the three around the
edge, integrated over the one variable left free by the delta factors, is
`exp (-πi(b + b⁻¹)² D / 4)` times the product of the weights of the other two, `D` being the change
of the level.

## Main results

* `QuantumTeichmuller.integral_fiveTerm`
-/

open MeasureTheory Complex StateIntegral
open QuantumTeichmuller.OrderedTriangulation
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {b : ℝ}

/-- Conjugation changes the sign of a factor. -/
theorem conj_tetCore (hb : 0 < b) {β : Fin 5 → Fin 3 → ℝ} {r : Fin 5} (hr : |1 - β r 0| < 1)
    (e : ℤˣ) (Z : Fin 5 → Fin 5 → ℝ) :
    starRingEnd ℂ (tetCore b β e r Z) = tetCore b β (-e) r Z := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp only [tetCore, show ((-1 : ℤˣ) = 1) ↔ False by decide, neg_neg, if_true, if_false]
  · exact conj_phiDen hb hr _ _ _
  · rw [← conj_phiDen hb hr, conj_conj]

/-- Negating the values negates their sum at an edge. -/
theorem fiveAngle_neg (a i j : Fin 5) (v : Fin 3 → ℝ) :
    fiveAngle a i j (fun k => -v k) = -fiveAngle a i j v := by
  rw [fiveAngle, fiveAngle, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

/-- The phase changes its sign with the orientation. -/
theorem localPhase_neg (b : ℝ) (β : Fin 5 → Fin 3 → ℝ) (σ : ℤˣ) (a a' a'' p q : Fin 5) :
    localPhase b β (-σ) a a' a'' p q = -localPhase b β σ a a' a'' p q := by
  simp only [localPhase, levelChange, signedWeightAngle, neg_mul, neg_neg, Units.val_neg,
    Int.cast_neg, fiveAngle_neg]
  ring

/-- The identity for one orientation gives it for the other. -/
theorem LocalFiveTerm.neg (hb : 0 < b) {β : Fin 5 → Fin 3 → ℝ} {σ : ℤˣ} {a a' a'' p q : Fin 5}
    (hβ : ∀ r, |1 - β r 0| < 1) (h : LocalFiveTerm b β σ a a' a'' p q) :
    LocalFiveTerm b β (-σ) a a' a'' p q := by
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have := congrArg (starRingEnd ℂ) (h Z Z' hZ hZ' hext ht hrow hrow')
  rw [← integral_conj] at this
  simpa only [map_mul, conj_tetCore hb (hβ _), neg_mul, neg_neg, ← exp_conj, conj_I, conj_ofReal,
    localPhase_neg, ofReal_neg, mul_neg] using this

/-- The identity at every edge and for both orientations. -/
theorem localFiveTerm (hb : 0 < b) {β : Fin 5 → Fin 3 → ℝ} (σ : ℤˣ) {a a' a'' p q : Fin 5}
    (ha : a < a') (ha' : a' < a'') (hpq : p < q) (hne : [a, a', a'', p, q].Nodup)
    (h34 : (p, q) ≠ (3, 4)) (hβ : IsMoveShape β a a' a'' p q) :
    LocalFiveTerm b β σ a a' a'' p q := by
  have hbd : ∀ r, |1 - β r 0| < 1 := fun r => by
    obtain ⟨hpos, hsum, -, -⟩ := hβ
    rw [abs_lt]
    constructor <;> linarith [hpos r 0, hpos r 1, hpos r 2, hsum r]
  suffices h : ∃ σ₀, LocalFiveTerm b β σ₀ a a' a'' p q by
    obtain ⟨σ₀, h⟩ := h
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₀ with rfl | rfl <;>
      first | exact h | simpa using h.neg hb hbd
  have key : ∀ a a' a'' p q : Fin 5, a < a' → a' < a'' → p < q → [a, a', a'', p, q].Nodup →
      (p, q) ≠ (3, 4) → [a, a', a'', p, q] ∈ ([[2, 3, 4, 0, 1], [1, 3, 4, 0, 2], [1, 2, 4, 0, 3],
        [1, 2, 3, 0, 4], [0, 3, 4, 1, 2], [0, 2, 4, 1, 3], [0, 2, 3, 1, 4], [0, 1, 4, 2, 3],
        [0, 1, 3, 2, 4]] : List (List (Fin 5))) := by decide +kernel
  have hm := key a a' a'' p q ha ha' hpq hne h34
  simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  · exact ⟨_, localFiveTerm_zero_one hb hβ⟩
  · exact ⟨_, localFiveTerm_zero_two hb hβ⟩
  · exact ⟨_, localFiveTerm_zero_three hb hβ⟩
  · exact ⟨_, localFiveTerm_zero_four hb hβ⟩
  · exact ⟨_, localFiveTerm_one_two hb hβ⟩
  · exact ⟨_, localFiveTerm_one_three hb hβ⟩
  · exact ⟨_, localFiveTerm_one_four hb hβ⟩
  · exact ⟨_, localFiveTerm_two_three hb hβ⟩
  · exact ⟨_, localFiveTerm_two_four hb hβ⟩

/-- Three products regrouped. -/
theorem mul_mul_mul_comm_three (u v w x y z : ℂ) :
    u * x * (v * y) * (w * z) = u * v * w * (x * y * z) := by
  ring

/-- The weight of a tetrahedron is a phase times its factor. -/
theorem tetrahedralFactor_eq_tetCore (hb : 0 < b) (α : Fin 5 → Fin 3 → ℝ) (e : ℤˣ) (r : Fin 5)
    (hr : |1 - α r 0 / π| < 1) (Z : Fin 5 → Fin 5 → ℝ) :
    tetrahedralFactor (b : ℂ) e (α r 0 / π) (α r 2 / π) (fun k => Z r (r.succAbove k)) =
      exp (I * (signedWeightAngle b (fun r j => α r j / π) e r : ℝ)) *
        tetCore b (fun r j => α r j / π) e r Z := by
  simp only [signedWeightAngle]
  set a₁ := α r 0 / π
  set a₃ := α r 2 / π
  set u := Z r (r.succAbove 3) - Z r (r.succAbove 2) with hu
  set x := Z r (r.succAbove 0)
  have hQ : (b : ℂ) + (b : ℂ)⁻¹ = ((2 * phiHalfWidth b : ℝ) : ℂ) := by
    simp only [phiHalfWidth]; push_cast; ring
  have key : exp (2 * π * I * (u : ℂ) * (x + a₃ * ((2 * phiHalfWidth b : ℝ) : ℂ) / (2 * I)) +
        π * I * (a₁ * a₃ + (a₁ - a₃) / 3 -
          (2 * ((((2 * phiHalfWidth b : ℝ) : ℂ)) ^ 2)⁻¹ + 1) / 6) /
            (4 * ((((2 * phiHalfWidth b : ℝ) : ℂ)) ^ 2)⁻¹)) /
        faddeevPhiC b ((u : ℂ) + (1 - a₁) * ((2 * phiHalfWidth b : ℝ) : ℂ) / (2 * I)) =
      exp (I * (weightAngle b a₁ a₃ : ℝ)) * phiDen b (1 - a₁) a₃ x u := by
    rw [AndersenKashaev.faddeevPhiC_ofReal hb, phiDen, phiAt, ← mul_div_assoc, ← exp_add]
    congr 2
    · simp only [denExp, weightAngle, div_eq_mul_inv, mul_inv, inv_I, inv_inv]
      push_cast
      linear_combination (-(2 * π * phiHalfWidth b * (a₃ : ℂ) * u)) * I_sq
    · simp only [div_eq_mul_inv, mul_inv, inv_I]
      push_cast
      ring
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp only [tetrahedralFactor, tetCore, if_true, hQ, ← hu, ← ofReal_sub, Units.val_one,
      Int.cast_one, one_mul]
    simpa only [hu, ofReal_sub] using key
  · simp only [tetrahedralFactor, tetCore, show ((-1 : ℤˣ) = 1) ↔ False by decide, if_false, hQ,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    have e := congrArg (starRingEnd ℂ) key
    rw [map_mul, conj_phiDen hb hr, ← exp_conj, map_mul, conj_I, conj_ofReal] at e
    simpa only [hu, ofReal_sub, ofReal_neg, mul_neg, neg_mul] using e

/-- Dividing the angles by a number divides their sum at an edge. -/
theorem fiveAngle_div (a i j : Fin 5) (v : Fin 3 → ℝ) (r : ℝ) :
    fiveAngle a i j (fun k => v k / r) = fiveAngle a i j v / r := by
  simp only [fiveAngle, Finset.sum_div, ite_div, zero_div]

/-- **The local five-term identity.**  If the angles of the five tetrahedra satisfy the relations
of a shaped 3-2 move along the edge `pq`, the integral over the variable of the face common to the
tetrahedra omitting `a'` and `a''` of the product of the weights of the three tetrahedra around
the edge is `exp (-πi(b + b⁻¹)² D / 4)` times the product of the weights of the other two, `D`
being the sum over the three of the following less the preceding angle at `pq`, over `6π`. -/
theorem integral_fiveTerm (b : ℝ) (hb : 0 < b) (σ : ℤˣ) (a a' a'' p q : Fin 5) (ha : a < a')
    (ha' : a' < a'') (hpq : p < q) (hne : [a, a', a'', p, q].Nodup) (h34 : (p, q) ≠ (3, 4))
    (α : Fin 5 → Fin 3 → ℝ) (hpos : ∀ r j, 0 < α r j) (hsum : ∀ r, ∑ j, α r j = π)
    (h2π : fiveAngle a p q (α a) + fiveAngle a' p q (α a') + fiveAngle a'' p q (α a'') = 2 * π)
    (hedge : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
      fiveAngle a i j (α a) + fiveAngle a' i j (α a') + fiveAngle a'' i j (α a'') =
        fiveAngle p i j (α p) + fiveAngle q i j (α q)) :
    let W : ℤˣ → Fin 5 → (Fin 5 → Fin 5 → ℝ) → ℂ := fun e r Z =>
      tetrahedralFactor (b : ℂ) e (α r 0 / π) (α r 2 / π) fun k => Z r (r.succAbove k)
    let eq : Fin 5 → (Fin 5 → Fin 5 → ℝ) → Prop := fun r Z =>
      Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2) = 0
    let d : Fin 5 → Fin 3 → ℝ := fun r j =>
      (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (α r (j + 1) - α r (j - 1))
    let D : ℝ := (6 * π)⁻¹ *
      (fiveAngle a p q (d a) + fiveAngle a' p q (d a') + fiveAngle a'' p q (d a''))
    ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
      (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
      (∀ t, ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], Z' t r s = Z r s) →
      (∀ t, Z' t a' a'' = t) → (∀ r ∈ [p, q], eq r Z) →
      (∀ t, ∀ r ∈ [a, a', a''], eq r (Z' t)) →
      ∫ t, W (-σ * (-1) ^ (a : ℕ)) a (Z' t) * W (-σ * (-1) ^ (a' : ℕ)) a' (Z' t) *
          W (-σ * (-1) ^ (a'' : ℕ)) a'' (Z' t) =
        exp (-(π * I * D * ((b : ℂ) + (b : ℂ)⁻¹) ^ 2 / 4)) *
          (W (σ * (-1) ^ (p : ℕ)) p Z * W (σ * (-1) ^ (q : ℕ)) q Z) := by
  intro W eq d D Z Z' hZ hZ' hext ht hrow hrow'
  have hπ := Real.pi_pos
  have hβ : IsMoveShape (fun r j => α r j / π) a a' a'' p q := by
    refine ⟨fun r j => div_pos (hpos r j) hπ, fun r => ?_, ?_, fun i j hij hne' => ?_⟩
    · have := hsum r
      rw [Fin.sum_univ_three] at this
      field_simp
      linarith
    · simp only [fiveAngle_div]
      field_simp
      linarith
    · simp only [fiveAngle_div]
      field_simp
      linarith [hedge i j hij hne']
  have hbd : ∀ r, |1 - α r 0 / π| < 1 := fun r => by
    obtain ⟨h, h', -, -⟩ := hβ
    rw [abs_lt]
    constructor <;> linarith [h r 0, h r 1, h r 2, h' r]
  set β : Fin 5 → Fin 3 → ℝ := fun r j => α r j / π with hβdef
  have H := localFiveTerm hb σ ha ha' hpq hne h34 hβ Z Z' hZ hZ' hext ht hrow hrow'
  have hW : ∀ e r Z, W e r Z = exp (I * (signedWeightAngle b β e r : ℝ)) * tetCore b β e r Z :=
    fun e r Z => tetrahedralFactor_eq_tetCore hb α e r (hbd r) Z
  have hD : D = levelChange β σ a a' a'' p q := by
    have key : ∀ r, fiveAngle r p q (d r) / π = fiveAngle r p q fun j =>
        (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (β r (j + 1) - β r (j - 1)) := fun r => by
      rw [← fiveAngle_div]
      simp only [d, hβdef, ← sub_div, mul_div_assoc]
    simp only [D, levelChange, ← key]
    field_simp
  have hQ : (b : ℂ) + (b : ℂ)⁻¹ = ((2 * phiHalfWidth b : ℝ) : ℂ) := by
    simp only [phiHalfWidth]; push_cast; ring
  simp only [hW]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun t => mul_mul_mul_comm_three _ _ _ _ _ _),
    integral_const_mul, H, hD, hQ]
  have he : exp (I * (signedWeightAngle b β (-σ * (-1) ^ (a : ℕ)) a : ℝ)) *
      exp (I * (signedWeightAngle b β (-σ * (-1) ^ (a' : ℕ)) a' : ℝ)) *
      exp (I * (signedWeightAngle b β (-σ * (-1) ^ (a'' : ℕ)) a'' : ℝ)) *
      exp (I * (localPhase b β σ a a' a'' p q : ℝ)) =
      exp (-(π * I * (levelChange β σ a a' a'' p q : ℝ) *
          ((2 * phiHalfWidth b : ℝ) : ℂ) ^ 2 / 4)) *
        exp (I * (signedWeightAngle b β (σ * (-1) ^ (p : ℕ)) p : ℝ)) *
        exp (I * (signedWeightAngle b β (σ * (-1) ^ (q : ℕ)) q : ℝ)) := by
    simp only [← exp_add, localPhase]
    congr 1
    push_cast
    ring
  linear_combination (tetCore b β (σ * (-1) ^ (p : ℕ)) p Z *
    tetCore b β (σ * (-1) ^ (q : ℕ)) q Z) * he

end QuantumTeichmuller
