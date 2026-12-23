import Canon.Other.Proofs.KnotPolynomial.MelvinMorton
import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots

/-!
# Series in `x` and `h`, specialised at `x = N h`

A family `f N` of series in `h` which is the specialisation at `x = N h` of one series `F` in two
variables has a Melvin–Morton expansion, and its highest order part is `F` at `h = 0`. The series
`F` lives in `ℚ⟦x⟧⟦h⟧`: its coefficient of `x ^ i * h ^ j` is `coeff i (coeff j F)`.
-/

noncomputable section

open PowerSeries Finset

namespace Canon.MelvinMorton

open KnotPolynomial

/-- Series in `x` and `h`, the outer variable being `h`. -/
abbrev DoubleSeries : Type := ℚ⟦X⟧⟦X⟧

section Diagonal

variable {R : Type*} [CommRing R]

/-- A series in two variables with both variables set equal. -/
def diagonal : R⟦X⟧⟦X⟧ →+* R⟦X⟧ where
  toFun F := mk fun n => ∑ p ∈ antidiagonal n, coeff p.2 (coeff p.1 F)
  map_one' := by
    ext n
    rw [coeff_mk, coeff_one, Finset.sum_eq_single ((0 : ℕ), n)]
    · simp [coeff_one]
    · intro p hp hne
      have h1 : p.1 ≠ 0 := fun h => hne <| Prod.ext h (by simpa [h] using mem_antidiagonal.1 hp)
      simp [coeff_one, h1]
    · simp
  map_zero' := by ext; simp
  map_add' F G := by ext; simp [sum_add_distrib]
  map_mul' F G := by
    ext n
    simp only [coeff_mk, coeff_mul, map_sum, ← Finset.sum_product', Finset.sum_mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun z => ⟨(z.2.1.1 + z.2.2.1, z.2.1.2 + z.2.2.2),
        ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2))⟩)
      (fun z => ⟨(z.2.1.1 + z.2.2.1, z.2.1.2 + z.2.2.2),
        ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2))⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨⟨a, b⟩, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hz
      simp only [mem_sigma, mem_antidiagonal, mem_product] at hz
    · simp only [mem_sigma, mem_antidiagonal, mem_product, and_true]; omega
    · simp only [mem_sigma, mem_antidiagonal, mem_product, and_true]; omega
    · obtain ⟨-, rfl, rfl⟩ := hz; rfl
    · obtain ⟨-, rfl, rfl⟩ := hz; rfl
    · rfl

/-- The coefficient `n` of the diagonal is the sum over the terms of total degree `n`. -/
theorem coeff_diagonal (F : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (diagonal F) = ∑ p ∈ antidiagonal n, coeff p.2 (coeff p.1 F) := by
  simp [diagonal]

/-- A series in the inner variable alone is its own diagonal. -/
theorem diagonal_C (f : R⟦X⟧) : diagonal (C f) = f := by
  ext n
  rw [coeff_diagonal, Finset.sum_eq_single ((0 : ℕ), n)]
  · simp
  · intro p hp hne
    have h1 : p.1 ≠ 0 := fun h => hne <| Prod.ext h (by simpa [h] using mem_antidiagonal.1 hp)
    simp [coeff_C, h1]
  · simp

/-- A series in the outer variable alone is its own diagonal. -/
theorem diagonal_map_C (f : R⟦X⟧) : diagonal (PowerSeries.map C f) = f := by
  ext n
  rw [coeff_diagonal, Finset.sum_eq_single (n, (0 : ℕ))]
  · simp
  · intro p hp hne
    have h2 : p.2 ≠ 0 := fun h => hne <| Prod.ext (by simpa [h] using mem_antidiagonal.1 hp) h
    simp [coeff_C, h2]
  · simp

end Diagonal

/-- Specialisation at `x = N h`. -/
def spec (N : ℚ) : DoubleSeries →+* ℚ⟦X⟧ :=
  diagonal.comp (PowerSeries.map (rescale N))

/-- The coefficient of `h ^ n` at `x = N h` collects the terms `x ^ i * h ^ j` with
`i + j = n`. -/
theorem coeff_spec (N : ℚ) (F : DoubleSeries) (n : ℕ) :
    coeff n (spec N F) = ∑ p ∈ antidiagonal n, coeff p.2 (coeff p.1 F) * N ^ p.2 := by
  simp only [spec, RingHom.comp_apply, coeff_diagonal, coeff_map, coeff_rescale]
  exact sum_congr rfl fun p _ => mul_comm _ _

/-- A series in `x` alone specialises to its rescaling. -/
theorem spec_C (N : ℚ) (f : ℚ⟦X⟧) : spec N (C f) = rescale N f := by
  rw [spec, RingHom.comp_apply, map_C, diagonal_C]

/-- A series in `h` alone is fixed by the specialisation. -/
theorem spec_map_C (N : ℚ) (f : ℚ⟦X⟧) : spec N (PowerSeries.map C f) = f := by
  have h : (rescale N).comp (C (R := ℚ)) = C :=
    RingHom.ext fun r => by ext n; rcases n with _ | n <;> simp [coeff_C]
  rw [spec, RingHom.comp_apply, ← RingHom.comp_apply (PowerSeries.map (rescale N)),
    ← PowerSeries.map_comp, h, diagonal_map_C]

/-- The value at `h = 0`, with `x` fixed. -/
def top : DoubleSeries →+* ℚ⟦X⟧ := PowerSeries.constantCoeff

/-- The coefficients at `h = 0` are those of the zeroth coefficient in `h`. -/
theorem coeff_top (F : DoubleSeries) (n : ℕ) : coeff n (top F) = coeff n (coeff 0 F) := by
  rw [top, coeff_zero_eq_constantCoeff]

/-- The coefficient of `N ^ j * h ^ n` in the specialisations of `F`. -/
def expansionCoeff (F : DoubleSeries) (n j : ℕ) : ℚ :=
  if j ≤ n then coeff j (coeff (n - j) F) else 0

/-- The specialisations of one double series have a Melvin–Morton expansion. -/
theorem isMelvinMortonExpansion_of_spec {f : ℕ → ℚ⟦X⟧} {F : DoubleSeries}
    (h : ∀ N : ℕ, 1 ≤ N → f N = spec N F) : IsMelvinMortonExpansion f (expansionCoeff F) := by
  refine ⟨fun n j hj => if_neg hj.not_ge, fun N hN n => ?_⟩
  rw [h N hN, coeff_spec, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [expansionCoeff, if_pos hj', show n + 1 - 1 - j = n - j by omega,
    show n - (n - j) = j by omega]

/-- The highest order part of the specialisations is the value at `h = 0`. -/
theorem highestOrderPart_expansionCoeff (F : DoubleSeries) :
    highestOrderPart (expansionCoeff F) = top F := by
  ext n
  simp [highestOrderPart, expansionCoeff, coeff_top]

/-- A polynomial that vanishes at all large natural numbers is zero. -/
theorem polynomial_eq_zero_of_forall_le {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : Polynomial R} (M : ℕ) (h : ∀ N : ℕ, M ≤ N → P.eval (N : R) = 0) : P = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((M + m : ℕ) : R))
      (fun a b hab => by simpa using Nat.cast_injective hab) fun m => h _ (Nat.le_add_right _ _)

/-- Melvin–Morton coefficients are determined by the family. -/
theorem expansion_unique {f f' : ℕ → ℚ⟦X⟧} {b b' : ℕ → ℕ → ℚ}
    (hb : IsMelvinMortonExpansion f b) (hb' : IsMelvinMortonExpansion f' b')
    (h : ∀ N, 1 ≤ N → f N = f' N) : b = b' := by
  funext n j
  rcases lt_or_ge n j with hj | hj
  · rw [hb.1 n j hj, hb'.1 n j hj]
  · let P : Polynomial ℚ := ∑ i ∈ range (n + 1), Polynomial.monomial i (b n i - b' n i)
    have hP : P = 0 := by
      refine polynomial_eq_zero_of_forall_le 1 fun M hN => ?_
      simp [P, Polynomial.eval_finsetSum, Finset.sum_sub_distrib,
        ← hb.2 _ hN, ← hb'.2 _ hN, h _ hN]
    have := congrArg (fun Q => Polynomial.coeff Q j) hP
    simpa [P, Polynomial.coeff_monomial, hj, sub_eq_zero, Nat.lt_succ_iff] using this

/-- The difference `exp (h / 2) - exp (-h / 2)` is `h` times its divided form. -/
theorem X_mul_halfExpDiffDivX : X * halfExpDiffDivX = halfExpDiff := by
  ext (_ | n)
  · simp [halfExpDiff, -coeff_zero_eq_constantCoeff, coeff_rescale, coeff_exp, coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, halfExpDiffDivX, coeff_mk]

/-- The constant term of `(exp (h / 2) - exp (-h / 2)) / h` is one. -/
theorem constantCoeff_halfExpDiffDivX : constantCoeff halfExpDiffDivX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, halfExpDiffDivX, coeff_mk]
  simp [halfExpDiff, coeff_rescale, coeff_exp]
  norm_num

/-- `exp (h / 4)`, the bracket variable. -/
def bracketUnit : DoubleSeriesˣ :=
  Units.map (PowerSeries.map (C (R := ℚ))).toMonoidHom (expUnit (1 / 4))

/-- `exp (x / 4)`, the power of the bracket variable by the colour. -/
def colourUnit : DoubleSeriesˣ :=
  Units.map (C (R := ℚ⟦X⟧)).toMonoidHom (expUnit (1 / 4))

/-- At `x = N h` the bracket variable is `exp (h / 4)`. -/
theorem map_spec_bracketUnit (N : ℚ) :
    Units.map (spec N).toMonoidHom bracketUnit = expUnit (1 / 4) :=
  Units.ext (spec_map_C N _)

/-- At `x = N h` the colour variable is the power `N` of the bracket variable. -/
theorem map_spec_colourUnit (N : ℕ) :
    Units.map (spec N).toMonoidHom colourUnit = expUnit (1 / 4) ^ (N : ℤ) := by
  refine Units.ext ((spec_C _ _).trans ?_)
  rw [rescale_expUnit, expUnit_zpow, Int.cast_natCast]

/-- At `h = 0` the bracket variable is one. -/
theorem map_top_bracketUnit : Units.map top.toMonoidHom bracketUnit = 1 := by
  refine Units.ext ?_
  change PowerSeries.constantCoeff (PowerSeries.map C _) = 1
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_expUnit, map_one]

/-- At `h = 0` the colour variable is `exp (x / 4)`. -/
theorem map_top_colourUnit : Units.map top.toMonoidHom colourUnit = expUnit (1 / 4) :=
  Units.ext (constantCoeff_C _)

/-- All terms of total degree below `T` vanish. -/
def HasOrder (T : ℕ) (F : DoubleSeries) : Prop :=
  ∀ i j, i + j < T → coeff i (coeff j F) = 0

/-- Every series has order zero. -/
theorem hasOrder_zero (F : DoubleSeries) : HasOrder 0 F := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- The order may be lowered. -/
theorem HasOrder.mono {S T : ℕ} {F : DoubleSeries} (h : HasOrder T F) (hST : S ≤ T) :
    HasOrder S F := fun i j hij => h i j (hij.trans_le hST)

/-- The order of a product is the sum of the orders. -/
theorem HasOrder.mul {S T : ℕ} {F G : DoubleSeries} (hF : HasOrder S F) (hG : HasOrder T G) :
    HasOrder (S + T) (F * G) := by
  intro i j hij
  simp only [coeff_mul, map_sum]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [mem_antidiagonal] at hp hq
  rcases Nat.lt_or_ge (q.1 + p.1) S with h | h
  · rw [hF _ _ h, zero_mul]
  · rw [hG _ _ (by omega), mul_zero]

/-- A factor on the right keeps the order. -/
theorem HasOrder.mul_right {T : ℕ} {F : DoubleSeries} (hF : HasOrder T F) (G : DoubleSeries) :
    HasOrder T (F * G) := by simpa using hF.mul (hasOrder_zero G)

/-- A factor on the left keeps the order. -/
theorem HasOrder.mul_left {T : ℕ} {F : DoubleSeries} (hF : HasOrder T F) (G : DoubleSeries) :
    HasOrder T (G * F) := by rw [mul_comm]; exact hF.mul_right G

/-- A series without constant term has order one. -/
theorem hasOrder_one_of_constantCoeff_top {F : DoubleSeries}
    (h : PowerSeries.constantCoeff (top F) = 0) : HasOrder 1 F := by
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  simpa [top] using h

/-- The order of a finite product is the sum of the orders. -/
theorem hasOrder_prod {ι : Type*} (s : Finset ι) {F : ι → DoubleSeries} {T : ι → ℕ}
    (h : ∀ i ∈ s, HasOrder (T i) (F i)) : HasOrder (∑ i ∈ s, T i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact hasOrder_zero _
  | cons a s ha ih =>
    rw [sum_cons, prod_cons]
    exact (h a (mem_cons_self a s)).mul (ih fun i hi => h i (mem_cons_of_mem hi))

end Canon.MelvinMorton

end
