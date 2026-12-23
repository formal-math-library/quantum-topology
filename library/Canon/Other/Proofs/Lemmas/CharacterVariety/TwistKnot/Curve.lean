import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.FunctionField
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Representation
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Content

/-!
# The eigenvalue curve of a twist knot

Substituting `z = (l - 1) (1 - m ^ 2) / (l + m ^ 2)` and `s = m ^ 2 + m ^ (-2)` in the Riley
polynomial and clearing denominators gives a polynomial in `l` and `m`. Its primitive part is
irreducible over `ℂ` and has degree `rileyDegree n` in `l`: a relation between the eigenvalues
on the function field of the Riley curve cannot have a lower degree.

## Main result

* `Canon.CharacterVariety.TwistKnot.exists_irreducible_curve`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety.TwistKnot

/-- A bound for the degrees in `s` of the coefficients of the Riley polynomial. -/
def coeffBound (n : ℤ) : ℕ :=
  (Finset.range (rileyDegree n + 1)).sup fun j => ((rileyPoly n).coeff j).natDegree

/-- A coefficient of the Riley polynomial at `s = m ^ 2 + m ^ (-2)`, times a power of `m ^ 2`. -/
def scaledCoeff (n : ℤ) (j : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (coeffBound n + 1),
    C (((rileyPoly n).coeff j).coeff i) * (X ^ 4 + 1) ^ i * (X ^ 2) ^ (coeffBound n - i)

/-- The Riley polynomial at `z = (L - 1) (1 - M ^ 2) / (L + M ^ 2)`, with cleared denominators. -/
def clearedRiley (n : ℤ) : ℤ[X][X] :=
  ∑ j ∈ Finset.range (rileyDegree n + 1),
    C (scaledCoeff n j) * ((X - 1) * C (1 - X ^ 2)) ^ j * (X + C (X ^ 2)) ^ (rileyDegree n - j)

/-- Clearing the denominators in the value of a polynomial at a quotient. -/
theorem sum_coeff_mul_pow {R K : Type*} [CommRing R] [Field K] (f : R →+* K) {p : R[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (a : K) {b : K} (hb : b ≠ 0) :
    ∑ i ∈ Finset.range (N + 1), f (p.coeff i) * a ^ i * b ^ (N - i) =
      p.eval₂ f (a / b) * b ^ N := by
  rw [eval₂_eq_sum_range' f (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have e : b ^ N = b ^ i * b ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [e, div_pow]
  field_simp

variable {K : Type*} [Field K] {n : ℤ}

/-- The value of the Riley polynomial through its coefficients. -/
theorem eval₂_rileyPoly (s z : K) :
    (rileyPoly n).eval₂ (eval₂RingHom (Int.castRingHom K) s) z = riley n s z := by
  rw [rileyPoly, ← coe_eval₂RingHom, map_riley]
  simp

/-- The value of a scaled coefficient. -/
theorem eval₂_scaledCoeff {m : K} (hm : m ≠ 0) {j : ℕ} (hj : j ≤ rileyDegree n) :
    (scaledCoeff n j).eval₂ (Int.castRingHom K) m =
      ((rileyPoly n).coeff j).eval₂ (Int.castRingHom K) (m ^ 2 + m⁻¹ ^ 2) *
        (m ^ 2) ^ coeffBound n := by
  have e : m ^ 2 + m⁻¹ ^ 2 = (m ^ 4 + 1) / m ^ 2 := by field_simp
  have hle : ((rileyPoly n).coeff j).natDegree ≤ coeffBound n :=
    Finset.le_sup (f := fun j => ((rileyPoly n).coeff j).natDegree)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  rw [e, ← sum_coeff_mul_pow _ hle _ (pow_ne_zero 2 hm)]
  simp only [scaledCoeff, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_C,
    eval₂_one]

/-- The value of the cleared Riley polynomial where `L + M ^ 2` does not vanish. -/
theorem eval₂_clearedRiley (hn : n ≠ 0) {m l : K} (hm : m ≠ 0) (hl : l + m ^ 2 ≠ 0) :
    (clearedRiley n).eval₂ (eval₂RingHom (Int.castRingHom K) m) l =
      riley n (m ^ 2 + m⁻¹ ^ 2) ((l - 1) * (1 - m ^ 2) / (l + m ^ 2)) *
        (l + m ^ 2) ^ rileyDegree n * (m ^ 2) ^ coeffBound n := by
  rw [← eval₂_rileyPoly, ← sum_coeff_mul_pow _ (monic_rileyPoly hn).2.le _ hl, Finset.sum_mul,
    clearedRiley, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X, eval₂_C, eval₂_one,
    coe_eval₂RingHom]
  rw [eval₂_scaledCoeff hm (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
  ring

/-- The value of the cleared Riley polynomial on `L = -M ^ 2`. -/
theorem eval₂_clearedRiley_neg_sq (hn : n ≠ 0) {m : K} (hm : m ≠ 0) :
    (clearedRiley n).eval₂ (eval₂RingHom (Int.castRingHom K) m) (-m ^ 2) =
      (m ^ 4 - 1) ^ rileyDegree n * (m ^ 2) ^ coeffBound n := by
  rw [clearedRiley, eval₂_finsetSum, Finset.sum_eq_single_of_mem (rileyDegree n)
    (Finset.self_mem_range_succ _)]
  · have hc : (rileyPoly n).coeff (rileyDegree n) = 1 := by
      rw [← (monic_rileyPoly hn).2]; exact (monic_rileyPoly hn).1.coeff_natDegree
    simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, eval₂_one,
      coe_eval₂RingHom, Nat.sub_self, pow_zero, mul_one]
    rw [eval₂_scaledCoeff hm le_rfl, hc, eval₂_one, one_mul,
      show (-m ^ 2 - 1) * (1 - m ^ 2) = m ^ 4 - 1 by ring]
    ring
  · intro j hj hj'
    have : rileyDegree n - j ≠ 0 := by
      have := Finset.mem_range.1 hj
      omega
    simp only [eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_C, coe_eval₂RingHom,
      neg_add_cancel, zero_pow this, mul_zero]

/-- Over a value `m ≠ 0` the cleared Riley polynomial does not vanish identically. -/
theorem exists_eval₂_clearedRiley_ne_zero (hn : n ≠ 0) {m : K} (hm : m ≠ 0) [CharZero K] :
    ∃ l : K, (clearedRiley n).eval₂ (eval₂RingHom (Int.castRingHom K) m) l ≠ 0 := by
  by_cases h4 : m ^ 4 = 1
  · refine ⟨0, ?_⟩
    rw [eval₂_clearedRiley hn hm (by simp [hm])]
    refine mul_ne_zero (mul_ne_zero ?_ (by simp [hm])) (by simp [hm])
    have : (m ^ 2 - 1) * (m ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 this with h | h
    · rw [sub_eq_zero.1 h, inv_pow, sub_eq_zero.1 h]
      norm_num [riley_two_zero]
    · rw [eq_neg_of_add_eq_zero_left h, inv_pow, eq_neg_of_add_eq_zero_left h]
      norm_num
      exact (riley_neg_two_two n).ne_zero
  · exact ⟨-m ^ 2, by
      rw [eval₂_clearedRiley_neg_sq hn hm]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h4)) (by simp [hm])⟩

/-- The degree in `L` of the cleared Riley polynomial is at most that of the Riley polynomial. -/
theorem natDegree_clearedRiley_le (n : ℤ) : (clearedRiley n).natDegree ≤ rileyDegree n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h1 : ((X - 1) * C (1 - X ^ 2) : ℤ[X][X]).natDegree ≤ 1 :=
    (natDegree_mul_C_le _ _).trans (natDegree_sub_le_of_le natDegree_X_le natDegree_one.le)
  have h2 : (X + C (X ^ 2) : ℤ[X][X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le natDegree_X_le (by simp)
  refine natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le j h1))
    (natDegree_pow_le_of_le _ h2) |>.trans ?_
  have := Finset.mem_range.1 hj
  omega

/-- A polynomial with integer coefficients, evaluated at a complex point. -/
theorem evalEval_map_castRingHom (p : ℤ[X][X]) (m l : ℂ) :
    (p.map (mapRingHom (Int.castRingHom ℂ))).evalEval m l =
      p.eval₂ (eval₂RingHom (Int.castRingHom ℂ) m) l := by
  rw [← eval₂_evalRingHom, eval₂_map]
  congr 1
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)

/-- Evaluation over a complex algebra, of a polynomial with integer coefficients. -/
theorem eval₂_map_aeval {E : Type*} [Field E] [Algebra ℂ E] (p : ℤ[X][X]) (μ ν : E) :
    (p.map (mapRingHom (Int.castRingHom ℂ))).eval₂ (aeval μ).toRingHom ν =
      p.eval₂ (eval₂RingHom (Int.castRingHom E) μ) ν := by
  rw [eval₂_map]
  congr 1
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)

/-- There is an irreducible polynomial over `ℤ`, irreducible over `ℂ` and of degree
`rileyDegree n` in `L`, whose zeros with `M ≠ 0` are those of the cleared Riley polynomial. -/
theorem exists_irreducible_curve (hn : n ≠ 0) :
    ∃ B : ℤ[X][X], Irreducible B ∧ B.IsPrimitive ∧ B.natDegree = rileyDegree n ∧
      Irreducible (B.map (mapRingHom (Int.castRingHom ℂ))) ∧
      ∀ m l : ℂ, m ≠ 0 → ((B.map (mapRingHom (Int.castRingHom ℂ))).evalEval m l = 0 ↔
        (clearedRiley n).eval₂ (eval₂RingHom (Int.castRingHom ℂ) m) l = 0) := by
  have : NormalizedGCDMonoid ℤ[X] := Nonempty.some inferInstance
  set ι : ℤ[X] →+* ℂ[X] := mapRingHom (Int.castRingHom ℂ) with hι
  have hι' : Function.Injective ι := map_injective _ Int.cast_injective
  set P := clearedRiley n with hP
  set c := P.content
  set B := P.primPart
  have hPB : P = C c * B := P.eq_C_content_mul_primPart
  have heval : ∀ m l : ℂ, m ≠ 0 → c.eval₂ (Int.castRingHom ℂ) m ≠ 0 ∧
      ((B.map ι).evalEval m l = 0 ↔ P.eval₂ (eval₂RingHom (Int.castRingHom ℂ) m) l = 0) := by
    intro m l hm
    have e : ∀ k : ℂ, P.eval₂ (eval₂RingHom (Int.castRingHom ℂ) m) k =
        c.eval₂ (Int.castRingHom ℂ) m * (B.map ι).evalEval m k := fun k => by
      rw [evalEval_map_castRingHom, hPB, eval₂_mul, eval₂_C, coe_eval₂RingHom]
    obtain ⟨l₀, hl₀⟩ := exists_eval₂_clearedRiley_ne_zero hn hm
    rw [← hP, e] at hl₀
    have hc := left_ne_zero_of_mul hl₀
    exact ⟨hc, by rw [e, mul_eq_zero, or_iff_right hc]⟩
  have hP0 : P ≠ 0 := fun h => by
    obtain ⟨l₀, hl₀⟩ := exists_eval₂_clearedRiley_ne_zero (K := ℂ) hn one_ne_zero
    simp [← hP, h] at hl₀
  have hBprim : B.IsPrimitive := P.isPrimitive_primPart
  -- the generic point
  obtain ⟨E, _, _, μ, θ, htr, hφ, hkey⟩ := exists_generic_point hn
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  have hμ0 : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hU := offDiag_ne_zero hμ0 hφ
  set ν : E := -(μ⁻¹ - μ + μ * θ) / (μ - μ⁻¹ + θ * μ⁻¹) with hν
  have hμ4 : μ ^ 4 - 1 ≠ 0 := fun h => htr <| by
    refine ⟨X ^ 4 - 1, fun h0 => ?_, by simpa using h⟩
    have := congrArg (coeff · 4) h0
    simp [coeff_one] at this
  have hadd : (ν + μ ^ 2) * (μ - μ⁻¹ + θ * μ⁻¹) = (μ ^ 4 - 1) * μ⁻¹ := by
    rw [hν, add_mul, div_mul_cancel₀ _ hU]
    field_simp
    ring
  have hne : ν + μ ^ 2 ≠ 0 := left_ne_zero_of_mul (hadd ▸ mul_ne_zero hμ4 (inv_ne_zero hμ0))
  have hθ : θ = (ν - 1) * (1 - μ ^ 2) / (ν + μ ^ 2) := by
    have h1 : ν * (μ - μ⁻¹ + θ * μ⁻¹) = -(μ⁻¹ - μ + μ * θ) := div_mul_cancel₀ _ hU
    rw [eq_div_iff hne]
    field_simp at h1
    linear_combination h1
  have hνθ : θ ∈ IntermediateField.adjoin ℂ ({μ, ν} : Set E) := by
    rw [hθ]
    have h1 := IntermediateField.subset_adjoin ℂ ({μ, ν} : Set E) (Set.mem_insert μ _)
    have h2 := IntermediateField.subset_adjoin ℂ ({μ, ν} : Set E) (Set.mem_insert_of_mem μ rfl)
    exact div_mem (mul_mem (sub_mem h2 (one_mem _)) (sub_mem (one_mem _) (pow_mem h1 2)))
      (add_mem h2 (pow_mem h1 2))
  have hPν : P.eval₂ (eval₂RingHom (Int.castRingHom E) μ) ν = 0 := by
    rw [hP, eval₂_clearedRiley hn hμ0 hne, ← hθ, hφ, zero_mul, zero_mul]
  have hc0 : c ≠ 0 := fun h => hP0 (by rw [hPB, h, C_0, zero_mul])
  have hBν : (B.map ι).eval₂ (aeval μ).toRingHom ν = 0 := by
    rw [eval₂_map_aeval]
    rw [hPB, eval₂_mul, eval₂_C, coe_eval₂RingHom] at hPν
    refine (mul_eq_zero.1 hPν).resolve_left fun h => hc0 ?_
    have e : aeval μ (ι c) = 0 := by
      rw [hι, coe_mapRingHom, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_def,
        algebraMap_int_eq, h]
    exact hι' ((map_zero ι).symm ▸ (transcendental_iff_injective.1 htr
      (e.trans (map_zero (aeval μ)).symm)))
  have hB0 : B ≠ 0 := P.primPart_ne_zero
  have hA0 : B.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι').2 hB0
  have hdeg : B.natDegree = rileyDegree n := by
    refine le_antisymm (P.natDegree_primPart.trans_le (natDegree_clearedRiley_le n)) ?_
    rw [← natDegree_map_eq_of_injective hι']
    exact hkey ν hνθ _ hA0 hBν
  have hd : 0 < rileyDegree n := by unfold rileyDegree; split_ifs <;> omega
  -- a factor free of `L` is a constant
  have hconst : ∀ f g : ℂ[X][X], B.map ι = f * g → f.natDegree = 0 → IsUnit f := by
    intro f g hfg hf
    obtain ⟨a, rfl⟩ : ∃ a, f = C a := ⟨_, eq_C_of_natDegree_eq_zero hf⟩
    refine isUnit_C.2 (by_contra fun hu => ?_)
    have ha : a ≠ 0 := fun ha => hA0 (by rw [hfg, ha, C_0, zero_mul])
    obtain ⟨m, hm⟩ := IsAlgClosed.exists_root a fun h =>
      hu (isUnit_iff_degree_eq_zero.2 h)
    rw [IsRoot.def] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · -- then `M` divides every coefficient
      have hX : C X ∣ B := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
        rw [X_dvd_iff]
        have h := congrArg (fun p => (p.coeff i).eval 0) hfg
        simp only [coeff_map, coeff_C_mul, eval_mul, hm, zero_mul] at h
        rw [hι, coe_mapRingHom, ← coeff_zero_eq_eval_zero, coeff_map] at h
        exact Int.cast_injective (α := ℂ) (by simpa using h)
      exact not_isUnit_X (hBprim X hX)
    · obtain ⟨l₀, hl₀⟩ := exists_eval₂_clearedRiley_ne_zero hn hm0
      refine hl₀ ((heval m l₀ hm0).2.1 ?_)
      rw [hfg, evalEval_mul, evalEval_C, hm, zero_mul]
  have hirr : Irreducible (B.map ι) := by
    refine ⟨fun h => ?_, fun f g hfg => ?_⟩
    · have h0 := natDegree_eq_zero_of_isUnit h
      rw [natDegree_map_eq_of_injective hι', hdeg] at h0
      omega
    have hf0 := left_ne_zero_of_mul (hfg ▸ hA0)
    have hg0 := right_ne_zero_of_mul (hfg ▸ hA0)
    have hfg' := congrArg natDegree hfg
    rw [natDegree_mul hf0 hg0, natDegree_map_eq_of_injective hι', hdeg] at hfg'
    rw [hfg, eval₂_mul] at hBν
    rcases mul_eq_zero.1 hBν with h | h
    · exact .inr (hconst g f (hfg.trans (mul_comm f g)) (by
        have := hkey ν hνθ f hf0 h
        omega))
    · exact .inl (hconst f g hfg (by
        have := hkey ν hνθ g hg0 h
        omega))
  exact ⟨B, hBprim.irreducible_of_irreducible_map_of_injective hι' hirr, hBprim, hdeg, hirr,
    fun m l hm => (heval m l hm).2⟩

end Canon.CharacterVariety.TwistKnot

end
