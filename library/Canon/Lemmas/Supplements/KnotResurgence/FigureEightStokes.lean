/-
The Stokes matrices of the figure-eight knot in terms of series through which its state integral
factorises.
-/
import Canon.Lemmas.Supplements.KnotResurgence.ConstantPart
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightCoefficients

/-!
# The Stokes matrices of the figure-eight knot

Garoufalidis, Gu and Mariño give the Stokes matrices of the figure-eight knot in terms of the
series `G⁰` and `G¹`.  If the state integral factorises through two solutions of its equation at `q`
and two at `q⁻¹`, then the entries of these matrices are rational combinations of the products of
the values of these solutions as well.

## Main results

* `Supplements.FigureEight.Factorizes.mem_products`
* `Supplements.FigureEight.Factorizes.exists_eq_C`
* `Supplements.FigureEight.exists_stokesMatrix`
-/

noncomputable section

open Complex

open scoped Matrix Real

namespace Supplements.FigureEight

open FurtherTheorems.StateIntegral (im_neg_inv_pos wave)

open FurtherTheorems.StateIntegral.FigureEight (fundamentalMatrix seriesOne seriesZero)

variable {V V' : Fin 2 → ℤ → LaurentSeries ℚ} {a : Matrix (Fin 2) (Fin 2) ℂ}
  {n n' : Fin 2 → ℤ} {x y : Fin 2 → ℚ} {p p' : Fin 2 → Fin 2 → ℂ → ℂ}

/-- The exponential of a rational multiple of `2 π i` is a root of unity. -/
theorem exp_pow_den (r : ℚ) : exp (2 * π * I * r) ^ r.den = 1 := by
  rw [← exp_nat_mul, exp_eq_one_iff]
  refine ⟨r.num, ?_⟩
  have : (r.den : ℂ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
  linear_combination 2 * π * I * this

/-- Such a root of unity is not one if the number is between `-1` and `1`. -/
theorem eq_zero_of_exp_eq_one {r : ℚ} (hr : |r| < 1) (h : exp (2 * π * I * r) = 1) : r = 0 := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  have h1 : (r : ℂ) = n := by
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp
    exact mul_left_cancel₀ h2 (by rw [hn]; ring)
  have h2 : r = n := by exact_mod_cast h1
  rw [h2] at hr ⊢
  have : |n| < 1 := by exact_mod_cast hr
  rw [Int.abs_lt_one_iff.1 this, Int.cast_zero]

/-- **A bilinear relation at one point** with constant coefficients. -/
theorem exists_sum_eq {C : ℂ} (h : IsModularPair (coefficients (fun i => x i + 1 / 8) p)
      (coefficients (fun j => -y j - 1 / 8) p') a n n' (fun i => exp (2 * π * I * (x i + 1 / 8)))
      (fun j => exp (2 * π * I * (-y j - 1 / 8))) C) (hC : C ≠ 0) (hxy : ∀ i j, |x i - y j| < 1) :
    ∃ c : Fin 2 → Fin 2 → ℂ, ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ u u' : Fin 2 → ℂ,
      ∑ i, ∑ j, c i j * (∑ s, p i s q * u s) * (∑ s, p' j s q * u' s) =
        u 0 * u' 1 + u 1 * u' 0 := by
  classical
  obtain ⟨a', ha⟩ := h.exists_mul_eq_one hC
  set μ : Fin 2 → ℂ := fun i => exp (2 * π * I * (x i + 1 / 8))
  set μ' : Fin 2 → ℂ := fun j => exp (2 * π * I * (-y j - 1 / 8))
  let ζ (i j : Fin 2) : ℂ := exp (2 * π * I * (x i - y j : ℚ))
  refine ⟨fun i j => (C * I)⁻¹ * if ζ i j = 1 then
    IsModularPair.crossMatrix a a' n n' μ μ' (3 / 4) (5 / 4) i j else 0, fun q hq hq' u u' => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := exists_wave_eq hq hq'
  choose β hβ hβ' using fun N : ℕ => exists_sq_eq (τ := τ - 1 + N) (by simpa using hτ)
  have hβ₀ (N : ℕ) : β N ≠ 0 := fun h => by
    have := hβ N
    simp [h] at this
  have hζ (i j : Fin 2) : ζ i j ^ (∏ z : Fin 2 × Fin 2, (x z.1 - y z.2).den) = 1 := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem
      (fun z : Fin 2 × Fin 2 => (x z.1 - y z.2).den) (Finset.mem_univ (i, j))
    rw [hk, pow_mul, exp_pow_den, one_pow]
  generalize hU : (fun i => ∑ s, p i s (wave τ) * u s) = U
  generalize hU' : (fun j => ∑ s, p' j s (wave τ) * u' s) = U'
  have key := sum_filter_eq_of_forall_sum (κ := Fin 2 × Fin 2 × Fin 2 × Fin 2)
    (ζ := fun z => ζ z.1 z.2.1) (Finset.prod_ne_zero_iff.2 fun z _ => Rat.den_nz _)
    (fun z => hζ z.1 z.2.1) (β := fun N => (β N, β (N + 1))) (m := fun z => n z.1 - n z.2.2.1)
    (k := fun z => n' z.2.2.2 - n' z.2.1)
    (c := fun z => IsModularPair.crossCoefficient a a' n n' μ μ' z.1 z.2.1 z.2.2.1 z.2.2.2 *
      exp (2 * π * I * τ * (x z.1 - y z.2.1)) * U z.1 * U' z.2.1)
    (L := C * I * (u 0 * u' 1 + u 1 * u' 0)) (x := 3 / 4) (y := 5 / 4) (fun N N' h => ?_)
    (fun N => ⟨hβ₀ N, hβ₀ (N + 1), ?_⟩) (fun N => ?_) (by norm_num) (by norm_num) (by norm_num)
  · refine mul_left_cancel₀ (mul_ne_zero hC I_ne_zero) (Eq.trans ?_ key)
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [congrFun hU i, congrFun hU' j]
    by_cases hz : ζ i j = 1
    · have h0 := eq_zero_of_exp_eq_one (hxy i j) hz
      have h1 : (x i : ℂ) - y j = 0 := by exact_mod_cast h0
      simp only [hz, if_true, h1, mul_zero, exp_zero, mul_one]
      rw [mul_assoc _ _ (U i), mul_assoc _ _ (U' j), mul_inv_cancel_left₀ (mul_ne_zero hC I_ne_zero),
        IsModularPair.crossMatrix_apply (by norm_num) (by norm_num)]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    · simp [hz]
  · have h₁ : β N = β N' := congrArg Prod.fst h
    have := (hβ' N).symm.trans ((congrArg (· ^ 2) h₁).trans (hβ' N'))
    exact_mod_cast add_left_cancel this
  · rw [hβ', hβ', Nat.cast_add_one]
    ring
  · have e₁ : β (N + 1) ^ 2 = τ + N := by
      rw [hβ', Nat.cast_add_one]
      ring
    have hw : wave (τ + N) = wave τ := by simpa using wave_periodic.nat_mul N τ
    have e (f : Fin 2 → ℂ) (p : Fin 2 → Fin 2 → ℂ → ℂ) (u : Fin 2 → ℂ) (i : Fin 2) :
        (coefficients f p (τ + N) *ᵥ u) i =
          exp (2 * π * I * (τ + N) * f i) * ∑ s, p i s (wave τ) * u s := by
      simp only [Matrix.mulVec, dotProduct, coefficients, Matrix.of_apply, hw, Finset.mul_sum,
        mul_assoc]
    have := h.sum_eq ha (fun i => exp_ne_zero _) (fun j => exp_ne_zero _) hC (b := β (N + 1))
      (b₁ := β N) (hβ _) (by simpa [e₁] using hτ) (hβ _) (by rw [e₁, hβ']; ring) u u'
    rw [← this]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e₂ : exp (2 * π * I * τ * (x i - y j)) * ζ i j ^ N =
        exp (2 * π * I * (τ + N) * (x i + 1 / 8)) *
          exp (2 * π * I * (τ + N) * (-y j - 1 / 8)) := by
      simp only [ζ]
      rw [← exp_nat_mul, ← exp_add, ← exp_add]
      push_cast
      ring_nf
    rw [e₁, e, e, congrFun hU i, congrFun hU' j,
      IsModularPair.crossMatrix_apply (hβ₀ N) (hβ₀ (N + 1))]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    linear_combination IsModularPair.crossCoefficient a a' n n' μ μ' i j m k * U i * U' j *
      (β N ^ (n i - n m) * β (N + 1) ^ (n' k - n' j)) * e₂

/-- The series converge at the nome. -/
theorem summable_of_hasSum_mul_exp {f : LaurentSeries ℚ} {z r w : ℂ}
    (h : HasSum (fun m : ℤ => (f.coeff m : ℂ) * exp (z * (m + r))) w) :
    Summable fun m : ℤ => (extend f).coeff m * exp z ^ m := by
  refine (h.summable.mul_left (exp (-(z * r)))).congr fun m => ?_
  rw [coeff_extend, mul_left_comm, ← exp_add, ← exp_int_mul]
  ring_nf

/-- The series through which the state integral factorises converge on the punctured disc. -/
theorem Factorizes.summable {r : ℕ} {V V' : Fin r → ℤ → LaurentSeries ℚ}
    {a : Matrix (Fin r) (Fin r) ℂ} {n n' : Fin r → ℤ} {x y : Fin r → ℚ}
    (h : Factorizes V V' a n n' x y)
    (i : Fin r) (k : ℤ) {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    (Summable fun m : ℤ => (extend (V i k)).coeff m * q ^ m) ∧
      Summable fun m : ℤ => (extend (V' i (-k))).coeff m * q ^ m := by
  obtain ⟨τ, hτ, rfl⟩ := exists_wave_eq hq hq'
  constructor
  · obtain ⟨b, hb, rfl⟩ := exists_sq_eq hτ
    obtain ⟨w, -, h₁, -⟩ := h b hb hτ k 0
    exact summable_of_hasSum_mul_exp (h₁ i)
  · obtain ⟨b, hb, hb'⟩ := exists_sq_eq (im_neg_inv_pos hτ)
    obtain ⟨-, w', -, h₁, -⟩ := h b hb (hb' ▸ im_neg_inv_pos hτ) 0 k
    have e : -(2 * π * I) / b ^ 2 = 2 * π * I * τ := by
      rw [hb']
      field_simp
    simp only [e, sub_eq_add_neg] at h₁
    exact summable_of_hasSum_mul_exp (h₁ i)

/-- The rational combinations of the products of the values of two families of series. -/
abbrev products {r : ℕ} (V V' : Fin r → ℤ → LaurentSeries ℚ) : Submodule ℚ (LaurentSeries ℚ) :=
  Submodule.span ℚ {z | ∃ i j k l, z = V i k * V' j l}

/-- **The symmetric products of `G⁰` and `G¹` are rational combinations** of the products of any
solutions through which the state integral factorises. -/
theorem Factorizes.mem_products (h : Factorizes V V' a n n' x y) (hxy : ∀ i j, |x i - y j| < 1)
    (hV : ∀ i, ∃ P : Fin 2 → LaurentSeries ℚ, ∀ k,
      V i k = P 0 * descendant 0 k + P 1 * descendant 1 k)
    (hV' : ∀ j, ∃ P : Fin 2 → LaurentSeries ℚ, ∀ k,
      V' j (-k) = P 0 * descendant 0 k + P 1 * descendant 1 k) (k l : ℤ) :
    descendant 0 k * descendant 1 l + descendant 1 k * descendant 0 l ∈ products V V' := by
  choose P hP using hV
  choose P' hP' using hV'
  choose p hp₀ hp using fun i => exists_hasLaurentValue (hP i) fun k _ hq hq' =>
    (h.summable i k hq hq').1
  choose p' hp₀' hp' using fun j => exists_hasLaurentValue (hP' j) fun k _ hq hq' =>
    (h.summable j k hq hq').2
  obtain ⟨c, hc⟩ := exists_sum_eq (h.isModularPair hp hp')
    (neg_ne_zero.2 (div_ne_zero (exp_ne_zero _) two_ne_zero)) hxy
  have hv (i j : Fin 2) (k l : ℤ) : HasLaurentValue (extend (descendant i k * descendant j l))
      fun q => value i q k * value j q l := by
    rw [map_mul]
    exact (hasLaurentValue_descendant i k).mul (hasLaurentValue_descendant j l)
  have hw (z : Fin 2 × Fin 2) : HasLaurentValue (c z.1 z.2 • extend (V z.1 k * V' z.2 (-l)))
      fun q => c z.1 z.2 * ((p z.1 0 q * value 0 q k + p z.1 1 q * value 1 q k) *
        (p' z.2 0 q * value 0 q l + p' z.2 1 q * value 1 q l)) := by
    rw [map_mul, ← HahnSeries.C_mul_eq_smul]
    exact (HasLaurentValue.const _).mul ((hp z.1 k).mul (hp' z.2 l))
  have key : extend (descendant 0 k * descendant 1 l + descendant 1 k * descendant 0 l) =
      ∑ z : Fin 2 × Fin 2, c z.1 z.2 • extend (V z.1 k * V' z.2 (-l)) := by
    rw [map_add]
    refine ((hv 0 1 k l).add (hv 1 0 k l)).eq_of_eqOn (.sum fun z _ => hw z) fun q hq hq' => ?_
    have := hc q hq hq' (value · q k) (value · q l)
    simp only [Fin.sum_univ_two] at this
    simp only [Pi.add_apply, ← this, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  refine Submodule.span_mono ?_ (mem_span_of_extend_eq_sum key)
  rintro _ ⟨z, -, rfl⟩
  exact ⟨z.1, z.2, k, -l, rfl⟩

/-- **The Stokes matrices of the figure-eight knot** have entries that are rational combinations of
the symmetric products of `G⁰` and `G¹`.  The matrices of Garoufalidis, Gu and Mariño are given by
`M = (0 1; 1 1)` and `P = (0 -1; 1 2)` in the upper half-plane, and by `M = (-1 -1; 0 1)` and
`P = (1 0; -2 1)` in the lower. -/
theorem exists_stokesMatrix (M P : Matrix (Fin 2) (Fin 2) ℚ) :
    let c (M : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map fun r => HahnSeries.C (r : ℂ)
    ∃ S : Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ),
      S.map extend = c M * fundamentalMatrix (-1) * c !![0, 1 / 2; 1 / 2, 0] *
        (fundamentalMatrix (-1))ᵀ * c P ∧
      ∀ E : Submodule ℚ (LaurentSeries ℚ),
        (∀ k l, descendant 0 k * descendant 1 l + descendant 1 k * descendant 0 l ∈ E) →
          ∀ i j, S i j ∈ E := by
  intro c
  let a : Fin 2 → ℤ := ![-1, 0]
  have hw (i : Fin 2) : fundamentalMatrix (-1) i = ![seriesZero (a i), seriesOne (a i)] := by
    fin_cases i <;> rfl
  refine ⟨fun i j => ∑ s, ∑ t, (M i s * P t j * (1 / 2)) •
    (descendant 0 (a s) * descendant 1 (a t) + descendant 1 (a s) * descendant 0 (a t)), ?_,
      fun E hE i j => Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (hE _ _)⟩
  ext1 i j
  change extend (∑ s, ∑ t, (M i s * P t j * (1 / 2)) • (descendant 0 (a s) * descendant 1 (a t) +
    descendant 1 (a s) * descendant 0 (a t))) = _
  simp only [c, map_add, map_mul, extend_descendant_zero, extend_descendant_one, extend_smul,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.transpose_apply, hw, Rat.cast_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_zero, map_zero]
  ring

/-- A series with rational coefficients that is a complex constant is a rational one. -/
theorem eq_C_of_extend_eq_C {x : LaurentSeries ℚ} {z : ℂ} (h : extend x = HahnSeries.C z) :
    x = HahnSeries.C (x.coeff 0) := by
  ext m
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hm
  · rw [hm]
  · have := congrArg (·.coeff m) h
    rw [coeff_extend, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm] at this
    exact_mod_cast this

/-- **Multiples of `G⁰` and `G¹`** through which the state integral factorises, with the same second
solutions, are constant ones. -/
theorem Factorizes.exists_eq_C {c : Fin 2 → LaurentSeries ℚ}
    (h : Factorizes (fun i => c i • descendant i) (fun i k => descendant i (-k)) a n n' x y)
    (hxy : ∀ i j, |x i - y j| < 1) (i : Fin 2) : ∃ r : ℚ, r ≠ 0 ∧ c i = HahnSeries.C r := by
  have hc (i : Fin 2) : ∃ f, HasLaurentValue (extend (c i)) f := by
    obtain ⟨p, hp, -⟩ := exists_hasLaurentValue (P := Pi.single i (c i)) (y := c i • descendant i)
      (fun k => by fin_cases i <;> simp) fun k _ hq hq' => (h.summable i k hq hq').1
    exact ⟨p i, by simpa using hp i⟩
  choose f hf using hc
  let p (i s : Fin 2) (q : ℂ) : ℂ := if s = i then f i q else 0
  let p' (j t : Fin 2) (_ : ℂ) : ℂ := if t = j then 1 else 0
  have h₁ (i : Fin 2) (k : ℤ) : HasLaurentValue (extend ((c i • descendant i) k)) fun q =>
      p i 0 q * value 0 q k + p i 1 q * value 1 q k := by
    have e : (fun q => p i 0 q * value 0 q k + p i 1 q * value 1 q k) = f i * (value i · k) :=
      funext fun q => by fin_cases i <;> simp [p]
    rw [e, Pi.smul_apply, smul_eq_mul, map_mul]
    exact (hf i).mul (hasLaurentValue_descendant i k)
  have h₂ (j : Fin 2) (k : ℤ) : HasLaurentValue (extend (descendant j (- -k))) fun q =>
      p' j 0 q * value 0 q k + p' j 1 q * value 1 q k := by
    have e : (fun q => p' j 0 q * value 0 q k + p' j 1 q * value 1 q k) = (value j · k) :=
      funext fun q => by fin_cases j <;> simp [p']
    rw [e, neg_neg]
    exact hasLaurentValue_descendant j k
  obtain ⟨d, hd⟩ := exists_sum_eq (h.isModularPair h₁ h₂)
    (neg_ne_zero.2 (div_ne_zero (exp_ne_zero _) two_ne_zero)) hxy
  have h₃ (q : ℂ) (hq : q ≠ 0) (hq' : ‖q‖ < 1) : d i (Equiv.swap 0 1 i) * f i q = 1 := by
    have := hd q hq hq' (Pi.single i 1) (Pi.single (Equiv.swap 0 1 i) 1)
    fin_cases i <;> simpa [p, p'] using this
  have h₄ : extend (c i) = HahnSeries.C (d i (Equiv.swap 0 1 i))⁻¹ :=
    (hf i).eq_of_eqOn (HasLaurentValue.const _) fun q hq hq' =>
      eq_inv_of_mul_eq_one_right (h₃ q hq hq')
  refine ⟨_, fun h₀ => ?_, eq_C_of_extend_eq_C h₄⟩
  have h₅ := congrArg (·.coeff 0) h₄
  rw [coeff_extend, h₀, Rat.cast_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same,
    zero_eq_inv] at h₅
  simpa [← h₅] using h₃ (1 / 2) (by norm_num) (by norm_num)

end Supplements.FigureEight

end
