import Canon.NumberTheory.EllipticCurve.CongruentNumber
import Mathlib.Computability.Reduce

open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate

private theorem isCongruentNumber_mul_sq_of {r t : ℚ} (h : IsCongruentNumber r) (ht : t ≠ 0) :
    IsCongruentNumber (r * t ^ 2) := by
  obtain ⟨hr, a, b, c, h1, h2⟩ := h
  refine ⟨mul_ne_zero hr (pow_ne_zero _ ht), a * t, b * t, c * t, ?_, ?_⟩
  · linear_combination t ^ 2 * h1
  · rw [← h2]; ring

private theorem isCongruentNumber_mul_sq_iff {r t : ℚ} (ht : t ≠ 0) :
    IsCongruentNumber (r * t ^ 2) ↔ IsCongruentNumber r := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCongruentNumber_mul_sq_of h ht⟩
  have := isCongruentNumber_mul_sq_of h (inv_ne_zero ht)
  rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one] at this

private theorem isCongruentNumber_neg_iff {r : ℚ} :
    IsCongruentNumber (-r) ↔ IsCongruentNumber r := by
  have key : ∀ s : ℚ, IsCongruentNumber s → IsCongruentNumber (-s) := by
    rintro s ⟨hs, a, b, c, h1, h2⟩
    exact ⟨neg_ne_zero.mpr hs, -a, b, c, by rw [neg_sq]; exact h1, by rw [← h2]; ring⟩
  exact ⟨fun h ↦ by simpa using key _ h, key r⟩

/-- The code `(p, m, q)` of `(p − m)/q` and the natural number `|p − m| q` name congruent numbers
together. -/
private theorem isCongruentNumber_code_iff (p m q : ℕ) :
    IsCongruentNumber (((p : ℚ) - m) / q) ↔
      IsCongruentNumber (((p - m + (m - p)) * q : ℕ) : ℚ) := by
  have habs : (((p - m + (m - p) : ℕ)) : ℚ) = |(p : ℚ) - m| := by
    rcases le_total p m with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by simpa using h),
        neg_sub]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]
  rw [Nat.cast_mul, habs]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [← isCongruentNumber_mul_sq_iff (r := ((p : ℚ) - m) / q) hq',
    show ((p : ℚ) - m) / q * (q : ℚ) ^ 2 = ((p : ℚ) - m) * q by field_simp]
  rcases abs_choice ((p : ℚ) - m) with h | h <;> rw [h]
  rw [neg_mul, isCongruentNumber_neg_iff]

private theorem computable_code :
    Computable fun t : ℕ × ℕ × ℕ ↦ (t.1 - t.2.1 + (t.2.1 - t.1)) * t.2.2 :=
  (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
    (Primrec.snd.comp Primrec.snd)).to_comp

/-- The curve `E₁ : y² = x³ − x` (the congruent number curve of `1`). -/
noncomputable abbrev E₁ : WeierstrassCurve ℚ := congruentNumberCurve 1

theorem E₁_nonsingular_zero_zero : E₁.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff' ..).mpr ?_, Or.inl ?_⟩ <;>
    norm_num [E₁, congruentNumberCurve, short]

/-- `6` is a congruent number: the area of the `3`-`4`-`5` triangle. -/
theorem isCongruentNumber_six : IsCongruentNumber 6 :=
  ⟨by norm_num, 3, 4, 5, by norm_num, by norm_num⟩

/-- `0` is not a congruent number (the degenerate triangle is excluded). -/
theorem not_isCongruentNumber_zero : ¬ IsCongruentNumber 0 :=
  fun h ↦ h.1 rfl

/-- `−6` is a congruent number: `±n` is the area, so the sign is immaterial. -/
theorem isCongruentNumber_neg_six : IsCongruentNumber (-6) :=
  ⟨by norm_num, -3, 4, 5, by norm_num, by norm_num⟩

/-- `5` is a congruent number, with sides `3/2, 20/3, 41/6` (no integral right triangle has area
`5`). -/
theorem isCongruentNumber_five : IsCongruentNumber 5 :=
  ⟨by norm_num, 3 / 2, 20 / 3, 41 / 6, by norm_num, by norm_num⟩

/-- The congruent number problem is equivalent to the decision problem for natural numbers. -/
theorem congruentNumberProblem_iff_nat :
    CongruentNumberProblem ↔ ComputablePred fun k : ℕ ↦ IsCongruentNumber k := by
  constructor
  · refine fun h ↦ ComputablePred.computable_of_manyOneReducible
      ⟨fun k ↦ (k, 0, 1), Computable.pair Computable.id (Computable.const _), fun k ↦ ?_⟩ h
    simp
  · exact ComputablePred.computable_of_manyOneReducible
      ⟨_, computable_code, fun t ↦ isCongruentNumber_code_iff t.1 t.2.1 t.2.2⟩

/-- The congruent number problem is equivalent to the decision problem for nonnegative rationals
`p/q`. -/
theorem congruentNumberProblem_iff_nonneg :
    CongruentNumberProblem ↔
      ComputablePred fun t : ℕ × ℕ ↦ IsCongruentNumber ((t.1 : ℚ) / t.2) := by
  constructor
  · refine fun h ↦ ComputablePred.computable_of_manyOneReducible
      ⟨fun t ↦ (t.1, 0, t.2), Computable.pair Computable.fst
        (Computable.pair (Computable.const 0) Computable.snd), fun t ↦ ?_⟩ h
    simp
  · refine fun h ↦ congruentNumberProblem_iff_nat.mpr <|
      ComputablePred.computable_of_manyOneReducible
        ⟨fun k ↦ (k, 1), Computable.pair Computable.id (Computable.const _), fun k ↦ ?_⟩ h
    simp

/-- The point at infinity maps to the trivial class. -/
theorem twoDescentMap_zero {K : Type*} [Field K] (W : WeierstrassCurve K) :
    W.twoDescentMap 0 = 1 :=
  rfl

open Classical in
/-- `P` and `−P` have the same image (the map factors through `E/2E`, and `P − (−P) = 2P`). -/
theorem twoDescentMap_neg {K : Type*} [Field K] (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    W.twoDescentMap (-P) = W.twoDescentMap P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have hc : ∀ a : AdjoinRoot W.Ψ₂Sq,
        (if W.toAffine.negY x y = W.toAffine.negY x (W.toAffine.negY x y) then a else 0) =
          if y = W.toAffine.negY x y then a else 0 := fun a ↦ by
      rw [Affine.negY_negY]; exact if_congr eq_comm rfl rfl
    simp only [Affine.Point.neg_some, twoDescentMap, hc]

open Classical in
/-- On `y² = x³ − x` the `2`-torsion point `(0, 0)` has nontrivial image: its class is that of
`4T² − T − 4` in `ℚ[T]/(4T³ − 4T)`, whose value `−1` at the root `T = 1` is not a square. -/
theorem twoDescentMap_E₁_zero_zero_ne_one :
    E₁.twoDescentMap (.some 0 0 E₁_nonsingular_zero_zero) ≠ 1 := by
  have hb₂ : E₁.b₂ = 0 := by norm_num [E₁, congruentNumberCurve, short, b₂]
  have hb₄ : E₁.b₄ = -2 := by norm_num [E₁, congruentNumberCurve, short, b₄]
  have hb₆ : E₁.b₆ = 0 := by norm_num [E₁, congruentNumberCurve, short, b₆]
  have h1 : E₁.Ψ₂Sq.eval₂ (RingHom.id ℚ) 1 = 0 := by
    simp only [Ψ₂Sq, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, RingHom.id_apply, hb₂,
      hb₄, hb₆]
    norm_num
  have h0 : (0 : ℚ) = E₁.toAffine.negY 0 0 := by
    simp [E₁, congruentNumberCurve, short]
  simp only [twoDescentMap]
  split_ifs
  all_goals try exact absurd h0 (by assumption)
  ·
    intro hq
    rw [QuotientGroup.eq_one_iff] at hq
    obtain ⟨v, hv⟩ := hq
    have h2 := congrArg (fun w : (AdjoinRoot E₁.Ψ₂Sq)ˣ ↦ AdjoinRoot.lift (RingHom.id ℚ) 1 h1
      (w : AdjoinRoot E₁.Ψ₂Sq)) hv
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow, IsUnit.unit_spec, map_add,
      map_sub, AdjoinRoot.lift_of, AdjoinRoot.lift_root, AdjoinRoot.lift_mk, eval₂_add, eval₂_mul,
      eval₂_C, eval₂_X, eval₂_pow, RingHom.id_apply, hb₂, hb₄] at h2
    norm_num at h2
    nlinarith [sq_nonneg (AdjoinRoot.lift (RingHom.id ℚ) 1 h1 (v : AdjoinRoot E₁.Ψ₂Sq))]
  ·
    exfalso
    apply ‹¬IsUnit _›
    refine isUnit_iff_exists_inv.mpr
      ⟨AdjoinRoot.mk E₁.Ψ₂Sq (C (1 / 4) * X ^ 2 - X - C (1 / 4)), ?_⟩
    rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_sub, ← map_add, ← map_mul,
      ← map_one (AdjoinRoot.mk E₁.Ψ₂Sq), AdjoinRoot.mk_eq_mk]
    refine ⟨C (1 / 4) * X - C (17 / 16), Polynomial.funext fun t ↦ ?_⟩
    simp only [Ψ₂Sq, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, hb₂, hb₄,
      hb₆]
    ring

namespace FlynnCurve

/-- `(±1, 2)` and `(0, ±1)` are rational points of `C : y² = (x² + 1)(x⁴ + 1)`. -/
theorem polynomial_evalEval_points :
    (polynomial ℚ).evalEval 1 2 = 0 ∧ (polynomial ℚ).evalEval (-1) 2 = 0 ∧
      (polynomial ℚ).evalEval 0 1 = 0 ∧ (polynomial ℚ).evalEval 0 (-1) = 0 := by
  norm_num [polynomial, evalEval_C]

/-- `(2, 9)` is not a point of `C` (`5 · 17 = 85 ≠ 81`). -/
theorem polynomial_evalEval_two_nine : (polynomial ℚ).evalEval 2 9 ≠ 0 := by
  norm_num [polynomial, evalEval_C]

/-- The point `(1, 2)` of `C` is a ring map from the coordinate ring to `ℚ`. -/
theorem exists_coordinateRing_hom_one_two :
    ∃ φ : CoordinateRing ℚ →+* ℚ, φ (AdjoinRoot.of _ X) = 1 ∧ φ (AdjoinRoot.root _) = 2 :=
  ⟨AdjoinRoot.lift (evalRingHom 1) 2 (by norm_num [polynomial]), by simp, AdjoinRoot.lift_root _⟩

/-- The coordinate ring has no ring map to `ℚ` at `(0, 0)`, which is not on `C`. -/
theorem not_exists_coordinateRing_hom_zero_zero :
    ¬ ∃ φ : CoordinateRing ℚ →+* ℚ, φ (AdjoinRoot.of _ X) = 0 ∧ φ (AdjoinRoot.root _) = 0 := by
  rintro ⟨φ, hx, hy⟩
  have h : (φ.comp (AdjoinRoot.mk (polynomial ℚ))) (Y ^ 2 - C ((X ^ 2 + 1) * (X ^ 4 + 1))) = 0 := by
    rw [RingHom.comp_apply]; exact (congrArg φ AdjoinRoot.mk_self).trans (map_zero φ)
  simp [hx, hy] at h

namespace Y₁

/-- `(0, ±1)` are rational points of `Y₁ : w² = x⁴ + 1`. -/
theorem polynomial_evalEval_points :
    (polynomial ℚ).evalEval 0 1 = 0 ∧ (polynomial ℚ).evalEval 0 (-1) = 0 := by
  norm_num [polynomial, evalEval_C]

/-- `(1, 1)` is not a point of `Y₁` (it is a point of `Y₂`). -/
theorem polynomial_evalEval_one_one : (polynomial ℚ).evalEval 1 1 ≠ 0 := by
  norm_num [polynomial, evalEval_C]

/-- The point `(0, 1)` of `Y₁` is a ring map from the coordinate ring to `ℚ`. -/
theorem exists_coordinateRing_hom_zero_one :
    ∃ φ : CoordinateRing ℚ →+* ℚ, φ (AdjoinRoot.of _ X) = 0 ∧ φ (AdjoinRoot.root _) = 1 :=
  ⟨AdjoinRoot.lift (evalRingHom 0) 1 (by norm_num [polynomial]), by simp, AdjoinRoot.lift_root _⟩

/-- The coordinate ring has no ring map to `ℚ` at `(0, 0)`, which is not on `Y₁`. -/
theorem not_exists_coordinateRing_hom_zero_zero :
    ¬ ∃ φ : CoordinateRing ℚ →+* ℚ, φ (AdjoinRoot.of _ X) = 0 ∧ φ (AdjoinRoot.root _) = 0 := by
  rintro ⟨φ, hx, hy⟩
  have h : (φ.comp (AdjoinRoot.mk (polynomial ℚ))) (Y ^ 2 - C (X ^ 4 + 1)) = 0 := by
    rw [RingHom.comp_apply]; exact (congrArg φ AdjoinRoot.mk_self).trans (map_zero φ)
  simp [hx, hy] at h

end Y₁

namespace Y₂

/-- `(±1, ±1)` are rational points of `Y₂ : 2w² = x⁴ + 1`. -/
theorem polynomial_evalEval_points :
    (polynomial ℚ).evalEval 1 1 = 0 ∧ (polynomial ℚ).evalEval 1 (-1) = 0 ∧
      (polynomial ℚ).evalEval (-1) 1 = 0 ∧ (polynomial ℚ).evalEval (-1) (-1) = 0 := by
  norm_num [polynomial, evalEval_C]

/-- `(0, 1)` is not a point of `Y₂` (it is a point of `Y₁`). -/
theorem polynomial_evalEval_zero_one : (polynomial ℚ).evalEval 0 1 ≠ 0 := by
  norm_num [polynomial, evalEval_C]

/-- The point `(1, 1)` of `Y₂` is a ring map from the coordinate ring to `ℚ`. -/
theorem exists_coordinateRing_hom_one_one :
    ∃ φ : CoordinateRing ℚ →+* ℚ, φ (AdjoinRoot.of _ X) = 1 ∧ φ (AdjoinRoot.root _) = 1 :=
  ⟨AdjoinRoot.lift (evalRingHom 1) 1 (by norm_num [polynomial]), by simp, AdjoinRoot.lift_root _⟩

/-- The coordinate ring has no ring map to `ℚ` at `(0, 0)`, which is not on `Y₂`. -/
theorem not_exists_coordinateRing_hom_zero_zero :
    ¬ ∃ φ : CoordinateRing ℚ →+* ℚ, φ (AdjoinRoot.of _ X) = 0 ∧ φ (AdjoinRoot.root _) = 0 := by
  rintro ⟨φ, hx, hy⟩
  have h : (φ.comp (AdjoinRoot.mk (polynomial ℚ))) (C (C 2) * Y ^ 2 - C (X ^ 4 + 1)) = 0 := by
    rw [RingHom.comp_apply]; exact (congrArg φ AdjoinRoot.mk_self).trans (map_zero φ)
  simp [hx, hy] at h

end Y₂

end FlynnCurve
