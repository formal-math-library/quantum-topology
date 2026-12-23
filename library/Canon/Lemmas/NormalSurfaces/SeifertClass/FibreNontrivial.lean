/-
The fibre is not trivial in the group of a fibration over a sphere with three cone points.
-/
import Canon.Lemmas.GroupTheory.TriangleTriple
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The fibre over a triangle

In a Seifert group over the sphere with three cone points the fibre is not trivial, the group
being finite or not: there is a representation by matrices of determinant one sending the fibre
to minus the identity. A cone goes to a matrix whose power of the order of the cone is the
identity or minus the identity as its second invariant is even or odd, which fixes only its
trace, and two matrices have any given traces with any trace of their product.

The matrices of two of the cones do not commute, so neither do the cones.

## Main results

* `NormalSurfaces.SeifertClass.exists_representation_triangle`
* `NormalSurfaces.SeifertClass.fibre_ne_one_triangle`
* `NormalSurfaces.SeifertClass.exists_not_commute_triangle`
-/

open Matrix Complex

namespace NormalSurfaces.SeifertClass

/-- For `n ≥ 2` prime to `β` there is a trace at which the `n`-th power of every matrix of
determinant one is `(-1) ^ β`. -/
theorem exists_trace_pow_eq {n : ℕ} (hn : 2 ≤ n) {β : ℤ} (h : IsCoprime (n : ℤ) β) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ ζ ^ 2 ≠ 1 ∧ ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 →
      A.trace = ζ + ζ⁻¹ → A ^ n = (-1 : ℂ) ^ β • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set w : ℂ := exp (Real.pi * I / n) with hw
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hwn : w ^ n = -1 := by
    rw [hw, ← exp_nat_mul, mul_div_cancel₀ _ hn0, exp_pi_mul_I]
  have hw2 : w ^ 2 ≠ 1 := by
    rw [hw, ← exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi * I / n) = 2 * Real.pi * I / n by
      push_cast; ring]
    exact (isPrimitiveRoot_exp n (by omega)).ne_one (by omega)
  rcases Int.even_or_odd β with hβ | hβ
  · have hodd : Odd n := by
      rcases Nat.even_or_odd n with he | ho
      · have hu := h.isUnit_of_dvd' (Int.natCast_dvd_natCast.2 he.two_dvd) hβ.two_dvd
        exact absurd (Int.isUnit_iff.1 hu) (by norm_num)
      · exact ho
    refine ⟨-w, neg_ne_zero.2 (exp_ne_zero _), by rwa [neg_sq], fun A hA htr => ?_⟩
    have h1 : (-A) ^ n = -1 := pow_eq_neg_one_of_trace_eq (-A)
      (by rw [det_neg, Fintype.card_fin, neg_one_sq, one_mul, hA]) hwn hw2
      (by rw [trace_neg, htr, inv_neg]; ring)
    rw [hodd.neg_pow, neg_inj] at h1
    rw [hβ.neg_one_zpow, one_smul, h1]
  · refine ⟨w, exp_ne_zero _, hw2, fun A hA htr => ?_⟩
    rw [hβ.neg_one_zpow, neg_one_smul, pow_eq_neg_one_of_trace_eq A hA hwn hw2 htr]

/-- The powers of minus the identity. -/
theorem coe_neg_one_zpow (k : ℤ) : (((-1 : SpecialLinearGroup (Fin 2) ℂ) ^ k :
    SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) ^ k • 1 := by
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow, hk.neg_one_zpow, one_smul, SpecialLinearGroup.coe_one]
  · rw [hk.neg_one_zpow, hk.neg_one_zpow, neg_one_smul, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one]

/-- **Matrices of determinant one over a triangle.** The fibre goes to minus the identity and the
first two cones go to matrices that do not commute. -/
theorem exists_representation_triangle {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} (hα : ∀ i, 2 ≤ α i)
    (hcop : ∀ i, IsCoprime (α i : ℤ) (β i)) (b : ℤ) :
    ∃ φ : SeifertGroup true 0 α β b →* SpecialLinearGroup (Fin 2) ℂ,
      φ (PresentedGroup.of none) = -1 ∧ ¬Commute (φ (PresentedGroup.of (some (Sum.inl 0))))
        (φ (PresentedGroup.of (some (Sum.inl 1)))) := by
  obtain ⟨x, hx0, hx, hX⟩ := exists_trace_pow_eq (hα 0) (hcop 0)
  obtain ⟨y, -, -, hY⟩ := exists_trace_pow_eq (hα 1) (hcop 1)
  obtain ⟨z, -, -, hZ⟩ := exists_trace_pow_eq (hα 2) (hcop 2)
  have hd : x - x⁻¹ ≠ 0 := fun h => hx (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ hx0)
  set σ : ℂ := (-1) ^ b with hσdef
  have hσ : σ * σ = 1 := by
    rcases Int.even_or_odd b with hb | hb <;> simp [hσdef, hb.neg_one_zpow]
  obtain ⟨p, s, hps, hps'⟩ : ∃ p s : ℂ, p + s = y + y⁻¹ ∧ p * x + s * x⁻¹ = σ * (z + z⁻¹) :=
    ⟨(σ * (z + z⁻¹) - x⁻¹ * (y + y⁻¹)) / (x - x⁻¹),
      (x * (y + y⁻¹) - σ * (z + z⁻¹)) / (x - x⁻¹),
      by rw [← add_div, div_eq_iff hd]; ring, by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring⟩
  let H : SpecialLinearGroup (Fin 2) ℂ := -1
  let X : SpecialLinearGroup (Fin 2) ℂ := ⟨!![x, 0; 0, x⁻¹], by
    rw [det_fin_two_of]; field_simp; ring⟩
  let Y : SpecialLinearGroup (Fin 2) ℂ := ⟨!![p, 1; p * s - 1, s], by
    rw [det_fin_two_of]; ring⟩
  let Z : SpecialLinearGroup (Fin 2) ℂ := (X * Y)⁻¹ * H ^ b
  have hcomm : ∀ g : SpecialLinearGroup (Fin 2) ℂ, Commute g H := Commute.neg_one_right
  have hZt : (Z : Matrix (Fin 2) (Fin 2) ℂ).trace = z + z⁻¹ := by
    rw [show (Z : Matrix (Fin 2) (Fin 2) ℂ) = ((X * Y)⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1 *
      ((H ^ b : SpecialLinearGroup (Fin 2) ℂ)).1 from rfl, coe_neg_one_zpow, ← hσdef,
      mul_smul_comm, mul_one, trace_smul, smul_eq_mul, SpecialLinearGroup.coe_inv,
      adjugate_fin_two, SpecialLinearGroup.coe_mul]
    simp only [X, Y, trace_fin_two, mul_fin_two, of_apply, cons_val_zero, cons_val_one]
    linear_combination σ * hps' + (z + z⁻¹) * hσ
  have hone : ∀ (g : SpecialLinearGroup (Fin 2) ℂ) (n : ℕ) (k : ℤ),
      (g : Matrix (Fin 2) (Fin 2) ℂ) ^ n = (-1 : ℂ) ^ k • 1 → g ^ n * H ^ k = 1 := fun g n k h => by
    have h1 : g ^ n = H ^ k := Subtype.ext (by rw [SpecialLinearGroup.coe_pow, coe_neg_one_zpow, h])
    rw [h1, ← (Commute.refl H).mul_zpow, neg_mul_neg, one_mul, one_zpow]
  let f : Option (Gen true 0 3) → SpecialLinearGroup (Fin 2) ℂ := fun a =>
    a.elim H (Sum.elim ![X, Y, Z] fun _ => 1)
  have hrel : ∀ w ∈ seifertRels true 0 α β b, FreeGroup.lift f w = 1 := by
    rintro w (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · rcases a with i | q
      · simp [f, fibreGen, baseSign, (hcomm _).eq]
      · exact q.1.elim0
    · simp [f, baseWord, surfaceWord, List.finRange_succ, liftWord, fibreGen, Z, mul_assoc]
    · simp only [coneWord, map_mul, map_zpow, map_pow]
      fin_cases i
      · simpa [f, liftWord, fibreGen] using hone X _ _ (hX _ X.2 (by simp [X, trace_fin_two]))
      · simpa [f, liftWord, fibreGen] using hone Y _ _ (hY _ Y.2 (by simp [Y, trace_fin_two, hps]))
      · simpa [f, liftWord, fibreGen] using hone Z _ _ (hZ _ Z.2 hZt)
  refine ⟨PresentedGroup.toGroup hrel, PresentedGroup.toGroup.of hrel, fun h => ?_⟩
  rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h
  have h1 : ((X : Matrix (Fin 2) (Fin 2) ℂ) * Y) 0 1 = ((Y : Matrix (Fin 2) (Fin 2) ℂ) * X) 0 1 :=
    congrFun (congrFun (congrArg Subtype.val h.eq) 0) 1
  simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h1
  exact hx (by rw [sq]; nth_rw 1 [h1]; exact inv_mul_cancel₀ hx0)

/-- **The fibre over a triangle is not trivial.** -/
theorem fibre_ne_one_triangle {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} (hα : ∀ i, 2 ≤ α i)
    (hcop : ∀ i, IsCoprime (α i : ℤ) (β i)) (b : ℤ) :
    (PresentedGroup.of none : SeifertGroup true 0 α β b) ≠ 1 := by
  obtain ⟨φ, hφ, -⟩ := exists_representation_triangle hα hcop b
  intro h
  rw [h, map_one] at hφ
  have h1 := congrFun (congrFun (congrArg Subtype.val hφ) 0) 0
  norm_num at h1

/-- **The group over a triangle is not commutative.** -/
theorem exists_not_commute_triangle {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} (hα : ∀ i, 2 ≤ α i)
    (hcop : ∀ i, IsCoprime (α i : ℤ) (β i)) (b : ℤ) :
    ∃ g h : SeifertGroup true 0 α β b, ¬Commute g h :=
  let ⟨φ, _, hφ⟩ := exists_representation_triangle hα hcop b
  ⟨_, _, fun h => hφ (h.map φ)⟩

end NormalSurfaces.SeifertClass
