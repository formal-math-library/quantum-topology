/-
Classes of two curves of an orbifold group without commensurable conjugates.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Two curves without commensurable conjugates

A base that carries two disjoint-from-cones curves whose classes in the orbifold group have no
commensurable conjugates carries two vertical tori that cannot be matched.  The pairs are `a, b`
on a handle, `a ^ 2, a a'` on two crosscaps, two overlapping pairs of cones on the sphere with at
least four, and two pairs of the same two cones on the projective plane.  For the last two the
classes are told apart in a family of representations in `PGL(2, ℂ)`: the first stays one
hyperbolic element while the trace of the second grows without bound.

In all statements the case `m = 0` says that the first class has infinite order, and the case
`n = 0` the same for the second.

## Main results

* `NormalSurfaces.SeifertClass.eq_zero_of_isConj_zpow_handle`
* `NormalSurfaces.SeifertClass.eq_zero_of_isConj_zpow_crosscaps`
* `NormalSurfaces.SeifertClass.eq_zero_of_isConj_zpow_sphere`
* `NormalSurfaces.SeifertClass.eq_zero_of_isConj_zpow_projective`

This file contains auxiliary lemmas only.
-/

open Matrix
open scoped MatrixGroups Real

noncomputable section

namespace NormalSurfaces.SeifertClass

/-! ### Homomorphisms to the integers -/

/-- Two classes told apart by homomorphisms to the integers and to one more group. -/
theorem eq_zero_of_isConj_zpow_of_hom {Q H : Type*} [Group Q] [Group H] (χ : Q →* Multiplicative ℤ)
    (ψ : Q →* H) {c d : Q} (hc : χ c ≠ 1) (hd : χ d = 1) (hd' : ¬ IsOfFinOrder (ψ d)) {n m : ℤ}
    (h : IsConj (c ^ n) (d ^ m)) : n = 0 ∧ m = 0 := by
  have hn : n = 0 := by
    have := isConj_iff_eq.1 (χ.map_isConj h)
    rw [map_zpow, map_zpow, hd, _root_.one_zpow] at this
    have := congrArg Multiplicative.toAdd this
    rw [toAdd_zpow, toAdd_one, zsmul_eq_mul, Int.cast_id, mul_eq_zero] at this
    exact this.resolve_right fun e => hc (toAdd_eq_zero.1 e)
  subst hn
  refine ⟨rfl, ?_⟩
  rw [zpow_zero, isConj_one_right] at h
  by_contra hm
  exact hd' (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, by rw [← map_zpow, h, map_one]⟩)

variable {g r : ℕ} {α : Fin r → ℕ}

/-- The two curves of a handle. -/
theorem eq_zero_of_isConj_zpow_handle (j : Fin g) {n m : ℤ}
    (h : IsConj ((PresentedGroup.of (Sum.inr (j, false)) : OrbifoldGroup true g α) ^ n)
      ((PresentedGroup.of (Sum.inr (j, true))) ^ m)) : n = 0 ∧ m = 0 := by
  have hom : ∀ s : Bool, ∃ χ : OrbifoldGroup true g α →* Multiplicative ℤ, ∀ t : Bool,
      χ (PresentedGroup.of (Sum.inr (j, t))) = Multiplicative.ofAdd (if t = s then 1 else 0) := by
    intro s
    obtain ⟨χ, hχ⟩ := exists_orbifold_hom (ε := true) (g := g) (α := α)
      (Sum.elim (fun _ => 1) fun p : Fin g × Bool =>
        Multiplicative.ofAdd (if p.1 = j ∧ p.2 = s then (1 : ℤ) else 0)) (fun i => by simp [cone])
      (by rw [map_surfaceWord_true]; simp [cone])
    exact ⟨χ, fun t => by simp [hχ]⟩
  obtain ⟨χ, hχ⟩ := hom false
  obtain ⟨ψ, hψ⟩ := hom true
  refine eq_zero_of_isConj_zpow_of_hom χ ψ ?_ (by simp [hχ]) ?_ h
  · simp [hχ]
  · rw [hψ, if_pos rfl]
    exact not_isOfFinOrder_of_isMulTorsionFree (by simp)

/-- The square of a crosscap and its product with another. -/
theorem eq_zero_of_isConj_zpow_crosscaps (hg : 2 ≤ g) {n m : ℤ}
    (h : IsConj (((PresentedGroup.of (Sum.inr (⟨0, by omega⟩, ())) :
        OrbifoldGroup false g α) ^ 2) ^ n)
      ((PresentedGroup.of (Sum.inr (⟨0, by omega⟩, ())) *
        PresentedGroup.of (Sum.inr (⟨1, by omega⟩, ()))) ^ m)) : n = 0 ∧ m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  obtain ⟨χ, hχ⟩ := exists_orbifold_hom (ε := false) (g := k + 2) (α := α)
    (Sum.elim (fun _ => 1) fun p : Fin (k + 2) × Unit =>
      if p.1 = 0 then Multiplicative.ofAdd (1 : ℤ)
      else if p.1 = 1 then (Multiplicative.ofAdd (1 : ℤ))⁻¹ else 1) (fun i => by simp [cone])
    (by simp [cone, surfaceWord, map_list_prod, List.map_map, List.finRange_succ,
      Function.comp_def, Fin.succ_ne_zero, Fin.succ_succ_ne_one, pow_two, ← mul_assoc])
  obtain ⟨ψ, hψ⟩ := exists_orbifold_hom (ε := false) (g := k + 2) (α := α)
    (Sum.elim (fun _ => 1) fun p : Fin (k + 2) × Unit =>
      if p.1 = 0 then DihedralGroup.sr (0 : ZMod 0) else
        if p.1 = 1 then DihedralGroup.sr 1 else 1) (fun i => by simp [cone])
    (by simp [cone, surfaceWord, map_list_prod, List.map_map, List.finRange_succ,
      Function.comp_def, Fin.succ_ne_zero, Fin.succ_succ_ne_one, pow_two])
  refine eq_zero_of_isConj_zpow_of_hom χ ψ ?_ ?_ ?_ h
  · simp [hχ, ← toAdd_eq_zero]
  · simp [hχ]
  · rw [← orderOf_eq_zero_iff]
    simp [hψ, DihedralGroup.orderOf_r_one]

/-! ### Traces -/

/-- A matrix of determinant one has powers whose traces are at least as large in absolute value,
once its trace is at least three. -/
theorem norm_trace_le_norm_trace_pow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    (ht : 3 ≤ ‖M.trace‖) {k : ℕ} (hk : k ≠ 0) : ‖M.trace‖ ≤ ‖(M ^ k).trace‖ := by
  have hsq : M * M = M.trace • M - (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [det_fin_two] at hM
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;>
      first | linear_combination hM | linear_combination -hM | ring1
  have hrec : ∀ k : ℕ, (M ^ (k + 2)).trace = M.trace * (M ^ (k + 1)).trace - (M ^ k).trace := by
    intro k
    rw [pow_add M k 2, pow_two, hsq, mul_sub, mul_one, Algebra.mul_smul_comm, ← pow_succ,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have key : ∀ k : ℕ, ‖(M ^ k).trace‖ ≤ ‖(M ^ (k + 1)).trace‖ ∧
      ‖M.trace‖ ≤ ‖(M ^ (k + 1)).trace‖ := by
    intro k
    induction k with
    | zero => simpa [trace_one] using (by linarith : (2 : ℝ) ≤ ‖M.trace‖)
    | succ k ih =>
      have h := norm_sub_norm_le (M.trace * (M ^ (k + 1)).trace) (M ^ k).trace
      rw [← hrec, norm_mul] at h
      have := mul_le_mul_of_nonneg_right ht (norm_nonneg (M ^ (k + 1)).trace)
      constructor <;> linarith [norm_nonneg (M ^ (k + 1)).trace]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact (key k).2

/-- Classes with one projective image have one normalised squared trace. -/
theorem trace_sq_eq_of_mk_eq {X Y : GL (Fin 2) ℂ}
    (h : ProjGenLinGroup.mk X = ProjGenLinGroup.mk Y) :
    ((X : Matrix (Fin 2) (Fin 2) ℂ).trace) ^ 2 * (Y : Matrix (Fin 2) (Fin 2) ℂ).det =
      ((Y : Matrix (Fin 2) (Fin 2) ℂ).trace) ^ 2 * (X : Matrix (Fin 2) (Fin 2) ℂ).det := by
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h
  rw [← hc]
  simp [trace_fin_two, det_fin_two, scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The squared trace of an integral power. -/
theorem trace_sq_zpow (X : GL (Fin 2) ℂ) (hX : (X : Matrix (Fin 2) (Fin 2) ℂ).det = 1) (n : ℤ) :
    ((X ^ n : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
      ((X ^ n : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        ((X : Matrix (Fin 2) (Fin 2) ℂ) ^ n.natAbs).trace := by
  have hdet : ∀ k : ℕ, ((X : Matrix (Fin 2) (Fin 2) ℂ) ^ k).det = 1 := fun k => by
    rw [det_pow, hX, one_pow]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [hdet]
  · rw [zpow_neg, zpow_natCast, Matrix.coe_units_inv, Units.val_pow_eq_pow_val, Matrix.inv_def,
      hdet, Int.natAbs_neg, Int.natAbs_natCast, Ring.inverse_one, one_smul]
    refine ⟨by rw [det_adjugate, hdet, one_pow], ?_⟩
    rw [trace_fin_two, trace_fin_two, adjugate_fin_two]
    simp [add_comm]

/-- The matrix `diag (2, 1 / 2)`. -/
def diagTwo : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1 / 2] (by simp [det_fin_two])

/-- It has infinite order in the projective group. -/
theorem eq_zero_of_mk_diagTwo_zpow {n : ℤ} (h : ProjGenLinGroup.mk diagTwo ^ n = 1) : n = 0 := by
  by_contra hn
  have hord : ¬ IsOfFinOrder (ProjGenLinGroup.mk diagTwo) := by
    rw [← orderOf_eq_zero_iff, orderOf_mk_eq diagTwo (ν₁ := 2) (ν₂ := 1 / 2)
      (by simp [diagTwo, trace_fin_two]) (by simp [diagTwo, det_fin_two]) (by norm_num),
      orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, hk1⟩
    rw [show (2 : ℂ) / (1 / 2) = ((4 : ℕ) : ℂ) by norm_num, ← Nat.cast_pow, Nat.cast_eq_one] at hk1
    have := Nat.one_lt_pow hk.ne' (by norm_num : 1 < 4)
    omega
  exact hord (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, h⟩)

/-- An element of unboundedly growing trace is no conjugate power of a fixed hyperbolic one. -/
theorem eq_zero_of_isConj_family {n m : ℤ}
    (h : ∀ K : ℝ, ∃ Y : GL (Fin 2) ℂ, (Y : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
      K ≤ ‖(Y : Matrix (Fin 2) (Fin 2) ℂ).trace‖ ∧
      IsConj (ProjGenLinGroup.mk diagTwo ^ n) (ProjGenLinGroup.mk Y ^ m)) : n = 0 ∧ m = 0 := by
  have hm : m = 0 := by
    by_contra hm
    set C := ‖((diagTwo : Matrix (Fin 2) (Fin 2) ℂ) ^ n.natAbs).trace‖
    obtain ⟨Y, hY, hK, hconj⟩ := h (max 3 (C + 1))
    obtain ⟨p, hp⟩ := isConj_iff.1 hconj
    obtain ⟨P, rfl⟩ := ProjGenLinGroup.mk_surjective p
    rw [← map_zpow, ← map_zpow, ← map_inv, ← map_mul, ← map_mul] at hp
    have key := trace_sq_eq_of_mk_eq hp
    obtain ⟨hd1, ht1⟩ := trace_sq_zpow diagTwo (by simp [diagTwo, det_fin_two]) n
    obtain ⟨hd2, ht2⟩ := trace_sq_zpow Y hY m
    rw [hd2, Units.val_mul, Units.val_mul, Matrix.det_units_conj, Matrix.trace_units_conj, hd1,
      mul_one, mul_one, ht1, ht2] at key
    have hn := congrArg norm key
    rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at hn
    have := norm_trace_le_norm_trace_pow hY ((le_max_left _ _).trans hK)
      (Int.natAbs_ne_zero.2 hm)
    linarith [(le_max_right 3 (C + 1)).trans hK]
  subst hm
  obtain ⟨Y, -, -, hconj⟩ := h 0
  rw [zpow_zero, isConj_one_left] at hconj
  exact ⟨eq_zero_of_mk_diagTwo_zpow hconj, rfl⟩

/-- A matrix of determinant one and trace `2 cos (π / a)` has order dividing `a`. -/
theorem mk_pow_eq_one_of_trace {a : ℕ} (ha : 2 ≤ a) (X : GL (Fin 2) ℂ)
    (hd : (X : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (ht : (X : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * (Real.cos (π / a) : ℂ)) :
    ProjGenLinGroup.mk X ^ a = 1 := by
  set p : ℂˣ := Units.mk0 (Complex.exp ((π / a : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
  have hp : orderOf (p * p) = a := orderOf_exp_mul_self (by omega)
  have hne : (p : ℂ) ≠ (p : ℂ)⁻¹ := fun e => mul_self_ne_one hp ha
    (Units.ext (by rw [Units.val_mul, Units.val_one]; nth_rw 1 [e]; simp))
  refine orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq ?_)
  rw [orderOf_mk_eq X (ν₁ := (p : ℂ)) (ν₂ := (p : ℂ)⁻¹) (by rw [ht, ← exp_add_inv]; rfl)
    (by rw [hd, mul_inv_cancel₀ p.ne_zero]) hne, div_inv_eq_mul, ← Units.val_mul, orderOf_units,
    hp]

/-- A family of two pairs of elliptic elements of prescribed orders: the first pair is fixed and
has the product `diagTwo`, the second has the given diagonal product, and one mixed trace is
unbounded. -/
theorem exists_twisted_pairs {a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (inverse : Bool) (K : ℝ) :
    ∃ A B C E : GL (Fin 2) ℂ, ProjGenLinGroup.mk A ^ a = 1 ∧ ProjGenLinGroup.mk B ^ b = 1 ∧
      ProjGenLinGroup.mk C ^ c = 1 ∧ ProjGenLinGroup.mk E ^ d = 1 ∧ A * B = diagTwo ∧
      C * E = (bif inverse then diagTwo⁻¹ else diagTwo) ∧
      ((B * C : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
      K ≤ ‖((B * C : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace‖ := by
  obtain ⟨μ, hμ0, hμ1, hμD⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ μ * μ - 1 ≠ 0 ∧
      ((bif inverse then diagTwo⁻¹ else diagTwo : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![μ, 0; 0, 1 / μ] := by
    cases inverse
    · exact ⟨2, two_ne_zero, by norm_num, rfl⟩
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      show ((diagTwo⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [Matrix.coe_units_inv]
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagTwo, Matrix.mul_apply, Fin.sum_univ_two]
  -- the diagonal entry of the first member of a pair
  have hsolve : ∀ (ν s t : ℂ), ν ≠ 0 → ν * ν - 1 ≠ 0 →
      ∃ p q : ℂ, p + q = s ∧ q * ν + p * (1 / ν) = t := by
    intro ν s t h0 h1
    refine ⟨s - (t * ν - s) / (ν * ν - 1), (t * ν - s) / (ν * ν - 1), by ring, ?_⟩
    generalize hw : (t * ν - s) / (ν * ν - 1) = w
    rw [div_eq_iff h1] at hw
    field_simp
    linear_combination -hw
  let τ : ℕ → ℂ := fun k => 2 * (Real.cos (π / k) : ℂ)
  obtain ⟨p, q, hpq, hpq'⟩ := hsolve 2 (τ a) (τ b) two_ne_zero (by norm_num)
  obtain ⟨p', q', hpq₂, hpq₂'⟩ := hsolve μ (τ c) (τ d) hμ0 hμ1
  obtain ⟨u, hu1, huK⟩ : ∃ u : ℝ, 1 ≤ u ∧ 2 * (|K| + ‖q * 2 * p' + p * (1 / 2) * q'‖ +
      ‖(p * q - 1) * 2 * (p' * q' - 1)‖) + 1 ≤ u :=
    ⟨_, le_add_of_nonneg_left (by positivity), le_refl _⟩
  have hu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  let A : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![p, 1; p * q - 1, q]
    (by simp [det_fin_two])
  let C : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![p', (p' * q' - 1) / u; (u : ℂ), q']
    (by simp [det_fin_two, div_mul_cancel₀ _ hu])
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [A, det_fin_two]
  have hC : (C : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [C, det_fin_two, div_mul_cancel₀ _ hu]
  have hinv : ∀ X : GL (Fin 2) ℂ, (X : Matrix (Fin 2) (Fin 2) ℂ).det = 1 →
      ((X⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        adjugate (X : Matrix (Fin 2) (Fin 2) ℂ) := fun X hX => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hX, Ring.inverse_one, one_smul]
  have hD : ((diagTwo : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [diagTwo, det_fin_two]
  have hD' : ((bif inverse then diagTwo⁻¹ else diagTwo : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [hμD, det_fin_two, hμ0]
  refine ⟨A, A⁻¹ * diagTwo, C, C⁻¹ * bif inverse then diagTwo⁻¹ else diagTwo,
    mk_pow_eq_one_of_trace ha A hA ?_, mk_pow_eq_one_of_trace hb _ ?_ ?_,
    mk_pow_eq_one_of_trace hc C hC ?_, mk_pow_eq_one_of_trace hd _ ?_ ?_, by group, by group,
    ?_, ?_⟩
  · simp [A, trace_fin_two, hpq, τ]
  · rw [Units.val_mul, det_mul, hinv A hA, det_adjugate, hA, hD]
    simp
  · rw [Units.val_mul, hinv A hA]
    simp [A, diagTwo, trace_fin_two, adjugate_fin_two]
    simpa [τ] using hpq'
  · simp [C, trace_fin_two, hpq₂, τ]
  · rw [Units.val_mul, det_mul, hinv C hC, det_adjugate, hC, hD']
    simp
  · rw [Units.val_mul, hinv C hC, hμD]
    simp [C, trace_fin_two, adjugate_fin_two]
    simpa [τ] using hpq₂'
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hinv A hA, det_adjugate, hA, hD, hC]
    simp
  · have e : ((A⁻¹ * diagTwo * C : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        (q * 2 * p' + p * (1 / 2) * q') - ((p * q - 1) * 2 * (p' * q' - 1)) / u - (u : ℂ) / 2 := by
      rw [Units.val_mul, Units.val_mul, hinv A hA]
      simp [A, C, diagTwo, trace_fin_two, adjugate_fin_two]
      ring
    rw [e]
    set P := q * 2 * p' + p * (1 / 2) * q'
    set R := (p * q - 1) * 2 * (p' * q' - 1)
    have h1 : ‖R / u‖ ≤ ‖R‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact div_le_self (norm_nonneg _) hu1
    have h2 : ‖(u : ℂ) / 2‖ = u / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      norm_num
    have h3 := norm_sub_norm_le ((u : ℂ) / 2) (P - R / u)
    have h4 := norm_sub_le P (R / (u : ℂ))
    rw [norm_sub_rev ((u : ℂ) / 2)] at h3
    linarith [le_abs_self K]

/-- Two pairs of cones of a sphere that share one cone. -/
theorem eq_zero_of_isConj_zpow_sphere (hr : 4 ≤ r) (hα : ∀ i, 2 ≤ α i) {n m : ℤ}
    (h : IsConj ((PresentedGroup.of (cone ⟨0, by omega⟩) *
        PresentedGroup.of (cone ⟨1, by omega⟩) : OrbifoldGroup true 0 α) ^ n)
      ((PresentedGroup.of (cone ⟨1, by omega⟩) *
        PresentedGroup.of (cone ⟨2, by omega⟩)) ^ m)) : n = 0 ∧ m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 4 := ⟨r - 4, by omega⟩
  refine eq_zero_of_isConj_family fun K => ?_
  obtain ⟨A, B, C, E, hA, hB, hC, hE, hAB, hCE, hdet, hK⟩ :=
    exists_twisted_pairs (hα 0) (hα 1) (hα 2) (hα 3) true K
  let x : Fin (k + 4) → PGL(2, ℂ) := Fin.cons (ProjGenLinGroup.mk A)
    (Fin.cons (ProjGenLinGroup.mk B) (Fin.cons (ProjGenLinGroup.mk C)
      (Fin.cons (ProjGenLinGroup.mk E) fun _ => 1)))
  have hx : ∀ i, x i ^ α i = 1 := by
    refine Fin.cases hA (Fin.cases hB (Fin.cases hC (Fin.cases hE fun j => ?_)))
    simp [x]
  have hprod : (List.ofFn x).prod = 1 := by
    simp only [x, List.ofFn_cons, List.prod_cons, List.ofFn_const, List.prod_replicate, one_pow,
      mul_one, ← map_mul, hCE, cond_true]
    rw [← mul_assoc A, hAB, mul_inv_cancel, map_one]
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α)
    (Sum.elim x fun p : Fin 0 × Bool => p.1.elim0) (fun i => hx i)
    (by simp only [cone, Sum.elim_inl]; rw [hprod]; simp [surfaceWord])
  refine ⟨B * C, hdet, hK, ?_⟩
  have e := φ.map_isConj h
  rw [map_zpow, map_zpow, map_mul, map_mul] at e
  simp only [hφ, cone, Sum.elim_inl] at e
  rw [show x ⟨0, by omega⟩ = ProjGenLinGroup.mk A from rfl,
    show x ⟨1, by omega⟩ = ProjGenLinGroup.mk B from rfl,
    show x ⟨2, by omega⟩ = ProjGenLinGroup.mk C from rfl, ← map_mul, ← map_mul, hAB] at e
  exact e

/-- The exchange of the two factors. -/
def factorSwap (P : Type*) [Group P] : ℤˣ →* MulAut (P × P) where
  toFun u := if u = 1 then 1 else MulEquiv.prodComm
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext x <;> simp

theorem factorSwap_neg_one {P : Type*} [Group P] (x : P × P) :
    factorSwap P (-1) x = x.swap :=
  rfl

/-- The square of the exchange followed by a translation on one factor. -/
theorem inl_mul_inr_sq {P : Type*} [Group P] (d : P) :
    (SemidirectProduct.inl (d, 1) * SemidirectProduct.inr (-1) :
      (P × P) ⋊[factorSwap P] ℤˣ) ^ 2 = SemidirectProduct.inl (d, d) := by
  ext <;> simp [pow_two, factorSwap_neg_one]

/-- The conjugate by the exchange followed by a translation on one factor. -/
theorem inl_mul_inr_conj {P : Type*} [Group P] (d p q : P) :
    (SemidirectProduct.inl (d, 1) * SemidirectProduct.inr (-1) :
        (P × P) ⋊[factorSwap P] ℤˣ) * SemidirectProduct.inl (p, q) *
      (SemidirectProduct.inl (d, 1) * SemidirectProduct.inr (-1))⁻¹ =
      SemidirectProduct.inl (d * q * d⁻¹, p) := by
  ext <;> simp [factorSwap_neg_one]

/-- Two pairs of the same two cones of a projective plane. -/
theorem eq_zero_of_isConj_zpow_projective (hr : 2 ≤ r) (hα : ∀ i, 2 ≤ α i) {n m : ℤ}
    (h : IsConj (((PresentedGroup.of (cone ⟨0, by omega⟩) : OrbifoldGroup false 1 α) *
        PresentedGroup.of (cone ⟨1, by omega⟩)) ^ n)
      (((PresentedGroup.of (cone ⟨0, by omega⟩) : OrbifoldGroup false 1 α) *
        ((PresentedGroup.of (Sum.inr (0, ())) : OrbifoldGroup false 1 α) *
        PresentedGroup.of (cone ⟨1, by omega⟩) *
        (PresentedGroup.of (Sum.inr (0, ())) : OrbifoldGroup false 1 α)⁻¹)) ^ m)) :
    n = 0 ∧ m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  refine eq_zero_of_isConj_family fun K => ?_
  obtain ⟨A, B, C, E, hA, hB, hC, hE, hAB, hCE, hdet, hK⟩ :=
    exists_twisted_pairs (hα 0) (hα 1) (hα 0) (hα 1) false K
  let D : PGL(2, ℂ) := ProjGenLinGroup.mk diagTwo
  let ι : PGL(2, ℂ) × PGL(2, ℂ) →* (PGL(2, ℂ) × PGL(2, ℂ)) ⋊[factorSwap PGL(2, ℂ)] ℤˣ :=
    SemidirectProduct.inl
  let t : (PGL(2, ℂ) × PGL(2, ℂ)) ⋊[factorSwap PGL(2, ℂ)] ℤˣ :=
    ι (D⁻¹, 1) * SemidirectProduct.inr (-1)
  let x : Fin (k + 2) → (PGL(2, ℂ) × PGL(2, ℂ)) ⋊[factorSwap PGL(2, ℂ)] ℤˣ := Fin.cons (ι (ProjGenLinGroup.mk A, ProjGenLinGroup.mk C))
    (Fin.cons (ι (ProjGenLinGroup.mk B, ProjGenLinGroup.mk E)) fun _ => 1)
  have hx : ∀ i, x i ^ α i = 1 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · show ι _ ^ _ = 1
      rw [← map_pow, Prod.pow_mk, hA, hC, ← Prod.one_eq_mk, map_one]
    · show ι _ ^ _ = 1
      rw [← map_pow, Prod.pow_mk]
      erw [hB, hE]
      rw [← Prod.one_eq_mk, map_one]
    · simp [x]
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := false) (g := 1) (α := α)
    (Sum.elim x fun _ : Fin 1 × Unit => t) (fun i => hx i)
    (by
      simp [cone, x, surfaceWord, List.finRange_succ, t, ι, inl_mul_inr_sq]
      simp [← map_mul, hAB, hCE, D, ← Prod.one_eq_mk])
  have e := φ.map_isConj h
  rw [map_zpow, map_zpow, map_mul, map_mul, map_mul, map_mul, map_inv] at e
  simp only [hφ, cone, Sum.elim_inl, Sum.elim_inr] at e
  rw [show x ⟨0, by omega⟩ = ι (ProjGenLinGroup.mk A, ProjGenLinGroup.mk C) from rfl,
    show x ⟨1, by omega⟩ = ι (ProjGenLinGroup.mk B, ProjGenLinGroup.mk E) from rfl] at e
  have hconj : t * ι (ProjGenLinGroup.mk B, ProjGenLinGroup.mk E) * t⁻¹ =
      ι (D⁻¹ * ProjGenLinGroup.mk E * D, ProjGenLinGroup.mk B) := by
    simpa [t, ι] using inl_mul_inr_conj D⁻¹ (ProjGenLinGroup.mk B) (ProjGenLinGroup.mk E)
  rw [hconj, ← map_mul, ← map_mul, ← map_zpow, ← map_zpow] at e
  obtain ⟨w, hw⟩ := isConj_iff.1 e
  have hl := congrArg SemidirectProduct.left hw
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.inv_left] at hl
  simp [ι, ← map_mul, hAB, hCE] at hl
  refine ⟨B * C, hdet, hK, ?_⟩
  have hconjCB : IsConj (ProjGenLinGroup.mk (C * B) ^ m) (ProjGenLinGroup.mk (B * C) ^ m) :=
    isConj_iff.2 ⟨ProjGenLinGroup.mk B, by
      rw [← conj_zpow, ← map_inv, ← map_mul, ← map_mul]; group⟩
  refine IsConj.trans ?_ hconjCB
  refine isConj_iff.2 ⟨w.left.2, ?_⟩
  rcases Int.units_eq_one_or w.right with hu | hu <;> simp [hu, factorSwap] at hl <;>
    simpa [mul_assoc] using congrArg Prod.snd hl

end NormalSurfaces.SeifertClass
