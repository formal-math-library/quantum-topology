/-
Quotients of orbifold groups keeping the orders of the cone elements.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.PGLTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Quotients of orbifold groups

For prescribed orders `α i` there are elements of exactly these orders satisfying the relation of
an orbifold group, in a finite group and, with an element of infinite order when the orbifold is
not spherical, in `PGL(2, ℂ)`.  So in the orbifold group each cone element has exactly its order,
in some finite quotient too, and off the spherical orbifolds the group is infinite.

## Main results

* `NormalSurfaces.SeifertClass.exists_finite_sphere`: a sphere with at least three cone points.
* `NormalSurfaces.SeifertClass.exists_finite_surface`: the other bases.
* `NormalSurfaces.SeifertClass.exists_infinite_sphere`: at least four cone points on a sphere.
* `NormalSurfaces.SeifertClass.exists_infinite_triangle`: three with `1/a + 1/b + 1/c ≤ 1`.
* `NormalSurfaces.SeifertClass.exists_infinite_projective`: at least two on a projective plane.
-/

open Matrix
open scoped MatrixGroups commutatorElement Real

namespace NormalSurfaces.SeifertClass

variable {K : Type*} [Field K]

/-- The last cone element: a product of an upper and a lower triangular class takes any ratio of
eigenvalues other than `1`. -/
theorem orderOf_upper_mul_lower {δ μ ν c : Kˣ} (hν : ν ≠ 1) (hc : c * c = δ * μ * ν) :
    orderOf (upper δ 1 * lower μ ((c : K) + c / ν - δ * μ - 1)) = orderOf ν := by
  have hν0 : (ν : K) ≠ 0 := ν.ne_zero
  rw [upper, lower, ← map_mul, orderOf_mk_eq _ (ν₁ := (c : K)) (ν₂ := (c : K) / ν),
    div_div_eq_mul_div, mul_div_cancel_left₀ _ c.ne_zero, orderOf_units]
  · simp [trace_fin_two]
    ring
  · simp [det_fin_two]
    have h : (c : K) * c = δ * μ * ν := by exact_mod_cast congrArg Units.val hc
    field_simp
    linear_combination -h
  · intro h
    refine hν (Units.ext ?_)
    rw [eq_div_iff hν0] at h
    exact mul_left_cancel₀ c.ne_zero (by simpa using h)

/-- On a sphere with `n + 3` cone points, over any field with square roots of the product of the
ratios: elements of the orders of the ratios with product one, the first two upper triangular. -/
theorem exists_sphere_tuple {n : ℕ} (l : Fin (n + 3) → Kˣ) (hl : ∀ i, l i ≠ 1) {c : Kˣ}
    (hc : c * c = ∏ i, l i) :
    ∃ x : Fin (n + 3) → PGL(2, K), (∀ i, orderOf (x i) = orderOf (l i)) ∧
      (List.ofFn x).prod = 1 ∧ x 0 = upper (l 0) 1 ∧ (1 ≤ n → x 1 = upper (l 1) 0) := by
  set δ : Kˣ := ∏ i : Fin (n + 1), l i.castSucc.castSucc
  set μ := l (Fin.last (n + 1)).castSucc
  set ν := l (Fin.last (n + 2))
  have hδ : c * c = δ * μ * ν := by
    rw [hc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  let init : Fin (n + 1) → PGL(2, K) := fun i =>
    upper (l i.castSucc.castSucc) (if i = 0 then 1 else 0)
  let B := lower μ ((c : K) + c / ν - δ * μ - 1)
  have hinit : (List.ofFn init).prod = upper δ 1 := by
    have h0 : ∀ i : Fin n, init i.succ = upper (l i.succ.castSucc.castSucc) 0 := fun i => by
      simp [init, Fin.succ_ne_zero]
    rw [List.ofFn_succ, List.prod_cons, funext h0,
      prod_ofFn_upper fun i : Fin n => l i.succ.castSucc.castSucc]
    simp [init, upper_mul, δ, Fin.prod_univ_succ]
  let x : Fin (n + 3) → PGL(2, K) := Fin.snoc (Fin.snoc init B) (upper δ 1 * B)⁻¹
  refine ⟨x, fun i => ?_, ?_, ?_, fun h1 => ?_⟩
  · refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
    · simp only [x, Fin.snoc_last, orderOf_inv]
      exact orderOf_upper_mul_lower (hl _) hδ
    · simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
      exact orderOf_lower (hl _) _
    · simp only [x, Fin.snoc_castSucc, init]
      exact orderOf_upper (hl _) _
  · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.ofFn_succ',
      List.concat_eq_append, List.prod_append]
    simp only [x, Fin.snoc_castSucc, Fin.snoc_last, List.prod_cons, List.prod_nil, mul_one]
    rw [hinit]
    exact mul_inv_cancel _
  · rw [show (0 : Fin (n + 3)) = (0 : Fin (n + 1)).castSucc.castSucc from rfl]
    simp [x, init]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show x (1 : Fin (n + 1 + 1)).castSucc.castSucc = upper (l 1) 0
    simp only [x, Fin.snoc_castSucc]
    simp [init]

/-- Units of a finite field whose squares have prescribed orders. -/
theorem exists_units_zmod {ι : Type*} [Fintype ι] (α : ι → ℕ) (hα : ∀ i, 0 < α i) :
    ∃ p : ℕ, p.Prime ∧ ∃ ρ : ι → (ZMod p)ˣ, ∀ i, orderOf (ρ i * ρ i) = α i := by
  have hN : 2 * ∏ i, α i ≠ 0 :=
    mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (hα i).ne')
  obtain ⟨p, hp, -, hp1⟩ := Nat.exists_prime_gt_modEq_one 1 hN
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  refine ⟨p, hp, fun i => g ^ ((p - 1) / (2 * α i)), fun i => ?_⟩
  have hdvd : 2 * α i ∣ p - 1 :=
    ((mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem α (Finset.mem_univ i))).trans
      ((Nat.modEq_iff_dvd' hp.one_le).1 hp1.symm))
  obtain ⟨m, hm⟩ := hdvd
  have h2 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hd : (p - 1) / α i = (p - 1) / (2 * α i) + (p - 1) / (2 * α i) := by
    rw [hm, Nat.mul_div_cancel_left _ (by have := hα i; omega), mul_comm 2 (α i), mul_assoc,
      Nat.mul_div_cancel_left _ (hα i), two_mul]
  rw [← pow_add, ← hd, ← hg]
  refine orderOf_pow_orderOf_div (by omega) ?_
  rw [hg, hm]
  exact ⟨2 * m, by ring⟩

/-- A unit whose square has order at least two is not a square root of one. -/
theorem mul_self_ne_one {G : Type*} [Monoid G] {ρ : G} {a : ℕ} (h : orderOf (ρ * ρ) = a)
    (ha : 2 ≤ a) : ρ * ρ ≠ 1 := fun h1 => by
  rw [h1, orderOf_one] at h
  omega

/-- A finite quotient of the orbifold group of a sphere with at least three cone points in which
each cone element keeps its order. -/
theorem exists_finite_sphere {n : ℕ} (α : Fin (n + 3) → ℕ) (hα : ∀ i, 2 ≤ α i) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (x : Fin (n + 3) → F),
      (∀ i, orderOf (x i) = α i) ∧ (List.ofFn x).prod = 1 := by
  obtain ⟨p, hp, ρ, hρ⟩ := exists_units_zmod α fun i => by have := hα i; omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx, hprod, -⟩ := exists_sphere_tuple (fun i => ρ i * ρ i)
    (fun i => mul_self_ne_one (hρ i) (hα i)) (c := ∏ i, ρ i) Finset.prod_mul_distrib.symm
  exact ⟨PGL(2, ZMod p), inferInstance,
    Finite.of_surjective _ ProjGenLinGroup.mk_surjective, x, fun i => (hx i).trans (hρ i), hprod⟩

/-- A finite group with elements of prescribed orders whose product is both a commutator and a
square: a quotient for every base other than the sphere. -/
theorem exists_finite_surface {r : ℕ} (α : Fin r → ℕ) (hα : ∀ i, 0 < α i) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (x : Fin r → F) (a b : F),
      (∀ i, orderOf (x i) = α i) ∧ (List.ofFn x).prod = a * a ∧
        (List.ofFn x).prod = ⁅a, b⁆ := by
  obtain ⟨p, hp, ρ, hρ⟩ := exists_units_zmod α hα
  have : Fact p.Prime := ⟨hp⟩
  set c := ∏ i, ρ i with hc
  have hprod : (List.ofFn fun i => upper (ρ i * ρ i) (0 : ZMod p)).prod = upper (c * c) 0 := by
    rw [prod_ofFn_upper, Finset.prod_mul_distrib]
  let w : PGL(2, ZMod p) := ProjGenLinGroup.mk
    (GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two]))
  refine ⟨PGL(2, ZMod p), inferInstance, Finite.of_surjective _ ProjGenLinGroup.mk_surjective,
    fun i => upper (ρ i * ρ i) 0, upper c 0, w,
    fun i => (orderOf_upper_zero _).trans (hρ i), ?_, ?_⟩
  · rw [hprod, upper_mul, mul_zero, add_zero]
  · have h : upper c (0 : ZMod p) * w = upper (c * c) 0 * (w * upper c 0) := by
      simp only [upper, w, ← map_mul]
      refine ProjGenLinGroup.mk_eq_mk_iff.2 ⟨c, Units.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, scalar_apply]
    rw [hprod, commutatorElement_def, h]
    group

/-- The square of the unit `exp (π I / a)` has order `a`. -/
theorem orderOf_exp_mul_self {a : ℕ} (ha : a ≠ 0) :
    orderOf (Units.mk0 (Complex.exp ((π / a : ℝ) * Complex.I)) (Complex.exp_ne_zero _) *
      Units.mk0 (Complex.exp ((π / a : ℝ) * Complex.I)) (Complex.exp_ne_zero _)) = a := by
  rw [← orderOf_units, Units.val_mul, Units.val_mk0, ← Complex.exp_add]
  refine (Eq.symm ?_)
  rw [show ((π / a : ℝ) : ℂ) * Complex.I + ((π / a : ℝ) : ℂ) * Complex.I =
      2 * π * Complex.I / a by push_cast; ring]
  exact (Complex.isPrimitiveRoot_exp a ha).eq_orderOf

/-- A sphere with at least four cone points has an infinite quotient keeping the orders. -/
theorem exists_infinite_sphere {n : ℕ} (hn : 1 ≤ n) (α : Fin (n + 3) → ℕ) (hα : ∀ i, 2 ≤ α i) :
    ∃ x : Fin (n + 3) → PGL(2, ℂ), (∀ i, orderOf (x i) = α i) ∧ (List.ofFn x).prod = 1 ∧
      ¬IsOfFinOrder ⁅x 0, x 1⁆ := by
  let ρ : Fin (n + 3) → ℂˣ := fun i =>
    Units.mk0 (Complex.exp ((π / α i : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
  have hρ : ∀ i, orderOf (ρ i * ρ i) = α i := fun i =>
    orderOf_exp_mul_self (by have := hα i; omega)
  obtain ⟨x, hx, hprod, h0, h1⟩ := exists_sphere_tuple (fun i => ρ i * ρ i)
    (fun i => mul_self_ne_one (hρ i) (hα i)) (c := ∏ i, ρ i) Finset.prod_mul_distrib.symm
  refine ⟨x, fun i => (hx i).trans (hρ i), hprod, ?_⟩
  rw [h0, h1 hn]
  refine not_isOfFinOrder_commutator_upper _ _ fun h => mul_self_ne_one (hρ 1) (hα 1) ?_
  exact Units.ext (by simpa [eq_comm] using h)

/-- A projective plane with at least two cone points has an infinite quotient keeping the
orders. -/
theorem exists_infinite_projective {n : ℕ} (α : Fin (n + 2) → ℕ) (hα : ∀ i, 2 ≤ α i) :
    ∃ (x : Fin (n + 2) → PGL(2, ℂ)) (a : PGL(2, ℂ)), (∀ i, orderOf (x i) = α i) ∧
      (List.ofFn x).prod = a * a ∧ ¬IsOfFinOrder ⁅x 0, x 1⁆ := by
  let ρ : Fin (n + 2) → ℂˣ := fun i =>
    Units.mk0 (Complex.exp ((π / α i : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
  have hρ : ∀ i, orderOf (ρ i * ρ i) = α i := fun i =>
    orderOf_exp_mul_self (by have := hα i; omega)
  set l : Fin (n + 2) → ℂˣ := fun i => ρ i * ρ i
  have hl : ∀ i, l i ≠ 1 := fun i => mul_self_ne_one (hρ i) (hα i)
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℂˣ, c * c = ∏ i, l i ∧ (c : ℂ) + 1 ≠ 0 := by
    by_cases h : ((∏ i, ρ i : ℂˣ) : ℂ) + 1 = 0
    · refine ⟨-∏ i, ρ i, by rw [neg_mul_neg, Finset.prod_mul_distrib], ?_⟩
      rw [Units.val_neg, eq_neg_of_add_eq_zero_left h]
      norm_num
    · exact ⟨∏ i, ρ i, Finset.prod_mul_distrib.symm, h⟩
  let x : Fin (n + 2) → PGL(2, ℂ) := fun i => upper (l i) (if i = 0 then 1 else 0)
  refine ⟨x, upper c (1 / ((c : ℂ) + 1)), fun i => (orderOf_upper (hl i) _).trans (hρ i), ?_, ?_⟩
  · have h0 : ∀ i : Fin (n + 1), x i.succ = upper (l i.succ) 0 := fun i => by
      simp [x, Fin.succ_ne_zero]
    rw [List.ofFn_succ, List.prod_cons, funext h0, prod_ofFn_upper fun i : Fin (n + 1) => l i.succ,
      upper_mul, upper_mul, hc, ← Fin.prod_univ_succ]
    congr 1
    rw [mul_zero, zero_add, if_pos rfl, mul_one_div, ← add_div, div_self hc1]
  · refine not_isOfFinOrder_commutator_upper _ _ fun h => hl 1 ?_
    exact Units.ext (by simpa [eq_comm] using h)

/-- A non-trivial element of determinant one with a real trace at least two has infinite order. -/
theorem not_isOfFinOrder_mk_of_two_le (g : GL (Fin 2) ℂ) {t : ℝ}
    (ht : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = t) (ht2 : 2 ≤ t)
    (hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) (hne : g ≠ 1) :
    ¬IsOfFinOrder (ProjGenLinGroup.mk g) := by
  obtain rfl | hlt := ht2.eq_or_lt
  · exact not_isOfFinOrder_mk g (by simpa using ht) hd hne
  set r := Real.sqrt (t ^ 2 - 4)
  have hr : r * r = t ^ 2 - 4 := Real.mul_self_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  set u : ℝ := (t + r) / 2
  have hu : 1 < u := by show 1 < (t + r) / 2; linarith
  have h1 : u * (t - u) = 1 := by show (t + r) / 2 * (t - (t + r) / 2) = 1; linarith
  have hne2 : (u : ℂ) ≠ ((t - u : ℝ) : ℂ) := by
    intro h
    have : u = t - u := Complex.ofReal_injective h
    nlinarith
  rw [← orderOf_eq_zero_iff, orderOf_mk_eq g (ν₁ := (u : ℂ)) (ν₂ := ((t - u : ℝ) : ℂ))
    (by rw [ht]; push_cast; ring) (by rw [hd, ← Complex.ofReal_mul, h1, Complex.ofReal_one]) hne2,
    orderOf_eq_zero_iff, ← Complex.ofReal_div, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, hk1⟩
  have h2 : (u / (t - u)) ^ k = 1 := by exact_mod_cast hk1
  have h3 : 1 < u / (t - u) := by
    rw [show t - u = 1 / u by field_simp; linarith, div_div_eq_mul_div, div_one]
    nlinarith
  exact (one_lt_pow₀ h3 hk.ne').ne' h2

/-- Twice a cosine as a sum of exponentials. -/
theorem exp_add_inv (A : ℝ) :
    Complex.exp (A * Complex.I) + (Complex.exp (A * Complex.I))⁻¹ = 2 * (Real.cos A : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos, ← Complex.exp_neg, neg_mul]

/-- A triangle group that is not spherical has an infinite quotient keeping the orders. -/
theorem exists_infinite_triangle {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b * c + a * c + a * b ≤ a * b * c) :
    ∃ x y : PGL(2, ℂ), orderOf x = a ∧ orderOf y = b ∧ orderOf (x * y) = c ∧
      ¬IsOfFinOrder ⁅x, y⁆ := by
  set A : ℝ := π / a
  set B : ℝ := π / b
  set C : ℝ := π / c
  set p : ℂˣ := Units.mk0 (Complex.exp (A * Complex.I)) (Complex.exp_ne_zero _) with hp
  set q : ℂˣ := Units.mk0 (Complex.exp (B * Complex.I)) (Complex.exp_ne_zero _) with hq
  set w : ℂˣ := Units.mk0 (Complex.exp (C * Complex.I)) (Complex.exp_ne_zero _)
  have hpo : orderOf (p * p) = a := orderOf_exp_mul_self (by omega)
  have hqo : orderOf (q * q) = b := orderOf_exp_mul_self (by omega)
  have hwo : orderOf (w * w) = c := orderOf_exp_mul_self (by omega)
  set e : ℂˣ := -(p * q * w)
  set s : ℂ := (e : ℂ) + e / (w * w : ℂˣ) - (p * p : ℂˣ) * (q * q : ℂˣ) - 1
  refine ⟨upper (p * p) 1, lower (q * q) s,
    (orderOf_upper (mul_self_ne_one hpo ha) 1).trans hpo,
    (orderOf_lower (mul_self_ne_one hqo hb) s).trans hqo,
    (orderOf_upper_mul_lower (mul_self_ne_one hwo hc) (c := e)
      (by simp only [e, neg_mul_neg]; ac_rfl)).trans hwo, ?_⟩
  let gA : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![((p * p : ℂˣ) : ℂ), 1; 0, 1]
    (by simp [det_fin_two])
  let gB : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![((q * q : ℂˣ) : ℂ), 0; s, 1]
    (by simp [det_fin_two])
  rw [show upper (p * p) (1 : ℂ) = ProjGenLinGroup.mk gA from rfl,
    show lower (q * q) s = ProjGenLinGroup.mk gB from rfl, ← map_commutatorElement]
  have hne : ⁅gA, gB⁆ ≠ 1 := fun h1 => by
    have := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      (commutatorElement_eq_one_iff_mul_comm.1 h1)
    refine mul_self_ne_one hqo hb (Units.ext ?_)
    simpa [gA, gB, Matrix.mul_apply, Fin.sum_univ_two, eq_comm] using this
  have hdet : ((⁅gA, gB⁆ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _), Units.val_one]
  set T := ((⁅gA, gB⁆ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace with hT
  have hTs : (T - 2) * ((p * p : ℂˣ) * (q * q : ℂˣ)) =
      s * (s + (1 - (p * p : ℂˣ)) * (1 - (q * q : ℂˣ))) := by
    have key : (⁅gA, gB⁆ : GL (Fin 2) ℂ) * (gB * gA) = gA * gB := by
      rw [commutatorElement_def]; group
    have hk := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ)) key
    have h00 := congr_fun (congr_fun hk 0) 0
    have h01 := congr_fun (congr_fun hk 0) 1
    have h10 := congr_fun (congr_fun hk 1) 0
    have h11 := congr_fun (congr_fun hk 1) 1
    simp [gA, gB, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    rw [hT, trace_fin_two]
    push_cast
    linear_combination (s + 1) * h00 - s * (p : ℂ) * p * h01 - (q : ℂ) * q * h10 +
      (p : ℂ) * p * q * q * h11
  have hreal : T = ((2 + 4 * (Real.cos C + Real.cos (A + B)) *
      (Real.cos C + Real.cos (A - B)) : ℝ) : ℂ) := by
    have hplus : (p : ℂ) * q + ((p : ℂ) * q)⁻¹ = 2 * (Real.cos (A + B) : ℂ) := by
      rw [← exp_add_inv (A + B), hp, hq, Units.val_mk0, Units.val_mk0, ← Complex.exp_add,
        Complex.ofReal_add, add_mul]
    have hminus : (p : ℂ) / q + ((p : ℂ) / q)⁻¹ = 2 * (Real.cos (A - B) : ℂ) := by
      rw [← exp_add_inv (A - B), hp, hq, Units.val_mk0, Units.val_mk0, ← Complex.exp_sub,
        Complex.ofReal_sub, sub_mul]
    have hC : (w : ℂ) + (w : ℂ)⁻¹ = 2 * (Real.cos C : ℂ) := exp_add_inv C
    have hp0 : (p : ℂ) ≠ 0 := p.ne_zero
    have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
    have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
    have h1 : s = -((p : ℂ) * q) * (((w : ℂ) + (w : ℂ)⁻¹) + ((p : ℂ) * q + ((p : ℂ) * q)⁻¹)) := by
      simp only [s, e, Units.val_mul, Units.val_neg]
      field_simp
      ring
    have h2 : s + (1 - (p * p : ℂˣ)) * (1 - (q * q : ℂˣ)) =
        -((p : ℂ) * q) * (((w : ℂ) + (w : ℂ)⁻¹) + ((p : ℂ) / q + ((p : ℂ) / q)⁻¹)) := by
      simp only [s, e, Units.val_mul, Units.val_neg]
      field_simp
      ring
    rw [h2, h1, hC, hplus, hminus] at hTs
    refine add_right_cancel (b := -2) (mul_right_cancel₀
      (mul_ne_zero (p * p).ne_zero (q * q).ne_zero) ?_)
    rw [← sub_eq_add_neg, hTs, Units.val_mul, Units.val_mul]
    push_cast
    ring
  refine not_isOfFinOrder_mk_of_two_le _ hreal ?_ hdet hne
  have hπ := Real.pi_pos
  have hsum : A + B + C ≤ π := by
    have h' : ((b : ℝ) * c + a * c + a * b) ≤ a * b * c := by exact_mod_cast h
    have : A + B + C = π * (((b : ℝ) * c + a * c + a * b) / (a * b * c)) := by
      simp only [A, B, C]
      field_simp
    rw [this]
    exact mul_le_of_le_one_right hπ.le ((div_le_one (by positivity)).2 h')
  have hle : ∀ m : ℕ, 2 ≤ m → 0 < π / m ∧ π / m ≤ π / 2 := fun m hm =>
    ⟨div_pos hπ (by positivity),
      div_le_div_of_nonneg_left hπ.le two_pos (by exact_mod_cast hm)⟩
  obtain ⟨hA0, hA2⟩ := hle a ha
  obtain ⟨hB0, hB2⟩ := hle b hb
  obtain ⟨hC0, hC2⟩ := hle c hc
  have h1 : 0 ≤ Real.cos C + Real.cos (A + B) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hC0.le (by linarith : π - (A + B) ≤ π)
      (by linarith : C ≤ π - (A + B))
    rw [Real.cos_pi_sub] at this
    linarith
  have h2 : 0 ≤ Real.cos C + Real.cos (A - B) :=
    add_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hC2⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  nlinarith [mul_nonneg h1 h2]

end NormalSurfaces.SeifertClass
