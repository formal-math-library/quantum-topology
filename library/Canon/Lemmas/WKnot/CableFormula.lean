import Canon.Lemmas.WKnot.CableMatrix
import Canon.Lemmas.WKnot.SquareZero
import Canon.Lemmas.WKnot.CableDet
import Canon.Lemmas.WKnot.SetSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The sums over permutations of the cablings of a diagram

The generating function of the sums over permutations of the matrices of all cablings of a
diagram is determined by the power series `det (1 + T (1 - e ^ (-s d x)))`: if `ℓ` is its
logarithm, the cycles of length `j ≥ 2` contribute `-ℓ_j` and the cycles of length `1`
contribute the sum of the signs.
-/

/-! ### Set series: constants, multiples of the variables, generating functions -/

namespace SetSeries

variable {κ A : Type*} [DecidableEq κ] [CommRing A]

/-- The derivation `deg` kills the constants. -/
theorem deg_algebraMap (a : A) : deg (algebraMap A (SetSeries κ A) a) = 0 := by
  refine funext fun C => ?_
  rw [deg_apply, algebraMap_apply, zero_apply]
  split_ifs with h
  · rw [h, Finset.card_empty, Nat.cast_zero, zero_mul]
  · rw [mul_zero]

/-- A multiple of a variable has square zero. -/
theorem smul_eps_mul_smul_eps (r : A) (c : κ) :
    (r • eps c) * (r • eps c) = (0 : SetSeries κ A) := by
  rw [smul_mul_smul_comm, eps_mul_eps, smul_zero]

/-- A product of multiples of variables, one for each element of a set `V` of pairs, is
homogeneous of degree the number of elements of `V`. -/
theorem deg_prod_smul_eps {ι : Type*} [DecidableEq ι] (s : ι → A) (V : Finset (ι × κ)) :
    deg (∏ p ∈ V, s p.1 • eps p.2 : SetSeries κ A) = V.card • ∏ p ∈ V, s p.1 • eps p.2 := by
  refine funext fun C => ?_
  rw [deg_apply, natCast_smul_apply, prod_smul_eps_apply]
  split_ifs with h
  · rw [← h.2, Finset.card_image_of_injOn h.1, nsmul_eq_mul]
  · rw [mul_zero, smul_zero]

/-- The derivation `deg` of a generating function in multiples of the variables with constant
coefficients. -/
theorem deg_sum_prod_smul_eps_mul {ι : Type*} [DecidableEq ι] (s : ι → A)
    (P : Finset (Finset (ι × κ))) (g : Finset (ι × κ) → A) :
    deg (∑ V ∈ P, (∏ p ∈ V, s p.1 • eps p.2) * algebraMap A (SetSeries κ A) (g V)) =
      ∑ V ∈ P, V.card • ((∏ p ∈ V, s p.1 • eps p.2) * algebraMap A (SetSeries κ A) (g V)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [deg_mul, deg_prod_smul_eps, deg_algebraMap, mul_zero, add_zero, smul_mul_assoc]

/-- The constant term of a generating function in multiples of the variables. -/
theorem sum_prod_smul_eps_mul_apply_empty {ι : Type*} [DecidableEq ι] (s : ι → A)
    (U : Finset (ι × κ)) (g : Finset (ι × κ) → A) :
    (∑ V ∈ U.powerset, (∏ p ∈ V, s p.1 • eps p.2) * algebraMap A (SetSeries κ A) (g V) :
      SetSeries κ A) ∅ = g ∅ := by
  rw [sum_apply, Finset.sum_eq_single ∅]
  · rw [mul_algebraMap_apply, Finset.prod_empty, one_apply, if_pos rfl, one_mul]
  · intro V _ hV
    rw [mul_algebraMap_apply, prod_smul_eps_apply, if_neg, zero_mul]
    rintro ⟨-, h⟩
    exact hV (Finset.image_eq_empty.1 h)
  · exact fun h => absurd (Finset.empty_mem_powerset U) h

/-- The coefficients of a generating function, in multiples of the variables, whose terms
are counted with the number of their variables. -/
theorem sum_card_smul_prod_smul_eps_mul_apply {ι : Type*} [DecidableEq ι] (s : ι → A)
    (P : Finset (Finset (ι × κ))) (g : Finset (ι × κ) → A) (C : Finset κ) :
    (∑ S ∈ P, S.card • ((∏ p ∈ S, s p.1 • eps p.2) * algebraMap A (SetSeries κ A) (g S)) :
      SetSeries κ A) C =
      ∑ S ∈ P, if Set.InjOn Prod.snd (S : Set (ι × κ)) ∧ S.image Prod.snd = C then
        C.card • ((∏ p ∈ S, s p.1) * g S) else 0 := by
  rw [sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [natCast_smul_apply, mul_algebraMap_apply, prod_smul_eps_apply]
  split_ifs with h
  · rw [← h.2, Finset.card_image_of_injOn h.1]
  · rw [zero_mul, smul_zero]

/-- A sum over the sets of pairs that lie one to one over a single point `c` is a sum over
the points `(i, c)`. -/
theorem sum_powerset_univ_ite_singleton {ι M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [AddCommMonoid M] (c : κ) (F : Finset (ι × κ) → M) :
    (∑ S ∈ (Finset.univ : Finset (ι × κ)).powerset,
      if Set.InjOn Prod.snd (S : Set (ι × κ)) ∧ S.image Prod.snd = {c} then F S else 0) =
      ∑ i, F {(i, c)} := by
  rw [← Finset.sum_filter]
  have hfil : ((Finset.univ : Finset (ι × κ)).powerset.filter fun S : Finset (ι × κ) =>
      Set.InjOn Prod.snd (S : Set (ι × κ)) ∧ S.image Prod.snd = {c}) =
      Finset.univ.image fun i : ι => ({(i, c)} : Finset (ι × κ)) := by
    refine Finset.ext fun S => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨hinj, himg⟩
      have hcard : S.card = 1 := by
        rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_singleton]
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hcard
      rw [Finset.image_singleton, Finset.singleton_inj] at himg
      exact ⟨p.1, by rw [← himg]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by simp, by simp⟩
  rw [hfil, Finset.sum_image]
  intro i _ j _ h
  simpa using h

end SetSeries

namespace WKnot

open Finset PowerSeries SetSeries

/-! ### The set series of the exponential series and of `det (1 + T (1 - e ^ (-s d x)))` -/

section Polar

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- The set series of the exponential series is the product of the series `1 + ε c`. -/
theorem polar_exp : (polar (exp ℚ) : SetSeries κ ℚ) = ∏ c, (1 + eps c) := by
  refine funext fun C => ?_
  have h := prod_one_add_smul_eps_apply (1 : ℚ) (univ : Finset κ) C
  rw [if_pos (subset_univ C), one_pow] at h
  simp only [one_smul] at h
  rw [h, polar_apply, coeff_exp]
  have hne : (C.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp [hne]

/-- The product of the series `1 + ε c` is inverse to the product of the series `1 - ε c`. -/
theorem prod_one_add_eps_mul_prod_one_sub_eps {A : Type*} [CommRing A] :
    (∏ c : κ, (1 + eps c : SetSeries κ A)) * ∏ c : κ, (1 - eps c) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun c _ => ?_
  have h := eps_mul_eps (A := A) c
  calc (1 + eps c : SetSeries κ A) * (1 - eps c) = 1 - eps c * eps c := by ring
    _ = 1 := by rw [h, sub_zero]

/-- The set series of the powers `e ^ (-n x)` of the exponential series, for `n = ±1`. -/
theorem polar_exp_unit_zpow_neg {n : ℤ} (hn : n = 1 ∨ n = -1) :
    (polar (((isUnit_exp ℚ).unit ^ (-n) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) : SetSeries κ ℚ) =
      ∏ c, (1 - (n : ℚ) • eps c) := by
  rcases hn with rfl | rfl
  · have h1 : (polar (((isUnit_exp ℚ).unit ^ (-1 : ℤ) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) :
        SetSeries κ ℚ) =
        ((Units.map (polar : PowerSeries ℚ →+* SetSeries κ ℚ).toMonoidHom
          (isUnit_exp ℚ).unit)⁻¹ : (SetSeries κ ℚ)ˣ) := by
      rw [zpow_neg_one, ← map_inv]
      rfl
    rw [h1]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Units.coe_map]
    show polar (exp ℚ) * _ = 1
    rw [polar_exp]
    simp only [Int.cast_one, one_smul]
    exact prod_one_add_eps_mul_prod_one_sub_eps
  · have h1 : ((isUnit_exp ℚ).unit ^ (-(-1 : ℤ)) : (PowerSeries ℚ)ˣ) = (isUnit_exp ℚ).unit := by
      rw [neg_neg, zpow_one]
    rw [h1]
    show polar (exp ℚ) = _
    rw [polar_exp]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The set series of the series `det (1 + T (1 - e ^ (-s d x)))` as a determinant of set
series. -/
theorem polar_alexanderSeries_eq_det (T : J → J → ℤ) (d s : J → ℤ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (polar (alexanderSeries T d s) : SetSeries κ ℚ) =
      (1 + (Matrix.of fun i j => ((T i j : ℤ) : SetSeries κ ℚ)) * Matrix.diagonal fun i =>
        1 - ∏ c, (1 - ((s i * d i : ℤ) : ℚ) • eps c)).det := by
  have hsd : ∀ i, s i * d i = 1 ∨ s i * d i = -1 := fun i => by
    rcases hs i with h | h <;> rcases hd i with h' | h' <;> simp [h, h']
  unfold alexanderSeries
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.mul_diagonal, map_add, map_mul, Matrix.of_apply, Matrix.of_apply,
    map_intCast, map_sub, map_one, polar_exp_unit_zpow_neg (hsd j)]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

end Polar

/-! ### The cabled span matrix -/

section Cabled

variable {J : Type*} [DecidableEq J]

/-- The entries of the cabled matrix of the array `T` are the entries of `cableSpan`. -/
theorem cableSpanMatrix_apply_eq_intCast {R : Type*} [CommRing R] (m : ℕ) (T : J → J → ℤ)
    (d : J → ℤ) (c e : Fin m) (i j : J) :
    cableSpanMatrix m (Matrix.of fun i j => ((T i j : ℤ) : R)) (fun i => d i = 1) (c, i) (e, j) =
      ((cableSpan T d (i, (c : ℕ)) (j, (e : ℕ)) : ℤ) : R) := by
  simp only [cableSpanMatrix, cableSpan, Matrix.of_apply, Fin.lt_def]
  split_ifs <;> simp

/-- The entries of `cableSpan` between a copy and itself vanish. -/
theorem cableSpan_self (T : J → J → ℤ) (d : J → ℤ) (p : J × ℕ) : cableSpan T d p p = 0 := by
  simp [cableSpan]

variable [Fintype J]

/-- **The set series of `det (1 + T (1 - e ^ (-s d x)))`** is the generating function, in the
variables `s i * d i * ε c` attached to the copies `(i, c)` of the crossings, of the sums
over permutations of minus the span matrix of the cabled diagram in which every cycle has
the weight `-1`. -/
theorem polar_alexanderSeries (m : ℕ) (T : J → J → ℤ) (d s : J → ℤ) (hT : ∀ i, T i i = 0)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (polar (alexanderSeries T d s) : SetSeries (Fin m) ℚ) =
      ∑ V ∈ (univ : Finset (J × Fin m)).powerset,
        (∏ p ∈ V, ((s p.1 * d p.1 : ℤ) : ℚ) • eps p.2) *
          algebraMap ℚ (SetSeries (Fin m) ℚ)
            (cycleSum (fun _ => -1)
              (fun p q => -((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : ℚ)) V) := by
  classical
  set Tq : Matrix J J (SetSeries (Fin m) ℚ) :=
    Matrix.of fun i j => ((T i j : ℤ) : SetSeries (Fin m) ℚ) with hTq
  set y : Fin m × J → SetSeries (Fin m) ℚ := fun p => ((s p.2 * d p.2 : ℤ) : ℚ) • eps p.1 with hy
  have hKD := det_one_add_cableSpanMatrix_mul_diagonal m Tq
    (fun i => by rw [hTq, Matrix.of_apply, hT i, Int.cast_zero]) (fun i => d i = 1) y
  rw [polar_alexanderSeries_eq_det T d s hd hs, ← hKD,
    ← Matrix.det_submatrix_equiv_self (Equiv.prodComm J (Fin m))]
  have hsub : (1 + cableSpanMatrix m Tq (fun i => d i = 1) * Matrix.diagonal y).submatrix
      (Equiv.prodComm J (Fin m)) (Equiv.prodComm J (Fin m)) =
      1 - (Matrix.of fun p q : J × Fin m =>
          algebraMap ℚ (SetSeries (Fin m) ℚ)
            (-((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : ℚ))) *
        Matrix.diagonal fun p : J × Fin m => ((s p.1 * d p.1 : ℤ) : ℚ) • eps p.2 := by
    refine Matrix.ext fun ⟨i, c⟩ ⟨j, e⟩ => ?_
    rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal,
      Matrix.mul_diagonal, Matrix.of_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    rw [hTq, cableSpanMatrix_apply_eq_intCast, map_neg, map_intCast, neg_mul, sub_neg_eq_add]
    congr 1
    simp only [and_comm]
  rw [hsub, det_one_sub_mul_diagonal (fun p => smul_eps_mul_smul_eps _ _)]
  refine Finset.sum_congr rfl fun V _ => ?_
  congr 1
  rw [map_cycleSum]
  simp only [Matrix.of_apply, map_neg, map_one]

end Cabled

/-- A cycle sum over at least two points of the matrix of the cabled diagram is the product
of minus the directions of the points times the cycle sum of the cabled span matrix. -/
theorem cycSum_cableMatrix {J A : Type*} [DecidableEq J] [CommRing A] (m : ℕ) (T : J → J → ℤ)
    (d : J → ℤ) {S : Finset (J × Fin m)} (hS : 1 < S.card) :
    cycSum (fun p q => ((cableMatrix T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A)) S =
      (∏ p ∈ S, -((d p.1 : ℤ) : A)) *
        cycSum (fun p q => ((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A)) S := by
  rw [← cycSum_mul_left]
  refine cycSum_congr_of_one_lt hS fun p _ q _ hpq => ?_
  have hne : ((p.1, (p.2 : ℕ)) : J × ℕ) ≠ (q.1, (q.2 : ℕ)) := fun h =>
    hpq (Prod.ext (Prod.mk.inj h).1 (Fin.ext (Prod.mk.inj h).2))
  rw [cableMatrix, if_neg hne]
  push_cast
  ring

/-! ### The first two coefficients and the logarithmic derivative -/

variable {J : Type*} [Fintype J] [DecidableEq J] {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The series `det (1 + T (1 - e ^ (-s d x)))` has constant term `1`. -/
theorem constantCoeff_alexanderSeries (T : J → J → ℤ) (d s : J → ℤ) :
    constantCoeff (alexanderSeries T d s) = 1 := by
  have hu : ∀ n : ℤ,
      constantCoeff (((isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := by
    intro n
    have h1 : Units.map (constantCoeff (R := ℚ)).toMonoidHom (isUnit_exp ℚ).unit = 1 :=
      Units.ext (by
        show constantCoeff (exp ℚ) = 1
        exact constantCoeff_exp)
    have h2 : constantCoeff (((isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
        ((Units.map (constantCoeff (R := ℚ)).toMonoidHom (isUnit_exp ℚ).unit ^ n : ℚˣ) : ℚ) := by
      rw [← map_zpow]
      rfl
    rw [h2, h1, one_zpow, Units.val_one]
  unfold alexanderSeries
  rw [RingHom.map_det]
  convert Matrix.det_one (n := J) (R := ℚ)
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_diagonal, map_add,
    map_mul, map_sub, map_one, hu, sub_self, mul_zero, add_zero, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- For an array `T` with zero diagonal and directions and signs `±1`, the series
`det (1 + T (1 - e ^ (-s d x)))` has no term of degree `1`. -/
theorem coeff_one_alexanderSeries (T : J → J → ℤ) (d s : J → ℤ) (hT : ∀ i, T i i = 0)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    coeff 1 (alexanderSeries T d s) = 0 := by
  have h := congrFun (polar_alexanderSeries 1 T d s hT hd hs) (univ : Finset (Fin 1))
  rw [polar_apply, SetSeries.sum_apply, Finset.card_univ, Fintype.card_fin, Nat.factorial_one,
    Nat.cast_one, one_mul] at h
  rw [h]
  refine Finset.sum_eq_zero fun V _ => ?_
  rw [mul_algebraMap_apply, prod_smul_eps_apply (fun i => ((s i * d i : ℤ) : ℚ))]
  split_ifs with hV
  · have hcard : V.card = 1 := by
      rw [← Finset.card_image_of_injOn hV.1, hV.2, Finset.card_univ, Fintype.card_fin]
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hcard
    rw [cycleSum_singleton, cableSpan_self, Int.cast_zero, neg_zero, mul_zero, mul_zero]
  · rw [zero_mul]

/-- **The logarithmic derivative of `det (1 + T (1 - e ^ (-s d x)))` as a set series**: if
`ℓ` is a logarithm of that series, the set series of `x ℓ'` is the generating function of
minus the cycle sums of minus the span matrix of the cabled diagram. -/
theorem sum_card_smul_prod_mul_cycSum_cableSpan (m : ℕ) (T : J → J → ℤ) (d s : J → ℤ)
    (hT : ∀ i, T i i = 0) (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {ℓ : PowerSeries ℚ}
    (hℓ : alexanderSeries T d s * derivative ℚ ℓ = derivative ℚ (alexanderSeries T d s)) :
    ∑ S ∈ (univ : Finset (J × Fin m)).powerset,
        S.card • ((∏ p ∈ S, ((s p.1 * d p.1 : ℤ) : ℚ) • eps p.2) *
          algebraMap ℚ (SetSeries (Fin m) ℚ)
            (-1 * cycSum
              (fun p q => -((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : ℚ)) S)) =
      polar (X * derivative ℚ ℓ) := by
  classical
  set B₀ : J × Fin m → J × Fin m → ℚ :=
    fun p q => -((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : ℚ) with hB₀
  set D : SetSeries (Fin m) ℚ := ∑ V ∈ (univ : Finset (J × Fin m)).powerset,
    (∏ p ∈ V, ((s p.1 * d p.1 : ℤ) : ℚ) • eps p.2) *
      algebraMap ℚ (SetSeries (Fin m) ℚ) (cycleSum (fun _ => -1) B₀ V) with hD
  have hpolar : polar (alexanderSeries T d s) = D := polar_alexanderSeries m T d s hT hd hs
  have hD0 : D ∅ = 1 := by
    rw [hD, sum_prod_smul_eps_mul_apply_empty (fun i => ((s i * d i : ℤ) : ℚ)), cycleSum_empty]
  have hSQ := sum_card_smul_prod_mul_cycleSum
    (y := fun p : J × Fin m => (((s p.1 * d p.1 : ℤ) : ℚ) • eps p.2 : SetSeries (Fin m) ℚ))
    (fun p => smul_eps_mul_smul_eps _ _) (fun _ => (-1 : SetSeries (Fin m) ℚ))
    (fun p q => algebraMap ℚ (SetSeries (Fin m) ℚ) (B₀ p q)) univ
  have h1 : ∀ V, cycleSum (fun _ => (-1 : SetSeries (Fin m) ℚ))
      (fun p q => algebraMap ℚ (SetSeries (Fin m) ℚ) (B₀ p q)) V =
      algebraMap ℚ (SetSeries (Fin m) ℚ) (cycleSum (fun _ => -1) B₀ V) := by
    intro V
    rw [map_cycleSum]
    simp only [map_neg, map_one]
  have h2 : ∀ S : Finset (J × Fin m), (-1 : SetSeries (Fin m) ℚ) *
      cycSum (fun p q => algebraMap ℚ (SetSeries (Fin m) ℚ) (B₀ p q)) S =
      algebraMap ℚ (SetSeries (Fin m) ℚ) (-1 * cycSum B₀ S) := by
    intro S
    rw [map_mul, map_neg, map_one, map_cycSum]
  simp only [h1, h2] at hSQ
  have hdeg : deg D = polar (X * derivative ℚ ℓ) * D := by
    rw [← hpolar, deg_polar, ← hℓ, ← map_mul]
    congr 1
    ring
  rw [← deg_sum_prod_smul_eps_mul (fun i => ((s i * d i : ℤ) : ℚ))] at hSQ
  exact eq_of_mul_eq_mul hD0 (hSQ.symm.trans hdeg)

/-! ### The recursion and the cable formula -/

/-- The recursion for the coefficients of a power series `h` in terms of a series with given
coefficients says that `x h'` is the product of that series and `h`. -/
theorem X_mul_derivative_eq_mk_mul (σ : ℚ) (x : ℕ → A) (ℓ : PowerSeries ℚ) (h : PowerSeries A)
    (hrec : ∀ k : ℕ, (k + 1) • coeff (k + 1) h =
      σ • (x 1 * coeff k h) -
        ∑ j ∈ range k, (j + 2) • (coeff (j + 2) ℓ • (x (j + 2) * coeff (k - 1 - j) h))) :
    X * derivative A h =
      PowerSeries.mk (fun n =>
        if n = 0 then 0 else if n = 1 then σ • x 1 else -(n • (coeff n ℓ • x n))) * h := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | k
  · rw [coeff_zero_X_mul, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_mk, if_pos rfl, zero_mul]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [coeff_mk]
    have hk := hrec k
    rw [nsmul_eq_mul] at hk
    have hsum : ∑ j ∈ range k, (if j + 1 + 1 = 0 then 0 else if j + 1 + 1 = 1 then σ • x 1 else
          -((j + 1 + 1) • (coeff (j + 1 + 1) ℓ • x (j + 1 + 1)))) * coeff (k + 1 - (j + 1 + 1)) h =
        -∑ j ∈ range k, (j + 2) • (coeff (j + 2) ℓ • (x (j + 2) * coeff (k - 1 - j) h)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k := Finset.mem_range.1 hj
      have e : k + 1 - (j + 1 + 1) = k - 1 - j := by omega
      rw [if_neg (by omega), if_neg (by omega), e]
      simp only [Algebra.smul_def]
      ring
    rw [hsum]
    simp only [Nat.zero_add, one_ne_zero, if_true, if_false, zero_mul, add_zero,
      Nat.add_sub_cancel]
    rw [Nat.cast_add, Nat.cast_one] at hk
    rw [mul_comm, hk, Algebra.smul_def, Algebra.smul_def]
    ring

/-- **The coefficients of the generating function of the cycle sums of the cabled diagram**:
`0` for the empty set, the sum of the signs times `x 1` for a point, and for a set `C` of
`n ≥ 2` points minus `n ! * n` times the coefficient of `x ^ n` of a logarithm `ℓ` of the
series `det (1 + T (1 - e ^ (-s d x)))`, times `x n`. -/
theorem sum_card_smul_prod_mul_cycSum_cableMatrix_apply (m : ℕ) (T : J → J → ℤ) (d s : J → ℤ)
    (hT : ∀ i, T i i = 0) (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {ℓ : PowerSeries ℚ}
    (hℓ : alexanderSeries T d s * derivative ℚ ℓ = derivative ℚ (alexanderSeries T d s))
    (x : ℕ → A) (C : Finset (Fin m)) :
    (∑ S ∈ (univ : Finset (J × Fin m)).powerset,
        S.card • ((∏ p ∈ S, ((s p.1 : ℤ) : A) • eps p.2) *
          algebraMap A (SetSeries (Fin m) A)
            (x S.card * cycSum
              (fun p q => ((cableMatrix T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A)) S)) :
      SetSeries (Fin m) A) C =
      (C.card.factorial : A) *
        (if C.card = 0 then 0 else if C.card = 1 then (∑ i, (s i : ℚ)) • x 1
          else -(C.card • (coeff C.card ℓ • x C.card))) := by
  classical
  rw [sum_card_smul_prod_smul_eps_mul_apply (fun i => ((s i : ℤ) : A))]
  by_cases h0 : C.card = 0
  · rw [if_pos h0, mul_zero]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [h0, zero_smul, ite_self]
  by_cases h1 : C.card = 1
  · rw [if_neg h0, if_pos h1]
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h1
    rw [sum_powerset_univ_ite_singleton c fun S : Finset (J × Fin m) =>
      ({c} : Finset (Fin m)).card • ((∏ p ∈ S, ((s p.1 : ℤ) : A)) * (x S.card * cycSum
        (fun p q => ((cableMatrix T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A)) S))]
    simp only [Finset.card_singleton, one_smul, Finset.prod_singleton, cycSum_singleton,
      Nat.factorial_one, Nat.cast_one, one_mul, cableMatrix, if_true, Int.cast_one, mul_one]
    rw [Algebra.smul_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_intCast]
  · rw [if_neg h0, if_neg h1]
    have h2 : 1 < C.card := by omega
    have hLD := congrFun (sum_card_smul_prod_mul_cycSum_cableSpan m T d s hT hd hs hℓ) C
    rw [sum_card_smul_prod_smul_eps_mul_apply (fun i => ((s i * d i : ℤ) : ℚ)), polar_apply]
      at hLD
    have hco : coeff C.card (X * derivative ℚ ℓ) = coeff C.card ℓ * C.card := by
      obtain ⟨k, hk⟩ : ∃ k, C.card = k + 1 := ⟨C.card - 1, by omega⟩
      rw [hk, coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    rw [hco] at hLD
    have hLD' := congrArg (algebraMap ℚ A) hLD
    rw [map_sum] at hLD'
    have hterm : ∀ S ∈ (univ : Finset (J × Fin m)).powerset,
        (if Set.InjOn Prod.snd (S : Set (J × Fin m)) ∧ S.image Prod.snd = C then
          C.card • ((∏ p ∈ S, ((s p.1 : ℤ) : A)) * (x S.card * cycSum
            (fun p q => ((cableMatrix T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A)) S))
        else 0) =
        -x C.card * algebraMap ℚ A
          (if Set.InjOn Prod.snd (S : Set (J × Fin m)) ∧ S.image Prod.snd = C then
            C.card • ((∏ p ∈ S, ((s p.1 * d p.1 : ℤ) : ℚ)) * (-1 * cycSum (fun p q =>
              -((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : ℚ)) S))
          else 0) := by
      intro S _
      split_ifs with hc
      · have hcard : S.card = C.card := by rw [← hc.2, Finset.card_image_of_injOn hc.1]
        have hS : 1 < S.card := by omega
        have hB : cycSum (fun p q : J × Fin m => algebraMap ℚ A
            (-((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : ℚ))) S =
            (∏ p ∈ S, (-1 : A)) * cycSum
              (fun p q => ((cableSpan T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A)) S := by
          rw [← cycSum_mul_left]
          refine cycSum_congr fun p _ q _ => ?_
          rw [map_neg, map_intCast, neg_one_mul]
        have hσ : ∏ p ∈ S, algebraMap ℚ A ((s p.1 * d p.1 : ℤ) : ℚ) =
            (∏ p ∈ S, ((s p.1 : ℤ) : A)) * ∏ p ∈ S, ((d p.1 : ℤ) : A) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [map_intCast, Int.cast_mul]
        have hd' : ∏ p ∈ S, -((d p.1 : ℤ) : A) =
            (∏ p ∈ S, (-1 : A)) * ∏ p ∈ S, ((d p.1 : ℤ) : A) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p _ => (neg_one_mul _).symm
        rw [cycSum_cableMatrix m T d hS, hcard, map_nsmul, map_mul, map_prod, map_mul, map_neg,
          map_one, map_cycSum, hB, hσ, hd', nsmul_eq_mul, nsmul_eq_mul]
        ring
      · rw [map_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hLD', map_mul, map_mul, map_natCast,
      map_natCast, nsmul_eq_mul, Algebra.smul_def]
    ring

/-- Let `ℓ` be a logarithm of the series `det (1 + T (1 - e ^ (-s d x)))` and let `h` be a
power series with constant term `1` whose logarithmic derivative is that of the series with
coefficients `(∑ i, s i) * x 1` in degree `1` and `-ℓ_j * x j` in degree `j ≥ 2`. Then
`m ! * h_m` is the sum, over all ways `a` of giving a crossing to each of `m` slots, of the
signs of the crossings times the sum over permutations of the matrix of the cabled diagram
on the copies `(a c, c)`, with weights `x`. -/
theorem cable_formula (T : J → J → ℤ) (d s : J → ℤ) (hT : ∀ i, T i i = 0)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (hs : ∀ i, s i = 1 ∨ s i = -1) {ℓ : PowerSeries ℚ}
    (hℓ : alexanderSeries T d s * derivative ℚ ℓ = derivative ℚ (alexanderSeries T d s))
    (x : ℕ → A) {h : PowerSeries A} (h0 : constantCoeff h = 1)
    (hrec : ∀ k : ℕ, (k + 1) • coeff (k + 1) h =
      (∑ i, (s i : ℚ)) • (x 1 * coeff k h) -
        ∑ j ∈ range k, (j + 2) • (coeff (j + 2) ℓ • (x (j + 2) * coeff (k - 1 - j) h)))
    (m : ℕ) :
    ∑ a : Fin m → J, (∏ c, (s (a c) : ℚ)) •
        cycleSum x (fun p q => ((cableMatrix T d p q : ℤ) : A))
          (univ.image fun c : Fin m => (a c, (c : ℕ))) =
      m.factorial • coeff m h := by
  classical
  set Lc : J × Fin m → J × Fin m → A :=
    fun p q => ((cableMatrix T d (p.1, (p.2 : ℕ)) (q.1, (q.2 : ℕ)) : ℤ) : A) with hLc
  set G : SetSeries (Fin m) A := ∑ V ∈ (univ : Finset (J × Fin m)).powerset,
    (∏ p ∈ V, ((s p.1 : ℤ) : A) • eps p.2) *
      algebraMap A (SetSeries (Fin m) A) (cycleSum x Lc V) with hG
  set LG : SetSeries (Fin m) A := ∑ S ∈ (univ : Finset (J × Fin m)).powerset,
    S.card • ((∏ p ∈ S, ((s p.1 : ℤ) : A) • eps p.2) *
      algebraMap A (SetSeries (Fin m) A) (x S.card * cycSum Lc S)) with hLG
  set g : PowerSeries A := PowerSeries.mk fun n =>
    if n = 0 then 0 else if n = 1 then (∑ i, (s i : ℚ)) • x 1 else -(n • (coeff n ℓ • x n))
    with hg
  have hLGg : LG = polar g := by
    refine funext fun C => ?_
    rw [polar_apply, hg, coeff_mk]
    exact sum_card_smul_prod_mul_cycSum_cableMatrix_apply m T d s hT hd hs hℓ x C
  have hSQ := sum_card_smul_prod_mul_cycleSum
    (y := fun p : J × Fin m => (((s p.1 : ℤ) : A) • eps p.2 : SetSeries (Fin m) A))
    (fun p => smul_eps_mul_smul_eps _ _) (fun n => algebraMap A (SetSeries (Fin m) A) (x n))
    (fun p q => algebraMap A (SetSeries (Fin m) A) (Lc p q)) univ
  have h1 : ∀ V, cycleSum (fun n => algebraMap A (SetSeries (Fin m) A) (x n))
      (fun p q => algebraMap A (SetSeries (Fin m) A) (Lc p q)) V =
      algebraMap A (SetSeries (Fin m) A) (cycleSum x Lc V) :=
    fun V => (map_cycleSum _ _ _ _).symm
  have h2 : ∀ S : Finset (J × Fin m), algebraMap A (SetSeries (Fin m) A) (x S.card) *
      cycSum (fun p q => algebraMap A (SetSeries (Fin m) A) (Lc p q)) S =
      algebraMap A (SetSeries (Fin m) A) (x S.card * cycSum Lc S) := by
    intro S
    rw [map_mul, map_cycSum]
  simp only [h1, h2] at hSQ
  rw [← deg_sum_prod_smul_eps_mul (fun i => ((s i : ℤ) : A))] at hSQ
  have hH : deg (polar h : SetSeries (Fin m) A) = LG * polar h := by
    rw [deg_polar, X_mul_derivative_eq_mk_mul (∑ i, (s i : ℚ)) x ℓ h hrec, map_mul, hLGg]
  have hL0 : LG ∅ = 0 := by
    rw [hLGg, polar_apply, hg, coeff_mk, Finset.card_empty, if_pos rfl, mul_zero]
  have hG0 : G ∅ = 1 := by
    rw [hG, sum_prod_smul_eps_mul_apply_empty (fun i => ((s i : ℤ) : A)), cycleSum_empty]
  have hH0 : (polar h : SetSeries (Fin m) A) ∅ = 1 := by
    rw [polar_apply, Finset.card_empty, Nat.factorial_zero, Nat.cast_one, one_mul,
      coeff_zero_eq_constantCoeff_apply, h0]
  have hGH : G = polar h := eq_of_deg_eq_mul hL0 hSQ hH (hG0.trans hH0.symm)
  have huniv := congrFun hGH (univ : Finset (Fin m))
  rw [polar_apply, Finset.card_univ, Fintype.card_fin, hG] at huniv
  have hev := sum_prod_smul_eps_mul_apply_univ (κ := Fin m) (fun i : J => ((s i : ℤ) : A)) univ
    (fun V => cycleSum x Lc V)
  rw [Finset.univ_product_univ, Fintype.piFinset_univ] at hev
  rw [hev] at huniv
  rw [nsmul_eq_mul, ← huniv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun c _ => map_intCast _ _
  · have himg : (univ.image fun c : Fin m => (a c, (c : ℕ))) =
        (univ.image fun c : Fin m => (a c, c)).image fun p : J × Fin m => (p.1, (p.2 : ℕ)) := by
      rw [Finset.image_image]
      rfl
    rw [himg, cycleSum_image]
    intro p _ q _ hpq
    exact Prod.ext (Prod.mk.inj hpq).1 (Fin.ext (Prod.mk.inj hpq).2)

end WKnot
