/-
The module structure of the vector module of quantum affine sl(3).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThree
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The module structure of the vector module of quantum affine `sl(3)`

For a parameter that is not a root of unity the joint eigenspaces of the `k_i` are the three
coordinate lines; the module is simple, and its first basis vector is an eigenvector of every
`φ^±_{i,n}` with the series of the linear polynomial `1 - a q⁻¹ u` at the first node.
-/

namespace QuantumGroup

namespace QuantumAffine

open Matrix

variable {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- An element acts on the vector module by its matrix. -/
theorem slThree_smul_of (z : QuantumAffine (CartanDatum.typeA 2) q) (w : Fin 3 → ℂ) :
    z • RepModule.of (slThreeEnd a hv) w =
      RepModule.of (slThreeEnd a hv) ((slThreeRep a hv z).mulVec w) :=
  rfl

/-- The central generator acts as `1`. -/
theorem slThree_cHalf_smul (u : RepModule (slThreeEnd a hv)) :
    cHalf (CartanDatum.typeA 2) q 1 • u = u := by
  obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
  rw [slThree_smul_of]
  simp [slThreeRep, cHalf, freeC, slThreeGen]

/-- The action of `k_i`. -/
theorem slThree_k_smul (i : Fin 2) (w : Fin 3 → ℂ) :
    k (CartanDatum.typeA 2) q 1 i • RepModule.of (slThreeEnd a hv) w =
      RepModule.of (slThreeEnd a hv)
        (fun p => ((q ^ slThreeWeight i p : ℂˣ) : ℂ) * w p) := by
  rw [slThree_smul_of]
  congr 1
  funext p
  simp [slThreeRep, k, freeK, slThreeGen, Matrix.mulVec_diagonal]

/-- The three weights are distinct. -/
theorem slThreeWeight_injective :
    Function.Injective fun (p : Fin 3) (i : Fin 2) => slThreeWeight i p := by
  intro p p' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases p <;> fin_cases p' <;> simp_all [slThreeWeight]

/-- The joint eigenvectors of the `k_i` are supported on the matching weight. -/
theorem slThree_eigen_iff (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (y : Fin 2 → ℤ) (w : Fin 3 → ℂ) :
    (∀ i, k (CartanDatum.typeA 2) q 1 i • RepModule.of (slThreeEnd a hv) w =
        ((qPow (CartanDatum.typeA 2) q i ^ y i : ℂˣ) : ℂ) • RepModule.of (slThreeEnd a hv) w) ↔
      ∀ p, w p ≠ 0 → (fun i => slThreeWeight i p) = y := by
  simp only [slThree_k_smul, qPow_typeA_two, ← map_smul, EmbeddingLike.apply_eq_iff_eq, funext_iff,
    Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h p hp i
    have e : q ^ slThreeWeight i p = q ^ y i := Units.ext (mul_right_cancel₀ hp (h i p))
    have h1 : q ^ (slThreeWeight i p - y i) = 1 := by rw [_root_.zpow_sub, e, mul_inv_cancel]
    by_contra hne
    have hd : (slThreeWeight i p - y i).natAbs ≠ 0 := by omega
    rcases Int.natAbs_eq (slThreeWeight i p - y i) with e | e <;> rw [e] at h1
    · exact hq _ hd (by rwa [zpow_natCast] at h1)
    · exact hq _ hd (by rwa [zpow_neg, zpow_natCast, inv_eq_one] at h1)
  · intro h i p
    rcases eq_or_ne (w p) 0 with hp | hp
    · simp [hp]
    · rw [h p hp i]

/-- The dimension of a subspace cut out by the eigenvalues of the `k_i`. -/
theorem slThree_finrank (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (y : Fin 2 → ℤ)
    (S : Submodule ℂ (RepModule (slThreeEnd a hv)))
    (hS : ∀ u, u ∈ S ↔ ∀ i, k (CartanDatum.typeA 2) q 1 i • u =
      ((qPow (CartanDatum.typeA 2) q i ^ y i : ℂˣ) : ℂ) • u) :
    Module.finrank ℂ S = if ∃ p, (fun i => slThreeWeight i p) = y then 1 else 0 := by
  split_ifs with hy
  · obtain ⟨p, rfl⟩ := hy
    have : S = ℂ ∙ RepModule.of (slThreeEnd a hv) (Pi.single p 1) := by
      refine le_antisymm (fun u hu => ?_) ?_
      · obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
        rw [hS, slThree_eigen_iff a hv hq] at hu
        refine Submodule.mem_span_singleton.2 ⟨w p, ?_⟩
        rw [← map_smul]
        congr 1
        funext t
        rcases eq_or_ne t p with rfl | ht
        · simp
        · simp [ht, show w t = 0 from by_contra fun h => ht (slThreeWeight_injective (hu t h))]
      · rw [Submodule.span_singleton_le_iff_mem, hS, slThree_eigen_iff a hv hq]
        intro t ht
        obtain rfl : t = p := by_contra fun h => ht (by simp [h])
        rfl
    rw [this]
    exact finrank_span_singleton (by simp)
  · have : S = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
      rw [hS, slThree_eigen_iff a hv hq] at hu
      rw [show w = 0 from funext fun t => by_contra fun h => hy ⟨t, hu t h⟩, map_zero]
    rw [this, finrank_bot]

/-- A sum over all weights of the dimensions of the eigenspaces has the three terms of the basis
vectors. -/
theorem slThree_finsum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {M : Type*} [AddCommMonoid M]
    (S : (Fin 2 → ℤ) → Submodule ℂ (RepModule (slThreeEnd a hv)))
    (hS : ∀ y u, u ∈ S y ↔ ∀ i, k (CartanDatum.typeA 2) q 1 i • u =
      ((qPow (CartanDatum.typeA 2) q i ^ y i : ℂˣ) : ℂ) • u)
    (g : (Fin 2 → ℤ) → ℕ → M) (hg : ∀ y, g y 0 = 0) :
    ∑ᶠ y, g y (Module.finrank ℂ (S y)) =
      g ![1, 0] 1 + g ![-1, 1] 1 + g ![0, -1] 1 := by
  classical
  rw [finsum_eq_finsetSum_of_support_subset _
    (s := Finset.univ.image fun (p : Fin 3) (i : Fin 2) => slThreeWeight i p) ?_,
    Finset.sum_image slThreeWeight_injective.injOn]
  · have h1 : ∀ p, Module.finrank ℂ (S fun i => slThreeWeight i p) = 1 := fun p => by
      rw [slThree_finrank a hv hq _ _ (hS _), if_pos ⟨p, rfl⟩]
    simp only [Fin.sum_univ_three, h1]
    congr <;> funext i <;> fin_cases i <;> rfl
  · intro y hy
    by_contra h
    rw [Function.mem_support, slThree_finrank a hv hq _ _ (hS y),
      if_neg (by simpa using h), hg] at hy
    exact hy rfl

/-- The coordinate vectors are eigenvectors of the `k_i`. -/
theorem slThree_k_single (i : Fin 2) (p : Fin 3) (c : ℂ) :
    k (CartanDatum.typeA 2) q 1 i • RepModule.of (slThreeEnd a hv) (Pi.single p c) =
      ((qPow (CartanDatum.typeA 2) q i ^ slThreeWeight i p : ℂˣ) : ℂ) •
        RepModule.of (slThreeEnd a hv) (Pi.single p c) := by
  rw [slThree_k_smul, qPow_typeA_two, ← map_smul]
  congr 1
  funext t
  rcases eq_or_ne t p with rfl | ht <;> simp [*]

/-- The vector module maps onto all matrices. -/
theorem slThreeRep_surjective : Function.Surjective (slThreeRep a hv) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hx : ∀ (s : ℤˣ) (i : Fin 2),
      Matrix.single (slThreeRow s i) (slThreeCol s i) (1 : ℂ) ∈ (slThreeRep a hv).range :=
    fun s i => ⟨x (CartanDatum.typeA 2) q s i 0, by
      show slThreeRep a hv (x (CartanDatum.typeA 2) q s i 0) = _
      simp [slThreeRep, x, freeX, slThreeGen, slThreeRow, slThreeCol]⟩
  have e01 : Matrix.single (0 : Fin 3) 1 (1 : ℂ) ∈ (slThreeRep a hv).range := hx 1 0
  have e12 : Matrix.single (1 : Fin 3) 2 (1 : ℂ) ∈ (slThreeRep a hv).range := hx 1 1
  have e10 : Matrix.single (1 : Fin 3) 0 (1 : ℂ) ∈ (slThreeRep a hv).range := by
    simpa [slThreeRow, slThreeCol, hne] using hx (-1) 0
  have e21 : Matrix.single (2 : Fin 3) 1 (1 : ℂ) ∈ (slThreeRep a hv).range := by
    simpa [slThreeRow, slThreeCol, hne] using hx (-1) 1
  have hmul : ∀ {p t r : Fin 3}, Matrix.single p t (1 : ℂ) ∈ (slThreeRep a hv).range →
      Matrix.single t r (1 : ℂ) ∈ (slThreeRep a hv).range →
      Matrix.single p r (1 : ℂ) ∈ (slThreeRep a hv).range := fun h h' => by
    simpa using mul_mem h h'
  have all : ∀ p t : Fin 3, Matrix.single p t (1 : ℂ) ∈ (slThreeRep a hv).range := by
    intro p t
    fin_cases p <;> fin_cases t
    exacts [hmul e01 e10, e01, hmul e01 e12, e10, hmul e10 e01, e12, hmul e21 e10, e21,
      hmul e21 e12]
  intro A
  have hA : A ∈ (slThreeRep a hv).range := by
    rw [Matrix.matrix_eq_sum_single A]
    refine sum_mem fun p _ => sum_mem fun t _ => ?_
    simpa [Matrix.smul_single] using Subalgebra.smul_mem _ (all p t) (A p t)
  exact hA

/-- The vector module is simple. -/
theorem slThree_isSimpleModule :
    IsSimpleModule (QuantumAffine (CartanDatum.typeA 2) q) (RepModule (slThreeEnd a hv)) := by
  have : Nontrivial (RepModule (slThreeEnd a hv)) := inferInstanceAs (Nontrivial (Fin 3 → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun u hu u' => ?_⟩
  obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u
  obtain ⟨w', rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective u'
  obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := Function.ne_iff.1 fun h => hu (by simp [show w = 0 from h])
  obtain ⟨z, hz⟩ := slThreeRep_surjective a hv
    (Matrix.of fun i j => if j = p then w' i / w p else 0)
  refine ⟨z, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, slThree_smul_of, hz]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, hp]

/-- The raising currents kill the first basis vector. -/
theorem slThree_x_first (i : Fin 2) (r : ℤ) :
    x (CartanDatum.typeA 2) q 1 i r • RepModule.of (slThreeEnd a hv) (Pi.single 0 1) = 0 := by
  rw [slThree_smul_of, show (slThreeRep a hv (x (CartanDatum.typeA 2) q 1 i r)).mulVec
    (Pi.single 0 1) = 0 from ?_, map_zero]
  funext p
  fin_cases i <;> simp [slThreeRep, x, freeX, slThreeGen]

/-- Only the multiples of the first basis vector are killed by the raising currents. -/
theorem slThree_eq_smul_first {w : Fin 3 → ℂ}
    (h : ∀ i, x (CartanDatum.typeA 2) q 1 i 0 • RepModule.of (slThreeEnd a hv) w = 0) :
    RepModule.of (slThreeEnd a hv) w = w 0 • RepModule.of (slThreeEnd a hv) (Pi.single 0 1) := by
  have key : ∀ i : Fin 2, w i.succ = 0 := fun i => by
    have hi := h i
    rw [slThree_smul_of] at hi
    have := congrFun ((RepModule.of (slThreeEnd a hv)).map_eq_zero_iff.1 hi) i.castSucc
    simpa [slThreeRep, x, freeX, slThreeGen, Matrix.single_mulVec] using this
  rw [← map_smul]
  congr 1
  funext p
  fin_cases p
  · simp
  · simpa using key 0
  · simpa using key 1

/-- The eigenvalue of `φ^s_{i, s n}` on the first basis vector. -/
theorem slThree_phi_first (s : ℤˣ) (i : Fin 2) (n : ℕ) :
    phi (CartanDatum.typeA 2) q s i ((s : ℤ) * n) •
        RepModule.of (slThreeEnd a hv) (Pi.single 0 1) =
      (if n = 0 then ((q ^ ((s : ℤ) * slThreeWeight i 0) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ)) * (slThreeWeight i 0 : ℂ) *
          (((a * q ^ (i : ℕ)) ^ (s : ℤ) : ℂˣ) : ℂ) ^ n) •
        RepModule.of (slThreeEnd a hv) (Pi.single 0 1) := by
  rw [slThree_smul_of, ← map_smul]
  congr 1
  rw [slThreeRep, phi, lift_mk, slThree_freePhi,
    if_neg (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, if_true]
    funext p
    fin_cases p <;> simp [slThreeGen, Matrix.mulVec_diagonal]
  · rw [if_neg (mul_ne_zero s.ne_zero (by simpa using hn)), if_neg hn]
    funext p
    fin_cases p <;> simp [zpow_mul, zpow_natCast]
    ring

section series

open Polynomial

/-- The series of a highest vector of a fundamental module: its products with the rescaled linear
polynomial, at `0` and at `∞`. -/
theorem linear_series (v b : ℂˣ) :
    let P : ℂ[X] := 1 - Polynomial.C ((b : ℂ) * (v : ℂ)⁻¹) * X
    let Ψ : ℤˣ → PowerSeries ℂ := fun s => PowerSeries.mk fun n =>
      if n = 0 then ((v ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ)) * ((b ^ (s : ℤ) : ℂˣ) : ℂ) ^ n
    Ψ 1 * ((P.comp (Polynomial.C (v : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) =
        ((Polynomial.C ((v : ℂ) ^ P.natDegree) *
          P.comp (Polynomial.C ((v⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) ∧
      Ψ (-1) * (((P.comp (Polynomial.C (v : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
        ((Polynomial.C ((v : ℂ) ^ P.natDegree) *
          (P.comp (Polynomial.C ((v⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) := by
  intro P Ψ
  have hdeg : P.natDegree = 1 := by
    rw [show P = Polynomial.C (-((b : ℂ) * (v : ℂ)⁻¹)) * X + Polynomial.C 1 by simp [P]; ring,
      Polynomial.natDegree_linear (by simp)]
  have hc : ∀ c : ℂ, P.comp (Polynomial.C c * X) =
      Polynomial.C (-((b : ℂ) * (v : ℂ)⁻¹ * c)) * X + Polynomial.C 1 := fun c => by simp [P]; ring
  rw [hdeg, hc, hc]
  refine ⟨?_, ?_⟩
  · ext n
    rcases n with _ | n
    · simp [Ψ]
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
        Polynomial.coe_X, mul_add, ← mul_assoc, map_add, PowerSeries.coeff_succ_mul_X]
      simp [Ψ]
      rcases n with _ | n
      · simp; field_simp; ring
      · simp; field_simp; ring
  · have hr : ∀ c : ℂ, c ≠ 0 → (Polynomial.C (-c) * X + Polynomial.C 1 : ℂ[X]).reverse =
        Polynomial.C 1 * X + Polynomial.C (-c) := by
      intro c hc0
      have hd : (Polynomial.C (-c) * X + Polynomial.C 1 : ℂ[X]).natDegree = 1 :=
        Polynomial.natDegree_linear (neg_ne_zero.2 hc0)
      ext n
      rw [Polynomial.coeff_reverse, hd]
      rcases n with _ | _ | n
      all_goals
        first
          | rw [Polynomial.revAt_le (Nat.zero_le 1)]
          | rw [Polynomial.revAt_le le_rfl]
          | rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun, if_neg (by omega)]
      all_goals simp [Polynomial.coeff_one, Polynomial.coeff_X]
    rw [hr _ (by simp), hr _ (by simp)]
    ext n
    rcases n with _ | n
    · simp [Ψ]; field_simp
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
        Polynomial.coe_X, mul_add, ← mul_assoc, map_add, PowerSeries.coeff_succ_mul_X]
      rcases n with _ | n
      · simp [Ψ]
      · simp [Ψ, PowerSeries.coeff_X, pow_succ, zpow_neg]; field_simp; ring

end series

/-- At the first node the first basis vector has the series of the linear polynomial
`1 - a q⁻¹ u`, and at the second node the series `1`. -/
theorem slThree_phi_first_series (s : ℤˣ) (i : Fin 2) (n : ℕ) :
    phi (CartanDatum.typeA 2) q s i ((s : ℤ) * n) •
        RepModule.of (slThreeEnd a hv) (Pi.single 0 1) =
      (if i = 0 then
        (if n = 0 then ((q ^ (s : ℤ) : ℂˣ) : ℂ)
          else ((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ)) * ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n)
        else if n = 0 then 1 else 0) • RepModule.of (slThreeEnd a hv) (Pi.single 0 1) := by
  rw [slThree_phi_first]
  fin_cases i <;> simp [slThreeWeight]

end QuantumAffine

end QuantumGroup
