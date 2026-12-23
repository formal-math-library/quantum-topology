import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.SimpleRing.Basic

open Polynomial

namespace Canon.Models.WeylAlgebraOne

def adRight {R : Type*} [Ring R] (a : R) : R →+ R :=
  AddMonoidHom.mulRight a - AddMonoidHom.mulLeft a

theorem adRight_apply {R : Type*} [Ring R] (a y : R) : adRight a y = y * a - a * y := rfl

theorem adRight_mul {R : Type*} [Ring R] (a b c : R) :
    adRight a (b * c) = adRight a b * c + b * adRight a c := by
  simp only [adRight_apply, sub_mul, mul_sub, mul_assoc]
  abel

theorem iterate_adRight_mul_eq_zero {R : Type*} [Ring R] (a : R) :
    ∀ (s m n : ℕ) (b c : R), m + n = s → (adRight a)^[m] b = 0 → (adRight a)^[n] c = 0 →
      (adRight a)^[s] (b * c) = 0 := by
  intro s
  induction s with
  | zero =>
    intro m n b c hs hb _
    obtain rfl : m = 0 := by omega
    rw [Function.iterate_zero, id_eq] at hb
    rw [hb, zero_mul, iterate_map_zero]
  | succ s ih =>
    intro m n b c hs hb hc
    rcases m with _ | m
    · rw [Function.iterate_zero, id_eq] at hb
      rw [hb, zero_mul, iterate_map_zero]
    rcases n with _ | n
    · rw [Function.iterate_zero, id_eq] at hc
      rw [hc, mul_zero, iterate_map_zero]
    rw [Function.iterate_succ_apply, adRight_mul, iterate_map_add]
    rw [ih m (n + 1) _ c (by omega) (by rwa [Function.iterate_succ_apply] at hb) hc,
      ih (m + 1) n b _ (by omega) hb (by rwa [Function.iterate_succ_apply] at hc), add_zero]

theorem iterate_add_eq_zero {R : Type*} [AddCommGroup R] (f : R →+ R) (M N : ℕ) (u v : R)
    (hu : f^[M] u = 0) (hv : f^[N] v = 0) : f^[M + N] (u + v) = 0 := by
  have h1 : f^[M + N] u = 0 := by
    rw [add_comm M N, Function.iterate_add_apply, hu, iterate_map_zero]
  have h2 : f^[M + N] v = 0 := by
    rw [Function.iterate_add_apply, hv, iterate_map_zero]
  rw [iterate_map_add, h1, h2, add_zero]

theorem not_finiteDimensional_of_mul_sub_mul_eq_one {K R : Type*} [Field K] [CharZero K] [Ring R]
    [Nontrivial R] [Algebra K R] (a b : R) (h : a * b - b * a = 1) : ¬ FiniteDimensional K R := by
  intro hfin
  have key : LinearMap.mulLeft K a * LinearMap.mulLeft K b
      - LinearMap.mulLeft K b * LinearMap.mulLeft K a = 1 :=
    LinearMap.ext fun y => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
        Module.End.one_apply, ← mul_assoc, ← sub_mul, h, one_mul]
  have htr := congrArg (LinearMap.trace K R) key
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at htr
  exact (Nat.cast_ne_zero.2 (Module.finrank_pos (R := K) (M := R)).ne') htr.symm

noncomputable def mulX : Module.End ℚ ℚ[X] := LinearMap.mulLeft ℚ X

noncomputable def diff : Module.End ℚ ℚ[X] := derivative

theorem diff_mul_mulX_sub : diff * mulX - mulX * diff = 1 :=
  LinearMap.ext fun q => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, diff, mulX, LinearMap.mulLeft_apply,
      derivative_mul, derivative_X, one_mul, Module.End.one_apply]
    ring

theorem mulX_pow_apply (m : ℕ) (q : ℚ[X]) : (mulX ^ m) q = X ^ m * q := by
  induction m with
  | zero => rw [pow_zero, Module.End.one_apply, pow_zero, one_mul]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, mulX, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

theorem apply_eq_mul_of_commute {T : Module.End ℚ ℚ[X]} (h : T * mulX = mulX * T) (q : ℚ[X]) :
    T q = q * T 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, add_mul]
  | monomial n c =>
    have hc : T * mulX ^ n = mulX ^ n * T := (Commute.pow_right h n).eq
    have h1 : T (X ^ n) = X ^ n * T 1 :=
      calc T (X ^ n) = T ((mulX ^ n) 1) := by rw [mulX_pow_apply, mul_one]
        _ = (mulX ^ n) (T 1) := by rw [← Module.End.mul_apply, hc, Module.End.mul_apply]
        _ = X ^ n * T 1 := mulX_pow_apply n _
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, h1, smul_mul_assoc]

theorem eq_algebraMap_of_commute (T : Module.End ℚ ℚ[X]) (h1 : T * mulX = mulX * T)
    (h2 : T * diff = diff * T) : T = algebraMap ℚ (Module.End ℚ ℚ[X]) ((T 1).coeff 0) := by
  have hd : derivative (T 1) = 0 := by
    have := LinearMap.congr_fun h2 1
    rw [Module.End.mul_apply, Module.End.mul_apply, diff, derivative_one, map_zero] at this
    exact this.symm
  refine LinearMap.ext fun q => ?_
  rw [apply_eq_mul_of_commute h1, Module.algebraMap_end_apply, smul_eq_C_mul, mul_comm,
    ← eq_C_of_derivative_eq_zero hd]

noncomputable def weyl : Subalgebra ℚ (Module.End ℚ ℚ[X]) := Algebra.adjoin ℚ {mulX, diff}

noncomputable def x : weyl := ⟨mulX, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

noncomputable def d : weyl := ⟨diff, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩

theorem d_mul_x_sub : d * x - x * d = 1 := Subtype.ext diff_mul_mulX_sub

theorem exists_iterate_adRight_x_eq_zero (t : weyl) : ∃ N, (adRight x)^[N] t = 0 := by
  obtain ⟨t, ht⟩ := t
  refine Algebra.adjoin_induction
    (p := fun y hy => ∃ N, (adRight x)^[N] (⟨y, hy⟩ : weyl) = 0) ?_ ?_ ?_ ?_ ht
  · intro y hy
    rcases hy with rfl | rfl
    · exact ⟨1, sub_self _⟩
    · refine ⟨2, ?_⟩
      change adRight x (adRight x d) = 0
      rw [adRight_apply x d, d_mul_x_sub, adRight_apply x 1, one_mul, mul_one, sub_self]
  · intro r
    exact ⟨1, sub_eq_zero.2 (Algebra.commutes r x)⟩
  · intro y z hy hz ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, iterate_add_eq_zero (adRight x) M N (⟨y, hy⟩ : weyl) ⟨z, hz⟩ hM hN⟩
  · intro y z hy hz ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, iterate_adRight_mul_eq_zero x (M + N) M N ⟨y, hy⟩ ⟨z, hz⟩ rfl hM hN⟩

theorem isCentral : Algebra.IsCentral ℚ weyl := by
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  have h1 : (z : Module.End ℚ ℚ[X]) * mulX = mulX * z := congrArg Subtype.val (hz x).symm
  have h2 : (z : Module.End ℚ ℚ[X]) * diff = diff * z := congrArg Subtype.val (hz d).symm
  exact Algebra.mem_bot.2 ⟨((z : Module.End ℚ ℚ[X]) 1).coeff 0,
    Subtype.ext (eq_algebraMap_of_commute _ h1 h2).symm⟩

theorem eq_top_of_mem_of_apply_eq_mul (I : TwoSidedIdeal weyl) :
    ∀ (n : ℕ) (t : weyl) (p : ℚ[X]), p.natDegree = n → p ≠ 0 → t ∈ I →
      (∀ q, (t : Module.End ℚ ℚ[X]) q = q * p) → I = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t p hn hp ht hq
  by_cases h0 : n = 0
  · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (hn.trans h0)
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [hpC, h, C_0])
    have htc : t = algebraMap ℚ weyl (p.coeff 0) := Subtype.ext (LinearMap.ext fun q => by
      change (t : Module.End ℚ ℚ[X]) q = algebraMap ℚ (Module.End ℚ ℚ[X]) (p.coeff 0) q
      rw [hq, Module.algebraMap_end_apply, smul_eq_C_mul, mul_comm, ← hpC])
    refine I.one_mem_iff.1 ?_
    have h1 : (1 : weyl) = algebraMap ℚ weyl (p.coeff 0)⁻¹ * t := by
      rw [htc, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [h1]
    exact I.mul_mem_left _ _ ht
  · have hdeg : (derivative p).natDegree < n := hn ▸ natDegree_derivative_lt (hn ▸ h0)
    refine ih _ hdeg (d * t - t * d) (derivative p) rfl (derivative_ne_zero.2 (hn ▸ h0))
      (I.sub_mem (I.mul_mem_left _ _ ht) (I.mul_mem_right _ _ ht)) fun q => ?_
    change diff ((t : Module.End ℚ ℚ[X]) q) - (t : Module.End ℚ ℚ[X]) (diff q) = _
    rw [hq, hq, diff, derivative_mul]
    ring

theorem exists_mem_adRight_x_eq_zero (I : TwoSidedIdeal weyl) :
    ∀ (N : ℕ) (t : weyl), t ∈ I → t ≠ 0 → (adRight x)^[N] t = 0 →
      ∃ s ∈ I, s ≠ 0 ∧ adRight x s = 0 := by
  intro N
  induction N with
  | zero => exact fun t _ ht0 hN => absurd hN ht0
  | succ N ih =>
    intro t ht ht0 hN
    by_cases hx : adRight x t = 0
    · exact ⟨t, ht, ht0, hx⟩
    · exact ih _ (I.sub_mem (I.mul_mem_right _ _ ht) (I.mul_mem_left _ _ ht)) hx
        (by rwa [Function.iterate_succ_apply] at hN)

theorem isSimpleRing : IsSimpleRing weyl := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ I, t ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (eq_bot_iff.2 fun t ht => (TwoSidedIdeal.mem_bot _).2 (h t ht))
  obtain ⟨N, hN⟩ := exists_iterate_adRight_x_eq_zero t
  obtain ⟨s, hs, hs0, hsx⟩ := exists_mem_adRight_x_eq_zero I N t ht ht0 hN
  have hcomm : (s : Module.End ℚ ℚ[X]) * mulX = mulX * s :=
    congrArg Subtype.val (sub_eq_zero.1 hsx)
  have hq := apply_eq_mul_of_commute hcomm
  have hp : (s : Module.End ℚ ℚ[X]) 1 ≠ 0 := fun h =>
    hs0 (Subtype.ext (LinearMap.ext fun q => by rw [hq, h, mul_zero]; rfl))
  exact eq_top_of_mem_of_apply_eq_mul I _ s _ rfl hp hs hq

theorem not_finiteDimensional : ¬ FiniteDimensional ℚ weyl :=
  not_finiteDimensional_of_mul_sub_mul_eq_one d x d_mul_x_sub

end Canon.Models.WeylAlgebraOne
