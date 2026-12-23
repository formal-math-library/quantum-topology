import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Canon.RepresentationTheory.Coxeter.Realization
import Canon.RootSystem.CoxeterMatrix

/-!
# Coroots and roots paired by a generalized Cartan matrix

For a Cartan datum `C`, let `c` and `f` be families of vectors and of linear forms on a module over
a commutative ring with `⟨c_s, f_t⟩ = a_st`. Then the reflections `v ↦ v - ⟨v, f_s⟩ c_s` satisfy
the Coxeter relations of the Weyl group of `C`, and the two-coloured quantum numbers vanish at the
pairings: the two conditions on a realization of the Coxeter matrix of `C`.

* `QuantumGroup.CartanDatum.isLiftable_preReflection`: the Coxeter relations.
* `QuantumGroup.CartanDatum.twoColorQuantum_cartan`: the vanishing of the quantum numbers.
-/

open Module

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The pairs of off-diagonal Cartan numbers with their orders: the product is at least `4` or the
pair is one of the six of finite type. -/
theorem cartan_pair_cases {s t : I} (h : s ≠ t) :
    (C.cartan s t = 0 ∧ C.cartan t s = 0 ∧ C.coxeterMatrix s t = 2) ∨
      (C.cartan s t = -1 ∧ C.cartan t s = -1 ∧ C.coxeterMatrix s t = 3) ∨
      (C.cartan s t = -1 ∧ C.cartan t s = -2 ∧ C.coxeterMatrix s t = 4) ∨
      (C.cartan s t = -2 ∧ C.cartan t s = -1 ∧ C.coxeterMatrix s t = 4) ∨
      (C.cartan s t = -1 ∧ C.cartan t s = -3 ∧ C.coxeterMatrix s t = 6) ∨
      (C.cartan s t = -3 ∧ C.cartan t s = -1 ∧ C.coxeterMatrix s t = 6) ∨
      C.coxeterMatrix s t = 0 := by
  have ha := C.cartan_nonpos s t h
  have hb := C.cartan_nonpos t s h.symm
  have hsym := C.symm s t
  have hm : C.coxeterMatrix s t =
      if C.cartan s t * C.cartan t s = 0 then 2
      else if C.cartan s t * C.cartan t s = 1 then 3
      else if C.cartan s t * C.cartan t s = 2 then 4
      else if C.cartan s t * C.cartan t s = 3 then 6 else 0 :=
    if_neg h
  have hzero : C.cartan s t = 0 ↔ C.cartan t s = 0 := by
    have := C.d_pos s
    have := C.d_pos t
    constructor <;> intro h <;> rw [h, mul_zero] at hsym
    · exact (mul_eq_zero.mp hsym.symm).resolve_left (by omega)
    · exact (mul_eq_zero.mp hsym).resolve_left (by omega)
  generalize C.cartan s t = a at *
  generalize C.cartan t s = b at *
  generalize C.coxeterMatrix s t = m at *
  by_cases h4 : 4 ≤ a * b
  · simp only [hm]
    right; right; right; right; right; right
    split_ifs <;> omega
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl := hzero.mp rfl
    exact Or.inl ⟨rfl, rfl, hm⟩
  have hb0 : b ≠ 0 := fun h => ha0 (hzero.mpr h)
  have : -3 ≤ a := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha (show b + 1 ≤ 0 by omega)]
  have : -3 ≤ b := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a + 1 ≤ 0 by omega) hb]
  subst hm
  interval_cases a <;> interval_cases b <;> simp_all

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] (c : I → h) (f : I → Dual k h)

/-- Reflections paired by the Cartan numbers satisfy the Coxeter relations. -/
theorem isLiftable_preReflection (hp : ∀ s t, f t (c s) = (C.cartan s t : k)) :
    C.coxeterMatrix.IsLiftable fun s ↦ preReflection (c s) (f s) := by
  have hself : ∀ s, f s (c s) = 2 := fun s ↦ by rw [hp, C.cartan_diag]; norm_num
  have hs (s t : I) (v : h) (x y : k) :
      preReflection (c s) (f s) (v + x • c s + y • c t) =
        v + (-f s v - x - y * C.cartan t s) • c s + y • c t := by
    simp only [preReflection_apply, map_add, map_smul, hp, C.cartan_diag,
      Int.cast_ofNat]
    module
  have ht (s t : I) (v : h) (x y : k) :
      preReflection (c t) (f t) (v + x • c s + y • c t) =
        v + x • c s + (-f t v - x * C.cartan s t - y) • c t := by
    simp only [preReflection_apply, map_add, map_smul, hp, C.cartan_diag,
      Int.cast_ofNat]
    module
  intro s t
  refine LinearMap.ext fun v ↦ ?_
  rcases eq_or_ne s t with rfl | hst
  · rw [C.coxeterMatrix.diagonal, pow_one, Module.End.mul_apply, Module.End.one_apply]
    exact involutive_preReflection (hself s) v
  rw [Module.End.one_apply]
  have hv : v = v + (0 : k) • c s + (0 : k) • c t := by simp
  have hfin : ∀ x y : k, x = 0 → y = 0 → v + x • c s + y • c t = v := by
    rintro x y rfl rfl
    exact hv.symm
  rcases C.cartan_pair_cases hst with
    ⟨h₁, h₂, hm⟩ | ⟨h₁, h₂, hm⟩ | ⟨h₁, h₂, hm⟩ | ⟨h₁, h₂, hm⟩ | ⟨h₁, h₂, hm⟩ | ⟨h₁, h₂, hm⟩ | hm
  all_goals rw [hm]
  rotate_left 6
  · rw [pow_zero, Module.End.one_apply]
  all_goals
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply]
    conv_lhs => rw [hv]
    simp only [hs, ht, h₁, h₂]
    refine hfin _ _ ?_ ?_ <;>
      simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] <;> ring

/-- The two-coloured quantum numbers vanish at a pair of Cartan numbers of finite order. -/
theorem twoColorQuantum_cartan {s t : I} (hst : s ≠ t) (hm : C.coxeterMatrix s t ≠ 0) :
    CoxeterMatrix.Realization.twoColorQuantum (-(C.cartan s t : k)) (-(C.cartan t s : k))
      (C.coxeterMatrix s t) = (0, 0) := by
  rcases C.cartan_pair_cases hst with
    ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | h
  rotate_left 6
  · exact absurd h hm
  all_goals
    simp only [h₁, h₂, h, CoxeterMatrix.Realization.twoColorQuantum, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, neg_neg, neg_zero, Prod.mk.injEq]
    constructor <;> ring

end QuantumGroup.CartanDatum
