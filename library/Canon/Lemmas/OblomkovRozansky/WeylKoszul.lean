import Canon.Lemmas.MatrixFactorization.LocalizedCech
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Koszul complex of translations with a coordinate system

Let locally nilpotent operators `D i` on a vector space of characteristic zero have operators
`ξ j` with `D i (ξ j x) = ξ j (D i x) + δ i j x`, and let the `D i` commute with each other, as
translations with their coordinates do.  Then the Koszul complex of the `D i` has as cohomology
the common kernel in degree zero (`exists_koszul_sub_eq`).  Nothing is assumed on further structure
of the module, so this applies to every module with an action of the translations along the fibres
of the projection of the free flag Hilbert scheme.
-/

noncomputable section

open Finset LocalizedCech

namespace OblomkovRozansky.WeylKoszul

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- A locally nilpotent operator with a coordinate. -/
structure IsCoordinatePair (D ξ : Module.End K M) : Prop where
  apply_apply : ∀ x, D (ξ x) = ξ (D x) + x
  nilpotent : ∀ x, ∃ k, (D ^ k) x = 0

/-- The series `∑ (-1)^k / (k + 1)! ξ^(k+1) D^k`, a right inverse of `D`. -/
def primitiveFun (D ξ : Module.End K M) (x : M) : M :=
  ∑ᶠ k : ℕ, ((-1) ^ k / ((k + 1).factorial : K)) • (ξ ^ (k + 1)) ((D ^ k) x)

/-- The series is a finite sum. -/
theorem primitiveFun_eq_sum (D ξ : Module.End K M) {x : M} {N : ℕ} (h : (D ^ N) x = 0) :
    primitiveFun D ξ x =
      ∑ k ∈ range N, ((-1) ^ k / ((k + 1).factorial : K)) • (ξ ^ (k + 1)) ((D ^ k) x) := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Function.mem_support] at hk
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hN
  refine hk ?_
  have hk0 : (D ^ k) x = 0 := by
    rw [← Nat.sub_add_cancel (not_lt.mp hN), pow_add, Module.End.mul_apply, h, map_zero]
  rw [hk0, map_zero, smul_zero]

variable {D ξ : Module.End K M}

/-- A vanishing power stays zero. -/
theorem pow_apply_eq_zero {x : M} {N N' : ℕ} (h : (D ^ N) x = 0) (hN : N ≤ N') :
    (D ^ N') x = 0 := by
  rw [← Nat.sub_add_cancel hN, pow_add, Module.End.mul_apply, h, map_zero]

/-- The right inverse of `D` as a linear map. -/
def primitive (h : IsCoordinatePair D ξ) : Module.End K M where
  toFun := primitiveFun D ξ
  map_add' x y := by
    obtain ⟨a, ha⟩ := h.nilpotent x
    obtain ⟨b, hb⟩ := h.nilpotent y
    have ha' := pow_apply_eq_zero ha (le_max_left a b)
    have hb' := pow_apply_eq_zero hb (le_max_right a b)
    rw [primitiveFun_eq_sum D ξ (show (D ^ max a b) (x + y) = 0 by rw [map_add, ha', hb', add_zero]),
      primitiveFun_eq_sum D ξ ha', primitiveFun_eq_sum D ξ hb', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, smul_add]
  map_smul' c x := by
    obtain ⟨a, ha⟩ := h.nilpotent x
    rw [primitiveFun_eq_sum D ξ (show (D ^ a) (c • x) = 0 by rw [map_smul, ha, smul_zero]),
      primitiveFun_eq_sum D ξ ha, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, smul_comm]

/-- The commutator of `D` with a power of the coordinate. -/
theorem apply_pow_succ (h : IsCoordinatePair D ξ) (k : ℕ) (x : M) :
    D ((ξ ^ (k + 1)) x) = (ξ ^ (k + 1)) (D x) + ((k + 1 : ℕ) : K) • (ξ ^ k) x := by
  induction k with
  | zero => simpa using h.apply_apply x
  | succ k ih =>
    rw [pow_succ' ξ (k + 1), Module.End.mul_apply, h.apply_apply, ih, map_add, map_smul,
      Module.End.mul_apply, Nat.cast_succ (k + 1), add_smul, one_smul, add_assoc]
    simp only [pow_succ' ξ k, Module.End.mul_apply]

/-- The series is a right inverse of `D`. -/
theorem apply_primitive [CharZero K] (h : IsCoordinatePair D ξ) (x : M) :
    D (primitive h x) = x := by
  obtain ⟨N, hN⟩ := h.nilpotent x
  show D (primitiveFun D ξ x) = x
  rw [primitiveFun_eq_sum D ξ hN, map_sum]
  let a : ℕ → M := fun k => ((-1) ^ k / (k.factorial : K)) • (ξ ^ k) ((D ^ k) x)
  have hterm : ∀ k, D (((-1) ^ k / ((k + 1).factorial : K)) • (ξ ^ (k + 1)) ((D ^ k) x)) =
      a k - a (k + 1) := fun k => by
    rw [map_smul, apply_pow_succ h, smul_add, smul_smul]
    simp only [a, pow_succ' D k, Module.End.mul_apply]
    have hfac : ((k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac' : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have e : (-1 : K) ^ k / ((k + 1).factorial : K) * ((k + 1 : ℕ) : K) =
        (-1) ^ k / (k.factorial : K) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hfac hfac', Nat.factorial_succ]
      push_cast
      ring
    rw [e, pow_succ' (-1 : K) k, neg_one_mul, neg_div]
    module
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_range_sub']
  simp [a, hN]

/-- An operator commuting with `D` and with the coordinate commutes with the series. -/
theorem commute_primitive (h : IsCoordinatePair D ξ) {E : Module.End K M} (hD : Commute E D)
    (hξ : Commute E ξ) (x : M) : E (primitive h x) = primitive h (E x) := by
  obtain ⟨N, hN⟩ := h.nilpotent x
  have hN' : (D ^ N) (E x) = 0 := by
    rw [← Module.End.mul_apply, ← (hD.pow_right N).eq, Module.End.mul_apply, hN, map_zero]
  show E (primitiveFun D ξ x) = primitiveFun D ξ (E x)
  rw [primitiveFun_eq_sum D ξ hN, primitiveFun_eq_sum D ξ hN', map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← Module.End.mul_apply, (hξ.pow_right (k + 1)).eq, Module.End.mul_apply,
    ← Module.End.mul_apply E, (hD.pow_right k).eq, Module.End.mul_apply]

section Koszul

variable {A : Type*} [CommRing A] [Module A M] {τ : Type*} [LinearOrder τ]
  (D : τ → Module.End A M)

/-- The Koszul differential of a family of operators, on the cochains indexed by sets. -/
def koszul : (Finset τ → M) →ₗ[A] (Finset τ → M) :=
  LinearMap.pi fun J =>
    ∑ i ∈ J, (sign i J : A) • (D i ∘ₗ LinearMap.proj (J.erase i))

/-- The Koszul differential at a set. -/
theorem koszul_apply (x : Finset τ → M) (J : Finset τ) :
    koszul D x J = ∑ i ∈ J, (sign i J : A) • D i (x (J.erase i)) := by
  simp [koszul, LinearMap.sum_apply]

/-- The contraction in the direction `i`. -/
def contraction (P : Module.End A M) (i : τ) : (Finset τ → M) →ₗ[A] (Finset τ → M) :=
  LinearMap.pi fun J => if i ∈ J then 0 else
    (sign i (insert i J) : A) • (P ∘ₗ LinearMap.proj (insert i J))

/-- The contraction at a set. -/
theorem contraction_apply (P : Module.End A M) (i : τ) (x : Finset τ → M) (J : Finset τ) :
    contraction P i x J =
      if i ∈ J then 0 else (sign i (insert i J) : A) • P (x (insert i J)) := by
  rw [contraction, LinearMap.pi_apply]
  split <;> rfl

/-- A sign squares to one. -/
theorem sign_mul_self (i : τ) (J : Finset τ) : (sign i J : A) * sign i J = 1 := by
  rw [sign, ← mul_pow]
  simp

variable {D}

/-- The contraction in the direction `i` is a homotopy from the identity to the projection off
that direction. -/
theorem koszul_contraction_add {i : τ} {P : Module.End A M} (hP : ∀ x, D i (P x) = x)
    (hcomm : ∀ j, j ≠ i → ∀ x, D j (P x) = P (D j x)) (x : Finset τ → M) (J : Finset τ) :
    koszul D (contraction P i x) J + contraction P i (koszul D x) J =
      if i ∈ J then x J else P (D i (x J)) := by
  simp only [koszul_apply, contraction_apply]
  by_cases hi : i ∈ J
  · rw [if_pos hi, if_pos hi, add_zero, Finset.sum_eq_single i]
    · rw [if_neg (notMem_erase i J), insert_erase hi, map_smul, hP, smul_smul, sign_mul_self,
        one_smul]
    · intro j _ hj
      rw [if_pos (mem_erase.mpr ⟨hj.symm, hi⟩), map_zero, smul_zero]
    · exact fun h => absurd hi h
  · rw [if_neg hi, if_neg hi, Finset.sum_insert hi, erase_insert hi, map_add, smul_add, map_smul,
      smul_smul, sign_mul_self, one_smul, map_sum, Finset.smul_sum, ← add_assoc,
      add_comm _ (P (D i (x J))), add_assoc, add_eq_left, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have hA : insert i (J.erase j) = (insert i J).erase j := (erase_insert_of_ne hji.symm).symm
    rw [if_neg (fun h => hi (mem_of_mem_erase h)), hA, map_smul, map_smul, hcomm j hji, smul_smul,
      smul_smul, ← add_smul]
    have h := sign_mul_sign_add (R := A) (mem_insert_of_mem hj) (mem_insert_self i J) hji
    rw [erase_insert hi] at h
    have h₁ := sign_mul_self (A := A) j J
    have h₂ := sign_mul_self (A := A) j (insert i J)
    rw [show (sign j J : A) * sign i ((insert i J).erase j) +
        sign i (insert i J) * sign j (insert i J) = sign j J * sign j (insert i J) *
        (sign j (insert i J) * sign i ((insert i J).erase j) + sign i (insert i J) * sign j J) by
      linear_combination -(sign j J * sign i ((insert i J).erase j)) * h₂ -
        (sign i (insert i J) * sign j (insert i J)) * h₁, h, mul_zero, zero_smul]

end Koszul

variable {τ : Type*} [LinearOrder τ] {D : τ → Module.End K M}

/-- **The Koszul complex of translations.**  Every cocycle differs by a coboundary from one
concentrated at the empty set with value in the common kernel. -/
theorem exists_koszul_sub_eq [Fintype τ] [CharZero K] {ξ : τ → Module.End K M}
    (hD : ∀ i j, Commute (D i) (D j)) (hDξ : ∀ i j, i ≠ j → Commute (D i) (ξ j))
    (hpair : ∀ i, IsCoordinatePair (D i) (ξ i)) {x : Finset τ → M} (hx : koszul D x = 0) :
    ∃ z, (∀ J, J.Nonempty → x J = koszul D z J) ∧ ∀ i, D i (x ∅) = 0 := by
  suffices key : ∀ s : Finset τ, ∃ z, koszul D (x - koszul D z) = 0 ∧
      (∀ J, ∀ i ∈ s, i ∈ J → (x - koszul D z) J = 0) ∧
      (∀ J, ∀ i ∈ s, D i ((x - koszul D z) J) = 0) by
    obtain ⟨z, -, h1, h2⟩ := key univ
    refine ⟨z, fun J ⟨i, hi⟩ => sub_eq_zero.mp (h1 J i (mem_univ i) hi), fun i => ?_⟩
    have := h2 ∅ i (mem_univ i)
    rwa [Pi.sub_apply, koszul_apply, sum_empty, sub_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by rw [map_zero, sub_zero, hx], fun J i hi => absurd hi (notMem_empty i),
      fun J i hi => absurd hi (notMem_empty i)⟩
  | insert i s his ih =>
    obtain ⟨z, hy, h1, h2⟩ := ih
    set P := primitive (hpair i)
    have hP : ∀ m, D i (P m) = m := apply_primitive (hpair i)
    have hcomm : ∀ j, j ≠ i → ∀ m, D j (P m) = P (D j m) := fun j hj m =>
      commute_primitive (hpair i) (hD j i) (hDξ j i hj) m
    set y := x - koszul D z
    refine ⟨z + contraction P i y, ?_⟩
    have hq : ∀ J, (x - koszul D (z + contraction P i y)) J =
        if i ∈ J then 0 else y J - P (D i (y J)) := fun J => by
      have h := koszul_contraction_add (D := D) hP hcomm y J
      rw [hy, map_zero, Pi.zero_apply, add_zero] at h
      rw [map_add, ← sub_sub, Pi.sub_apply, h]
      show y J - _ = _
      split <;> simp
    refine ⟨?_, fun J j hj hjJ => ?_, fun J j hj => ?_⟩
    · funext J
      rw [koszul_apply, Pi.zero_apply]
      simp only [hq]
      by_cases hi : i ∈ J
      · refine Finset.sum_eq_zero fun j _ => ?_
        rcases eq_or_ne j i with rfl | hji
        · rw [if_neg (notMem_erase j J), map_sub, hP, sub_self, smul_zero]
        · rw [if_pos (mem_erase.mpr ⟨hji.symm, hi⟩), map_zero, smul_zero]
      · have h0 := congrFun hy J
        rw [koszul_apply, Pi.zero_apply] at h0
        have e : ∀ j ∈ J, (sign j J : K) • D j
              (if i ∈ J.erase j then 0 else y (J.erase j) - P (D i (y (J.erase j)))) =
            (sign j J : K) • D j (y (J.erase j)) -
              P (D i ((sign j J : K) • D j (y (J.erase j)))) := fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [if_neg (fun h => hi (mem_of_mem_erase h)), map_sub, hcomm j hji, smul_sub, map_smul,
            map_smul, ← Module.End.mul_apply (D j) (D i), (hD j i).eq, Module.End.mul_apply]
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← map_sum, ← map_sum, h0, map_zero,
          map_zero, sub_zero]
    · rw [hq]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [if_pos hjJ]
      · split
        · rfl
        · rw [h1 J j hjs hjJ, map_zero, map_zero, sub_zero]
    · rw [hq]
      split
      · exact map_zero _
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · rw [map_sub, hP, sub_self]
        · have hji : j ≠ i := fun h => his (h ▸ hjs)
          rw [map_sub, hcomm j hji, ← Module.End.mul_apply (D j) (D i), (hD j i).eq,
            Module.End.mul_apply, h2 J j hjs, map_zero, map_zero, sub_zero]

/-- A cocycle without a component at the empty set is a coboundary. -/
theorem exists_koszul_eq [Fintype τ] [CharZero K] {ξ : τ → Module.End K M}
    (hD : ∀ i j, Commute (D i) (D j)) (hDξ : ∀ i j, i ≠ j → Commute (D i) (ξ j))
    (hpair : ∀ i, IsCoordinatePair (D i) (ξ i)) {x : Finset τ → M} (hx : koszul D x = 0)
    (h0 : x ∅ = 0) : ∃ z, koszul D z = x := by
  obtain ⟨z, hz, -⟩ := exists_koszul_sub_eq hD hDξ hpair hx
  refine ⟨z, funext fun J => ?_⟩
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [koszul_apply, sum_empty, h0]
  · exact (hz J hJ).symm

end OblomkovRozansky.WeylKoszul
