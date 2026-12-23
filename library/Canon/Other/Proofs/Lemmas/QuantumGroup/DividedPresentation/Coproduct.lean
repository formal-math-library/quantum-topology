import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The coproduct on divided powers

If two divided families commute with each other, their convolution `∑ y i a * z i b` over
`a + b = n` is a divided family. So `x i n ↦ ∑ x i a ⊗ x i b` makes the algebra on divided powers
a cocommutative bialgebra, and `WithConv (DividedPresentation C R →ₗ[R] R)` is a commutative ring.

## Main definitions

* `Canon.GeneralizedCartanMatrix.convolution`: the convolution of two families.
* The bialgebra structure on `Canon.DividedPresentation`, which is cocommutative.

## Main statements

* `Canon.GeneralizedCartanMatrix.IsDividedFamily.convolution`: convolution keeps the relations.
* `Canon.DividedPresentation.comul_x`, `counit_x`: the values on generators.
-/

noncomputable section

open Finset TensorProduct

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I}

namespace GeneralizedCartanMatrix

variable {A : Type*} [Ring A]

/-- The convolution of two families. -/
def convolution (y z : I → ℕ → A) (i : I) (n : ℕ) : A :=
  ∑ p ∈ antidiagonal n, y i p.1 * z i p.2

/-- Exchanging the inner summation indices of a sum over four numbers with a given total. -/
lemma sum_antidiagonal_exchange {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1, ∑ t ∈ antidiagonal p.2, f q.1 q.2 t.1 t.2 =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1, ∑ t ∈ antidiagonal p.2,
        f q.1 t.1 q.2 t.2 := by
  simp only [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2),
      ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
    (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2),
      ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨a, b⟩, ⟨⟨q, q'⟩, ⟨t, t'⟩⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal, and_true] at h ⊢
  · omega
  · omega
  all_goals
    obtain ⟨-, rfl, rfl⟩ := h
    rfl

namespace IsDividedFamily

variable {y z : I → ℕ → A}

/-- The higher Serre relations hold with an empty middle letter too. -/
lemma higherSerre_eq_zero (h : C.IsDividedFamily y) {i j : I} (hij : i ≠ j) {n m : ℕ}
    (hm : (n : ℤ) * -C.a i j < m) : higherSerre y i j n m = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : ∀ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 • (y i p.1 * y j 0 * y i p.2) =
        ((-1 : ℤ) ^ p.1 * (m.choose p.1 : ℤ)) • y i m := fun p hp => by
      rw [h.zero, mul_one, h.mul, mem_antidiagonal.1 hp, mul_smul, natCast_zsmul]
    rw [higherSerre, sum_congr rfl e, ← sum_smul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a _ => (-1 : ℤ) ^ a * (m.choose a : ℤ)),
      Int.alternating_sum_range_choose_of_ne (by omega), zero_smul]
  · exact h.serre hij n m hn hm

/-- The convolution of two divided families that commute with each other is one. -/
theorem convolution (hy : C.IsDividedFamily y) (hz : C.IsDividedFamily z)
    (hc : ∀ i j a b, Commute (z i a) (y j b)) :
    C.IsDividedFamily (GeneralizedCartanMatrix.convolution y z) where
  zero i := by simp [GeneralizedCartanMatrix.convolution, hy.zero, hz.zero]
  mul i a b := by
    simp only [GeneralizedCartanMatrix.convolution, sum_mul, mul_sum, smul_sum]
    have e : ∀ p ∈ antidiagonal (a + b), (a + b).choose a • (y i p.1 * z i p.2) =
        ∑ q ∈ antidiagonal a, (p.1.choose q.1 * p.2.choose q.2) • (y i p.1 * z i p.2) :=
      fun p hp => by rw [← mem_antidiagonal.1 hp, Nat.add_choose_eq, sum_smul]
    rw [sum_congr rfl e, sum_comm (s := antidiagonal (a + b))]
    refine sum_comm.trans (sum_congr rfl fun q hq => ?_)
    rw [mem_antidiagonal] at hq
    refine sum_of_injOn (fun r => (q.1 + r.1, q.2 + r.2)) ?_ ?_ ?_ ?_
    · rintro ⟨r, r'⟩ _ ⟨s, s'⟩ _ hrs
      simp only [Prod.mk.injEq] at hrs ⊢
      omega
    · rintro ⟨r, r'⟩ hr
      simp only [mem_coe, mem_antidiagonal] at hr ⊢
      omega
    · rintro ⟨u, v⟩ huv hout
      rw [mem_antidiagonal] at huv
      rcases lt_or_ge u q.1 with h | h
      · simp [Nat.choose_eq_zero_of_lt h]
      rcases lt_or_ge v q.2 with h' | h'
      · simp [Nat.choose_eq_zero_of_lt h']
      exact absurd ⟨(u - q.1, v - q.2), by simp only [mem_coe, mem_antidiagonal]; omega,
        Prod.ext (by simp; omega) (by simp; omega)⟩ hout
    · intro r _
      rw [(hc i i q.2 r.1).mul_mul_mul_comm, hy.mul, hz.mul, smul_mul_smul_comm]
  serre i j hij n m _ hm := by
    have e : higherSerre (GeneralizedCartanMatrix.convolution y z) i j n m =
        ∑ d ∈ antidiagonal n, ∑ p ∈ antidiagonal m,
          higherSerre y i j d.1 p.1 * higherSerre z i j d.2 p.2 := by
      simp only [higherSerre, GeneralizedCartanMatrix.convolution, sum_mul, mul_sum, smul_sum]
      rw [sum_comm (s := antidiagonal n) (t := antidiagonal m)]
      calc _ = ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1, ∑ t ∈ antidiagonal p.2,
            ∑ d ∈ antidiagonal n, (-1 : ℤ) ^ (q.1 + q.2) •
              (y i q.1 * z i q.2 * (y j d.1 * z j d.2) * (y i t.1 * z i t.2)) := by
            refine sum_congr rfl fun p _ => ?_
            refine (sum_congr rfl fun t _ => sum_comm).trans (sum_comm.trans ?_)
            exact sum_congr rfl fun q hq => sum_congr rfl fun t _ => sum_congr rfl fun d _ => by
              rw [mem_antidiagonal.1 hq]
        _ = _ := by
            rw [sum_antidiagonal_exchange m fun q q' t t' => ∑ d ∈ antidiagonal n,
              (-1 : ℤ) ^ (q + q') •
                (y i q * z i q' * (y j d.1 * z j d.2) * (y i t * z i t'))]
            refine sum_congr rfl fun p _ => ?_
            refine sum_comm.trans ((sum_congr rfl fun t _ => sum_comm).trans (sum_comm.trans
              (sum_congr rfl fun d _ => sum_congr rfl fun t _ => sum_congr rfl fun q _ => ?_)))
            rw [(hc i j t.1 d.1).mul_mul_mul_comm,
              ((hc i i t.1 q.2).mul_left (hc j i d.2 q.2)).mul_mul_mul_comm, smul_mul_smul_comm,
              ← pow_add]
    rw [e]
    refine sum_eq_zero fun d hd => sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hd hp
    by_cases h : (d.1 : ℤ) * -C.a i j < p.1
    · rw [hy.higherSerre_eq_zero hij h, zero_mul]
    · rw [hz.higherSerre_eq_zero hij (n := d.2) (m := p.2), mul_zero]
      rw [← hd, ← hp] at hm
      push_cast at hm
      linarith

end IsDividedFamily

end GeneralizedCartanMatrix

namespace DividedPresentation

variable (C) (R : Type*) [CommRing R]

lemma isDividedFamily_counit : C.IsDividedFamily fun _ n => (if n = 0 then 1 else 0 : R) where
  zero i := if_pos rfl
  mul i a b := by rcases a with _ | a <;> rcases b with _ | b <;> simp
  serre i j h n m hn hm := sum_eq_zero fun p _ => by simp [Nat.pos_iff_ne_zero.1 hn]

/-- The coproduct. -/
def comulHom :
    DividedPresentation C R →ₐ[R] DividedPresentation C R ⊗[R] DividedPresentation C R :=
  lift _ ((isDividedFamily_x.map (Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := DividedPresentation C R) (B := DividedPresentation C R)).toRingHom).convolution
    (isDividedFamily_x.map (Algebra.TensorProduct.includeRight (R := R)
      (A := DividedPresentation C R) (B := DividedPresentation C R)).toRingHom)
    fun _ _ _ _ => by simp [Commute, SemiconjBy])

/-- The counit. -/
def counitHom : DividedPresentation C R →ₐ[R] R :=
  lift _ (isDividedFamily_counit C R)

variable {C R}

lemma comulHom_x (i : I) (n : ℕ) :
    comulHom C R (x i n) = ∑ p ∈ antidiagonal n, x i p.1 ⊗ₜ[R] x i p.2 := by
  rw [comulHom, lift_x]
  simp [GeneralizedCartanMatrix.convolution]

lemma counitHom_x (i : I) (n : ℕ) :
    counitHom C R (x i n) = if n = 0 then 1 else 0 :=
  lift_x _ _ i n

instance : Bialgebra R (DividedPresentation C R) :=
  Bialgebra.ofAlgHom (comulHom C R) (counitHom C R)
    (algHom_ext fun i n => by
      simp only [AlgHom.comp_apply, comulHom_x, map_sum, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id, tmul_sum, sum_tmul,
        Algebra.TensorProduct.assoc_tmul]
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
        (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
      all_goals
        rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
        simp only [mem_sigma, mem_antidiagonal, and_true] at h ⊢
      · omega
      · omega
      · obtain ⟨-, rfl⟩ := h; rfl
      · obtain ⟨-, rfl⟩ := h; rfl)
    (algHom_ext fun i n => by
      simp only [AlgHom.comp_apply, comulHom_x, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id, counitHom_x, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.lid_symm_apply]
      rw [sum_eq_single (0, n)]
      · simp
      · rintro ⟨a, b⟩ hp hne
        rw [if_neg fun h => hne ?_, zero_tmul]
        subst h
        simp_all
      · simp)
    (algHom_ext fun i n => by
      simp only [AlgHom.comp_apply, comulHom_x, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id, counitHom_x, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.rid_symm_apply]
      rw [sum_eq_single (n, 0)]
      · simp
      · rintro ⟨a, b⟩ hp hne
        rw [if_neg fun h => hne ?_, tmul_zero]
        subst h
        simp_all
      · simp)

@[simp] lemma comul_x (i : I) (n : ℕ) :
    Coalgebra.comul (R := R) (x i n : DividedPresentation C R) =
      ∑ p ∈ antidiagonal n, x i p.1 ⊗ₜ[R] x i p.2 :=
  comulHom_x i n

@[simp] lemma counit_x (i : I) (n : ℕ) :
    Coalgebra.counit (R := R) (x i n : DividedPresentation C R) = if n = 0 then 1 else 0 :=
  counitHom_x i n

instance : Coalgebra.IsCocomm R (DividedPresentation C R) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (DividedPresentation C R)
        (DividedPresentation C R)).toAlgHom.comp (comulHom C R) = comulHom C R :=
      algHom_ext fun i n => by
        simp only [AlgHom.comp_apply, comulHom_x, map_sum, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.comm_tmul]
        exact Nat.sum_antidiagonal_swap (f := fun p => x i p.1 ⊗ₜ[R] x i p.2)
    exact congrArg AlgHom.toLinearMap h

end DividedPresentation

end Canon

end
