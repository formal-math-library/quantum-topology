/-
The Hecke algebra on the tensor powers of a Yang–Baxter matrix that keeps the letters, and the
traces weighted by the letters.
-/
import Canon.Lemmas.Hecke.Seminormal.SchurTrace
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.QuantumInvariant.TypeACabling.SkeinOperator

/-!
# Traces weighted by the letters

Let `c` solve the Yang–Baxter equation with `x⁻¹ c - x c⁻¹ = s - s⁻¹`.  Then `T i ↦ x⁻¹ s c_i` is
a representation of the Hecke algebra at `t = s ^ 2` on the words (`QuantumInvariant.heckeAct`),
the reverse of the skein action.  If `c` maps every two-letter word to combinations of itself and
its swap, weighting every word by the product of the values of a function at its letters gives a
family of traces that takes juxtaposition to products
(`QuantumInvariant.isTraceFamily_wordWeightTrace`).
-/

open Finset

namespace QuantumInvariant

open IsLinkValue HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {K : Type*} [Field K] {ι : Type*}

/-- The juxtaposition of an operator on `k` slots and one on `l` slots. -/
def juxtOp {k l : ℕ} (A : Matrix (Fin k → ι) (Fin k → ι) K) (B : Matrix (Fin l → ι) (Fin l → ι) K) :
    Matrix (Fin (k + l) → ι) (Fin (k + l) → ι) K :=
  Matrix.of fun f g => A (f ∘ Fin.castAdd l) (g ∘ Fin.castAdd l) *
    B (f ∘ Fin.natAdd k) (g ∘ Fin.natAdd k)

variable [Fintype ι] [DecidableEq ι] {k l : ℕ}

omit [DecidableEq ι] in
/-- Summation over the words of length `k + l` as summation over pairs of words. -/
theorem sum_words_add {M : Type*} [AddCommMonoid M] (F : (Fin k → ι) → (Fin l → ι) → M) :
    ∑ h : Fin (k + l) → ι, F (h ∘ Fin.castAdd l) (h ∘ Fin.natAdd k) = ∑ p, ∑ q, F p q := by
  rw [← Fintype.sum_prod_type' F]
  refine Fintype.sum_bijective (fun h => (h ∘ Fin.castAdd l, h ∘ Fin.natAdd k))
    ((Fin.appendEquiv k l).symm.bijective) _ _ fun h => rfl

omit [DecidableEq ι] in
/-- Juxtapositions multiply factor by factor. -/
theorem juxtOp_mul (A A' : Matrix (Fin k → ι) (Fin k → ι) K)
    (B B' : Matrix (Fin l → ι) (Fin l → ι) K) :
    juxtOp A B * juxtOp A' B' = juxtOp (A * A') (B * B') := by
  ext f g
  simp only [juxtOp, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul_sum]
  rw [← sum_words_add]
  exact Finset.sum_congr rfl fun h _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- Two words of length `k + l` are equal when both halves are. -/
theorem words_add_ext_iff {f g : Fin (k + l) → ι} :
    f = g ↔ f ∘ Fin.castAdd l = g ∘ Fin.castAdd l ∧ f ∘ Fin.natAdd k = g ∘ Fin.natAdd k := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun j => ?_⟩
  induction j using Fin.addCases with
  | left j => exact congrFun h.1 j
  | right j => exact congrFun h.2 j

omit [Fintype ι] in
/-- The juxtaposition of two identities is the identity. -/
theorem juxtOp_one :
    juxtOp (1 : Matrix (Fin k → ι) (Fin k → ι) K) (1 : Matrix (Fin l → ι) (Fin l → ι) K) = 1 := by
  ext f g
  simp only [juxtOp, Matrix.of_apply, Matrix.one_apply, words_add_ext_iff (f := f)]
  split_ifs <;> simp_all

omit [Fintype ι] in
/-- The operator of a letter among the first slots. -/
theorem siteOp_eq_juxtOp_left (i : Fin (k - 1)) (i' : Fin (k + l - 1)) (hi : (i' : ℕ) = i)
    (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp i' X = juxtOp (siteOp i X) (1 : Matrix (Fin l → ι) (Fin l → ι) K) := by
  have hil := i.isLt
  ext f g
  simp only [juxtOp, siteOp, Matrix.of_apply, Matrix.one_apply, Function.comp_apply, mul_ite,
    mul_one, mul_zero]
  by_cases h : ∀ j : Fin (k + l), j.val ≠ i'.val → j.val ≠ i'.val.succ → f j = g j
  · rw [if_pos h, if_pos fun j h1 h2 => h (Fin.castAdd l j) (by simpa [hi] using h1)
      (by simpa [hi] using h2),
      if_pos (show f ∘ Fin.natAdd k = g ∘ Fin.natAdd k from
        funext fun j => h (Fin.natAdd k j) (by simp; omega) (by simp; omega))]
    congr 1 <;> congr 1 <;> congr 1 <;> exact Fin.ext (by simp [hi])
  · rw [if_neg h]
    split_ifs with h2 h1 <;> first | rfl | (exfalso; refine h fun j hj1 hj2 => ?_)
    induction j using Fin.addCases with
    | left j => exact h1 j (by simpa [hi] using hj1) (by simpa [hi] using hj2)
    | right j => exact congrFun h2 j

omit [Fintype ι] in
/-- The operator of a letter among the last slots. -/
theorem siteOp_eq_juxtOp_right (i : Fin (l - 1)) (i' : Fin (k + l - 1)) (hi : (i' : ℕ) = k + i)
    (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp i' X = juxtOp (1 : Matrix (Fin k → ι) (Fin k → ι) K) (siteOp i X) := by
  have hil := i.isLt
  ext f g
  simp only [juxtOp, siteOp, Matrix.of_apply, Matrix.one_apply, Function.comp_apply, ite_mul,
    zero_mul, one_mul]
  by_cases h : ∀ j : Fin (k + l), j.val ≠ i'.val → j.val ≠ i'.val.succ → f j = g j
  · rw [if_pos h, if_pos (show f ∘ Fin.castAdd l = g ∘ Fin.castAdd l from
        funext fun j => h (Fin.castAdd l j) (by simp; omega) (by simp; omega)),
      if_pos fun j h1 h2 => h (Fin.natAdd k j) (by simp; omega) (by simp; omega)]
    congr 1 <;> congr 1 <;> congr 1 <;> exact Fin.ext (by simp [hi]; try omega)
  · rw [if_neg h]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; refine h fun j hj1 hj2 => ?_)
    induction j using Fin.addCases with
    | left j => exact congrFun h1 j
    | right j => exact h2 j (by simp at hj1; omega) (by simp at hj2; omega)

variable (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
  {x s : Kˣ} (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((s : K) - (s : K)⁻¹) • 1)

/-- The skein action, for the parameters written with the inverse of a unit. -/
noncomputable def skeinAct (m : ℕ) :
    Homfly.SkeinAlgebra K ((x⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) m →ₐ[K]
      (Matrix (Fin m → ι) (Fin m → ι) K)ᵐᵒᵖ :=
  Homfly.SkeinAlgebra.lift _ _ (braidOp c hc hybe m) fun i => by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, braidOp_σ, braidOp_σ_inv, inv_inv,
      ← MulOpposite.op_smul, ← MulOpposite.op_smul, ← MulOpposite.op_sub, siteOp_skein c hquad i,
      MulOpposite.op_smul, MulOpposite.op_one]

/-- Both actions send a combination of braids to the combination of their operators. -/
theorem skeinOp_skeinClass {m : ℕ} (a : MonoidAlgebra K (Braid.BraidGroup m)) :
    skeinOp c hc hybe hquad m (Homfly.braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) m a) =
      skeinAct c hc hybe hquad m
        (Homfly.braidSkeinClass ((x⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) m a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g r =>
    simp [Homfly.braidSkeinClass_single, skeinOp_ofBraid, skeinAct,
      Homfly.SkeinAlgebra.lift_ofBraid]

/-- The representation of the Hecke algebra at `t = s ^ 2` on the words. -/
noncomputable def heckeAct (m : ℕ) :
    HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m →ₐ[K]
      Matrix (Fin m → ι) (Fin m → ι) K :=
  AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ
      (skeinAct c hc hybe hquad m).toLinearMap ∘ₗ
        (Homfly.heckeToSkein x s rfl m).toLinearMap ∘ₗ rev _ _)
    (by simp [rev_one])
    (fun u w => by simp [rev_mul])

/-- The action is the reverse of the skein action. -/
theorem heckeAct_eq {m : ℕ} (u : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m) :
    heckeAct c hc hybe hquad m u =
      (skeinAct c hc hybe hquad m (Homfly.heckeToSkein x s rfl m (rev _ _ u))).unop :=
  rfl

/-- The operator of a generator. -/
theorem heckeAct_T {m : ℕ} (i : Fin (m - 1)) :
    heckeAct c hc hybe hquad m (T _ _ i) = ((x⁻¹ * s : Kˣ) : K) • siteOp i c := by
  rw [heckeAct_eq, rev_T, Homfly.heckeToSkein_T, map_smul, skeinAct,
    Homfly.SkeinAlgebra.lift_ofBraid, MulOpposite.unop_smul, braidOp_σ, MulOpposite.unop_op]

/-- The first strands act on the first slots. -/
theorem heckeAct_incl (u : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) k) :
    heckeAct c hc hybe hquad (k + l) (incl _ _ (Nat.le_add_right k l) u) =
      juxtOp (heckeAct c hc hybe hquad k u) 1 := by
  induction u using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← juxtOp_one (k := k) (l := l)]
    ext f g
    simp [juxtOp, mul_assoc]
  | gen i =>
    rw [incl_T, heckeAct_T, heckeAct_T, siteOp_eq_juxtOp_left i _ rfl]
    ext f g
    simp [juxtOp, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    ext f g
    simp [juxtOp, add_mul]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, juxtOp_mul, one_mul]

/-- The last strands act on the last slots. -/
theorem heckeAct_shift (u : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) l) :
    heckeAct c hc hybe hquad (k + l) (shift _ _ k u) =
      juxtOp 1 (heckeAct c hc hybe hquad l u) := by
  induction u using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← juxtOp_one (k := k) (l := l)]
    ext f g
    simp [juxtOp, mul_left_comm]
  | gen i =>
    rw [shift_T, heckeAct_T, heckeAct_T, siteOp_eq_juxtOp_right i _ (shiftIdx_val k i)]
    ext f g
    simp [juxtOp, mul_left_comm]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    ext f g
    simp [juxtOp, mul_add]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, juxtOp_mul, one_mul]

variable {S : Type*} [CommRing S] [Algebra K S] (y : ι → S)

/-- The sum of the diagonal entries, each weighted by the letters of its word. -/
noncomputable def wordWeightTrace (m : ℕ) :
    HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m →ₗ[K] S where
  toFun u := ∑ g, heckeAct c hc hybe hquad m u g g • ∏ j, y (g j)
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [mul_smul, Finset.smul_sum]

/-- Its definition. -/
theorem wordWeightTrace_apply (m : ℕ)
    (u : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m) :
    wordWeightTrace c hc hybe hquad y m u =
      ∑ g, heckeAct c hc hybe hquad m u g g • ∏ j, y (g j) :=
  rfl

variable (hcs : ∀ p q : ι × ι, c p q ≠ 0 → q = p ∨ q = p.swap)

include hcs in
/-- An entry between words with different weights is zero. -/
theorem heckeAct_apply_smul_prod {m : ℕ}
    (u : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m) :
    ∀ f g, heckeAct c hc hybe hquad m u f g • ∏ j, y (f j) =
      heckeAct c hc hybe hquad m u f g • ∏ j, y (g j) := by
  induction u using HeckeAlgebraB.induction_on with
  | scalar r =>
    intro f g
    rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · rw [h]
    · simp
  | gen i =>
    intro f g
    rw [heckeAct_T, Matrix.smul_apply, siteOp, Matrix.of_apply]
    split_ifs with h
    · by_cases h0 : c (f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩,
          f ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩)
        (g ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩,
          g ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩) = 0
      · simp [h0]
      congr 1
      rcases hcs _ _ h0 with e | e <;> simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at e
      · refine Finset.prod_congr rfl fun j _ => congrArg y ?_
        by_cases h1 : j.val = i.val
        · rw [show j = ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ from Fin.ext h1, e.1]
        by_cases h2 : j.val = i.val.succ
        · rw [show j = ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩ from Fin.ext h2, e.2]
        exact h j h1 h2
      · refine (Fintype.prod_equiv (Equiv.swap
          (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ : Fin m)
          ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩) _ _ fun j => congrArg y ?_)
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, e.2]
        · rw [h2, e.1]
        · exact h j (fun h' => h1 (Fin.ext h')) fun h' => h2 (Fin.ext h')
    · simp
  | add a b ha hb =>
    intro f g
    simp [add_smul, ha f g, hb f g]
  | mul a b ha hb =>
    intro f g
    rw [map_mul, Matrix.mul_apply, Finset.sum_smul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_smul, mul_smul, ← hb h g, smul_comm, ha f h, smul_comm]

include hcs in
/-- **The weighted traces multiply on juxtapositions.** -/
theorem isTraceFamily_wordWeightTrace :
    IsTraceFamily (s * s) (wordWeightTrace c hc hybe hquad y) := by
  refine ⟨?_, fun m u w => ?_, fun k l u w => ?_⟩
  · rw [wordWeightTrace_apply, map_one, Fintype.sum_eq_single (fun j => j.elim0)
      fun g hg => absurd (funext fun j => j.elim0) hg]
    simp
  · simp only [wordWeightTrace_apply, map_mul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    rw [mul_comm (heckeAct c hc hybe hquad m u g h), mul_smul, mul_smul,
      heckeAct_apply_smul_prod c hc hybe hquad y hcs u]
  · rw [wordWeightTrace_apply, map_mul, heckeAct_incl, heckeAct_shift, juxtOp_mul, mul_one,
      one_mul, wordWeightTrace_apply, wordWeightTrace_apply, Finset.sum_mul_sum, ← sum_words_add]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_add, juxtOp, Matrix.of_apply, smul_mul_smul_comm]
    rfl

end QuantumInvariant
