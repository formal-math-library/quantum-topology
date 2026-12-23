/-
The dimension of the cyclic invariants of a prime tensor power in a symmetric fusion category.
-/
import Canon.Lemmas.TensorCat.Symmetric.AverageTrace
import Canon.Lemmas.TensorCat.Symmetric.CycleTrace
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.TensorCat.RibbonDimSum

/-!
# The dimension of the cyclic invariants of a prime tensor power

In a symmetric fusion category over an algebraically closed field of characteristic zero, with
the trivial twist, let `X` be an object of dimension `d` and `p` a prime.  The symmetric group
of degree `p` acts on `X ^ ⊗p`; the identity has trace `d ^ p`
(`TensorCat.IsTwist.ribbonScalarDim_tensorPow`), and each of the other `p - 1` powers of the
cyclic permutation of the factors is a cycle of length `p`, of trace `d`
(`TensorCat.endScalar_ribbonTrace_perm_cycle`).  The sum of these traces is `p` times the
dimension of an object (`TensorCat.IsPremodular.exists_sum_ribbonTrace_pow_eq`), which gives
`TensorCat.exists_ribbonScalarDim_pow_add_eq`: `d ^ p + (p - 1) d = p · d(W)` for an object `W`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- For a twist, the scalar dimension of a tensor power is the power of the scalar dimension,
when the endomorphisms of the unit object are the scalars. -/
theorem IsTwist.ribbonScalarDim_tensorPow (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) (X : C) (n : ℕ) :
    ribbonScalarDim k θ (BraidRep.tensorPow X n) = ribbonScalarDim k θ X ^ n := by
  induction n with
  | zero => rw [BraidRep.tensorPow_zero, hθ.ribbonScalarDim_unit k h1, pow_zero]
  | succ n ih =>
    rw [BraidRep.tensorPow_succ, hθ.ribbonScalarDim_tensor k hU, ih, pow_succ']

/-- In a symmetric fusion category with the trivial twist, for every object `X` of dimension `d`
and every prime `p`, the number `d ^ p + (p - 1) d` is `p` times the dimension of an object: the
object of the invariants of the cyclic permutation of `X ^ ⊗p`. -/
theorem exists_ribbonScalarDim_pow_add_eq (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] [IsFusion k C] (X : C) (p : ℕ) (hp : p.Prime) :
    ∃ W : C, ribbonScalarDim k (Iso.refl (𝟭 C)) X ^ p +
        ((p : k) - 1) * ribbonScalarDim k (Iso.refl (𝟭 C)) X =
      (p : k) * ribbonScalarDim k (Iso.refl (𝟭 C)) W := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hpre : IsPremodular k (Iso.refl (𝟭 C)) := isPremodular_refl_of_symmetric k inferInstance
  have hs1 := IsFusion.simple_unit k C
  obtain ⟨φ, hφ⟩ := BraidRep.exists_rep_eq_comp_toPerm X (m + 2)
  have hord : orderOf (finRotate (m + 2)) = m + 2 := by
    rw [isCycle_finRotate.orderOf, support_finRotate, Finset.card_univ, Fintype.card_fin]
  have hg : φ (finRotate (m + 2)) ^ (m + 2) = 1 := by
    have h := pow_orderOf_eq_one (finRotate (m + 2))
    rw [hord] at h
    rw [← map_pow, h, map_one]
  obtain ⟨W, hW⟩ := hpre.exists_sum_ribbonTrace_pow_eq k (φ (finRotate (m + 2)))
    (Nat.succ_pos (m + 1)) hg
  refine ⟨W, ?_⟩
  have hpow : ∀ t ∈ Finset.range (m + 1),
      endScalar k (ribbonTrace (Iso.refl (𝟭 C)) (φ (finRotate (m + 2)) ^ (t + 1)).hom) =
        ribbonScalarDim k (Iso.refl (𝟭 C)) X := fun t ht => by
    have hco : (t + 1).Coprime (orderOf (finRotate (m + 2))) := by
      rw [hord]
      exact (Nat.coprime_of_lt_prime (Nat.succ_ne_zero t)
        (Nat.succ_lt_succ (Finset.mem_range.1 ht)) hp).symm
    rw [← map_pow]
    refine endScalar_ribbonTrace_perm_cycle k X (m + 1) φ hφ _
      (isCycle_finRotate.pow_iff.2 hco) ?_
    rw [Equiv.Perm.support_pow_coprime hco, support_finRotate, Finset.card_univ,
      Fintype.card_fin]
  have h0 : endScalar k
      (ribbonTrace (Iso.refl (𝟭 C)) (1 : Aut (BraidRep.tensorPow X (m + 2))).hom) =
        ribbonScalarDim k (Iso.refl (𝟭 C)) X ^ (m + 2) :=
    hpre.2.1.ribbonScalarDim_tensorPow k (IsTensor.unit_end (k := k) (C := C))
      (id_nonzero (𝟙_ C)) X (m + 2)
  rw [← hW, Finset.sum_range_succ', Finset.sum_congr rfl hpow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, pow_zero, h0]
  push_cast
  ring

end TensorCat
