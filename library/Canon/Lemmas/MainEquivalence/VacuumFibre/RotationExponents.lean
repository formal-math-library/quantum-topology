import Canon.Lemmas.MainEquivalence.VacuumFibre.IntegralExponents
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Exponents from a rotation

Let `ζ` be a primitive root of unity of order `n`, and let an additive map `v` multiply the vectors
on which an operator `P` is an integer `m` by `ζ ^ m`. On the vectors that `v` multiplies by
`ζ ^ j`, the operator `P` has exponents that are `j` modulo `n`.

## Main results

* `SatakeTheory.MainEquivalence.hasExponents_of_rotation`: so `P / n - j / n` has integral exponents.
-/

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **A rotation gives exponents**: the vectors on which it is a power `ζ ^ j` of the root of unity
have the exponent `j / n` modulo integers. -/
theorem hasExponents_of_rotation {k D D' M N : Type*} [Field k] [CharZero k] [Ring D] [Algebra k D]
    [Ring D'] [Algebra k D'] [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D' N] {E : D}
    {P : D'} {u : M →+ N} {v : N →+ N} {n : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (hu : Function.Injective u)
    (hc : ∀ (c : k) (x : M), u (algebraMap k D c • x) = algebraMap k D' c • u x)
    (hE : ∀ x : M, P • u x = n • u (E • x))
    (hN : ∀ y : N, y ∈ AddSubgroup.closure
      {y | ∃ m : ℤ, P • y = m • y ∧ v y = algebraMap k D' (ζ ^ m) • y}) {j : ℤ}
    (hj : ∀ x : M, v (u x) = algebraMap k D' (ζ ^ j) • u x) (x : M) :
    HasExponents .univ (Module.toModuleEnd ℤ M (E + algebraMap k D (-(j / n)))) x := by
  let := Module.compHom N (algebraMap k D')
  have hn : (n : k) ≠ 0 := NeZero.ne _
  let p : Module.End k N :=
    { toFun y := P • y
      map_add' := smul_add P
      map_smul' c y := by
        change P • algebraMap k D' c • y = algebraMap k D' c • P • y
        rw [← mul_smul, ← Algebra.commutes, mul_smul] }
  have key (y : N) : ∃ f : ℤ →₀ N, (∀ m, P • f m = m • f m ∧ v (f m) = (ζ ^ m) • f m) ∧
      f.sum (fun _ => AddMonoidHom.id N) = y := by
    induction hN y using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨m, hm, hv⟩ := hy
      refine ⟨.single m y, fun i => ?_, Finsupp.sum_single_index rfl⟩
      obtain rfl | hi := eq_or_ne i m
      · rw [Finsupp.single_eq_same]
        exact ⟨hm, hv⟩
      · simp [Finsupp.single_eq_of_ne hi]
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨g, hg, rfl⟩ := hb
      refine ⟨f + g, fun m => ?_, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl⟩
      simp only [Finsupp.add_apply, smul_add, map_add, hf, hg, and_self]
    | neg a _ ha =>
      obtain ⟨f, hf, rfl⟩ := ha
      refine ⟨-f, fun m => ?_, by simp [Finsupp.sum]⟩
      simp only [Finsupp.neg_apply, smul_neg, map_neg, hf, and_self]
  obtain ⟨f, hf, hy⟩ := key (u x)
  have h₀ (m) : (ζ ^ m - ζ ^ j) • f m = 0 := by
    by_cases hm : m ∈ f.support
    · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
        (p.eigenspaces_iSupIndep.comp (Int.cast_injective (α := k))) f.support
          (fun m => (ζ ^ m - ζ ^ j) • f m) (fun m _ => ?_) ?_ m hm
      · refine Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.2 ((hf m).1.trans ?_))
        exact (Int.cast_smul_eq_zsmul k m _).symm
      · have h := hj x
        rw [← hy, Finsupp.sum, map_sum] at h
        simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← (hf _).2]
        exact sub_eq_zero.2 h
    · rw [Finsupp.notMem_support_iff.1 hm, smul_zero]
  have hd (c : k) (y : N) : algebraMap k D' c • y = c • y := rfl
  refine .of_map (f := u.toIntLinearMap) (T := .univ) (η := Module.toModuleEnd ℤ N
    (algebraMap k D' (n : k)⁻¹ * (P - algebraMap k D' j))) 0 (fun x => ?_) (by simp) hu ?_
  · change u ((E + algebraMap k D (-(j / n))) • x) + (0 : ℤ) • u x =
      (algebraMap k D' (n : k)⁻¹ * (P - algebraMap k D' j)) • u x
    rw [zero_smul, add_zero, add_smul, map_add, hc, mul_smul, sub_smul, hE, hd, hd, hd, smul_sub,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn, smul_smul, neg_smul, sub_eq_add_neg,
      div_eq_inv_mul]
  · change HasExponents _ _ (u x)
    rw [← hy]
    refine (HasExponents.submodule _ _).sum_mem fun m _ => ?_
    obtain h | h := smul_eq_zero.1 (h₀ m)
    · obtain ⟨q, hq⟩ := (hζ.zpow_eq_one_iff_dvd (m - j)).1 <| by
        rw [zpow_sub₀ (hζ.ne_zero (NeZero.ne n)), sub_eq_zero.1 h, div_self]
        exact zpow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
      change HasExponents _ _ (f m)
      refine .step (n := q) (Set.mem_univ _) ?_
      have h₁ : (algebraMap k D' (n : k)⁻¹ * (P - algebraMap k D' j)) • f m - q • f m = 0 := by
        rw [mul_smul, sub_smul, (hf m).1, hd, hd, ← Int.cast_smul_eq_zsmul k m, ← sub_smul,
          smul_smul, ← Int.cast_sub, hq, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hn,
          Int.cast_smul_eq_zsmul, sub_self]
      exact h₁ ▸ .zero
    · change HasExponents _ _ (f m)
      rw [h]
      exact .zero

end SatakeTheory.MainEquivalence
