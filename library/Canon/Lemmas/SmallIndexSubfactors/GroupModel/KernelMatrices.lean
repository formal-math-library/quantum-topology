import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.InvariantMatrices
import Canon.Lemmas.SmallIndexSubfactors.GroupModel.KernelSymmetry
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.PUnit

/-!
# The levels of the kernel tower as algebras of matrices on functions

The level `2 l` of the kernel tower is the algebra of matrices on the functions `Fin l → Fin n`
with the normalised matrix trace, and the level `2 l + 1` is that of the matrices on
`Fin (l + 1) → Fin n` that vanish unless the two functions agree at the last place. An element
commutes with the level `1` when its matrix vanishes unless they agree at the first place. So the
invariant elements are the algebras of invariant block matrices of
`SmallIndexSubfactors.invariantBlocks`.

## Main definitions

* `SmallIndexSubfactors.levelHom`: matrices on `Fin l → Fin n` in the infinite tensor power.

## Main results

* `SmallIndexSubfactors.levelHom_injective`, `SmallIndexSubfactors.mem_level_iff`
* `SmallIndexSubfactors.permAut_levelHom`
* `SmallIndexSubfactors.fixed_mem_kernelLevel_even_iff`
* `SmallIndexSubfactors.fixed_mem_kernelLevel_odd_iff`
-/

open TensorTower

namespace SmallIndexSubfactors

variable {n l : ℕ}

/-- The functions on `Fin l` are the configurations on the sites `0, …, l - 1`. -/
def funConfigEquiv (n l : ℕ) : (Fin l → Fin n) ≃ Config n (Finset.range l) where
  toFun f m := f ⟨m.1, Finset.mem_range.1 m.2⟩
  invFun p i := p ⟨i.1, Finset.mem_range.2 i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The matrices on `Fin l → Fin n` inside the infinite tensor power. -/
noncomputable def levelHom (n l : ℕ) :
    Matrix (Fin l → Fin n) (Fin l → Fin n) ℂ →⋆ₐ[ℂ] TensorTower n :=
  (of (Finset.range l)).comp
    { Matrix.reindexAlgEquiv ℂ ℂ (funConfigEquiv n l) with
      toFun := Matrix.reindexAlgEquiv ℂ ℂ (funConfigEquiv n l)
      map_one' := map_one _
      map_zero' := map_zero _
      commutes' := AlgHomClass.commutes _
      map_star' := fun _ => rfl }

/-- The entries of the local operator of a matrix. -/
theorem levelHom_eq (M : Matrix (Fin l → Fin n) (Fin l → Fin n) ℂ) :
    levelHom n l M = of (Finset.range l)
      (M.submatrix (funConfigEquiv n l).symm (funConfigEquiv n l).symm) :=
  rfl

/-- The embedding of the matrices is injective. -/
theorem levelHom_injective [NeZero n] (l : ℕ) : Function.Injective (levelHom n l) :=
  (of_injective _).comp (Matrix.reindexAlgEquiv ℂ ℂ (funConfigEquiv n l)).injective

/-- The matrices on `Fin l → Fin n` make up the level `l` of the tower of matrix algebras. -/
theorem mem_level_iff {x : TensorTower n} : x ∈ level n l ↔ ∃ M, levelHom n l M = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := mem_loc.1 h
    exact ⟨y.submatrix (funConfigEquiv n l) (funConfigEquiv n l), rfl⟩
  · rintro ⟨M, rfl⟩
    exact of_mem_loc _

/-- A permutation of `Fin n` acts by permuting the functions. -/
theorem permAut_levelHom (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin l → Fin n) (Fin l → Fin n) ℂ) :
    permAut σ (levelHom n l M) =
      levelHom n l (M.submatrix (fun f i => σ⁻¹ (f i)) fun f i => σ⁻¹ (f i)) :=
  rfl

/-- A diagonal matrix unit of one site is the diagonal matrix of the functions with that value
there. -/
theorem levelHom_diagonal (a : Fin l) (i : Fin n) :
    levelHom n l (Matrix.diagonal fun f => if f a = i then 1 else 0) = siteUnit a.1 i i := by
  rw [levelHom_eq, siteUnit,
    ← of_incl (Finset.singleton_subset_iff.2 (Finset.mem_range.2 a.2)) (Matrix.single _ _ 1)]
  congr 1
  ext p q
  rw [Matrix.submatrix_apply, incl_apply, inclFun_apply, Matrix.single_apply,
    Matrix.diagonal_apply]
  simp only [cstEquiv_eq_res_iff (Finset.mem_range.2 a.2)]
  by_cases hpq : p = q
  · subst hpq
    simp [AgreeOff, eq_comm, funConfigEquiv]
  · rw [if_neg (fun e => hpq ((funConfigEquiv n l).symm.injective e))]
    by_cases hag : AgreeOff {a.1} p q
    · rw [if_pos hag, if_neg]
      rintro ⟨h₁, h₂⟩
      refine hpq (funext fun m => ?_)
      by_cases hm : m.1 = a.1
      · rw [show m = ⟨a.1, Finset.mem_range.2 a.2⟩ from Subtype.ext hm, ← h₁, ← h₂]
      · exact hag m (Finset.notMem_singleton.2 hm)
    · rw [if_neg hag]

/-- A matrix commutes with the diagonal matrix units of a site exactly when it vanishes between
functions that differ there. -/
theorem forall_siteUnit_commute_iff [NeZero n] (a : Fin l)
    (M : Matrix (Fin l → Fin n) (Fin l → Fin n) ℂ) :
    (∀ i : Fin n, siteUnit a.1 i i * levelHom n l M = levelHom n l M * siteUnit a.1 i i) ↔
      ∀ f g, f a ≠ g a → M f g = 0 := by
  simp only [← levelHom_diagonal, ← map_mul, (levelHom_injective l).eq_iff, ← Matrix.ext_iff,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine ⟨fun h f g hfg => ?_, fun h i f g => ?_⟩
  · simpa [hfg.symm] using h (f a) f g
  · by_cases hfg : f a = g a
    · rw [hfg, mul_comm]
    · rw [h f g hfg, mul_zero, zero_mul]

/-- The level `2 l + 1` consists of the matrices that vanish between functions differing at the
last place. -/
theorem levelHom_mem_kernelLevel_odd_iff [NeZero n]
    (M : Matrix (Fin (l + 1) → Fin n) (Fin (l + 1) → Fin n) ℂ) :
    levelHom n (l + 1) M ∈ kernelLevel n (2 * l + 1) ↔
      ∀ f g, f (Fin.last l) ≠ g (Fin.last l) → M f g = 0 :=
  mem_kernelLevel_odd.trans <| (and_iff_right (mem_level_iff.2 ⟨M, rfl⟩)).trans
    (forall_siteUnit_commute_iff (Fin.last l) M)

/-- Commuting with the level `1` is commuting with the diagonal matrix units of the first
site. -/
theorem forall_commute_kernelLevel_one_iff {x : TensorTower n} :
    (∀ y ∈ kernelLevel n 1, y * x = x * y) ↔
      ∀ i : Fin n, siteUnit 0 i i * x = x * siteUnit 0 i i := by
  refine ⟨fun h i => h _ (siteUnit_diag_mem 0 i), fun h y hy => ?_⟩
  obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mul_diag (l := 0) hy
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hci : c i ∈ (⊥ : StarSubalgebra ℂ (TensorTower n)) := by
    rw [← level_zero]
    exact hc i
  obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.1 hci
  rw [← hz, mul_assoc, h, ← mul_assoc, ← mul_assoc, Algebra.commutes]

variable {G : Type*} [Group G] [MulAction G (Fin n)] [NeZero n]

/-- A matrix is fixed by a group acting on `Fin n` exactly when its entries are invariant. -/
theorem levelHom_fixed_iff (M : Matrix (Fin l → Fin n) (Fin l → Fin n) ℂ) :
    (∀ g : G, permAut (MulAction.toPermHom G (Fin n) g) (levelHom n l M) = levelHom n l M) ↔
      ∀ (g : G) f f', M (g • f) (g • f') = M f f' := by
  simp only [permAut_levelHom, (levelHom_injective l).eq_iff, ← Matrix.ext_iff]
  refine ⟨fun h g f f' => ?_, fun h g f f' => ?_⟩
  · exact (by simpa [MulAction.toPermHom_apply] using h g (g • f) (g • f') : _ = _).symm
  · rw [← h g⁻¹ f f', Matrix.submatrix_apply]
    rfl

/-- **The invariant part of an even level** is the algebra of invariant matrices on the
functions `Fin l → Fin n`. -/
theorem fixed_mem_kernelLevel_even_iff {x : TensorTower n} :
    (x ∈ kernelLevel n (2 * l) ∧ ∀ g : G, permAut (MulAction.toPermHom G (Fin n) g) x = x) ↔
      ∃ M ∈ invariantBlocks G (fun _ : Fin l → Fin n => PUnit.unit.{1}),
        levelHom n l M = x := by
  rw [kernelLevel_two_mul, mem_level_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, rfl⟩, h⟩
    exact ⟨M, ⟨(levelHom_fixed_iff M).1 h, fun _ _ h' => absurd rfl h'⟩, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨⟨M, rfl⟩, (levelHom_fixed_iff M).2 hM.1⟩

/-- **The invariant part of the commutant of the level `1` in an odd level** is the algebra of
invariant matrices on the functions `Fin (l + 1) → Fin n` that vanish unless both the first and
the last places agree. -/
theorem fixed_mem_kernelLevel_odd_iff {x : TensorTower n} :
    (x ∈ kernelLevel n (2 * l + 1) ∧ (∀ y ∈ kernelLevel n 1, y * x = x * y) ∧
        ∀ g : G, permAut (MulAction.toPermHom G (Fin n) g) x = x) ↔
      ∃ M ∈ invariantBlocks G (fun f : Fin (l + 1) → Fin n => (f 0, f (Fin.last l))),
        levelHom n (l + 1) M = x := by
  rw [forall_commute_kernelLevel_one_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, h0, h⟩
    obtain ⟨M, rfl⟩ := mem_level_iff.1 (mem_kernelLevel_odd.1 hx).1
    refine ⟨M, ⟨(levelHom_fixed_iff M).1 h, fun f f' hne => ?_⟩, rfl⟩
    rw [ne_eq, Prod.mk.injEq, not_and_or] at hne
    rcases hne with hne | hne
    · exact (forall_siteUnit_commute_iff 0 M).1 h0 f f' hne
    · exact (levelHom_mem_kernelLevel_odd_iff M).1 hx f f' hne
  · rintro ⟨M, hM, rfl⟩
    exact ⟨(levelHom_mem_kernelLevel_odd_iff M).2 fun f f' h =>
        hM.2 f f' fun e => h (Prod.ext_iff.1 e).2,
      (forall_siteUnit_commute_iff 0 M).2 fun f f' h =>
        hM.2 f f' fun e => h (Prod.ext_iff.1 e).1,
      (levelHom_fixed_iff M).2 hM.1⟩

end SmallIndexSubfactors
