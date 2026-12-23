import Canon.Lemmas.Subfactor.TensorPower
import Mathlib.Algebra.Central.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Tensor powers of an algebra over itself

For the subalgebra `⊤` of `M` every tensor power `M ⊗_M ⋯ ⊗_M M` is `M` again, through the
multiplication map. When `M` is a simple ring with centre `ℂ`, the bimodule `M` is irreducible
and its only endomorphisms are the scalars.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

/-- The ordered product of `k + 1` elements of a monoid does not change when an element moves
from the right of one factor to the left of the next one. -/
theorem prod_ofFn_update_mul {A : Type u} [Monoid A] :
    ∀ (k : ℕ) (m : Fin (k + 1) → A) (i : Fin k) (n : A),
      (List.ofFn (Function.update m i.castSucc (m i.castSucc * n))).prod =
        (List.ofFn (Function.update m i.succ (n * m i.succ))).prod
  | 0, _, i, _ => i.elim0
  | k + 1, m, i, n => by
    obtain ⟨a, p, rfl⟩ : ∃ a p, m = Fin.cons a p :=
      ⟨m 0, Fin.tail m, (Fin.cons_self_tail m).symm⟩
    induction i using Fin.cases with
    | zero =>
      obtain ⟨b, q, rfl⟩ : ∃ b q, p = Fin.cons b q :=
        ⟨p 0, Fin.tail p, (Fin.cons_self_tail p).symm⟩
      rw [Fin.castSucc_zero, Fin.update_cons_zero, ← Fin.cons_update, Fin.update_cons_zero]
      simp [mul_assoc]
    | succ i =>
      have h := prod_ofFn_update_mul k p i n
      rw [← Fin.succ_castSucc, ← Fin.cons_update, ← Fin.cons_update]
      simp only [Fin.cons_succ, List.ofFn_cons, List.prod_cons]
      rw [h]

/-- The ordered product of `x, 1, …, 1` is `x`. -/
theorem prod_ofFn_mulSingle_zero {A : Type u} [Monoid A] (k : ℕ) (x : A) :
    (List.ofFn (Pi.mulSingle (0 : Fin (k + 1)) x : Fin (k + 1) → A)).prod = x := by
  have h : (Pi.mulSingle (0 : Fin (k + 1)) x : Fin (k + 1) → A) = Fin.cons x (fun _ => 1) := by
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp
  rw [h, List.ofFn_cons, List.prod_cons, List.ofFn_const, List.prod_replicate, one_pow, mul_one]

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

/-- Over `⊤`, an element placed in any factor next to `y ⊗ 1 ⊗ ⋯ ⊗ 1` can be multiplied into
the first factor. -/
theorem mk_single_zero_mul_single (k : ℕ) (y n : M) (j : Fin (k + 1)) :
    TensorPowerSucc.mk (⊤ : Subalgebra ℂ M) k (FreePower.single k 0 y * FreePower.single k j n) =
      TensorPowerSucc.mk ⊤ k (FreePower.single k 0 (y * n)) := by
  induction j using Fin.induction with
  | zero => rw [map_mul (FreePower.single k 0) y n]
  | succ i ih =>
    rw [FreePower.single_mul_single_comm k (Fin.succ_ne_zero i).symm,
      ← mk_mul_single ⊤ k (FreePower.single k 0 y) i ⟨n, Algebra.mem_top⟩]
    exact ih

/-- Over `⊤`, the enveloping algebra acts on the image of `incl` by multiplication on both
sides. -/
theorem tmul_smul_incl_top (k : ℕ) (a b x : M) :
    (a ⊗ₜ[ℂ] op b) • incl (⊤ : Subalgebra ℂ M) k x = incl ⊤ k (a * x * b) := by
  rw [incl_apply, incl_apply, ← map_smul, FreePower.tmul_smul, ← mul_assoc,
    ← map_mul (FreePower.single k 0) a x, mk_single_zero_mul_single]

/-- Over `⊤`, the class of a pure tensor whose factors of index above `j` are `1` lies in the
image of `incl`. -/
theorem exists_incl_eq_mk_tprod (k : ℕ) : ∀ (j : ℕ) (m : Fin (k + 1) → M),
    (∀ i : Fin (k + 1), j < i.val → m i = 1) →
      ∃ y : M, incl (⊤ : Subalgebra ℂ M) k y = TensorPowerSucc.mk ⊤ k (FreePower.tprod k m)
  | 0, m, hm => by
    refine ⟨m 0, ?_⟩
    rw [incl_apply, FreePower.single_apply]
    congr 2
    funext i
    by_cases h : i = 0
    · subst h
      simp
    · rw [Pi.mulSingle_eq_of_ne h, hm i (Nat.pos_of_ne_zero fun e => h (Fin.ext e))]
  | j + 1, m, hm => by
    by_cases hjk : j < k
    · have h1 : FreePower.tprod k m =
          FreePower.single k (Fin.succ ⟨j, hjk⟩) (m (Fin.succ ⟨j, hjk⟩)) *
            FreePower.tprod k (Function.update m (Fin.succ ⟨j, hjk⟩) 1) := by
        rw [← FreePower.tprod_update_mul_left]
        simp
      have h2 := mk_mul_single (⊤ : Subalgebra ℂ M) k
        (FreePower.tprod k (Function.update m (Fin.succ ⟨j, hjk⟩) 1)) ⟨j, hjk⟩
        ⟨m (Fin.succ ⟨j, hjk⟩), Algebra.mem_top⟩
      rw [h1, ← h2, ← FreePower.tprod_update_mul]
      refine exists_incl_eq_mk_tprod k j _ fun i hi => ?_
      have hne : i ≠ Fin.castSucc ⟨j, hjk⟩ := fun e => by
        rw [e] at hi
        exact lt_irrefl _ hi
      rw [Function.update_of_ne hne]
      by_cases hs : i = Fin.succ ⟨j, hjk⟩
      · rw [hs, Function.update_self]
      · rw [Function.update_of_ne hs]
        refine hm i (lt_of_le_of_ne hi fun e => hs (Fin.ext ?_))
        simp [← e]
    · exact exists_incl_eq_mk_tprod k j m fun i hi =>
        absurd (lt_of_lt_of_le hi (Nat.lt_succ_iff.1 i.isLt)) hjk

/-- Over `⊤`, every element of the tensor power is of the form `x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem incl_top_surjective (k : ℕ) :
    Function.Surjective (incl (⊤ : Subalgebra ℂ M) k) := by
  intro x
  induction x using TensorPowerSucc.induction_on with
  | tprod m => exact exists_incl_eq_mk_tprod k k m fun i hi => absurd i.isLt (by omega)
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- The multiplication map `m 0 ⊗ ⋯ ⊗ m k ↦ m 0 * ⋯ * m k` on the tensor power over `⊤`. -/
noncomputable def mulMap (k : ℕ) : TensorPowerSucc (⊤ : Subalgebra ℂ M) k →ₗ[ℂ] M :=
  lift ⊤ k (MultilinearMap.mkPiAlgebraFin ℂ (k + 1) M) (fun m i n => by
    rw [MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply]
    exact prod_ofFn_update_mul k m i n)

/-- The multiplication map on the class of a pure tensor. -/
theorem mulMap_mk_tprod (k : ℕ) (m : Fin (k + 1) → M) :
    mulMap k (TensorPowerSucc.mk ⊤ k (FreePower.tprod k m)) = (List.ofFn m).prod :=
  (lift_mk_tprod ⊤ k _ _ m).trans (MultilinearMap.mkPiAlgebraFin_apply _)

/-- The multiplication map sends `x ⊗ 1 ⊗ ⋯ ⊗ 1` to `x`. -/
theorem mulMap_incl (k : ℕ) (x : M) : mulMap k (incl (⊤ : Subalgebra ℂ M) k x) = x := by
  rw [incl_apply, FreePower.single_apply, mulMap_mk_tprod, prod_ofFn_mulSingle_zero]

/-- Over `⊤`, the tensor power is `M`: the class of `m 0 ⊗ ⋯ ⊗ m k` goes to the product
`m 0 * ⋯ * m k`. -/
noncomputable def topEquiv (k : ℕ) : TensorPowerSucc (⊤ : Subalgebra ℂ M) k ≃ₗ[ℂ] M :=
  LinearEquiv.ofLinearMap (mulMap k) (incl ⊤ k)
    (by
      ext x
      exact mulMap_incl k x)
    (by
      ext x
      obtain ⟨y, rfl⟩ := incl_top_surjective k x
      exact congrArg (incl ⊤ k) (mulMap_incl k y))

/-- `topEquiv` on the class of a pure tensor. -/
theorem topEquiv_mk_tprod (k : ℕ) (m : Fin (k + 1) → M) :
    topEquiv k (TensorPowerSucc.mk ⊤ k (FreePower.tprod k m)) = (List.ofFn m).prod :=
  mulMap_mk_tprod k m

/-- The inverse of `topEquiv` is `incl`. -/
theorem topEquiv_symm_apply (k : ℕ) (x : M) :
    (topEquiv k).symm x = incl (⊤ : Subalgebra ℂ M) k x :=
  rfl

/-- `topEquiv` on `x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem topEquiv_incl (k : ℕ) (x : M) : topEquiv k (incl (⊤ : Subalgebra ℂ M) k x) = x := by
  rw [← topEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- Under `topEquiv` the enveloping algebra acts by multiplication on both sides. -/
theorem topEquiv_tmul_smul (k : ℕ) (a b : M) (x : TensorPowerSucc (⊤ : Subalgebra ℂ M) k) :
    topEquiv k ((a ⊗ₜ[ℂ] op b) • x) = a * topEquiv k x * b := by
  obtain ⟨y, rfl⟩ := incl_top_surjective k x
  rw [tmul_smul_incl_top, topEquiv_incl, topEquiv_incl]

/-- Over `⊤`, two tensor powers are isomorphic as `M`-`M` bimodules. -/
noncomputable def topLinearEquiv (k l : ℕ) :
    TensorPowerSucc (⊤ : Subalgebra ℂ M) k ≃ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc (⊤ : Subalgebra ℂ M) l :=
  LinearEquiv.ofLinearMap
    (ofTmulSMul ⊤ ((topEquiv k).trans (topEquiv l).symm).toLinearMap (fun a b x => by
      simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
      rw [topEquiv_tmul_smul, topEquiv_symm_apply, topEquiv_symm_apply, tmul_smul_incl_top]))
    (ofTmulSMul ⊤ ((topEquiv l).trans (topEquiv k).symm).toLinearMap (fun a b x => by
      simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
      rw [topEquiv_tmul_smul, topEquiv_symm_apply, topEquiv_symm_apply, tmul_smul_incl_top]))
    (by
      ext x
      simp [ofTmulSMul_apply])
    (by
      ext x
      simp [ofTmulSMul_apply])

/-- `topLinearEquiv` sends `x ⊗ 1 ⊗ ⋯ ⊗ 1` to `x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem topLinearEquiv_incl (k l : ℕ) (x : M) :
    topLinearEquiv k l (incl (⊤ : Subalgebra ℂ M) k x) = incl ⊤ l x := by
  change (topEquiv l).symm (topEquiv k (incl ⊤ k x)) = incl ⊤ l x
  rw [topEquiv_incl, topEquiv_symm_apply]

/-- Over `⊤`, a tensor power of a nontrivial algebra is not zero. -/
theorem nontrivial_top [Nontrivial M] (k : ℕ) :
    Nontrivial (TensorPowerSucc (⊤ : Subalgebra ℂ M) k) :=
  (topEquiv k).toEquiv.nontrivial

/-- Over `⊤`, the class of `1 ⊗ ⋯ ⊗ 1` is not zero. -/
theorem mk_one_ne_zero_top [Nontrivial M] (k : ℕ) :
    TensorPowerSucc.mk (⊤ : Subalgebra ℂ M) k 1 ≠ 0 := by
  intro h
  have h1 := topEquiv_incl k (1 : M)
  rw [incl_one, h, map_zero] at h1
  exact zero_ne_one h1

/-- For a simple ring `M`, a nonzero sub-bimodule of a tensor power of `M` over `⊤` is the whole
tensor power. -/
theorem eq_top_of_ne_bot [IsSimpleRing M] (k : ℕ)
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) k)) (hS : S ≠ ⊥) : S = ⊤ := by
  let I : TwoSidedIdeal M := TwoSidedIdeal.mk' {x | incl ⊤ k x ∈ S}
    (by simp)
    (fun {x y} hx hy => by
      change incl ⊤ k (x + y) ∈ S
      rw [map_add]
      exact S.add_mem hx hy)
    (fun {x} hx => by
      change incl ⊤ k (-x) ∈ S
      rw [map_neg]
      exact S.neg_mem hx)
    (fun {x y} hy => by
      have h := tmul_smul_mem ⊤ ⊤ ⊤ S (Algebra.mem_top (x := x)) (Algebra.mem_top (x := (1 : M)))
        hy
      rwa [tmul_smul_incl_top, mul_one] at h)
    (fun {x y} hx => by
      have h := tmul_smul_mem ⊤ ⊤ ⊤ S (Algebra.mem_top (x := (1 : M))) (Algebra.mem_top (x := y))
        hx
      rwa [tmul_smul_incl_top, one_mul] at h)
  have hI : ∀ y : M, y ∈ I ↔ incl ⊤ k y ∈ S := fun y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  rcases eq_bot_or_eq_top I with h | h
  · refine absurd ?_ hS
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := incl_top_surjective k x
    have hy : y ∈ I := (hI y).2 hx
    rw [h, TwoSidedIdeal.mem_bot] at hy
    rw [hy, map_zero]
  · rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨y, rfl⟩ := incl_top_surjective k x
    have hy : y ∈ I := by
      rw [h]
      trivial
    exact (hI y).1 hy

/-- For a simple ring `M`, every tensor power of `M` over `⊤` is an irreducible bimodule. -/
theorem isSimpleModule_top [IsSimpleRing M] (k : ℕ) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) k) :=
  have := nontrivial_top (M := M) k
  { eq_bot_or_eq_top := fun S => or_iff_not_imp_left.2 (eq_top_of_ne_bot k S) }

/-- For a simple ring `M`, a sub-bimodule of a tensor power of `M` over `⊤` is irreducible
exactly when it is the whole tensor power. -/
theorem isSimpleModule_iff_eq_top [IsSimpleRing M] (k : ℕ)
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) k)) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S ↔ S = ⊤ := by
  constructor
  · intro h
    exact eq_top_of_ne_bot k S ((Submodule.nontrivial_iff_ne_bot).1 (IsSimpleModule.nontrivial
      (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S))
  · rintro rfl
    have := isSimpleModule_top (M := M) k
    exact IsSimpleModule.congr Submodule.topEquiv

/-- For a simple ring `M`, the sub-bimodule of `M` generated by `1` is everything. -/
theorem span_mk_one_eq_top [IsSimpleRing M] :
    Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      {TensorPowerSucc.mk (⊤ : Subalgebra ℂ M) 0 1} = ⊤ := by
  refine eq_top_of_ne_bot 0 _ fun h => mk_one_ne_zero_top (M := M) 0 ?_
  have h1 : TensorPowerSucc.mk (⊤ : Subalgebra ℂ M) 0 1 ∈
      Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊤ : Subalgebra ℂ M) 0 1} :=
    Submodule.subset_span rfl
  rw [h] at h1
  exact (Submodule.mem_bot _).1 h1

/-- Over `⊤`, two tensor powers are isomorphic as bimodules over the subalgebra `⊤`. -/
noncomputable def topSubLinearEquiv (k l : ℕ) :
    TensorPowerSucc (⊤ : Subalgebra ℂ M) k
      ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      TensorPowerSucc (⊤ : Subalgebra ℂ M) l :=
  LinearEquiv.ofLinearMap (restrictEnv ⊤ ⊤ ⊤ (topLinearEquiv k l).toLinearMap)
    (restrictEnv ⊤ ⊤ ⊤ (topLinearEquiv l k).toLinearMap)
    (by
      ext x
      obtain ⟨y, rfl⟩ := incl_top_surjective l x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, restrictEnv_apply,
        LinearEquiv.coe_coe]
      rw [topLinearEquiv_incl, topLinearEquiv_incl])
    (by
      ext x
      obtain ⟨y, rfl⟩ := incl_top_surjective k x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, restrictEnv_apply,
        LinearEquiv.coe_coe]
      rw [topLinearEquiv_incl, topLinearEquiv_incl])

/-- `topSubLinearEquiv` sends `x ⊗ 1 ⊗ ⋯ ⊗ 1` to `x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem topSubLinearEquiv_incl (k l : ℕ) (x : M) :
    topSubLinearEquiv (M := M) k l (incl ⊤ k x) = incl ⊤ l x :=
  topLinearEquiv_incl k l x

/-- Over `⊤`, two sub-bimodules that are whole tensor powers are isomorphic. -/
theorem nonempty_linearEquiv_of_eq_top {k l : ℕ}
    {S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) k)}
    {T : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) l)} (hS : S = ⊤) (hT : T = ⊤) :
    Nonempty (↥S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥T) := by
  subst hS hT
  exact ⟨Submodule.topEquiv.trans ((topSubLinearEquiv k l).trans Submodule.topEquiv.symm)⟩

/-- The canonical map of bimodules between two whole tensor powers over `⊤`, seen as
sub-bimodules. -/
noncomputable def topHom (k l : ℕ) :
    ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc (⊤ : Subalgebra ℂ M) k))
      →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc (⊤ : Subalgebra ℂ M) l)) :=
  (Submodule.topEquiv.trans ((topSubLinearEquiv (M := M) k l).trans
    Submodule.topEquiv.symm)).toLinearMap

/-- The canonical map sends `x ⊗ 1 ⊗ ⋯ ⊗ 1` to `x ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
theorem topHom_incl (k l : ℕ) (a : M)
    (h : incl ⊤ k a ∈ (⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) k))) :
    Subtype.val (topHom (M := M) k l ⟨incl ⊤ k a, h⟩) = incl ⊤ l a :=
  topSubLinearEquiv_incl k l a

/-- A map of bimodules between whole tensor powers over `⊤` is determined by the image `z` of
`1`, which commutes with every element of `M`. -/
theorem topEquiv_apply_incl (k l : ℕ)
    (φ : ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc (⊤ : Subalgebra ℂ M) k))
      →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc (⊤ : Subalgebra ℂ M) l))) (a : M) :
    topEquiv l (Subtype.val (φ ⟨incl ⊤ k a, Submodule.mem_top⟩)) =
        a * topEquiv l (Subtype.val (φ ⟨incl ⊤ k 1, Submodule.mem_top⟩)) ∧
      topEquiv l (Subtype.val (φ ⟨incl ⊤ k a, Submodule.mem_top⟩)) =
        topEquiv l (Subtype.val (φ ⟨incl ⊤ k 1, Submodule.mem_top⟩)) * a := by
  constructor
  · have h1 : (⟨incl ⊤ k a, Submodule.mem_top⟩ :
        (⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          (TensorPowerSucc (⊤ : Subalgebra ℂ M) k))) =
        (((⟨a, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ]
          op (⟨1, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M))) :
            ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) •
          ⟨incl ⊤ k 1, Submodule.mem_top⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, subalgebra_tmul_smul, tmul_smul_incl_top, mul_one, mul_one]
    rw [h1, map_smul, Submodule.coe_smul, subalgebra_tmul_smul, topEquiv_tmul_smul, mul_one]
  · have h1 : (⟨incl ⊤ k a, Submodule.mem_top⟩ :
        (⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          (TensorPowerSucc (⊤ : Subalgebra ℂ M) k))) =
        (((⟨1, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ]
          op (⟨a, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M))) :
            ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) •
          ⟨incl ⊤ k 1, Submodule.mem_top⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, subalgebra_tmul_smul, tmul_smul_incl_top, mul_one, one_mul]
    rw [h1, map_smul, Submodule.coe_smul, subalgebra_tmul_smul, topEquiv_tmul_smul, one_mul]

/-- For an algebra `M` with centre `ℂ`, every map of bimodules between whole tensor powers over
`⊤` is a scalar multiple of the canonical one. -/
theorem exists_smul_topHom_eq [Algebra.IsCentral ℂ M] (k l : ℕ)
    (φ : ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc (⊤ : Subalgebra ℂ M) k))
      →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc (⊤ : Subalgebra ℂ M) l))) :
    ∃ c : ℂ, c • topHom (M := M) k l = φ := by
  have hz : topEquiv l (Subtype.val (φ ⟨incl ⊤ k 1, Submodule.mem_top⟩)) ∈
      Subalgebra.center ℂ M := by
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← (topEquiv_apply_incl k l φ a).1, ← (topEquiv_apply_incl k l φ a).2]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hz)
  refine ⟨c, LinearMap.ext fun x => Subtype.ext ?_⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨a, rfl⟩ := incl_top_surjective k x
  apply (topEquiv l).injective
  rw [(topEquiv_apply_incl k l φ a).1, ← hc, LinearMap.smul_apply,
    Submodule.coe_smul_of_tower, map_smul, topHom_incl, topEquiv_incl,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- The scalar multiples of the canonical map between whole tensor powers of a nontrivial
algebra are pairwise different. -/
theorem smul_topHom_injective [Nontrivial M] (k l : ℕ) :
    Function.Injective fun c : ℂ => c • topHom (M := M) k l := by
  intro c c' h
  have h1 := congrArg (fun f => topEquiv l (Subtype.val (f ⟨incl ⊤ k 1, Submodule.mem_top⟩))) h
  simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, map_smul] at h1
  rw [topHom_incl, topEquiv_incl] at h1
  apply (algebraMap ℂ M).injective
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact h1

/-- For a simple ring `M` with centre `ℂ`, the maps of bimodules between two tensor powers of
`M` over `⊤` form a space of dimension one. -/
theorem finrank_linearMap_of_eq_top [IsSimpleRing M] [Algebra.IsCentral ℂ M] {k l : ℕ}
    {S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) k)}
    {T : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc (⊤ : Subalgebra ℂ M) l)} (hS : S = ⊤) (hT : T = ⊤) :
    Module.finrank ℂ
      (↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥T) = 1 := by
  subst hS hT
  exact ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ (topHom (M := M) k l))
    ⟨smul_topHom_injective k l, exists_smul_topHom_eq k l⟩).finrank_eq).symm.trans
    (CommSemiring.finrank_self ℂ)

end TensorPowerSucc

end Subfactor
