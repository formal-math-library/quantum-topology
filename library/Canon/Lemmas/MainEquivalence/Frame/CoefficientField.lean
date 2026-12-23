import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Smooth.Field

/-!
# Coefficient fields and bases adapted to the maximal ideal

A local `ℚ`-algebra whose maximal ideal is nilpotent contains a copy of its residue field. Over
this field a module of finite length has a basis in which the maximal ideal acts by strictly
triangular matrices.

## Main results

* `IsLocalRing.exists_coefficientField`
* `IsLocalRing.exists_triangularBasis`
-/

open Module

namespace IsLocalRing

/-- A local `ℚ`-algebra with nilpotent maximal ideal contains a copy of its residue field. -/
theorem exists_coefficientField (T : Type*) [CommRing T] [IsLocalRing T] [Algebra ℚ T]
    (hm : IsNilpotent (maximalIdeal T)) :
    ∃ ι : ResidueField T →+* T, ∀ x, residue T (ι x) = x := by
  obtain ⟨s, x, hs⟩ := exists_isTranscendenceBasis' ℚ (ResidueField T)
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth ℚ (ResidueField T) :=
    .of_algebraicIndependent_of_isSeparable hs.1
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift (maximalIdeal T) hm
    (AlgHom.id ℚ (ResidueField T))
  exact ⟨f, fun x => DFunLike.congr_fun hf x⟩

/-- A finite dimensional module over an algebra that is a field plus a nilpotent ideal has a basis
in which the ideal acts by strictly triangular matrices. -/
theorem exists_triangularBasis {K T : Type*} [Field K] [CommRing T] [Algebra K T] {m : Ideal T}
    (hm : IsNilpotent m) (hK : ∀ t : T, ∃ c : K, t - algebraMap K T c ∈ m) (n : ℕ) :
    ∀ (N : Type*) [AddCommGroup N] [Module K N] [Module T N] [IsScalarTower K T N]
      [Module.Finite K N], finrank K N = n →
      ∃ b : Basis (Fin n) K N, ∀ t ∈ m, ∀ i j, j ≤ i → b.repr (t • b i) j = 0 := by
  induction n with
  | zero =>
    intro N _ _ _ _ _ hN
    exact ⟨finBasisOfFinrankEq K N hN, fun _ _ i => i.elim0⟩
  | succ n ih =>
    intro N _ _ _ _ _ hN
    have : Nontrivial N := (finrank_pos_iff (R := K)).1 (by omega)
    have hP : m • (⊤ : Submodule T N) ≠ ⊤ := fun h => by
      obtain ⟨k, hk⟩ := hm
      have h' : m ^ k • (⊤ : Submodule T N) = ⊤ := by
        clear hk
        induction k with
        | zero => rw [pow_zero, one_smul]
        | succ l ih => rw [pow_succ, mul_smul, h, ih]
      rw [hk, zero_smul] at h'
      exact bot_ne_top h'
    obtain ⟨f, hf, hPf⟩ := Submodule.exists_le_ker_of_lt_top
      ((m • (⊤ : Submodule T N)).restrictScalars K)
      (lt_top_iff_ne_top.2 fun h => hP (Submodule.restrictScalars_injective K T N h))
    have hmf : ∀ t ∈ m, ∀ x, f (t • x) = 0 := fun t ht x =>
      LinearMap.mem_ker.1 (hPf ((Submodule.restrictScalars_mem K _ _).2
        (Submodule.smul_mem_smul ht Submodule.mem_top)))
    have hker : ∀ (t : T) (x : N), f x = 0 → f (t • x) = 0 := fun t x hx => by
      obtain ⟨c, hc⟩ := hK t
      have h := hmf _ hc x
      rwa [sub_smul, map_sub, algebraMap_smul, map_smul f, hx, smul_zero, sub_zero] at h
    let H : Submodule T N :=
      { carrier := {x | f x = 0}
        add_mem' := fun {x y} hx hy => by
          show f (x + y) = 0
          rw [map_add, show f x = 0 from hx, show f y = 0 from hy, add_zero]
        zero_mem' := map_zero f
        smul_mem' := fun t x hx => hker t x hx }
    have : Module.Finite K H := FiniteDimensional.of_injective (H.subtype.restrictScalars K)
      H.injective_subtype
    obtain ⟨b', hb'⟩ := ih H (by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      rw [hN] at this
      exact Nat.succ.inj this)
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hf
    let b : Basis (Fin (n + 1)) K N := Basis.mkFinCons (N := H.restrictScalars K) y
      (b'.map ((Submodule.restrictScalarsEquiv K T N H).symm.restrictScalars K))
      (fun c x hx h => by
        have := congrArg f h
        rw [map_add, map_smul, LinearMap.mem_ker.1 hx, map_zero, add_zero] at this
        exact (smul_eq_zero.1 this).resolve_right hy)
      fun z => ⟨-(f z / f y), by
        show f (z + -(f z / f y) • y) = 0
        rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hy, add_neg_cancel]⟩
    have hb0 : b 0 = y := by simp [b]
    have hbs : ∀ j : Fin n, b j.succ = b' j := fun j => by simp [b]
    have key : ∀ x : H, ⇑(b.repr x) = Fin.cons 0 (b'.repr x) := fun x => by
      have h : (x : N) = ∑ i, (Fin.cons 0 (b'.repr x) : Fin (n + 1) → K) i • b i := by
        rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
        conv_lhs => rw [← b'.sum_repr x]
        rw [AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun j _ => by rw [hbs, Fin.cons_succ]; rfl
      rw [h, b.repr_sum_self]
    refine ⟨b, fun t ht i j hij => ?_⟩
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · have := key ⟨t • b 0, hmf t ht _⟩
      rw [this, Fin.le_zero_iff.1 hij]
      rfl
    · rw [hbs]
      have := key (t • b' i)
      rw [Submodule.coe_smul] at this
      rw [this]
      obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
      · rfl
      · exact hb' t ht i j (Fin.succ_le_succ_iff.1 hij)

/-- A module of finite length is finite dimensional over a field covering the residue field. -/
theorem finite_of_isFiniteLength {K T : Type*} [Field K] [CommRing T] [IsLocalRing T] [Algebra K T]
    (hK : ∀ t : T, ∃ c : K, t - algebraMap K T c ∈ maximalIdeal T) {N : Type*} [AddCommGroup N]
    [Module T N] (h : IsFiniteLength T N) :
    ∀ [Module K N] [IsScalarTower K T N], Module.Finite K N := by
  induction h with
  | of_subsingleton => intros; infer_instance
  | @of_simple_quotient M _ _ N _ _ ih =>
    intro _ _
    have : Module.Finite K (N.restrictScalars K) := ih
    have h₁ : Module.Finite K (M ⧸ N) := by
      have := IsSimpleModule.nontrivial T (M ⧸ N)
      obtain ⟨x, hx⟩ := exists_ne (0 : M ⧸ N)
      have hmax := eq_maximalIdeal (IsSimpleModule.ker_toSpanSingleton_isMaximal T hx)
      refine Module.Finite.of_surjective (LinearMap.toSpanSingleton K (M ⧸ N) x) fun y => ?_
      obtain ⟨t, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective T hx y
      obtain ⟨c, hc⟩ := hK t
      rw [← hmax, LinearMap.mem_ker, map_sub, sub_eq_zero] at hc
      exact ⟨c, by
        rw [hc, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, algebraMap_smul]⟩
    have : Module.Finite K (M ⧸ N.restrictScalars K) :=
      Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K N).symm
    exact Module.Finite.of_submodule_quotient (N.restrictScalars K)

end IsLocalRing
