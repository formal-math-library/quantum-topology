/-
The positive roots of a root datum and of its Cartan datum.
-/
import Canon.Lemmas.RootSystem.RootSum
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# The positive roots of a root datum and of its Cartan datum

A base of a reduced root datum, numbered by a finite type, has a Cartan datum: its matrix consists
of the pairings of the simple roots with the simple coroots, and the canonical form of the root
datum gives the symmetrizers.  The roots of the Cartan datum are the coefficients of the roots of
the root datum on the simple roots, and the positive roots those of the positive roots.

All this holds for a finite reduced crystallographic root pairing over any domain of characteristic
zero: for the root data of reductive groups, over the integers, and for the roots of a Lie algebra,
over its field.

## Main results

* `SharedLemmasB.PositiveRoots.exists_cartanDatum`: the Cartan datum of a base, of finite type.
* `SharedLemmasB.PositiveRoots.image_roots`: its roots are those of the root datum.
* `SharedLemmasB.PositiveRoots.image_positiveRoots`: so are the positive roots.
-/

open QuantumGroup

namespace SharedLemmasB.PositiveRoots

variable {ι S X Y I : Type*} [CommRing S] [AddCommGroup X] [Module S X] [AddCommGroup Y]
  [Module S Y] [Fintype I] {R : RootPairing ι S X Y} {b : R.Base}

section Base

variable [CharZero S] (e : I ≃ b.support)

/-- Every root is a combination of the simple roots, with nonnegative coefficients exactly when it
is positive. -/
theorem exists_linearCombination_eq_root (i : ι) :
    ∃ β : I → ℤ, Fintype.linearCombination ℤ (fun j => R.root (e j)) β = R.root i ∧
      (b.IsPos i ↔ 0 ≤ β) := by
  obtain ⟨f, -, hsign, hf⟩ := b.exists_root_eq_sum_int i
  refine ⟨fun j => f (e j), ?_, fun hi j => ?_, fun h0 => ?_⟩
  · rw [Fintype.linearCombination_apply, hf, ← Finset.sum_coe_sort b.support]
    exact e.sum_comp fun j : b.support => f j • R.root j
  · rcases hsign with h | h
    · exact h.le _
    · exfalso
      have h1 : b.height i ≤ 0 := by
        rw [b.height_eq_sum hf]
        exact Finset.sum_nonpos fun j _ => h.le j
      rw [RootPairing.Base.isPos_iff] at hi
      omega
  · rw [RootPairing.Base.isPos_iff', b.height_eq_sum hf, ← Finset.sum_coe_sort]
    exact Finset.sum_nonneg fun j _ => by simpa using h0 (e.symm j)

/-- The simple roots are linearly independent. -/
theorem linearCombination_injective :
    Function.Injective (Fintype.linearCombination ℤ fun j => R.root (e j)) :=
  ((b.linearIndepOn_root.restrict_scalars' ℤ).comp e
    e.injective).fintypeLinearCombination_injective

end Base

section Dictionary

variable {e : I ≃ b.support} {C : CartanDatum I}
  (hC : ∀ i j, R.pairing (e j) (e i) = (C.cartan i j : S))
include hC

/-- The pairing with a simple coroot. -/
theorem coroot'_linearCombination (β : I → ℤ) (i : I) :
    R.coroot' (e i) (Fintype.linearCombination ℤ (fun j => R.root (e j)) β) =
      (C.toWeight β i : S) := by
  rw [Fintype.linearCombination_apply, map_sum, CartanDatum.toWeight, Finset.sum_apply,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, R.root_coroot'_eq_pairing, hC, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
    Int.cast_mul]
  rfl

/-- The simple reflections of the root lattice. -/
theorem linearCombination_rootReflection [DecidableEq I] (β : I → ℤ) (i : I) :
    Fintype.linearCombination ℤ (fun j => R.root (e j)) (C.rootReflection i β) =
      R.reflection (e i) (Fintype.linearCombination ℤ (fun j => R.root (e j)) β) := by
  rw [RootPairing.reflection_apply, coroot'_linearCombination hC, CartanDatum.rootReflection,
    map_sub, map_smul, Fintype.linearCombination_apply_single, one_smul, Int.cast_smul_eq_zsmul]

variable [CharZero S] [IsDomain S] [R.IsCrystallographic] [Finite ι] [R.IsReduced]

/-- The roots of the datum are the coefficients of the roots on the simple roots. -/
theorem mem_roots_iff {β : I → ℤ} : β ∈ C.roots ↔
    Fintype.linearCombination ℤ (fun j => R.root (e j)) β ∈ Set.range R.root := by
  classical
  constructor
  · intro hβ
    refine C.roots_induction (P := fun β => Fintype.linearCombination ℤ (fun j => R.root (e j)) β ∈
      Set.range R.root) (fun i => ⟨e i, ?_⟩)
      (fun i γ _ ⟨j, hj⟩ => ⟨R.reflectionPerm (e i) j, ?_⟩) hβ
    · rw [Fintype.linearCombination_apply_single, one_smul]
    · rw [linearCombination_rootReflection hC, ← hj, R.root_reflectionPerm]
  · rintro ⟨i, hi⟩
    induction i using b.induction_reflect generalizing β with
    | h₀ i ih =>
      rw [R.root_reflectionPerm, R.reflection_apply_self, neg_eq_iff_eq_neg, ← map_neg] at hi
      have h := CartanDatum.neg_mem_roots (ih hi)
      rwa [neg_neg] at h
    | h₁ i hi' =>
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi'⟩
      have h : β = Pi.single j 1 := linearCombination_injective e (by
        rw [← hi, Fintype.linearCombination_apply_single, one_smul, hj])
      exact h ▸ C.single_mem_roots j
    | h₂ i j ih hj =>
      obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
      have h := C.rootReflection_mem_roots k (ih (β := C.rootReflection k β) (by
        rw [linearCombination_rootReflection hC, ← hi, R.root_reflectionPerm, hk,
          R.reflection_same]))
      rwa [C.rootReflection_rootReflection] at h

/-- **The roots of a root datum are those of the Cartan datum of a base.** -/
theorem image_roots :
    Fintype.linearCombination ℤ (fun j => R.root (e j)) '' C.roots = Set.range R.root := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun β hβ => (mem_roots_iff hC).1 hβ) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨β, hβ, -⟩ := exists_linearCombination_eq_root e i
  exact ⟨β, (mem_roots_iff hC).2 ⟨i, hβ.symm⟩, hβ⟩

/-- The positive roots of the datum are the coefficients of the positive roots. -/
theorem mem_positiveRoots_iff {β : I → ℤ} : β ∈ C.positiveRoots ↔
    Fintype.linearCombination ℤ (fun j => R.root (e j)) β ∈ R.root '' {i | b.IsPos i} := by
  refine (and_congr_left' (mem_roots_iff hC)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨i, hi⟩, h0⟩
    obtain ⟨γ, hγ, hpos⟩ := exists_linearCombination_eq_root e i
    obtain rfl : γ = β := linearCombination_injective e (hγ.trans hi)
    exact ⟨i, hpos.2 h0, hi⟩
  · rintro ⟨i, hi, hβ⟩
    obtain ⟨γ, hγ, hpos⟩ := exists_linearCombination_eq_root e i
    obtain rfl : γ = β := linearCombination_injective e (hγ.trans hβ)
    exact ⟨⟨i, hβ⟩, hpos.1 hi⟩

/-- **The positive roots of a root datum are those of the Cartan datum of the base.** -/
theorem image_positiveRoots :
    Fintype.linearCombination ℤ (fun j => R.root (e j)) '' C.positiveRoots =
      R.root '' {i | b.IsPos i} := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.2 fun β hβ => (mem_positiveRoots_iff hC).1 hβ) ?_
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨β, hβ, -⟩ := exists_linearCombination_eq_root e i
  exact ⟨β, (mem_positiveRoots_iff hC).2 ⟨i, hi, hβ.symm⟩, hβ⟩

end Dictionary

/-- The canonical form of a root datum and a coroot. -/
theorem two_mul_rootForm_root [Fintype ι] (x : X) (i : ι) :
    2 * R.RootForm x (R.root i) = R.coroot' i x * R.RootForm (R.root i) (R.root i) := by
  have h := R.rootForm_reflection_reflection_apply i x (R.root i)
  rw [R.reflection_apply_self, R.reflection_apply, map_neg, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination -h

/-- **The Cartan datum of a base**, whose symmetrizers are the values of the canonical form. -/
theorem exists_cartanDatum [CharZero S] [IsDomain S] [R.IsCrystallographic] [Finite ι]
    (e : I ≃ b.support) :
    ∃ C : CartanDatum I, C.IsFiniteType ∧ ∀ i j, R.pairing (e j) (e i) = (C.cartan i j : S) := by
  have := Fintype.ofFinite ι
  let B := R.posRootForm ℤ
  have hd : ∀ i, ((B.rootLength i).natAbs : ℤ) = B.rootLength i := fun i =>
    Int.natAbs_of_nonneg (B.rootLength_pos i).le
  let C : CartanDatum I :=
    { cartan := Matrix.of fun i j => R.pairingIn ℤ (e j) (e i)
      d := fun i => (B.rootLength (e i)).natAbs
      cartan_diag := fun i => R.pairingIn_same ℤ _
      cartan_nonpos := fun i j hij => b.pairingIn_le_zero_of_ne
        (fun h => hij (e.injective (Subtype.ext h)).symm) (e j).2 (e i).2
      d_pos := fun i => Int.natAbs_pos.2 (B.rootLength_pos _).ne'
      symm := fun i j => by
        rw [hd, hd, mul_comm, mul_comm (B.rootLength _)]
        exact B.pairingIn_mul_eq_pairingIn_mul_swap _ _ }
  have hC : ∀ i j, R.pairing (e j) (e i) = (C.cartan i j : S) := fun i j =>
    (R.algebraMap_pairingIn ℤ (e j) (e i)).symm
  refine ⟨C, fun β hβ => ?_, hC⟩
  obtain ⟨x, hx⟩ : ∃ x : R.rootSpan ℤ, ∑ i, β i • R.root (e i) = x :=
    ⟨⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩,
      rfl⟩
  have hx' := (Fintype.linearCombination_apply ℤ (fun i => R.root (e i)) β).trans hx
  have hpos := R.posRootForm_posForm_pos_of_ne_zero ℤ (x := x) fun h =>
    hβ (linearCombination_injective e (hx'.trans (by rw [h, map_zero]; rfl)))
  have hnorm : C.rootNorm β = 2 * B.posForm x x := by
    refine Int.cast_injective (α := S) ?_
    have h := R.algebraMap_posRootForm_posForm ℤ x x
    rw [eq_intCast] at h
    rw [Int.cast_mul, h, CartanDatum.rootNorm, CartanDatum.form, Int.cast_sum]
    nth_rw 2 [← hx]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := two_mul_rootForm_root (R := R) x (e i)
    have h2 : ((C.d i : ℤ) : S) = R.RootForm (R.root (e i)) (R.root (e i)) :=
      (congrArg Int.cast (hd (e i))).trans (B.algebraMap_rootLength (e i))
    rw [← hx', coroot'_linearCombination hC, hx', ← h2] at h1
    rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(β i : S) * h1
  rw [hnorm]
  exact mul_pos two_pos hpos

end SharedLemmasB.PositiveRoots
