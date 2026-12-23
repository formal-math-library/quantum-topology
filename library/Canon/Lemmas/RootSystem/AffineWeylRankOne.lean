import Canon.GroupTheory.Coxeter.Examples
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The affine Weyl group of the root system of type `A₁` in the real line

The root system of type `A₁` in the Euclidean line `ℝ` has the roots `±1` and the coroots `±2`,
paired by multiplication. The affine reflection in the hyperplane `(x, α) = n` is `x ↦ 2n - x`,
the affine Weyl group is the group of the maps `x ↦ ±x + 2k` for the integers `k`, and with the
reflections `x ↦ -x` and `x ↦ 2 - x` it is a Coxeter system of infinite dihedral type
(`AffineWeylRankOne.coxeterSystem`). Conjugating by `x ↦ -x` gives a second Coxeter system on
the same group, with the reflections `x ↦ -x` and `x ↦ -2 - x`
(`AffineWeylRankOne.conjSystem`): its simple reflections are those of the base `{-α}`.
-/

namespace AffineWeylRankOne

open RootPairing

/-- Multiplication `ℝ × ℝ → ℝ` is a perfect pairing. -/
theorem isPerfPair_mul : (LinearMap.mul ℝ ℝ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℝ`, for `c ≠ 0`. -/
def unitsScale (c : ℝ) (hc : c ≠ 0) : ℤˣ ↪ ℝ :=
  ⟨fun u => c * ((u : ℤ) : ℝ), fun _ _ h => Units.ext (by exact_mod_cast mul_left_cancel₀ hc h)⟩

/-- The value of `unitsScale`. -/
@[simp] theorem unitsScale_apply (c : ℝ) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScale c hc u = c * ((u : ℤ) : ℝ) := rfl

/-- The root system of type `A₁` in the line `ℝ`, with roots `±1` and coroots `±2`, indexed by
the signs; the pairing is multiplication. -/
def a1 : RootPairing ℤˣ ℝ ℝ ℝ where
  toLinearMap := LinearMap.mul ℝ ℝ
  isPerfPair_toLinearMap := isPerfPair_mul
  root := unitsScale 1 one_ne_zero
  coroot := unitsScale 2 two_ne_zero
  root_coroot_two u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [LinearMap.mul_apply_apply]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num [LinearMap.mul_apply_apply]
  reflectionPerm_coroot u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num [LinearMap.mul_apply_apply]

/-- The roots of `a1` are `±1`. -/
theorem a1_root (u : ℤˣ) : a1.root u = ((u : ℤ) : ℝ) := by
  simp only [a1, unitsScale_apply, one_mul]

/-- The coroots of `a1` are `±2`. -/
theorem a1_coroot (u : ℤˣ) : a1.coroot u = 2 * ((u : ℤ) : ℝ) := rfl

/-- The pairing of `a1` is multiplication. -/
theorem a1_toLinearMap (x y : ℝ) : a1.toLinearMap x y = x * y := rfl

/-- The base of `a1` whose simple root is `1`. -/
def a1Base : a1.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by rw [a1_root]; norm_num)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by rw [a1_coroot]; norm_num)
  root_mem_or_neg_mem u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure
        ⟨1, by simp, by rw [a1_root, a1_root]; norm_num⟩)
  coroot_mem_or_neg_mem u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure
        ⟨1, by simp, by rw [a1_coroot, a1_coroot]; norm_num⟩)

/-- The support of `a1Base` is the positive root. -/
theorem a1Base_support : a1Base.support = {1} := rfl

/-- Two roots of `a1` are equal or opposite. -/
instance : a1.IsReduced where
  eq_or_eq_neg u v _ := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [a1_root]

/-- A nonzero subspace of the line is the whole line. -/
theorem eq_top_of_ne_bot {q : Submodule ℝ ℝ} (hq : q ≠ ⊥) : q = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff q).mp hq
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  have h : y = (y / x) • x := by
    rw [smul_eq_mul, div_mul_cancel₀ y hx0]
  rw [h]
  exact q.smul_mem _ hx

/-- The root system of type `A₁` is irreducible. -/
instance : a1.IsIrreducible where
  nontrivial := inferInstance
  nontrivial' := inferInstance
  eq_top_of_invtSubmodule_reflection _ _ hq := eq_top_of_ne_bot hq
  eq_top_of_invtSubmodule_coreflection _ _ hq := eq_top_of_ne_bot hq

/-- The difference of the positive root and any root of `a1` is a non-negative multiple of
the simple root. -/
theorem root_one_sub_mem (u : ℤˣ) :
    a1.root 1 - a1.root u ∈ AddSubmonoid.closure (a1.root '' a1Base.support) := by
  have h1 : a1.root 1 ∈ AddSubmonoid.closure (a1.root '' a1Base.support) :=
    AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [sub_self]
    exact zero_mem _
  · have e : a1.root 1 - a1.root (-1) = a1.root 1 + a1.root 1 := by
      simp only [a1_root, Units.val_neg, Units.val_one]
      norm_num
    rw [e]
    exact add_mem h1 h1

/-- The elements of the monoid generated by the simple root of `a1Base` are non-negative. -/
theorem nonneg_of_mem_closure {x : ℝ}
    (hx : x ∈ AddSubmonoid.closure (a1.root '' a1Base.support)) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    rw [a1Base_support, Finset.coe_singleton, Set.mem_singleton_iff] at hu
    rw [hu, a1_root]
    norm_num
  | zero => exact le_refl _
  | add y z _ _ hy hz => exact add_nonneg hy hz

/-- The difference of the negative root and the positive root of `a1` is not a non-negative
multiple of the simple root. -/
theorem root_neg_one_sub_notMem :
    a1.root (-1) - a1.root 1 ∉ AddSubmonoid.closure (a1.root '' a1Base.support) := by
  intro h
  have h0 := nonneg_of_mem_closure h
  simp only [a1_root, Units.val_neg, Units.val_one] at h0
  norm_num at h0

/-- The affine reflection in the hyperplane `(x, α) = n` of the root `α = ±1` is
`x ↦ ±2n - x`. -/
theorem flip_affineReflection_apply (u : ℤˣ) (n : ℤ) (x : ℝ) :
    a1.flip.affineReflection u n x = 2 * n * ((u : ℤ) : ℝ) - x := by
  rw [affineReflection_apply, reflection_apply]
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [a1_root, a1_coroot, a1_toLinearMap] <;> ring

/-- The reflection `x ↦ 2m - x` in the affine Weyl group of `a1`. -/
def affineRefl (m : ℤ) : a1.flip.affineWeylGroup :=
  ⟨a1.flip.affineReflection 1 m, Subgroup.subset_closure ⟨(1, m), rfl⟩⟩

/-- The values of `affineRefl`. -/
theorem affineRefl_apply (m : ℤ) (x : ℝ) :
    ((affineRefl m : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) x = 2 * m - x := by
  show a1.flip.affineReflection 1 m x = _
  rw [flip_affineReflection_apply]
  simp

/-- The reflections `x ↦ 2m - x` are involutions. -/
theorem affineRefl_mul_self (m : ℤ) : affineRefl m * affineRefl m = 1 := by
  refine Subtype.ext (AffineEquiv.ext fun x => ?_)
  simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, affineRefl_apply,
    OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
  ring

/-- The homomorphism from the infinite dihedral group `⟨σ₀, σ₁ | σ₀² = σ₁² = 1⟩` to the affine
Weyl group of `a1` that sends `σ₀` to `x ↦ -x` and `σ₁` to `x ↦ 2 - x`. -/
def ofInfiniteDihedral : CoxeterMatrix.infiniteDihedral.Group →* a1.flip.affineWeylGroup :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift ⟨fun i => affineRefl (i : ℕ), by
    intro i i'
    by_cases h : i = i'
    · subst h; simp [CoxeterMatrix.infiniteDihedral, affineRefl_mul_self]
    · simp [CoxeterMatrix.infiniteDihedral, h]⟩

/-- The generator `σ_i` of the infinite dihedral group. -/
abbrev dihedralSimple (i : Fin 2) : CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i

/-- `ofInfiniteDihedral` on the generators. -/
theorem ofInfiniteDihedral_simple (i : Fin 2) :
    ofInfiniteDihedral (dihedralSimple i) = affineRefl (i : ℕ) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- `ofInfiniteDihedral` on the powers of `σ₁ σ₀`: the translations `x ↦ x + 2k`. -/
theorem ofInfiniteDihedral_zpow_apply (k : ℤ) (x : ℝ) :
    ((ofInfiniteDihedral ((dihedralSimple 1 * dihedralSimple 0) ^ k) :
      a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) x = 2 * k + x := by
  have ht : ((ofInfiniteDihedral (dihedralSimple 1 * dihedralSimple 0) :
      a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) = AffineEquiv.constVAdd ℝ ℝ (2 : ℝ) := by
    ext x
    simp only [map_mul, ofInfiniteDihedral_simple, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply, affineRefl_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one]
    ring
  rw [map_zpow, Subgroup.coe_zpow, ht, ← AffineEquiv.constVAdd_zsmul]
  simp
  ring

/-- `ofInfiniteDihedral` on the elements `(σ₁ σ₀) ^ k σ₀`: the reflections `x ↦ 2k - x`. -/
theorem ofInfiniteDihedral_zpow_mul_apply (k : ℤ) (x : ℝ) :
    ((ofInfiniteDihedral ((dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0) :
      a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) x = 2 * k - x := by
  rw [map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply,
    ofInfiniteDihedral_zpow_apply, ofInfiniteDihedral_simple, affineRefl_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Int.cast_zero]
  ring

/-- In the infinite dihedral group, `σ₀ (σ₁ σ₀) ^ k = (σ₁ σ₀) ^ (-k) σ₀`. -/
theorem dihedralSimple_zero_mul_zpow (k : ℤ) :
    dihedralSimple 0 * (dihedralSimple 1 * dihedralSimple 0) ^ k =
      (dihedralSimple 1 * dihedralSimple 0) ^ (-k) * dihedralSimple 0 := by
  have hs : ∀ i, dihedralSimple i * dihedralSimple i = 1 := fun i => by simp
  have h0 : (dihedralSimple 0)⁻¹ = dihedralSimple 0 := inv_eq_of_mul_eq_one_right (hs 0)
  have h1 : (dihedralSimple 1)⁻¹ = dihedralSimple 1 := inv_eq_of_mul_eq_one_right (hs 1)
  have hc : dihedralSimple 0 * (dihedralSimple 1 * dihedralSimple 0) * (dihedralSimple 0)⁻¹ =
      (dihedralSimple 1 * dihedralSimple 0)⁻¹ := by
    rw [mul_inv_rev, h0, h1, mul_assoc, mul_assoc, hs 0, mul_one]
  have h2 := conj_zpow (a := dihedralSimple 0) (b := dihedralSimple 1 * dihedralSimple 0) (i := k)
  rw [hc, inv_zpow', h0] at h2
  rw [h2, mul_assoc (dihedralSimple 0 * _), hs 0, mul_one]

/-- Every element of the infinite dihedral group is `(σ₁ σ₀) ^ k` or `(σ₁ σ₀) ^ k σ₀`. -/
theorem exists_eq_zpow_or (w : CoxeterMatrix.infiniteDihedral.Group) :
    ∃ k : ℤ, w = (dihedralSimple 1 * dihedralSimple 0) ^ k ∨
      w = (dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0 := by
  have hs : ∀ i, dihedralSimple i * dihedralSimple i = 1 := fun i => by simp
  have h1 : ∀ x, dihedralSimple 1 * x =
      dihedralSimple 1 * dihedralSimple 0 * (dihedralSimple 0 * x) := fun x => by
    rw [mul_assoc, ← mul_assoc (dihedralSimple 0), hs 0, one_mul]
  induction w using CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases i
    · exact ⟨-k, Or.inr (dihedralSimple_zero_mul_zpow k)⟩
    · refine ⟨1 - k, Or.inr ?_⟩
      change dihedralSimple 1 * (dihedralSimple 1 * dihedralSimple 0) ^ k = _
      rw [h1, dihedralSimple_zero_mul_zpow, ← mul_assoc, ← zpow_one_add, sub_eq_add_neg]
    · refine ⟨-k, Or.inl ?_⟩
      change dihedralSimple 0 * ((dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0) = _
      rw [← mul_assoc, dihedralSimple_zero_mul_zpow, mul_assoc, hs 0, mul_one]
    · refine ⟨1 - k, Or.inl ?_⟩
      change dihedralSimple 1 * ((dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0) = _
      rw [h1, ← mul_assoc (dihedralSimple 0), dihedralSimple_zero_mul_zpow, mul_assoc (_ ^ (-k)),
        hs 0, mul_one, ← zpow_one_add, sub_eq_add_neg]

/-- `ofInfiniteDihedral` is injective. -/
theorem ofInfiniteDihedral_injective : Function.Injective ofInfiniteDihedral := by
  refine (injective_iff_map_eq_one _).mpr fun w hw => ?_
  have hw' : ∀ x : ℝ, ((ofInfiniteDihedral w : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) x = x := by
    intro x; rw [hw]; rfl
  obtain ⟨k, rfl | rfl⟩ := exists_eq_zpow_or w
  · have h0 := hw' 0
    rw [ofInfiniteDihedral_zpow_apply, add_zero] at h0
    have hk : k = 0 := by
      have : (k : ℝ) = 0 := by linarith
      exact_mod_cast this
    rw [hk, zpow_zero]
  · have h0 := hw' 0
    have h1 := hw' 1
    rw [ofInfiniteDihedral_zpow_mul_apply] at h0 h1
    linarith

/-- `ofInfiniteDihedral` is surjective. -/
theorem ofInfiniteDihedral_surjective : Function.Surjective ofInfiniteDihedral := by
  have hle : a1.flip.affineWeylGroup ≤
      ofInfiniteDihedral.range.map a1.flip.affineWeylGroup.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨u, m⟩, rfl⟩
    refine ⟨ofInfiniteDihedral
      ((dihedralSimple 1 * dihedralSimple 0) ^ (m * (u : ℤ)) * dihedralSimple 0), ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [Subgroup.coe_subtype, ofInfiniteDihedral_zpow_mul_apply,
      flip_affineReflection_apply]
    push_cast
    ring
  intro w
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle w.2
  exact ⟨g, Subtype.ext hg⟩

/-- The Coxeter system of infinite dihedral type on the affine Weyl group of `a1`, with the
simple reflections `x ↦ -x` and `x ↦ 2 - x`. -/
noncomputable def coxeterSystem :
    CoxeterSystem CoxeterMatrix.infiniteDihedral a1.flip.affineWeylGroup :=
  ⟨(MulEquiv.ofBijective ofInfiniteDihedral
    ⟨ofInfiniteDihedral_injective, ofInfiniteDihedral_surjective⟩).symm⟩

/-- The simple reflections of `coxeterSystem` are the affine reflections in the hyperplanes
`(x, α) = 0` and `(x, α) = 1` of the positive root `α`. -/
theorem coxeterSystem_simple (i : Fin 2) :
    ((coxeterSystem.simple i : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) =
      a1.flip.affineReflection 1 (i : ℕ) := by
  show ((ofInfiniteDihedral (dihedralSimple i) : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) = _
  rw [ofInfiniteDihedral_simple]
  rfl

/-- The simple reflections of `coxeterSystem` are the affine reflections in the walls of the
simple root and of the positive root at level `1`. -/
theorem range_coxeterSystem_simple :
    Set.range (fun i => ((coxeterSystem.simple i : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ)) =
      (fun u => a1.flip.affineReflection u 0) '' a1Base.support ∪
        {a1.flip.affineReflection 1 1} := by
  ext r
  simp only [Set.mem_range, coxeterSystem_simple, a1Base_support, Finset.coe_singleton,
    Set.image_singleton, Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- The Coxeter system on the affine Weyl group of `a1` with the simple reflections
`x ↦ -x` and `x ↦ -2 - x`: the conjugate of `coxeterSystem` by `x ↦ -x`. -/
noncomputable def conjSystem :
    CoxeterSystem CoxeterMatrix.infiniteDihedral a1.flip.affineWeylGroup :=
  coxeterSystem.map (MulAut.conj (affineRefl 0))

/-- The simple reflections of `conjSystem` are the affine reflections in the hyperplanes
`(x, -α) = 0` and `(x, -α) = 1` of the negative root `-α`. -/
theorem conjSystem_simple (i : Fin 2) :
    ((conjSystem.simple i : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ) =
      a1.flip.affineReflection (-1) (i : ℕ) := by
  ext x
  have h : (conjSystem.simple i : a1.flip.affineWeylGroup) =
      affineRefl 0 * coxeterSystem.simple i * (affineRefl 0)⁻¹ := rfl
  have hinv : (affineRefl 0)⁻¹ = affineRefl 0 := inv_eq_of_mul_eq_one_right (affineRefl_mul_self 0)
  rw [h, hinv]
  simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, affineRefl_apply,
    coxeterSystem_simple, flip_affineReflection_apply]
  push_cast
  ring

/-- The simple reflections of `conjSystem` are the affine reflections in the walls of the simple
root and of the negative root at level `1`. -/
theorem range_conjSystem_simple :
    Set.range (fun i => ((conjSystem.simple i : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ)) =
      (fun u => a1.flip.affineReflection u 0) '' a1Base.support ∪
        {a1.flip.affineReflection (-1) 1} := by
  have h0 : a1.flip.affineReflection (-1) 0 = a1.flip.affineReflection 1 0 := by
    ext x
    rw [flip_affineReflection_apply, flip_affineReflection_apply]
    simp
  ext r
  simp only [Set.mem_range, conjSystem_simple, a1Base_support, Finset.coe_singleton,
    Set.image_singleton, Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inr h0
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨0, h0⟩

/-- The base of `a1` whose simple root is `-1`. -/
def a1BaseNeg : a1.Base where
  support := {-1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by rw [a1_root]; norm_num)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by rw [a1_coroot]; norm_num)
  root_mem_or_neg_mem u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inr (AddSubmonoid.subset_closure
        ⟨-1, by simp, by rw [a1_root, a1_root]; norm_num⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨-1, by simp, rfl⟩)
  coroot_mem_or_neg_mem u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inr (AddSubmonoid.subset_closure
        ⟨-1, by simp, by rw [a1_coroot, a1_coroot]; norm_num⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨-1, by simp, rfl⟩)

/-- The support of `a1BaseNeg` is the negative root. -/
theorem a1BaseNeg_support : a1BaseNeg.support = {-1} := rfl

/-- The difference of the negative root and any root of `a1` is a non-negative multiple of the
simple root of `a1BaseNeg`. -/
theorem root_neg_one_sub_mem (u : ℤˣ) :
    a1.root (-1) - a1.root u ∈ AddSubmonoid.closure (a1.root '' a1BaseNeg.support) := by
  have h1 : a1.root (-1) ∈ AddSubmonoid.closure (a1.root '' a1BaseNeg.support) :=
    AddSubmonoid.subset_closure ⟨-1, Finset.mem_singleton_self (-1), rfl⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · have e : a1.root (-1) - a1.root 1 = a1.root (-1) + a1.root (-1) := by
      simp only [a1_root, Units.val_neg, Units.val_one]
      norm_num
    rw [e]
    exact add_mem h1 h1
  · rw [sub_self]
    exact zero_mem _

/-- The simple reflections of `conjSystem` are the affine reflections in the walls of the simple
root of `a1BaseNeg` and of the negative root at level `1`. -/
theorem range_conjSystem_simple_neg :
    Set.range (fun i => ((conjSystem.simple i : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ)) =
      (fun u => a1.flip.affineReflection u 0) '' a1BaseNeg.support ∪
        {a1.flip.affineReflection (-1) 1} := by
  ext r
  simp only [Set.mem_range, conjSystem_simple, a1BaseNeg_support, Finset.coe_singleton,
    Set.image_singleton, Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- The reflection `x ↦ 2 - x` is not a simple reflection of `conjSystem`. -/
theorem affineReflection_one_one_notMem_range_conjSystem :
    a1.flip.affineReflection 1 1 ∉
      Set.range (fun i => ((conjSystem.simple i : a1.flip.affineWeylGroup) : ℝ ≃ᵃ[ℝ] ℝ)) := by
  rintro ⟨i, hi⟩
  have h := congrArg (fun f : ℝ ≃ᵃ[ℝ] ℝ => f 0) hi
  simp only [conjSystem_simple, flip_affineReflection_apply] at h
  fin_cases i <;> norm_num at h

end AffineWeylRankOne
