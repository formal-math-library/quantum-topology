/-
Lemmas on the Weyl group of a realization of a generalized Cartan matrix.
-/
import Canon.QuantumGroup.RealizationWeylGroup
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.CartanRank
import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Lemmas on the Weyl group of a realization

For a realization `Rz` of the Cartan matrix of a Cartan datum `C` on a complex vector space `h`:

* the simple reflections are linear involutions of `h*` (`simpleReflectionEquiv`) and lie in the
  Weyl group; `s_i α_j = α_j - a i j α_i`, and `s_i` fixes the forms that vanish on `α_i^∨`;
* the relations between two simple reflections for `a i j a j i = 0, 1, 2`, and the iterates of
  `s_i s_j` on `α_i` when `a i j = a j i = -2`, which are pairwise distinct;
* the elements of the Weyl group preserve the linear forms with integer values on the simple
  coroots, and act on their coordinates `γ (α_j^∨)` as the elements of the Weyl group
  `CartanDatum.weylGroup` of the weight lattice (`exists_mem_weylGroup_cartanDatum`,
  `exists_mem_weylGroup_realization`);
* the Weyl group is that of the same roots and coroots read as a realization of the integer
  matrix over a field, `Matrix.Realization.weylGroup` (`weylGroup_eq_matrix_weylGroup`);
* on the standard realizations: the Weyl group of type `A₁` is `{1, -1}`; in type `B₂` the
  product `s_0 s_1` has the square `-1`; the Weyl group of the affine matrix `A₁⁽¹⁾` is infinite.
-/

namespace QuantumGroup

namespace Realization

open Module

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]
  (Rz : Realization C h)

/-- The value of a simple reflection: `s_i γ = γ - γ (α_i^∨) α_i`. -/
theorem simpleReflection_apply (i : I) (γ : Dual ℂ h) :
    Rz.simpleReflection i γ = γ - γ (Rz.coroot i) • Rz.root i :=
  rfl

/-- A simple root has the value `2` on its simple coroot. -/
theorem root_coroot_self (i : I) : Rz.root i (Rz.coroot i) = 2 := by
  rw [Rz.root_coroot, C.cartan_diag]
  norm_num

/-- The values of `s_i γ` on the simple coroots: `(s_i γ) (α_j^∨) = γ (α_j^∨) - γ (α_i^∨) a j i`. -/
theorem simpleReflection_apply_coroot (i j : I) (γ : Dual ℂ h) :
    Rz.simpleReflection i γ (Rz.coroot j) =
      γ (Rz.coroot j) - γ (Rz.coroot i) * (C.cartan j i : ℂ) := by
  rw [simpleReflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Rz.root_coroot]

/-- A simple reflection is additive. -/
theorem simpleReflection_add (i : I) (γ δ : Dual ℂ h) :
    Rz.simpleReflection i (γ + δ) = Rz.simpleReflection i γ + Rz.simpleReflection i δ := by
  simp only [simpleReflection_apply, LinearMap.add_apply]
  module

/-- A simple reflection commutes with scalars. -/
theorem simpleReflection_smul (i : I) (c : ℂ) (γ : Dual ℂ h) :
    Rz.simpleReflection i (c • γ) = c • Rz.simpleReflection i γ := by
  simp only [simpleReflection_apply, LinearMap.smul_apply, smul_eq_mul]
  module

/-- A simple reflection is an involution. -/
theorem simpleReflection_simpleReflection (i : I) (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection i γ) = γ := by
  simp only [simpleReflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Rz.root_coroot_self]
  module

/-- A simple reflection sends its simple root to the opposite. -/
theorem simpleReflection_root_self (i : I) : Rz.simpleReflection i (Rz.root i) = -Rz.root i := by
  rw [simpleReflection_apply, Rz.root_coroot_self]
  module

/-- The image of a simple root under a simple reflection: `s_i α_j = α_j - a i j α_i`. -/
theorem simpleReflection_root (i j : I) :
    Rz.simpleReflection i (Rz.root j) = Rz.root j - (C.cartan i j : ℂ) • Rz.root i := by
  rw [simpleReflection_apply, Rz.root_coroot]

/-- A simple reflection fixes the linear forms that vanish on its simple coroot. -/
theorem simpleReflection_of_apply_coroot_eq_zero (i : I) {γ : Dual ℂ h}
    (hγ : γ (Rz.coroot i) = 0) : Rz.simpleReflection i γ = γ := by
  rw [simpleReflection_apply, hγ, zero_smul, sub_zero]

/-- The simple reflection `s_i` as a linear automorphism of the dual `h*`. -/
def simpleReflectionEquiv (i : I) : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h where
  toFun := Rz.simpleReflection i
  map_add' := Rz.simpleReflection_add i
  map_smul' := Rz.simpleReflection_smul i
  invFun := Rz.simpleReflection i
  left_inv := Rz.simpleReflection_simpleReflection i
  right_inv := Rz.simpleReflection_simpleReflection i

/-- The linear automorphism `simpleReflectionEquiv i` acts as the simple reflection
`simpleReflection i`. -/
theorem simpleReflectionEquiv_apply (i : I) (γ : Dual ℂ h) :
    Rz.simpleReflectionEquiv i γ = Rz.simpleReflection i γ :=
  rfl

/-- The simple reflections lie in the Weyl group. -/
theorem simpleReflectionEquiv_mem_weylGroup (i : I) :
    Rz.simpleReflectionEquiv i ∈ Rz.weylGroup :=
  Subgroup.subset_closure ⟨i, fun _ => rfl⟩

/-- A linear automorphism that agrees with a simple reflection is that reflection. -/
theorem eq_simpleReflectionEquiv {s : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h} {i : I}
    (hs : ∀ γ, s γ = Rz.simpleReflection i γ) : s = Rz.simpleReflectionEquiv i :=
  LinearEquiv.ext hs

/-- The square of a simple reflection is the identity of the Weyl group. -/
theorem simpleReflectionEquiv_mul_self (i : I) :
    Rz.simpleReflectionEquiv i * Rz.simpleReflectionEquiv i = 1 :=
  LinearEquiv.ext (Rz.simpleReflection_simpleReflection i)

/-- A property of linear automorphisms of `h*` that holds for the simple reflections and the
identity and is stable under products holds for every element of the Weyl group. -/
theorem weylGroup_induction {P : (Dual ℂ h ≃ₗ[ℂ] Dual ℂ h) → Prop}
    (h1 : P 1) (hs : ∀ i w, P w → P (Rz.simpleReflectionEquiv i * w))
    {w : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h} (hw : w ∈ Rz.weylGroup) : P w := by
  have key : ∀ w ∈ Rz.weylGroup, ∀ v, P v → P (w * v) ∧ P (w⁻¹ * v) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem s hs' =>
      obtain ⟨i, hi⟩ := hs'
      have hsi := Rz.eq_simpleReflectionEquiv hi
      have hinv : s⁻¹ = Rz.simpleReflectionEquiv i := by
        rw [hsi, inv_eq_iff_mul_eq_one, Rz.simpleReflectionEquiv_mul_self]
      intro v hv
      exact ⟨hsi ▸ hs i v hv, hinv ▸ hs i v hv⟩
    | one => exact fun v hv => ⟨by rwa [one_mul], by rwa [inv_one, one_mul]⟩
    | mul a b _ _ iha ihb =>
      intro v hv
      refine ⟨?_, ?_⟩
      · rw [mul_assoc]
        exact (iha _ (ihb v hv).1).1
      · rw [mul_inv_rev, mul_assoc]
        exact (ihb _ (iha v hv).2).2
    | inv a _ iha =>
      intro v hv
      exact ⟨(iha v hv).2, by rw [inv_inv]; exact (iha v hv).1⟩
  have := (key w hw 1 h1).1
  rwa [mul_one] at this

/-! ### Two simple reflections -/

/-- Two simple reflections commute when `a i j = 0`. -/
theorem simpleReflection_comm {i j : I} (hij : C.cartan i j = 0) (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection j γ) =
      Rz.simpleReflection j (Rz.simpleReflection i γ) := by
  have hji : C.cartan j i = 0 := by
    have h1 := C.symm i j
    rw [hij, mul_zero] at h1
    have hd : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
    exact (mul_eq_zero.mp h1.symm).resolve_left hd
  simp only [simpleReflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Rz.root_coroot, hij, hji, Int.cast_zero, mul_zero, sub_zero]
  module

/-- The braid relation `s_i s_j s_i = s_j s_i s_j` when `a i j = a j i = -1`. -/
theorem simpleReflection_braid {i j : I} (hij : C.cartan i j = -1) (hji : C.cartan j i = -1)
    (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection j (Rz.simpleReflection i γ)) =
      Rz.simpleReflection j (Rz.simpleReflection i (Rz.simpleReflection j γ)) := by
  simp only [simpleReflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Rz.root_coroot, C.cartan_diag, hij, hji, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  module

/-- The relation `(s_i s_j)² = (s_j s_i)²` when `a i j a j i = 2`. -/
theorem simpleReflection_braid_four {i j : I} (hij : C.cartan i j * C.cartan j i = 2)
    (γ : Dual ℂ h) :
    Rz.simpleReflection i (Rz.simpleReflection j (Rz.simpleReflection i
        (Rz.simpleReflection j γ))) =
      Rz.simpleReflection j (Rz.simpleReflection i (Rz.simpleReflection j
        (Rz.simpleReflection i γ))) := by
  have hc : (C.cartan i j : ℂ) * (C.cartan j i : ℂ) = 2 := by exact_mod_cast hij
  simp only [simpleReflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Rz.root_coroot, C.cartan_diag, Int.cast_ofNat]
  match_scalars
  · ring
  · linear_combination (-(γ (Rz.coroot i)) * (C.cartan j i : ℂ)) * hc
  · linear_combination (γ (Rz.coroot j) * (C.cartan i j : ℂ)) * hc

/-- When `a i j = a j i = -2`, the `n`-th iterate of `s_i s_j` sends the simple root `α_i` to
`(2 n + 1) α_i + 2 n α_j`. -/
theorem iterate_simpleReflection_root {i j : I} (hij : C.cartan i j = -2)
    (hji : C.cartan j i = -2) (n : ℕ) :
    (fun γ => Rz.simpleReflection i (Rz.simpleReflection j γ))^[n] (Rz.root i) =
      ((2 * n + 1 : ℕ) : ℂ) • Rz.root i + ((2 * n : ℕ) : ℂ) • Rz.root j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [simpleReflection_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, Rz.root_coroot, C.cartan_diag, hij, hji, Int.cast_neg,
      Int.cast_ofNat]
    push_cast
    module

/-- Two different simple roots are linearly independent. -/
theorem linearIndependent_root_pair {i j : I} (hne : i ≠ j) :
    LinearIndependent ℂ ![Rz.root i, Rz.root j] := by
  have hinj : Function.Injective (![i, j] : Fin 2 → I) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne
  have h := Rz.linearIndependent_root.comp _ hinj
  have he : Rz.root ∘ ![i, j] = ![Rz.root i, Rz.root j] := by
    funext a
    fin_cases a <;> rfl
  rwa [he] at h

/-- The powers of a product of two simple reflections act by the iterates of the composite of
the two maps. -/
theorem pow_simpleReflectionEquiv_mul_apply (i j : I) (n : ℕ) (γ : Dual ℂ h) :
    ((Rz.simpleReflectionEquiv i * Rz.simpleReflectionEquiv j) ^ n) γ =
      (fun γ => Rz.simpleReflection i (Rz.simpleReflection j γ))^[n] γ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

/-- When `a i j = a j i = -2`, the powers of `s_i s_j` in the Weyl group are pairwise distinct. -/
theorem pow_simpleReflectionEquiv_mul_injective {i j : I} (hij : C.cartan i j = -2)
    (hji : C.cartan j i = -2) :
    Function.Injective
      fun n : ℕ => (Rz.simpleReflectionEquiv i * Rz.simpleReflectionEquiv j) ^ n := by
  have hne : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at hij
    omega
  intro n m hnm
  have h1 : ((2 * n + 1 : ℕ) : ℂ) • Rz.root i + ((2 * n : ℕ) : ℂ) • Rz.root j =
      ((2 * m + 1 : ℕ) : ℂ) • Rz.root i + ((2 * m : ℕ) : ℂ) • Rz.root j := by
    rw [← Rz.iterate_simpleReflection_root hij hji n,
      ← Rz.iterate_simpleReflection_root hij hji m,
      ← Rz.pow_simpleReflectionEquiv_mul_apply i j n,
      ← Rz.pow_simpleReflectionEquiv_mul_apply i j m]
    exact congrArg (fun w : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h => w (Rz.root i)) hnm
  have h2 := ((Rz.linearIndependent_root_pair hne).eq_of_pair h1).2
  have h3 : 2 * n = 2 * m := by exact_mod_cast h2
  omega

/-- When `a i j = a j i = -2` for two indices, the Weyl group is infinite. -/
theorem infinite_weylGroup {i j : I} (hij : C.cartan i j = -2) (hji : C.cartan j i = -2) :
    (Rz.weylGroup : Set (Dual ℂ h ≃ₗ[ℂ] Dual ℂ h)).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (Rz.pow_simpleReflectionEquiv_mul_injective hij hji) fun n => ?_
  exact pow_mem (mul_mem (Rz.simpleReflectionEquiv_mem_weylGroup i)
    (Rz.simpleReflectionEquiv_mem_weylGroup j)) n

/-! ### The Weyl group of the weight lattice -/

/-- The values of `s_i γ` on the simple coroots, when those of `γ` are the integers `x j`: they
are the coordinates of the reflection `CartanDatum.simpleReflection` of the weight `x`. -/
theorem simpleReflection_apply_coroot_of_int (i : I) {γ : Dual ℂ h} {x : I → ℤ}
    (hx : ∀ j, γ (Rz.coroot j) = x j) (j : I) :
    Rz.simpleReflection i γ (Rz.coroot j) = (C.simpleReflection i x j : ℤ) := by
  rw [simpleReflection_apply_coroot, hx, hx]
  simp only [CartanDatum.simpleReflection, CartanDatum.simpleRoot, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

/-- Every element `w` of the Weyl group of a realization acts on the linear forms with integer
values on the simple coroots as an element `w'` of the Weyl group of the weight lattice acts on
their coordinates: if `γ (α_j^∨) = x j` for all `j`, then `(w γ) (α_j^∨) = (w' x) j`. -/
theorem exists_mem_weylGroup_cartanDatum {w : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h} (hw : w ∈ Rz.weylGroup) :
    ∃ w' ∈ C.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ), (∀ j, γ (Rz.coroot j) = x j) →
      ∀ j, w γ (Rz.coroot j) = (w' x j : ℤ) := by
  refine Rz.weylGroup_induction (P := fun w => ∃ w' ∈ C.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ),
    (∀ j, γ (Rz.coroot j) = x j) → ∀ j, w γ (Rz.coroot j) = (w' x j : ℤ)) ?_ ?_ hw
  · exact ⟨1, one_mem _, fun γ x hx j => hx j⟩
  · rintro i w ⟨w', hw', hww'⟩
    refine ⟨C.weightReflection i * w', mul_mem (C.weightReflection_mem_weylGroup i) hw',
      fun γ x hx j => ?_⟩
    exact Rz.simpleReflection_apply_coroot_of_int i (hww' γ x hx) j

/-- Every element `w'` of the Weyl group of the weight lattice is the action on coordinates of an
element `w` of the Weyl group of a realization: if `γ (α_j^∨) = x j` for all `j`, then
`(w γ) (α_j^∨) = (w' x) j`. -/
theorem exists_mem_weylGroup_realization {w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw' : w' ∈ C.weylGroup) :
    ∃ w ∈ Rz.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ), (∀ j, γ (Rz.coroot j) = x j) →
      ∀ j, w γ (Rz.coroot j) = (w' x j : ℤ) := by
  have hgen : ∀ s ∈ {s : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) | ∃ i, ∀ x, s x = C.simpleReflection i x},
      ∃ i, s = C.weightReflection i ∧ s⁻¹ = C.weightReflection i := by
    rintro s ⟨i, hi⟩
    have hs : s = C.weightReflection i := LinearEquiv.ext hi
    refine ⟨i, hs, ?_⟩
    rw [hs, inv_eq_iff_mul_eq_one]
    exact LinearEquiv.ext (C.simpleReflection_simpleReflection_apply i)
  have hstep : ∀ i (y : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)),
      (∃ w ∈ Rz.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ), (∀ j, γ (Rz.coroot j) = x j) →
        ∀ j, w γ (Rz.coroot j) = (y x j : ℤ)) →
      ∃ w ∈ Rz.weylGroup, ∀ (γ : Dual ℂ h) (x : I → ℤ), (∀ j, γ (Rz.coroot j) = x j) →
        ∀ j, w γ (Rz.coroot j) = ((C.weightReflection i * y) x j : ℤ) := by
    rintro i y ⟨w, hw, hwy⟩
    exact ⟨Rz.simpleReflectionEquiv i * w, mul_mem (Rz.simpleReflectionEquiv_mem_weylGroup i) hw,
      fun γ x hx j => Rz.simpleReflection_apply_coroot_of_int i (hwy γ x hx) j⟩
  induction hw' using Subgroup.closure_induction_left with
  | one => exact ⟨1, one_mem _, fun γ x hx j => hx j⟩
  | mul_left s hs y _ ih =>
    obtain ⟨i, hsi, -⟩ := hgen s hs
    rw [hsi]
    exact hstep i y ih
  | inv_mul_cancel s hs y _ ih =>
    obtain ⟨i, -, hsi⟩ := hgen s hs
    rw [hsi]
    exact hstep i y ih

/-- The Weyl group is trivial when there is no index. -/
theorem weylGroup_eq_bot_of_isEmpty [IsEmpty I] : Rz.weylGroup = ⊥ := by
  have h0 : {s : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h | ∃ i, ∀ γ, s γ = Rz.simpleReflection i γ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hs => isEmptyElim hs.choose
  rw [weylGroup, h0, Subgroup.closure_empty]

/-! ### The Weyl group of a realization of a matrix over a field -/

omit [Fintype I] in
/-- The Cartan matrix of a Cartan datum is a generalized Cartan matrix: its diagonal entries are
`2`, the others are nonpositive, and `a i j = 0` exactly when `a j i = 0`. -/
theorem _root_.QuantumGroup.CartanDatum.isGeneralizedCartan (C : CartanDatum I) :
    C.cartan.IsGeneralizedCartan where
  diag := C.cartan_diag
  nonpos := C.cartan_nonpos
  eq_zero_iff := by
    have key : ∀ i j, C.cartan i j = 0 → C.cartan j i = 0 := by
      intro i j hij
      have hsymm := C.symm i j
      rw [hij, mul_zero] at hsymm
      have hd : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
      exact (mul_eq_zero.mp hsymm.symm).resolve_left hd
    exact fun i j => ⟨key i j, key j i⟩

/-- A realization of the Cartan matrix of a Cartan datum, as a realization of an integer matrix
over the field of complex numbers, with the same simple roots and simple coroots. -/
def toMatrixRealization : C.cartan.Realization ℂ h where
  simpleRoot := Rz.root
  simpleCoroot := Rz.coroot
  linearIndependent_simpleRoot := Rz.linearIndependent_root
  linearIndependent_simpleCoroot := Rz.linearIndependent_coroot
  simpleRoot_simpleCoroot := Rz.root_coroot
  rank_add_rank := by
    have hrank := Rz.rank_add_rank
    rw [hrank]
    push_cast
    rfl

/-- The Weyl group of a realization `Rz` is the Weyl group of any realization of the Cartan
matrix over `ℂ` that has the simple roots and the simple coroots of `Rz`. -/
theorem weylGroup_eq_matrix_weylGroup (hA : C.cartan.IsGeneralizedCartan)
    (R : C.cartan.Realization ℂ h) (hroot : R.simpleRoot = Rz.root)
    (hcoroot : R.simpleCoroot = Rz.coroot) : Rz.weylGroup = R.weylGroup hA := by
  have happly : ∀ i γ, R.simpleReflection hA i γ = Rz.simpleReflection i γ := by
    intro i γ
    rw [Matrix.Realization.simpleReflection, Module.reflection_apply, hroot, hcoroot,
      simpleReflection_apply, Dual.eval_apply]
  have hset : {s : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h | ∃ i, ∀ γ, s γ = Rz.simpleReflection i γ} =
      Set.range (R.simpleReflection hA) := by
    ext s
    constructor
    · rintro ⟨i, hs⟩
      exact ⟨i, LinearEquiv.ext fun γ => (happly i γ).trans (hs γ).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, happly i⟩
  rw [weylGroup, Matrix.Realization.weylGroup, hset]

/-- Every realization of the Cartan matrix of a Cartan datum gives a realization of this integer
matrix over `ℂ` with the same simple roots, simple coroots and Weyl group. -/
theorem exists_matrix_realization :
    ∃ (hA : C.cartan.IsGeneralizedCartan) (R : C.cartan.Realization ℂ h),
      R.simpleRoot = Rz.root ∧ R.simpleCoroot = Rz.coroot ∧ Rz.weylGroup = R.weylGroup hA :=
  ⟨C.isGeneralizedCartan, Rz.toMatrixRealization, rfl, rfl,
    Rz.weylGroup_eq_matrix_weylGroup C.isGeneralizedCartan Rz.toMatrixRealization rfl rfl⟩

/-! ### Examples -/

section Examples

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- On the standard realization of a nonsingular Cartan matrix, two linear forms with the same
values on the simple coroots are equal. -/
theorem ofDetNeZero_ext (D : CartanDatum J) (hdet : (D.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0)
    {γ δ : Dual ℂ (J → ℂ)}
    (hγδ : ∀ k, γ ((ofDetNeZero D hdet).coroot k) = δ ((ofDetNeZero D hdet).coroot k)) : γ = δ := by
  refine LinearMap.pi_ext fun k x => ?_
  have hx : (Pi.single k x : J → ℂ) = x • (ofDetNeZero D hdet).coroot k := by
    rw [ofDetNeZero_coroot, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hx, map_smul, map_smul, hγδ]

/-- In type `A₁`, on the standard realization, the simple reflection is `γ ↦ -γ`. -/
theorem simpleReflection_typeA_one (γ : Dual ℂ (Fin 1 → ℂ)) :
    (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).simpleReflection 0 γ = -γ := by
  refine ofDetNeZero_ext (CartanDatum.typeA 1) det_typeA_one_ne_zero fun k => ?_
  fin_cases k
  simp only [simpleReflection_apply_coroot, LinearMap.neg_apply]
  simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  ring

/-- The Weyl group of type `A₁`, on the standard realization, has the two elements `1` and
`-1`. -/
theorem mem_weylGroup_typeA_one (s : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ)) :
    s ∈ (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weylGroup ↔
      s = 1 ∨ s = LinearEquiv.neg ℂ := by
  have hneg : (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).simpleReflectionEquiv 0 =
      LinearEquiv.neg ℂ :=
    LinearEquiv.ext simpleReflection_typeA_one
  have hi : ∀ i : Fin 1,
      (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).simpleReflectionEquiv i =
        LinearEquiv.neg ℂ := by
    intro i
    fin_cases i
    exact hneg
  have hnn : (LinearEquiv.neg ℂ : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ)) *
      LinearEquiv.neg ℂ = 1 :=
    LinearEquiv.ext fun γ => neg_neg γ
  constructor
  · intro hs
    refine (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weylGroup_induction
      (P := fun w => w = 1 ∨ w = LinearEquiv.neg ℂ) (Or.inl rfl) ?_ hs
    rintro i w (rfl | rfl)
    · right
      rw [mul_one, hi]
    · left
      rw [hi, hnn]
  · rintro (rfl | rfl)
    · exact one_mem _
    · rw [← hneg]
      exact simpleReflectionEquiv_mem_weylGroup _ 0

/-- In type `A₁` the automorphism `-1` of the dual is not the identity. -/
theorem neg_ne_one_typeA_one :
    (LinearEquiv.neg ℂ : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ)) ≠ 1 := by
  intro h1
  have h2 := congrArg (fun w : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ) =>
    w (LinearMap.proj 0) (Pi.single 0 1)) h1
  simp at h2
  norm_num at h2

/-- The multiplication by `2` is not in the Weyl group of type `A₁`. -/
theorem smul_two_notMem_weylGroup_typeA_one :
    LinearEquiv.smulOfNeZero ℂ (Dual ℂ (Fin 1 → ℂ)) (2 : ℂ) two_ne_zero ∉
      (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weylGroup := by
  rw [mem_weylGroup_typeA_one]
  rintro (h1 | h1)
  · have h2 := congrArg (fun w : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ) =>
      w (LinearMap.proj 0) (Pi.single 0 1)) h1
    simp at h2
  · have h2 := congrArg (fun w : Dual ℂ (Fin 1 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 1 → ℂ) =>
      w (LinearMap.proj 0) (Pi.single 0 1)) h1
    simp at h2
    norm_num at h2

/-- In type `B₂`, on the standard realization, the square of `s_0 s_1` is `-1`: the product
`s_0 s_1` has order four. -/
theorem simpleReflection_typeB2 (γ : Dual ℂ (Fin 2 → ℂ)) :
    (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).simpleReflection 0
      ((ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).simpleReflection 1
        ((ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).simpleReflection 0
          ((ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).simpleReflection 1 γ))) = -γ := by
  refine ofDetNeZero_ext CartanDatum.typeB2 det_typeB2_ne_zero fun k => ?_
  fin_cases k
  · simp only [simpleReflection_apply_coroot, LinearMap.neg_apply]
    simp [CartanDatum.typeB2, CartanMatrix.B]
    ring
  · simp only [simpleReflection_apply_coroot, LinearMap.neg_apply]
    simp [CartanDatum.typeB2, CartanMatrix.B]
    ring

/-- In type `B₂` the automorphism `-1` of the dual is in the Weyl group. -/
theorem neg_mem_weylGroup_typeB2 :
    LinearEquiv.neg ℂ ∈ (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).weylGroup := by
  have h : ((ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).simpleReflectionEquiv 0 *
      (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).simpleReflectionEquiv 1) ^ 2 =
      LinearEquiv.neg ℂ := by
    rw [pow_two]
    exact LinearEquiv.ext simpleReflection_typeB2
  rw [← h]
  exact pow_mem (mul_mem (simpleReflectionEquiv_mem_weylGroup _ 0)
    (simpleReflectionEquiv_mem_weylGroup _ 1)) 2

/-- The Weyl group of the affine Cartan matrix `A₁⁽¹⁾` is infinite. -/
theorem infinite_weylGroup_affineSpace :
    (affineSpace.weylGroup : Set (Dual ℂ (Fin 3 → ℂ) ≃ₗ[ℂ] Dual ℂ (Fin 3 → ℂ))).Infinite :=
  affineSpace.infinite_weylGroup (i := 0) (j := 1) (by decide) (by decide)

end Examples

end Realization

end QuantumGroup
