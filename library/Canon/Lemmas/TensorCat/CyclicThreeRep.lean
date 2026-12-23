/-
Representations of the group of order three over a field with a primitive cube root of unity:
the decomposition into eigenspaces of the generator, a grading of the category by the group.
-/
import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Representations of the group of order three

Let `k` be a field in which `3 ≠ 0`, with an element `ζ` such that `ζ ^ 2 + ζ + 1 = 0` (a primitive
cube root of unity), and let `G = Multiplicative (ZMod 3)` be the group of order three. The
generator acts on every finite-dimensional representation `X` with cube `1`, so `X` is the direct
sum of the eigenspaces of the generator for the eigenvalues `1`, `ζ`, `ζ ^ 2`.

* `TensorCat.CyclicThree.eigenComponent ζ a`: the representations on which the generator acts by
  the scalar `ζ ^ a`.
* `TensorCat.CyclicThree.eigenIso`: a representation is the biproduct of its three eigenspaces.
* `TensorCat.CyclicThree.eigenGrading`: the components `eigenComponent ζ a` form a grading of the
  monoidal category `FDRep k G` by the group `G`.
* `TensorCat.CyclicThree.exists_mem_eigenComponent_not_isZero`: no component is zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TensorCat.CyclicThree

/-- The generator of the group of order three. -/
def gen : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- The exponent `0`, `1` or `2` of an element of the group of order three. -/
def expo (g : Multiplicative (ZMod 3)) : ℕ := (Multiplicative.toAdd g).val

/-- The cube of the generator of the group of order three is `1`. -/
theorem gen_mul_gen_mul_gen : gen * gen * gen = 1 := by decide

/-- The exponent of the generator is `1`. -/
theorem expo_gen : expo gen = 1 := by decide

/-- The elements of the group of order three are `1`, `gen` and `gen * gen`. -/
theorem univ_eq : (Finset.univ : Finset (Multiplicative (ZMod 3))) = {1, gen, gen * gen} := by
  decide

section Scalars

variable {k : Type*} [Field k] {ζ : k}

/-- An element `ζ` with `ζ ^ 2 + ζ + 1 = 0` satisfies `ζ ^ 3 = 1`. -/
theorem pow_three (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

/-- Powers of a cube root of unity depend on the exponent modulo three. -/
theorem pow_congr (hζ : ζ ^ 2 + ζ + 1 = 0) {m n : ℕ} (h : m % 3 = n % 3) : ζ ^ m = ζ ^ n := by
  rw [pow_eq_pow_mod m (pow_three hζ), pow_eq_pow_mod n (pow_three hζ), h]

/-- The sum `1 + ζ ^ m + ζ ^ (2 m)` is `3` if three divides `m` and `0` otherwise. -/
theorem one_add_pow_add_pow (hζ : ζ ^ 2 + ζ + 1 = 0) (m : ℕ) :
    1 + ζ ^ m + ζ ^ (2 * m) = if m % 3 = 0 then 3 else 0 := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h | h | h
  · rw [if_pos h, pow_congr hζ (n := 0) (by omega), pow_congr hζ (m := 2 * m) (n := 0) (by omega)]
    norm_num
  · rw [if_neg (by omega), pow_congr hζ (n := 1) (by omega),
      pow_congr hζ (m := 2 * m) (n := 2) (by omega)]
    linear_combination hζ
  · rw [if_neg (by omega), pow_congr hζ (n := 2) (by omega),
      pow_congr hζ (m := 2 * m) (n := 1) (by omega)]
    linear_combination hζ

/-- The three powers `1`, `ζ`, `ζ ^ 2` are different. -/
theorem pow_ne_pow (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0) {m n : ℕ} (h : m % 3 ≠ n % 3) :
    ζ ^ m ≠ ζ ^ n := fun he => by
  have h1 : ζ ^ (m + 2 * n) = 1 := by
    rw [pow_add, he, ← pow_add, pow_congr hζ (n := 0) (by omega), pow_zero]
  have h2 := one_add_pow_add_pow hζ (m + 2 * n)
  rw [if_neg (by omega), pow_mul', h1] at h2
  exact h3 (by linear_combination h2)

end Scalars

variable {k : Type} [Field k] (ζ : k)

/-- The representations of the group of order three on which the generator acts by the scalar
`ζ ^ a`, for `a = 0, 1, 2`. -/
def eigenComponent (a : Multiplicative (ZMod 3)) :
    ObjectProperty (FDRep k (Multiplicative (ZMod 3))) :=
  fun X => Action.ρ X gen = ζ ^ expo a • 𝟙 X.V

variable {ζ} in
/-- A representation lies in `eigenComponent ζ a` exactly when the generator acts on it by the
scalar `ζ ^ expo a`. -/
theorem eigenComponent_iff {a : Multiplicative (ZMod 3)} {X : FDRep k (Multiplicative (ZMod 3))} :
    eigenComponent ζ a X ↔ FDRep.ρ X gen = ζ ^ expo a • LinearMap.id := by
  refine ⟨fun h => ?_, fun h => FGModuleCat.hom_ext ?_⟩
  · rw [← FDRep.hom_hom_action_ρ, h]; rfl
  · rw [FDRep.hom_hom_action_ρ, h]; rfl

variable (X : FDRep k (Multiplicative (ZMod 3)))

/-- The actions of two elements of the group of order three on a representation commute. -/
theorem ρ_comm (g h : Multiplicative (ZMod 3)) (v : X) :
    FDRep.ρ X g (FDRep.ρ X h v) = FDRep.ρ X h (FDRep.ρ X g v) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]

/-- The cube of the action of the generator on a representation is the identity. -/
theorem ρ_gen_cube (v : X) : FDRep.ρ X gen (FDRep.ρ X gen (FDRep.ρ X gen v)) = v := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, gen_mul_gen_mul_gen,
    map_one, Module.End.one_apply]

/-- The eigenspace of the generator for the eigenvalue `ζ ^ a`. -/
def eigenspace (a : Multiplicative (ZMod 3)) : Submodule k X :=
  LinearMap.ker (FDRep.ρ X gen - ζ ^ expo a • LinearMap.id)

variable {ζ X} in
/-- A vector lies in `eigenspace ζ X a` exactly when the generator multiplies it by `ζ ^ expo a`. -/
theorem mem_eigenspace {a : Multiplicative (ZMod 3)} {v : X} :
    v ∈ eigenspace ζ X a ↔ FDRep.ρ X gen v = ζ ^ expo a • v := by
  simp [eigenspace, sub_eq_zero]

variable {ζ X} in
/-- Every element of the group maps each eigenspace of the generator into itself. -/
theorem ρ_mem_eigenspace {a : Multiplicative (ZMod 3)} (g : Multiplicative (ZMod 3)) {v : X}
    (hv : v ∈ eigenspace ζ X a) : FDRep.ρ X g v ∈ eigenspace ζ X a := by
  rw [mem_eigenspace] at hv ⊢
  rw [ρ_comm, hv, map_smul]

/-- The action of the group on an eigenspace of the generator. -/
def eigenRep (a : Multiplicative (ZMod 3)) :
    Representation k (Multiplicative (ZMod 3)) (eigenspace ζ X a) where
  toFun g := (FDRep.ρ X g).restrict fun _ hv => ρ_mem_eigenspace g hv
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- An eigenspace of the generator, as a representation. -/
abbrev eigenObj (a : Multiplicative (ZMod 3)) : FDRep k (Multiplicative (ZMod 3)) :=
  FDRep.of (eigenRep ζ X a)

/-- The representation `eigenObj ζ X a` lies in `eigenComponent ζ a`. -/
theorem eigenObj_mem (a : Multiplicative (ZMod 3)) : eigenComponent ζ a (eigenObj ζ X a) := by
  rw [eigenComponent_iff]
  ext ⟨v, hv⟩
  simp [eigenRep, mem_eigenspace.1 hv]

/-- The projector of a representation onto an eigenspace of the generator `T`:
`(1 + c ^ 2 T + c T ^ 2) / 3` for the eigenvalue `c = ζ ^ a`. -/
def eigenProj (a : Multiplicative (ZMod 3)) : X →ₗ[k] X :=
  (3 : k)⁻¹ • (LinearMap.id + (ζ ^ expo a) ^ 2 • FDRep.ρ X gen +
    ζ ^ expo a • (FDRep.ρ X gen ∘ₗ FDRep.ρ X gen))

/-- The projector `eigenProj ζ X a` takes `v` to `(v + c ^ 2 • T v + c • T (T v)) / 3`, where `T` is
the action of the generator and `c = ζ ^ expo a`. -/
theorem eigenProj_apply (a : Multiplicative (ZMod 3)) (v : X) :
    eigenProj ζ X a v = (3 : k)⁻¹ • (v + (ζ ^ expo a) ^ 2 • FDRep.ρ X gen v +
      ζ ^ expo a • FDRep.ρ X gen (FDRep.ρ X gen v)) := rfl

variable {ζ}

/-- The values of `eigenProj ζ X a` lie in `eigenspace ζ X a`. -/
theorem eigenProj_mem (hζ : ζ ^ 2 + ζ + 1 = 0) (a : Multiplicative (ZMod 3)) (v : X) :
    eigenProj ζ X a v ∈ eigenspace ζ X a := by
  rw [mem_eigenspace, eigenProj_apply]
  simp only [map_smul, map_add, ρ_gen_cube]
  have hc : (ζ ^ expo a) ^ 3 = 1 := by rw [← pow_mul, pow_congr hζ (n := 0) (by omega), pow_zero]
  generalize ζ ^ expo a = c at hc
  generalize FDRep.ρ X gen (FDRep.ρ X gen v) = u
  generalize FDRep.ρ X gen v = w
  have key : c • (3 : k)⁻¹ • (v + c ^ 2 • w + c • u) =
      (3 : k)⁻¹ • (c • v + c ^ 3 • w + c ^ 2 • u) := by module
  rw [key, hc]
  module

/-- The projector `eigenProj ζ X a` commutes with the action of every element of the group. -/
theorem eigenProj_ρ (a g : Multiplicative (ZMod 3)) (v : X) :
    eigenProj ζ X a (FDRep.ρ X g v) = FDRep.ρ X g (eigenProj ζ X a v) := by
  simp only [eigenProj_apply, map_smul, map_add, ρ_comm X gen g]

/-- On `eigenspace ζ X a` the projector `eigenProj ζ X b` is the identity if `a = b` and zero
otherwise. -/
theorem eigenProj_of_mem (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0)
    {a b : Multiplicative (ZMod 3)} {v : X} (hv : v ∈ eigenspace ζ X a) :
    eigenProj ζ X b v = if a = b then v else 0 := by
  rw [mem_eigenspace] at hv
  have h1 : eigenProj ζ X b v =
      ((3 : k)⁻¹ * (1 + ζ ^ (2 * expo b + expo a) + ζ ^ (2 * (2 * expo b + expo a)))) • v := by
    rw [eigenProj_apply, hv, map_smul, hv,
      pow_congr hζ (m := 2 * (2 * expo b + expo a)) (n := expo b + 2 * expo a) (by omega)]
    simp only [pow_add, pow_mul']
    module
  have h2 : ∀ a b : Multiplicative (ZMod 3), (2 * expo b + expo a) % 3 = 0 ↔ a = b := by decide
  replace h2 := h2 a b
  rw [h1, one_add_pow_add_pow hζ]
  by_cases hab : a = b
  · rw [if_pos (h2.2 hab), if_pos hab, inv_mul_cancel₀ h3, one_smul]
  · rw [if_neg (fun h => hab (h2.1 h)), if_neg hab, mul_zero, zero_smul]

/-- The three projectors `eigenProj ζ X a` add up to the identity. -/
theorem sum_eigenProj (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0) (v : X) :
    ∑ a, eigenProj ζ X a v = v := by
  have e1 : expo 1 = 0 := by decide
  have e2 : expo (gen * gen) = 2 := by decide
  have h1 : (1 : Multiplicative (ZMod 3)) ∉ ({gen, gen * gen} : Finset _) := by decide
  have h2 : gen ∉ ({gen * gen} : Finset (Multiplicative (ZMod 3))) := by decide
  rw [univ_eq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [eigenProj_apply, e1, e2, expo_gen, pow_zero, pow_one, one_pow, one_smul]
  generalize FDRep.ρ X gen (FDRep.ρ X gen v) = u
  generalize FDRep.ρ X gen v = w
  have s1 : (3 : k)⁻¹ * 3 = 1 := inv_mul_cancel₀ h3
  have s2 : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 = 0 := by linear_combination (ζ ^ 2 - ζ + 1) * hζ
  have s3 : 1 + ζ + ζ ^ 2 = 0 := by linear_combination hζ
  have key : (3 : k)⁻¹ • (v + w + u) + ((3 : k)⁻¹ • (v + ζ ^ 2 • w + ζ • u) +
      (3 : k)⁻¹ • (v + (ζ ^ 2) ^ 2 • w + ζ ^ 2 • u)) =
      ((3 : k)⁻¹ * 3) • v + ((3 : k)⁻¹ * (1 + ζ ^ 2 + (ζ ^ 2) ^ 2)) • w +
        ((3 : k)⁻¹ * (1 + ζ + ζ ^ 2)) • u := by module
  rw [key, s1, s2, s3, mul_zero, zero_smul, zero_smul, add_zero, add_zero, one_smul]

/-- The projection of a representation onto an eigenspace of the generator. -/
def eigenProjHom (hζ : ζ ^ 2 + ζ + 1 = 0) (a : Multiplicative (ZMod 3)) : X ⟶ eigenObj ζ X a where
  hom := FGModuleCat.ofHom (LinearMap.codRestrict _ (eigenProj ζ X a) (eigenProj_mem X hζ a))
  comm g := FGModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext (eigenProj_ρ X a g v)

variable (ζ) in
/-- The inclusion of an eigenspace of the generator. -/
def eigenInclHom (a : Multiplicative (ZMod 3)) : eigenObj ζ X a ⟶ X where
  hom := FGModuleCat.ofHom (eigenspace ζ X a).subtype
  comm _ := FGModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

/-- The inclusion of the eigenspace of `a` followed by the projection onto the eigenspace of `b` is
the identity if `a = b` and zero otherwise. -/
theorem eigenInclHom_eigenProjHom (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0)
    (a b : Multiplicative (ZMod 3)) :
    eigenInclHom ζ X a ≫ eigenProjHom X hζ b = if h : a = b then eqToHom (by rw [h]) else 0 := by
  split_ifs with h
  · subst h
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_))
    exact (eigenProj_of_mem X hζ h3 hv).trans (if_pos rfl)
  · refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_))
    exact (eigenProj_of_mem X hζ h3 hv).trans (if_neg h)

variable [HasFiniteBiproducts (FDRep k (Multiplicative (ZMod 3)))]

/-- A representation of the group of order three is the biproduct of the three eigenspaces of the
generator. -/
def eigenIso (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0) :
    X ≅ ⨁ fun i : (Finset.univ : Finset (Multiplicative (ZMod 3))) => eigenObj ζ X i.1 where
  hom := biproduct.lift fun i => eigenProjHom X hζ i.1
  inv := biproduct.desc fun i => eigenInclHom ζ X i.1
  hom_inv_id := by
    rw [biproduct.lift_desc,
      Finset.sum_coe_sort Finset.univ fun a => eigenProjHom X hζ a ≫ eigenInclHom ζ X a]
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    rw [Action.sum_hom]
    exact (sum_eigenProj X hζ h3 v)
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
      biproduct.ι_π, eigenInclHom_eigenProjHom X hζ h3]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, Subtype.coe_ne_coe.2 h]

open ZeroObject in
/-- The grading of the representations of the group of order three by the eigenvalue of the
generator: the component of `a` consists of the representations on which the generator acts by
`ζ ^ a`. -/
def eigenGrading (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0) :
    GroupGrading (Multiplicative (ZMod 3)) (FDRep k (Multiplicative (ZMod 3))) where
  component := eigenComponent ζ
  isClosedUnderIsomorphisms a := ⟨fun {X Y} e hX => by
    have h := e.inv.comm gen
    calc Action.ρ Y gen = Action.ρ Y gen ≫ e.inv.hom ≫ e.hom.hom := by
          rw [← Action.comp_hom, e.inv_hom_id, Action.id_hom, Category.comp_id]
      _ = ζ ^ expo a • 𝟙 Y.V := by
          rw [← Category.assoc, h, hX, Category.assoc, Linear.smul_comp, Category.id_comp,
            Linear.comp_smul, ← Action.comp_hom, e.inv_hom_id, Action.id_hom]⟩
  containsZero _ :=
    ⟨⟨0, isZero_zero _, ((Action.forget _ _).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
  hom_eq_zero {a b} hab {X Y} hX hY f := by
    have h := f.comm gen
    rw [hX, hY, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h
    have h' : (ζ ^ expo a - ζ ^ expo b) • f.hom = 0 := by rw [sub_smul, h, sub_self]
    have hne : ∀ a b : Multiplicative (ZMod 3), a ≠ b → expo a % 3 ≠ expo b % 3 := by decide
    exact Action.Hom.ext (((smul_eq_zero.1 h').resolve_left
      (sub_ne_zero.2 (pow_ne_pow hζ h3 (hne a b hab)))).trans Action.zero_hom.symm)
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => eigenObj ζ X i.1, fun i => eigenObj_mem ζ X i.1, ⟨eigenIso X hζ h3⟩⟩
  tensor_mem {a b X Y} hX hY := by
    have hab : ∀ a b : Multiplicative (ZMod 3), (expo a + expo b) % 3 = expo (a * b) % 3 := by
      decide
    change Action.ρ (X ⊗ Y) gen = ζ ^ expo (a * b) • 𝟙 (X.V ⊗ Y.V)
    rw [Action.tensor_ρ, hX, hY, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      ← MonoidalCategory.tensorHom_def, id_tensorHom_id, ← pow_add, pow_congr hζ (hab a b)]

/-- The components of `eigenGrading` are the properties `eigenComponent ζ`. -/
@[simp]
theorem eigenGrading_component (hζ : ζ ^ 2 + ζ + 1 = 0) (h3 : (3 : k) ≠ 0) :
    (eigenGrading hζ h3).component = eigenComponent ζ := rfl

variable (ζ) in
/-- The line on which the element `g` of the group of order three acts by `ζ ^ (a g)`. -/
def character (hζ : ζ ^ 2 + ζ + 1 = 0) (a : Multiplicative (ZMod 3)) :
    Representation k (Multiplicative (ZMod 3)) k where
  toFun g := ζ ^ (expo a * expo g) • LinearMap.id
  map_one' := by
    have h : ∀ a : Multiplicative (ZMod 3), expo a * expo 1 = 0 := by decide
    rw [h a, pow_zero, one_smul]; rfl
  map_mul' g h := by
    have hm : ∀ a g h : Multiplicative (ZMod 3),
        (expo a * expo (g * h)) % 3 = (expo a * expo g + expo a * expo h) % 3 := by decide
    ext
    simp [pow_congr hζ (hm a g h), pow_add, mul_comm]

omit [HasFiniteBiproducts (FDRep k (Multiplicative (ZMod 3)))] in
/-- No component of the grading by the eigenvalue of the generator is zero: the component of `a`
contains the line on which the generator acts by `ζ ^ a`. -/
theorem exists_mem_eigenComponent_not_isZero (hζ : ζ ^ 2 + ζ + 1 = 0)
    (a : Multiplicative (ZMod 3)) :
    ∃ X : FDRep k (Multiplicative (ZMod 3)), eigenComponent ζ a X ∧ ¬ IsZero X :=
  ⟨FDRep.of (character ζ hζ a), eigenComponent_iff.2 (by
      change ζ ^ (expo a * expo gen) • LinearMap.id = _
      rw [expo_gen, mul_one]), fun h => by
    have h' := (IsZero.iff_id_eq_zero _).1 ((Action.forget _ _).map_isZero h)
    exact one_ne_zero (α := k) (congrArg (fun f => f.hom.hom (1 : k)) h')⟩

end TensorCat.CyclicThree
