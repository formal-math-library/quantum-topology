import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.TensorCat.Modular
import Mathlib.Analysis.Complex.Basic

/-!
# The semion and the fermion

Two braided categories of graded vector spaces of the group with two elements over the complex
numbers, each with two classes of simple objects, the unit object and an invertible object `g`
of order two.

* The semion: the associator scalar is `-1` on `(g, g, g)` and the braiding of `g` with itself
  is the imaginary unit.  With the twist `θ_g = i` it is a modular category; its matrix
  `(s_{a^*, b})` has rows `1, 1` and `1, -1`.
* The fermion (super vector spaces): the associator is trivial and the braiding of `g` with
  itself is `-1`.  It is symmetric, hence not modular; all entries `s_{a^*, b}` are `1`.

## Main declarations

* `TensorCat.VecG.semion`, `TensorCat.VecG.fermion`: the two abelian 3-cocycles.
* `TensorCat.VecG.isModular_semion`, `TensorCat.VecG.not_isModular_fermion`.
* `TensorCat.VecG.twistScalar_semionClass`,
  `TensorCat.VecG.endScalar_sPairing_rightDual_semionClass`: the twists and the entries
  `s_{a^*, b}` of the semion.
* `TensorCat.VecG.endScalar_sPairing_rightDual_fermion`: the entries `s_{a^*, b}` of the
  fermion.
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory Matrix groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The generator of the group with two elements. -/
def genTwo : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The imaginary unit as a unit of the complex numbers. -/
noncomputable def imagUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem eq_one_or_eq_genTwo (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = genTwo := by
  revert a
  decide

theorem one_ne_genTwo : (1 : Multiplicative (ZMod 2)) ≠ genTwo := by decide

theorem genTwo_mul_genTwo : genTwo * genTwo = 1 := by decide

theorem genTwo_inv : genTwo⁻¹ = genTwo := by decide

/-! ### The semion -/

theorem semion_isAbelianMulCocycle₃ :
    IsAbelianMulCocycle₃
      (fun a b c : Multiplicative (ZMod 2) =>
        if a = genTwo ∧ b = genTwo ∧ c = genTwo then (-1 : ℂˣ) else 1)
      (fun a b : Multiplicative (ZMod 2) => if a = genTwo ∧ b = genTwo then imagUnit else 1) := by
  have hc := eq_one_or_eq_genTwo
  have hg := genTwo_mul_genTwo
  have hne := one_ne_genTwo
  have hi : imagUnit * imagUnit = -1 := by
    apply Units.ext
    simp [imagUnit]
  have hs : (-1 : ℂˣ) * -1 = 1 := by simp
  rw [← hi] at hs ⊢
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;> rcases hc g₄ with rfl | rfl <;>
      simp [hg, hne, hs]
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;>
      simp [hg, hne]
    simp only [mul_assoc]
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;>
      simp [hg, hne]
    rw [← mul_inv, ← mul_inv, hs, inv_one]

/-- The semion: the abelian 3-cocycle on the group with two elements whose associator scalar
is `-1` on the triple of generators and whose braiding scalar is the imaginary unit on the
pair of generators. -/
noncomputable def semion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  ⟨(fun a b c => if a = genTwo ∧ b = genTwo ∧ c = genTwo then -1 else 1,
    fun a b => if a = genTwo ∧ b = genTwo then imagUnit else 1), semion_isAbelianMulCocycle₃⟩

theorem semion_braid (a b : Multiplicative (ZMod 2)) :
    semion.1.2 a b = if a = genTwo ∧ b = genTwo then imagUnit else 1 := rfl

/-- The type of the classes of simple objects of the semion category. -/
abbrev SemionClass : Type _ := SimpleClass (VecG ℂ (toCocycle semion))

/-- The class of the one-dimensional object of degree `g` of the semion category. -/
noncomputable def semionClass (g : Multiplicative (ZMod 2)) : SemionClass :=
  simpleClassEquiv ℂ (toCocycle semion) g

theorem semionClass_surjective : Function.Surjective semionClass :=
  (simpleClassEquiv ℂ (toCocycle semion)).surjective

theorem semionClass_injective : Function.Injective semionClass :=
  (simpleClassEquiv ℂ (toCocycle semion)).injective

/-- The two classes of simple objects of the semion category, as a finite type. -/
noncomputable abbrev fintypeSemionClass : Fintype SemionClass :=
  Fintype.ofEquiv _ (simpleClassEquiv ℂ (toCocycle semion))

/-- The semion category is modular. -/
theorem isModular_semion : IsModular ℂ (twist semion) := by
  refine ⟨⟨inferInstance, isRibbon_twist semion⟩, inferInstance,
    (nondegenerate_endScalar_sPairing_twist_iff semion).2 fun g hg => ?_⟩
  rcases eq_one_or_eq_genTwo g with rfl | rfl
  · rfl
  · exfalso
    have h := hg genTwo
    rw [semion_braid, if_pos ⟨rfl, rfl⟩] at h
    have h2 := congrArg Units.val h
    simp [imagUnit] at h2
    norm_num at h2

/-- The twists of the semion category: `1` on the unit object and `i` on the semion. -/
theorem twistScalar_semionClass (g : Multiplicative (ZMod 2)) :
    twistScalar ℂ (twist semion) (semionClass g).out = if g = genTwo then Complex.I else 1 := by
  rw [twistScalar, semionClass, endScalar_twist_out, semion_braid]
  by_cases hg : g = genTwo
  · rw [if_pos ⟨hg, hg⟩, if_pos hg]
    rfl
  · rw [if_neg (fun h => hg h.1), if_neg hg]
    rfl

/-- The entries `s_{a^*, b}` of the semion category: `-1` on the pair of semions and `1`
elsewhere. -/
theorem endScalar_sPairing_rightDual_semionClass (g h : Multiplicative (ZMod 2)) :
    endScalar ℂ (sPairing (twist semion) ((semionClass g).out)ᘁ (semionClass h).out) =
      if g = genTwo ∧ h = genTwo then -1 else 1 := by
  rw [semionClass, semionClass, endScalar_sPairing_twist_rightDual_out, semion_braid,
    semion_braid]
  rcases eq_one_or_eq_genTwo g with rfl | rfl <;> rcases eq_one_or_eq_genTwo h with rfl | rfl <;>
    simp [one_ne_genTwo, genTwo_inv, imagUnit]

/-! ### The fermion -/

theorem fermion_isAbelianMulCocycle₃ :
    IsAbelianMulCocycle₃
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ)
      (fun a b : Multiplicative (ZMod 2) =>
        if a = genTwo ∧ b = genTwo then (-1 : ℂˣ) else 1) := by
  have hc := eq_one_or_eq_genTwo
  have hg := genTwo_mul_genTwo
  have hne := one_ne_genTwo
  rw [isAbelianMulCocycle₃_one_left_iff]
  constructor <;> intro a b d <;> rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    rcases hc d with rfl | rfl <;> simp [hg, hne]

/-- The fermion, or super vector spaces: the abelian 3-cocycle on the group with two elements
with trivial associator and braiding scalar `-1` on the pair of generators. -/
noncomputable def fermion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  ⟨(1, fun a b => if a = genTwo ∧ b = genTwo then -1 else 1), fermion_isAbelianMulCocycle₃⟩

theorem fermion_braid (a b : Multiplicative (ZMod 2)) :
    fermion.1.2 a b = if a = genTwo ∧ b = genTwo then -1 else 1 := rfl

/-- The double braiding of super vector spaces is trivial. -/
theorem fermion_pairing (g h : Multiplicative (ZMod 2)) :
    fermion.1.2 g h * fermion.1.2 h g = 1 := by
  rw [fermion_braid, fermion_braid]
  by_cases hg : g = genTwo ∧ h = genTwo
  · rw [if_pos hg, if_pos hg.symm]
    simp
  · rw [if_neg hg, if_neg fun h' => hg h'.symm, one_mul]

/-- The type of the classes of simple objects of super vector spaces. -/
abbrev FermionClass : Type _ := SimpleClass (VecG ℂ (toCocycle fermion))

/-- The two classes of simple objects of super vector spaces, as a finite type. -/
noncomputable abbrev fintypeFermionClass : Fintype FermionClass :=
  Fintype.ofEquiv _ (simpleClassEquiv ℂ (toCocycle fermion))

/-- The two classes of simple objects of super vector spaces are distinct. -/
theorem simpleClassEquiv_fermion_one_ne_genTwo :
    simpleClassEquiv ℂ (toCocycle fermion) 1 ≠ simpleClassEquiv ℂ (toCocycle fermion) genTwo :=
  fun h => one_ne_genTwo ((simpleClassEquiv ℂ (toCocycle fermion)).injective h)

/-- Super vector spaces are not modular. -/
theorem not_isModular_fermion : ¬ IsModular ℂ (twist fermion) := by
  rintro ⟨-, _, h⟩
  exact one_ne_genTwo
    (((nondegenerate_endScalar_sPairing_twist_iff fermion).1 h) genTwo
      fun x => fermion_pairing genTwo x).symm

/-- All entries `s_{a^*, b}` of super vector spaces are `1`. -/
theorem endScalar_sPairing_rightDual_fermion (a b : FermionClass) :
    endScalar ℂ (sPairing (twist fermion) (a.out)ᘁ b.out) = 1 := by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv ℂ (toCocycle fermion)).surjective a
  obtain ⟨h, rfl⟩ := (simpleClassEquiv ℂ (toCocycle fermion)).surjective b
  rw [endScalar_sPairing_twist_rightDual_out, ← Units.val_mul, fermion_pairing, Units.val_one]

end VecG

end TensorCat
