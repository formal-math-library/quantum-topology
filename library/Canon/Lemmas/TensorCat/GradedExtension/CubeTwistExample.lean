/-
A class of degree three that is not its own negative.
-/
import Canon.Lemmas.GroupCohomology.NormalisedThreeCocycle
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A class of degree three that is not its own negative

* `TensorCat.CubeTwistExample.cube`: the unital 3-cocycle of the group of order three that sends
  `a`, `b`, `c` to the power `a` of a primitive cube root of unity when `b + c` carries, and to `1`
  otherwise; `cube_class_ne_neg`: its class is not its own negative.
-/

noncomputable section

namespace TensorCat.CubeTwistExample

open CategoryTheory groupCohomology

/-- The group of order three. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- A primitive cube root of unity. -/
def root : rootsOfUnity 3 ℂ :=
  (Complex.isPrimitiveRoot_exp 3 three_ne_zero).toRootsOfUnity

/-- The exponent of the cocycle: `a` when `b + c` carries, and `0` otherwise. -/
def exponent (a b c : Z3) : ZMod 3 :=
  if 3 ≤ b.toAdd.val + c.toAdd.val then a.toAdd else 0

/-- The cocycle of the carry. -/
def cube (a b c : Z3) : ℂˣ :=
  AddChar.zmodChar 3 root.2 (exponent a b c)

theorem cube_eq_one {a b c : Z3} (h : exponent a b c = 0) : cube a b c = 1 :=
  (congrArg _ h).trans (AddChar.map_zero_eq_one _)

theorem isUnitalCocycle_cube : IsUnitalCocycle cube where
  isCocycle := fun a b c d => by
    simp only [cube, ← AddChar.map_add_eq_mul]
    refine congrArg _ ?_
    revert a b c d
    decide
  map_one_left g h := cube_eq_one (by revert g h; decide)
  map_one_mid g h := cube_eq_one (by revert g h; decide)
  map_one_right g h := cube_eq_one (by revert g h; decide)

/-- The class of the cocycle is not its own negative. -/
theorem cube_class_ne_neg :
    π (unitsModule ℂ Z3) 3 (mkCocycle₃ cube isUnitalCocycle_cube.isCocycle) ≠
      -π (unitsModule ℂ Z3) 3 (mkCocycle₃ cube isUnitalCocycle_cube.isCocycle) := by
  intro h
  have hc := isUnitalCocycle_cube.isCocycle
  have h1 : IsMulCocycle₃B fun _ _ _ : Z3 => (1 : ℂˣ) := fun _ _ _ _ => by simp
  have h0 : π (unitsModule ℂ Z3) 3 (mkCocycle₃ _ h1) = 0 := by
    have e : mkCocycle₃ (k := ℂ) (fun _ _ _ : Z3 => (1 : ℂˣ)) h1 = 0 := by
      refine (ModuleCat.mono_iff_injective (iCocycles (unitsModule ℂ Z3) 3)).1 inferInstance ?_
      funext v
      rw [iCocycles_mkCocycle₃, map_zero]
      rfl
    rw [e, map_zero]
  have h2 := (π_mkCocycle₃_mul hc hc).trans (eq_neg_iff_add_eq_zero.1 h)
  obtain ⟨ψ, hψ⟩ := (π_mkCocycle₃_eq_iff h1 (hc.mul hc)).1 (h0.trans h2.symm)
  let g : Z3 := Multiplicative.ofAdd 1
  have a : cube g 1 g * cube g 1 g = _ := hψ g 1 g
  have b : cube g g g * cube g g g = _ := hψ g g g
  have c : cube g (g * g) g * cube g (g * g) g = _ := hψ g (g * g) g
  have hg : g * (g * g) = 1 := by decide
  rw [cube_eq_one (by decide)] at a b
  rw [mul_assoc g g g, hg] at c
  simp only [one_mul, mul_one] at a b c
  have e : cube g (g * g) g * cube g (g * g) g = 1 := by
    refine Additive.ofMul.injective ?_
    have a' := congrArg Additive.ofMul a
    have b' := congrArg Additive.ofMul b
    have c' := congrArg Additive.ofMul c
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at a' b' c' ⊢
    linear_combination (norm := abel) a' + b' + c'
  have hv : cube g (g * g) g = root.1 := (congrArg (AddChar.zmodChar 3 root.2)
    (by decide : exponent g (g * g) g = 1)).trans ((AddChar.zmodChar_apply _ _).trans (pow_one _))
  have hr := Complex.isPrimitiveRoot_exp 3 three_ne_zero
  refine hr.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num) ?_
  rw [← hr.val_toRootsOfUnity_coe, pow_two]
  exact congrArg Units.val (hv ▸ e)

end TensorCat.CubeTwistExample

end
