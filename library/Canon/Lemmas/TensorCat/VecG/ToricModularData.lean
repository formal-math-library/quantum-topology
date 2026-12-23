import Canon.TensorCat.ToricCode
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# The modular data of the toric code

The toric code is the category of complex vector spaces graded by `ℤ/2 × ℤ/2` with the braiding
of the bicharacter `c ((a, b), (a', b')) = (-1)^(a b')` and the twist `θ_g = c (g, g)`.  It is
modular; in the order `1`, `e`, `m`, `ε` of the degrees `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`
its S-matrix `TensorCat.dualSMatrix` has entries `(-1)^(a b' + a' b)` and its T-matrix
`TensorCat.twistMatrix` is `diag (1, 1, 1, -1)`, of order two.

* `TensorCat.VecG.isModular_toricCode`: the toric code is modular.
* `TensorCat.VecG.dualSMatrix_toricCode`, `TensorCat.VecG.twistMatrix_toricCode`: the entries.
* `TensorCat.VecG.orderOf_twistMatrix_toricCode`: the T-matrix has order two.
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory Matrix groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The type of the classes of simple objects of the toric code. -/
abbrev ToricClass : Type _ := SimpleClass (VecG ℂ (toCocycle ToricCode.cocycle))

/-- The class of the one-dimensional object of degree `x` of the toric code. -/
noncomputable def toricClass (x : ZMod 2 × ZMod 2) : ToricClass :=
  simpleClassEquiv ℂ (toCocycle ToricCode.cocycle) (Multiplicative.ofAdd x)

theorem toricClass_surjective : Function.Surjective toricClass := fun a => by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv ℂ (toCocycle ToricCode.cocycle)).surjective a
  exact ⟨Multiplicative.toAdd g, rfl⟩

theorem toricClass_injective : Function.Injective toricClass := fun _ _ h =>
  Multiplicative.ofAdd.injective ((simpleClassEquiv ℂ (toCocycle ToricCode.cocycle)).injective h)

/-- The four classes of simple objects of the toric code, as a finite type. -/
noncomputable abbrev fintypeToricClass : Fintype ToricClass :=
  Fintype.ofEquiv _ (simpleClassEquiv ℂ (toCocycle ToricCode.cocycle))

/-- The braiding scalar of the toric code, as a complex number, is the sign `(-1)^(a b')`. -/
theorem toricCode_cocycle_apply (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    ((ToricCode.cocycle.1.2 x y : ℂˣ) : ℂ) =
      ((ToricCode.sign (Multiplicative.toAdd x) (Multiplicative.toAdd y) : ℤˣ) : ℤ) :=
  rfl

/-- Only the trivial element has double braiding scalar `1` with every element. -/
theorem toricCode_cocycle_nondegenerate (g : Multiplicative (ZMod 2 × ZMod 2))
    (hg : ∀ h, ToricCode.cocycle.1.2 g h * ToricCode.cocycle.1.2 h g = 1) : g = 1 := by
  have hs : ∀ s : ZMod 2 × ZMod 2,
      (∀ t, ToricCode.sign s t * ToricCode.sign t s = 1) → s = 0 := by
    decide
  have h0 : Multiplicative.toAdd g = 0 := hs _ fun t => by
    have h := hg (Multiplicative.ofAdd t)
    have hinj : Function.Injective (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) :=
      Units.map_injective (f := (Int.castRingHom ℂ : ℤ →* ℂ)) Int.cast_injective
    apply hinj
    rw [map_mul, map_one]
    exact h
  exact h0

/-- The toric code is modular. -/
theorem isModular_toricCode : IsModular ℂ (twist ToricCode.cocycle) :=
  ⟨⟨inferInstance, isRibbon_twist ToricCode.cocycle⟩, inferInstance,
    (nondegenerate_endScalar_sPairing_twist_iff ToricCode.cocycle).2
      toricCode_cocycle_nondegenerate⟩

/-- The S-matrix of the toric code: the entry at the degrees `(a, b)` and `(a', b')` is
`(-1)^(a b' + a' b)`. -/
theorem dualSMatrix_toricCode (x y : ZMod 2 × ZMod 2) :
    dualSMatrix ℂ (twist ToricCode.cocycle) (toricClass x) (toricClass y) =
      if x.1 * y.2 + y.1 * x.2 = 0 then 1 else -1 := by
  have hs : ∀ s t : ZMod 2 × ZMod 2, ToricCode.sign (-s) t * ToricCode.sign t (-s) =
      if s.1 * t.2 + t.1 * s.2 = 0 then 1 else -1 := by
    decide
  rw [dualSMatrix_apply, toricClass, toricClass, endScalar_sPairing_twist_rightDual_out,
    toricCode_cocycle_apply, toricCode_cocycle_apply]
  change (((ToricCode.sign (-x) y : ℤˣ) : ℤ) : ℂ) * (((ToricCode.sign y (-x) : ℤˣ) : ℤ) : ℂ) = _
  rw [← Int.cast_mul, ← Units.val_mul, hs x y]
  split_ifs <;> simp

/-- The twists of the toric code: `-1` on the fermion `ε`, of degree `(1, 1)`, and `1` on the
three other classes. -/
theorem twistScalar_toricClass (x : ZMod 2 × ZMod 2) :
    twistScalar ℂ (twist ToricCode.cocycle) (toricClass x).out =
      if x = (1, 1) then -1 else 1 := by
  have hs : ∀ t : ZMod 2 × ZMod 2, ToricCode.sign t t = if t = (1, 1) then -1 else 1 := by
    decide
  rw [twistScalar, toricClass, endScalar_twist_out, toricCode_cocycle_apply]
  change (((ToricCode.sign x x : ℤˣ) : ℤ) : ℂ) = _
  rw [hs x]
  split_ifs <;> simp

variable [DecidableEq ToricClass]

/-- The T-matrix of the toric code is diagonal, with the twists `1, 1, 1, -1`. -/
theorem twistMatrix_toricCode (x y : ZMod 2 × ZMod 2) :
    twistMatrix ℂ (twist ToricCode.cocycle) (toricClass x) (toricClass y) =
      if x = y then (if x = (1, 1) then -1 else 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, twistMatrix_apply_self, twistScalar_toricClass]
  · rw [if_neg hxy, twistMatrix_apply_ne]
    exact fun h' => hxy (toricClass_injective h')

variable [Fintype ToricClass]

/-- The T-matrix of the toric code has order two. -/
theorem orderOf_twistMatrix_toricCode : orderOf (twistMatrix ℂ (twist ToricCode.cocycle)) = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · rw [twistMatrix_pow_eq_one_iff]
    intro a
    obtain ⟨x, rfl⟩ := toricClass_surjective a
    rw [twistScalar_toricClass]
    split_ifs <;> norm_num
  · intro h
    have h1 := congrFun (congrFun h (toricClass (1, 1))) (toricClass (1, 1))
    rw [twistMatrix_toricCode, if_pos rfl, if_pos rfl, Matrix.one_apply_eq] at h1
    norm_num at h1

end VecG

end TensorCat
