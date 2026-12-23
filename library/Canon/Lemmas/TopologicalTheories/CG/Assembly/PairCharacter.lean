/-
The characters of the finite group of a prime power order and a root of unity.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.RootCharacter
import Canon.Lemmas.TopologicalTheories.CG.Assembly.DegreePart

/-!
# The two characters at a root of unity

For `m` dividing `B` the group `ℤ/m` sits in `ℤ/B` compatibly with the standard characters.  Let
`κ` go to the root of unity `ζ` under the standard character of `ℤ/L`.
The product of the standard characters of `ℤ/B × ℤ/L` reads the monomials at `ζ` of a cocycle
with values in `ℤ/m × ℤ`, and its restriction to the second factor those of the degree part.

## Main results

* `FarTopology.CG.exists_stdAddChar_comp_eq`, `FarTopology.CG.exists_pairCharacter`.
-/

open CategoryTheory AlgebraicTopology
open Knot.CassonGordon Knot.IsTwistedIntersectionMatrix
open scoped LaurentPolynomial

noncomputable section

namespace FarTopology.CG

/-- The inclusion of `ℤ/m` in `ℤ/B` for `m ∣ B` keeps the standard character. -/
theorem exists_stdAddChar_comp_eq {m B : ℕ} [NeZero m] [NeZero B] (h : m ∣ B) :
    ∃ e : ZMod m →+ ZMod B, Function.Injective e ∧
      ∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x := by
  obtain ⟨c, rfl⟩ := h
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun hc => NeZero.ne (m * c) (by rw [hc, mul_zero])
  let f : {f : ℤ →+ ZMod (m * c) // f m = 0} :=
    ⟨(Int.castAddHom (ZMod (m * c))).comp (AddMonoidHom.mulLeft (c : ℤ)), by
      show ((c * m : ℤ) : ZMod (m * c)) = 0
      rw [show (c * m : ℤ) = ((m * c : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
        ZMod.natCast_self]⟩
  have he : ∀ x, ZMod.stdAddChar (ZMod.lift m f x) = ZMod.stdAddChar x := fun x => by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe]
    show ZMod.stdAddChar (((c : ℤ) * i : ℤ) : ZMod (m * c)) = _
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    push_cast
    field_simp
  refine ⟨ZMod.lift m f, fun x y hxy => ZMod.injective_stdAddChar ?_, he⟩
  rw [← he, ← he, hxy]

/-- **The two characters.** -/
theorem exists_pairCharacter {m B L : ℕ} [NeZero m] [NeZero B] [NeZero L] {e : ZMod m →+ ZMod B}
    (hstd : ∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x)
    {ζ : Circle} {κ : ZMod L} (hκ : ZMod.stdAddChar κ = (ζ : ℂ)) :
    ∃ χ χ₀ : AddChar (ZMod B × ZMod L) ℂ,
      (∀ x y, χ (x, y) = ZMod.stdAddChar x * ZMod.stdAddChar (y * κ)) ∧
      (∀ x y, χ₀ (x, y) = ZMod.stdAddChar (y * κ)) ∧
      ∀ (X : Type) [TopologicalSpace X] (a : singularCochain X (ZMod m × ℤ) 1),
        evalMultiplier a (Circle.toUnits ζ) =
            charMultiplier χ (fun σ => (e (a σ).1, ((a σ).2 : ZMod L))) ∧
          evalMultiplier (degreePart a) (Circle.toUnits ζ) =
            charMultiplier χ₀ (fun σ => (e (a σ).1, ((a σ).2 : ZMod L))) := by
  let χ₀ : AddChar (ZMod B × ZMod L) ℂ :=
    ZMod.stdAddChar.compAddMonoidHom
      ((AddMonoidHom.mulRight κ).comp (AddMonoidHom.snd (ZMod B) (ZMod L)))
  let χ : AddChar (ZMod B × ZMod L) ℂ :=
    ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.fst (ZMod B) (ZMod L)) * χ₀
  refine ⟨χ, χ₀, fun x y => rfl, fun x y => rfl, fun X _ a => ?_⟩
  have hmono : ∀ (x : ZMod m) (j : ℤ), evalUnit (Circle.toUnits ζ) (monomial (x, j)) =
      ZMod.stdAddChar x * ZMod.stdAddChar ((j : ZMod L) * κ) := fun x j => by
    rw [← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, hκ, monomial_eq,
      LaurentPolynomial.smul_eq_C_mul, map_mul, evalUnit_C, evalUnit, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val]
    rfl
  constructor <;> funext σ
  · show evalUnit (Circle.toUnits ζ) (monomial (a σ)) =
      χ (e (a σ).1, ((a σ).2 : ZMod L))
    rw [← Prod.mk.eta (p := a σ), hmono]
    show _ = ZMod.stdAddChar (e (a σ).1) * ZMod.stdAddChar (((a σ).2 : ZMod L) * κ)
    rw [hstd]
  · show evalUnit (Circle.toUnits ζ) (monomial (0, (a σ).2)) =
      ZMod.stdAddChar (((a σ).2 : ZMod L) * κ)
    rw [hmono, AddChar.map_zero_eq_one, one_mul]

end FarTopology.CG
