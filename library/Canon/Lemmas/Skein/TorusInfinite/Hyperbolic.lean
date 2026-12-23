import Canon.Lemmas.Skein.TorusInfinite.TorusFunctor
import Canon.Lemmas.TensorCat.VecG.Modular
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The hyperbolic bicharacter

For a primitive `n`-th root of unity `ξ` the graded spaces with the bicharacter
`((a, b), (a', b')) ↦ ξ ^ (a b')` of `ℤ/n × ℤ/n` form a modular category, and the bicharacter is
trivial on `ℤ/n × 0`.

## Main definitions and results

* `QuantumGroup.FreeLusztigRep.hyperbolic`: the bicharacter.
* `QuantumGroup.FreeLusztigRep.isModular_hyperbolic`: the category is modular.
* `QuantumGroup.FreeLusztigRep.residueHom`: the class of an integer in `ℤ/n × 0`.
-/

open CategoryTheory TensorCat TensorCat.VecG

noncomputable section

namespace QuantumGroup.FreeLusztigRep

variable {K : Type} [Field K] {n : ℕ} [NeZero n] {ξ : K} (hξ : IsPrimitiveRoot ξ n)

/-- The character of `ℤ/n` with the value `ξ` at `1`. -/
def rootChar : Multiplicative (ZMod n) →* Kˣ :=
  (AddChar.zmodChar n hξ.pow_eq_one).toMonoidHom.toHomUnits

theorem rootChar_eq_one_iff {a : ZMod n} : rootChar hξ (.ofAdd a) = 1 ↔ a = 0 := by
  rw [Units.ext_iff]
  change AddChar.zmodChar n hξ.pow_eq_one a = 1 ↔ _
  rw [AddChar.zmodChar_apply, hξ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val,
    ZMod.cast_id]

/-- The **hyperbolic bicharacter** `((a, b), (a', b')) ↦ ξ ^ (a b')` of `ℤ/n × ℤ/n`. -/
def hyperbolic : Multiplicative (ZMod n × ZMod n) →* Multiplicative (ZMod n × ZMod n) →* Kˣ :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => rootChar hξ (.ofAdd (a.toAdd.1 * b.toAdd.2)))
    fun b c => by rw [toAdd_mul, Prod.snd_add, mul_add, ofAdd_add, map_mul]) fun a b =>
      MonoidHom.ext fun c => by
        change rootChar hξ (.ofAdd ((a * b).toAdd.1 * c.toAdd.2)) = _ * _
        rw [toAdd_mul, Prod.fst_add, add_mul, ofAdd_add, map_mul]
        rfl

/-- The graded spaces with the hyperbolic bicharacter form a modular category. -/
theorem isModular_hyperbolic : IsModular K (twist (classCocycle (hyperbolic hξ))) :=
  (isModular_twist_iff _).2 fun g h => by
    have h1 : rootChar hξ (.ofAdd (g.toAdd.1 * 1)) * rootChar hξ (.ofAdd (0 * g.toAdd.2)) = 1 :=
      h (.ofAdd (0, 1))
    have h2 : rootChar hξ (.ofAdd (g.toAdd.1 * 0)) * rootChar hξ (.ofAdd (1 * g.toAdd.2)) = 1 :=
      h (.ofAdd (1, 0))
    rw [zero_mul, ofAdd_zero, map_one, mul_one, mul_one, rootChar_eq_one_iff] at h1
    rw [mul_zero, ofAdd_zero, map_one, one_mul, one_mul, rootChar_eq_one_iff] at h2
    exact toAdd_eq_zero.1 (Prod.ext h1 h2)

/-- The dimension of this category. -/
theorem premodularDim_hyperbolic :
    (n : K) ^ 2 = premodularDim K (twist (classCocycle (hyperbolic hξ))) := by
  rw [premodularDim_twist, Nat.card_eq_fintype_card]
  simp [sq]

variable (n) in
/-- The class of an integer in `ℤ/n × 0`. -/
def residueHom : Multiplicative ℤ →* Multiplicative (ZMod n × ZMod n) :=
  AddMonoidHom.toMultiplicative ((AddMonoidHom.inl _ _).comp (Int.castAddHom (ZMod n)))

theorem hyperbolic_residueHom (a b : Multiplicative ℤ) :
    hyperbolic hξ (residueHom n a) (residueHom n b) = 1 := by
  change rootChar hξ (.ofAdd (_ * 0)) = 1
  rw [mul_zero, ofAdd_zero, map_one]

end QuantumGroup.FreeLusztigRep
