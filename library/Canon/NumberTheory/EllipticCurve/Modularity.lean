import Canon.NumberTheory.EllipticCurve.GaloisRepresentation
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

noncomputable section

namespace WeierstrassCurve

/-- The Frey curve `E : y² = x(x - aˡ)(x + bˡ)` attached to a hypothetical solution
`aˡ + bˡ = cˡ` of Fermat's equation of prime degree `ℓ`: `a₂ = bˡ - aˡ`, `a₄ = -aˡbˡ`, and
`Δ = 16(abc)^{2ℓ}` when `aˡ + bˡ = cˡ`. Defined for all `a, b` in a commutative ring and every `ℓ`;
the source's `a, b` are integers with `abc ≠ 0`, `aˡ ≡ -1 (mod 4)`, `bˡ ≡ 0 (mod 32)`, read over `ℚ`
(the normalisation makes `E` semistable, it does not change the equation). It is `freyCurveAB`
(`E_{A,B}`) at `A = aˡ`, `B = bˡ`.
See more: darmon-diamond-taylor-flt, Introduction, p. 8, prose (Frey's strategy).
Catalogue: nt-con-frey-curve. -/
def fermatFreyCurve {R : Type*} [CommRing R] (a b : R) (ℓ : ℕ) : WeierstrassCurve R :=
  freyCurveAB (a ^ ℓ) (b ^ ℓ)

section Torsion

variable {F : Type*} [Field F] (E : WeierstrassCurve F) (K : Type*) [Field K] [Algebra F K]
  [DecidableEq K]

/-- The `n`-division field `F(E[n]) ⊆ K` of `E/F`. It is the intermediate field generated over
`F` by the `x`- and `y`-coordinates of the affine points of `E(K)[n]` (Mathlib's
`AddSubgroup.torsionBy`), that is, the smallest field over which all points of `E[n]` are
defined.

Take `K = ℚ̄`, `E` the Frey curve and `ℓ` an odd prime. Then this is the source's number field
`L`, which is ramified only at `2` and `ℓ`; it is the field cut out by `ρ̄_{E,ℓ}`.
Note that `F(E[1]) = F`.
See more: darmon-diamond-taylor-flt, Introduction, p. 8, prose (Frey's strategy).
Catalogue: nt-def-torsion-subgroup-of-an-elliptic-curve. -/
def torsionField (n : ℕ) : IntermediateField F K :=
  IntermediateField.adjoin F {z | ∃ (x y : K) (h : (E.toAffine.baseChange K).Nonsingular x y),
    Affine.Point.some x y h ∈ AddSubgroup.torsionBy (E.toAffine.baseChange K).Point n ∧
      (z = x ∨ z = y)}

/-- The `ℤ/n`-module structure of `E(K)[n]`, Mathlib's `AddSubgroup.torsionBy.zmodModule`: the
source's `𝔽_ℓ`-vector space structure on `E[ℓ]` (`2`-dimensional for `K` algebraically closed,
`E` elliptic and `ℓ` prime to the characteristic).
See more: darmon-diamond-taylor-flt, Introduction, p. 8, prose (Frey's strategy).
Catalogue: nt-def-mod-galois-representation-of-an-elliptic-curve. -/
instance instModuleZModTorsionBy (n : ℕ) :
    Module (ZMod n) (AddSubgroup.torsionBy (E.toAffine.baseChange K).Point n) :=
  AddSubgroup.torsionBy.zmodModule

/-- The mod `n` Galois representation `ρ̄_{E,n} : Gal(K/F) → Aut_{ℤ/n}(E(K)[n])` of `E/F`:
`σ` sends `(x, y)` to `(σx, σy)` (Mathlib's `Affine.Point.map`), which preserves `E[n]`, and is
`ℤ/n`-linear since it is additive. For `K = ℚ̄` and `ℓ` prime it is the source's
`ρ̄_{E,ℓ} : G_ℚ → GL(E[ℓ]) ≅ GL_2(𝔽_ℓ)` without a chosen basis; it factors through the injection
`Gal(L/F) ↪ Aut(E[ℓ])`, `L = E.torsionField K ℓ`, and it is the reduction mod `ℓ` of `ρ_{E,ℓ}`.
See more: darmon-diamond-taylor-flt, Introduction, p. 8, prose (Frey's strategy).
Catalogue: nt-def-mod-galois-representation-of-an-elliptic-curve. -/
def modRepresentation (n : ℕ) :
    Representation (ZMod n) (K ≃ₐ[F] K) (AddSubgroup.torsionBy (E.toAffine.baseChange K).Point n)
    where
  toFun σ := AddMonoidHom.toZModLinearMap n
    { toFun := fun P => ⟨Affine.Point.map σ.toAlgHom P.1, AddSubgroup.torsionBy.nsmul_iff.2 <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q => Subtype.ext (map_add _ P.1 Q.1) }
  map_one' := by
    have h (P : (E.toAffine.baseChange K).Point) :
        Affine.Point.map (1 : K ≃ₐ[F] K).toAlgHom P = P := by cases P <;> rfl
    exact LinearMap.ext fun P => Subtype.ext (h P.1)
  map_mul' σ τ := by
    have h (P : (E.toAffine.baseChange K).Point) :
        Affine.Point.map (σ * τ).toAlgHom P =
          Affine.Point.map σ.toAlgHom (Affine.Point.map τ.toAlgHom P) := by cases P <;> rfl
    exact LinearMap.ext fun P => Subtype.ext (h P.1)

end Torsion

end WeierstrassCurve
