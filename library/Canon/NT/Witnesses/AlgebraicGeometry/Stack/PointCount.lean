import Canon.AlgebraicGeometry.Stack.PointCount
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace NT.Witnesses.AlgebraicGeometry.Stack.PointCount

open MulAction

/-- An algebraic closure `𝔽̄₃` of `𝔽₃`. -/
abbrev Fbar3 := AlgebraicClosure (ZMod 3)

/-- The Frobenius `x ↦ x³` of `𝔽̄₃` acting on `𝔾_m(𝔽̄₃)` and `𝔸¹(𝔽̄₃)`, compatibly with the
action of `𝔾_m` on `𝔸¹` by multiplication. See more: Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §8.1.3, p. 136 (`σ ∈ Gal(k̄/k)` acting on `M(k̄)` and `P(k̄)`). -/
noncomputable def frobGmA1 : FrobeniusData Fbar3ˣ Fbar3 where
  onGroup := Units.map (frobenius Fbar3 3).toMonoidHom
  onSet := frobenius Fbar3 3
  map_smul p m := by
    simp only [Units.smul_def, smul_eq_mul, map_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]

/-- The `𝔽₃`-point `(1, 1)` of `[𝔸¹/𝔾_m]`: the point `1 ∈ 𝔸¹(𝔽₃)` with the trivial twist, an
object of the Frobenius-fixed-point groupoid `X(𝔽₃)`. See more: Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §8.1.3, p. 136. -/
noncomputable def onePtGmA1 : frobGmA1.FixedPair where
  m := 1
  p := 1
  fixed := by simp [frobGmA1]

end NT.Witnesses.AlgebraicGeometry.Stack.PointCount
