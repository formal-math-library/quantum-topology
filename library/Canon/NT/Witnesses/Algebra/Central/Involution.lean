import Canon.Algebra.Central.Involution
import Canon.Algebra.Central.Involution.Sanity
import Mathlib.Analysis.Complex.Basic

namespace NT.Witnesses.Algebra.Central.Involution

/-- The standard hermitian form `ψ(u, v) = u₀ conj v₀ + u₁ conj v₁` on the free module `ℂ²` over
the field `ℂ` with its involution complex conjugation. -/
noncomputable def stdHermitianC2 : SesqForm ℂ (Fin 2 → ℂ) where
  toFun u v := ∑ i, u i * star (v i)
  map_add_left u u' v := by simp [Fin.sum_univ_two]; ring
  map_add_right u v v' := by simp [Fin.sum_univ_two]; ring
  map_smul_left a u v := by simp [Fin.sum_univ_two]; ring
  map_smul_right b u v := by simp [Fin.sum_univ_two, star_mul']; ring

/-- The standard form on `ℂ²` is hermitian: `ψ(v, u) = conj ψ(u, v)`. -/
theorem stdHermitianC2_isHermitian : stdHermitianC2.IsHermitian := by
  intro u v
  change ∑ i, v i * star (u i) = star (∑ i, u i * star (v i))
  simp [Fin.sum_univ_two, star_mul']
  ring

/-- The standard form on `ℂ²` is not identically zero: `ψ(e₀, e₀) = 1`. -/
theorem stdHermitianC2_ne_zero : stdHermitianC2 (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  change ∑ i, (Pi.single 0 1 : Fin 2 → ℂ) i * star ((Pi.single 0 1 : Fin 2 → ℂ) i) = 1
  simp [Fin.sum_univ_two]

end NT.Witnesses.Algebra.Central.Involution

