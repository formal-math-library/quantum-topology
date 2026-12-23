import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open scoped MatrixGroups

namespace SkeinClusterSurfaceSanity

/-- The line of `ℂ²` spanned by `(u, v) ≠ 0`. -/
def line (u v : ℂ) (h : ![u, v] ≠ 0) : Projectivization ℂ (Fin 2 → ℂ) := Projectivization.mk ℂ _ h

/-- `(1, 0) ≠ 0`. -/
theorem vec_one_zero_ne : ![(1 : ℂ), 0] ≠ 0 := fun h => by simpa using congrFun h 0

/-- `(0, 1) ≠ 0`. -/
theorem vec_zero_one_ne : ![(0 : ℂ), 1] ≠ 0 := fun h => by simpa using congrFun h 1

/-- `(1, 1) ≠ 0`. -/
theorem vec_one_one_ne : ![(1 : ℂ), 1] ≠ 0 := fun h => by simpa using congrFun h 0

/-- `(1, -1) ≠ 0`. -/
theorem vec_one_neg_one_ne : ![(1 : ℂ), -1] ≠ 0 := fun h => by simpa using congrFun h 0

/-- `2π`, the generator of the deck group of `Circle.exp : ℝ → S¹`. -/
def twoPiMultiple : AddSubgroup.zmultiples (2 * Real.pi) :=
  ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩

/-- The deck group `2πℤ` is infinite. -/
theorem deck_infinite : Infinite (AddSubgroup.zmultiples (2 * Real.pi)) :=
  Infinite.of_injective (fun n : ℤ => (⟨n • (2 * Real.pi), AddSubgroup.zsmul_mem_zmultiples _ _⟩ :
    AddSubgroup.zmultiples (2 * Real.pi))) fun m n h => by
      have h' := congrArg Subtype.val h
      simp only [zsmul_eq_mul] at h'
      exact_mod_cast mul_right_cancel₀ (by positivity) h'

/-- `2π` generates the deck group. -/
theorem zmultiples_twoPiMultiple : AddSubgroup.zmultiples twoPiMultiple = ⊤ := by
  refine eq_top_iff.2 fun ⟨x, hx⟩ _ => ?_
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
  exact ⟨n, Subtype.ext (by simp [twoPiMultiple])⟩

/-- The parity `2πn ↦ n mod 2` of a deck translation. -/
def windingParity : AddSubgroup.zmultiples (2 * Real.pi) →+ ZMod 2 :=
  haveI := deck_infinite
  (Int.castAddHom (ZMod 2)).comp
    (intEquivOfZMultiplesEqTop _ zmultiples_twoPiMultiple).symm.toAddMonoidHom

/-- The parity of the generator `2π` is `1`. -/
theorem windingParity_twoPiMultiple : windingParity twoPiMultiple = 1 := by
  simp [windingParity, twoPiMultiple, intEquivOfZMultiplesEqTop_symm_self]

/-- `0 ∈ ℝ`, a lift of `1 ∈ S¹`. -/
def expFibreZero : Circle.exp ⁻¹' {1} := ⟨0, by simp⟩

/-- `ℤ/2 → SL(2, ℂ)`, `1 ↦ −1`. -/
def signSL : Multiplicative (ZMod 2) →* SL(2, ℂ) where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (Multiplicative.toAdd a) with ha | ha <;>
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (Multiplicative.toAdd b) with hb | hb <;>
    simp [ha, hb]
    exact fun h => absurd (by decide : (1 + 1 : ZMod 2) = 0) h

/-- Every value of `signSL` is `1` or `−1`. -/
theorem signSL_eq_one_or_neg_one (a : Multiplicative (ZMod 2)) : signSL a = 1 ∨ signSL a = -1 := by
  simp only [signSL, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> simp

/-- `signSL` sends the generator `1 ∈ ℤ/2` to `−1`. -/
theorem signSL_ofAdd_one : signSL (Multiplicative.ofAdd 1) = -1 := by
  simp only [signSL, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact if_neg (by decide)

end SkeinClusterSurfaceSanity
