import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Orbit
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Normed.Ring.Units

open MeasureTheory

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.RelativeTraceFormula.Orbit

/-- `ℝˣ` carries the Borel σ-algebra of its topology (`Units.val` is an embedding). -/
instance : BorelSpace ℝˣ :=
  ⟨by
    rw [Units.isEmbedding_val₀.eq_induced, borel_comap, BorelSpace.measurable_eq (α := ℝ)]
    rfl⟩

/-- The stabilizer `H_γ = ℝˣ` (all of `H`) of any `γ` in the group case for `GL_1(ℝ)`. -/
abbrev S1 : Subgroup ℝˣ := ⊤

/-- `ℝˣ ≃ᵐ S1`, `h ↦ ⟨h, trivial⟩`. -/
def toS1 : ℝˣ ≃ᵐ S1 where
  toFun h := ⟨h, Subgroup.mem_top h⟩
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_id.subtype_mk
  measurable_invFun := measurable_subtype_coe

instance : Subsingleton (Quotient (QuotientGroup.rightRel S1)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))⟩

/-- Quotient Haar data at the real place, group case for `GL_1`: `H = ℝˣ`, `S = H_γ = ℝˣ`,
`dh` the Haar measure, `dt` its transport to `S`, `dh/dt` the Dirac mass on the point `S \ H`;
Weil's formula is the right invariance of `dh`. -/
def haarDataGL1Real : QuotientHaarData ℝˣ S1 where
  dh := Measure.haar
  isHaarMeasure_dh := inferInstance
  dt := Measure.map toS1 Measure.haar
  isHaarMeasure_dt :=
    (Subgroup.topEquiv (G := ℝˣ)).symm.isHaarMeasure_map Measure.haar
      (continuous_id.subtype_mk _) continuous_subtype_val
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    rw [integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom,
      toS1.measurableEmbedding.integral_map]
    change _ = ∫ h, φ (h * _) ∂Measure.haar
    simp_rw [mul_comm _ (Quotient.out _)]
    exact (integral_mul_left_eq_self φ _).symm

end NT.Witnesses.NumberTheory.Automorphic.RelativeTraceFormula.Orbit
