import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

namespace Canon.Models.LowerHalfInterval

/-- The closed lower half `A = [0, 1/2]` of the unit interval. -/
def lowerHalf : Set unitInterval := {t | (t : ℝ) ≤ 1 / 2}

/-- The lower half is closed in the unit interval. -/
theorem isClosed_lowerHalf : IsClosed lowerHalf :=
  isClosed_le continuous_subtype_val continuous_const

/-- The halving map `t ↦ t / 2` of the unit interval. -/
noncomputable def halve (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, div_nonneg t.2.1 zero_le_two, by linarith [t.2.2]⟩

/-- The lower half is the image of the unit interval under halving. -/
theorem range_halve : Set.range halve = lowerHalf := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    show (t : ℝ) / 2 ≤ 1 / 2
    linarith [t.2.2]
  · intro hs
    have hs' : (s : ℝ) ≤ 1 / 2 := hs
    refine ⟨⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩, Subtype.ext ?_⟩
    show 2 * (s : ℝ) / 2 = s
    ring

/-- The lower half is preconnected. -/
theorem isPreconnected_lowerHalf : IsPreconnected lowerHalf :=
  range_halve ▸ isPreconnected_range (continuous_induced_rng.2
    (continuous_subtype_val.div_const 2))

/-- The point `0` of the lower half. -/
def zero : lowerHalf := ⟨0, by show (0 : ℝ) ≤ 1 / 2; norm_num⟩

/-- The point `1/2` of the lower half. -/
noncomputable def half : lowerHalf :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, le_refl (1 / 2 : ℝ)⟩

/-- The jumping scalar family on the lower half: `1` at `0`, `2` at every `t > 0`. -/
noncomputable def jumpScalar (t : lowerHalf) : ℂ := if ((t : unitInterval) : ℝ) = 0 then 1 else 2

/-- Every value of the jumping family is nonzero. -/
theorem jumpScalar_ne_zero (t : lowerHalf) : jumpScalar t ≠ 0 := by
  unfold jumpScalar
  split_ifs <;> norm_num

/-- The jumping family is not continuous on the connected lower half. -/
theorem not_continuous_jumpScalar : ¬ Continuous jumpScalar := fun hc => by
  have := isPreconnected_iff_preconnectedSpace.1 isPreconnected_lowerHalf
  have h0 : (jumpScalar zero).re = 1 := by
    norm_num [jumpScalar, zero]
  have h1 : (jumpScalar half).re = 2 := by
    norm_num [jumpScalar, half]
  obtain ⟨t, ht⟩ := intermediate_value_univ zero half (Complex.continuous_re.comp hc)
    (show (3 / 2 : ℝ) ∈ Set.Icc _ _ by
      simp only [Function.comp_apply, h0, h1, Set.mem_Icc]; norm_num)
  simp only [Function.comp_apply, jumpScalar] at ht
  split_ifs at ht <;> norm_num at ht

end Canon.Models.LowerHalfInterval
