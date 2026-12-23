import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.ZMod

noncomputable section

namespace FiniteFlatWidening.ProfiniteModule

/-- `ℤ/3`, discrete, with the units `(ℤ/3)ˣ` (discrete) acting by multiplication, is a profinite
`ℤ/3[(ℤ/3)ˣ]`-module, although `ℤ/3` is no ring of integers of a finite extension of `ℚ_ℓ`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 62.
Catalogue: nt-def-profinite-o-g-module. -/
theorem isProfinite_units_zmod_three :
    letI : TopologicalSpace (ZMod 3)ˣ := ⊥
    (Representation.ofDistribMulAction (ZMod 3) (ZMod 3)ˣ (ZMod 3)).IsProfinite := by
  let _ : TopologicalSpace (ZMod 3)ˣ := ⊥
  have : DiscreteTopology (ZMod 3)ˣ := ⟨rfl⟩
  exact
    { isTopologicalAddGroup :=
        { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }
      compactSpace := inferInstance
      t2Space := inferInstance
      continuous_act := continuous_of_discreteTopology
      hasBasis := ⟨fun t => by
        rw [nhds_discrete, Filter.mem_pure]
        exact ⟨fun h0 => ⟨⊥, ⟨isOpen_discrete _, fun g x hx => by
            rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩, fun y hy => by
              rw [SetLike.mem_coe, Submodule.mem_bot] at hy; rw [hy]; exact h0⟩,
          fun ⟨U, _, hU⟩ => hU U.zero_mem⟩⟩ }

/-- The action in the witness is not trivial: the unit `-1` sends `1` to `2`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 62.
Catalogue: nt-def-profinite-o-g-module. -/
theorem ofDistribMulAction_neg_one_one :
    Representation.ofDistribMulAction (ZMod 3) (ZMod 3)ˣ (ZMod 3) (-1) 1 = 2 := by
  rw [Representation.ofDistribMulAction_apply_apply, Units.smul_def]
  decide

/-- The coefficient ring of the witness fails the source's standing assumption: `ℤ/3` is not of
characteristic zero, while the integers of a finite extension of `ℚ_ℓ` are.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 62.
Catalogue: nt-def-profinite-o-g-module. -/
theorem not_charZero_zmod_three : ¬ CharZero (ZMod 3) := fun h => by
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
  exact absurd (Nat.cast_injective (R := ZMod 3) (h3.trans Nat.cast_zero.symm)) (by decide)

/-- No ring map `ℤ_ℓ → ℤ/3` is injective, for any prime `ℓ`: `ℤ/3` contains no copy of `ℤ_ℓ`,
while the source's `O`, the integers of a finite extension of `ℚ_ℓ`, contains `ℤ_ℓ`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 62.
Catalogue: nt-def-profinite-o-g-module. -/
theorem not_injective_padicInt_zmod_three (ℓ : ℕ) [Fact ℓ.Prime] (f : ℤ_[ℓ] →+* ZMod 3) :
    ¬ Function.Injective f := fun hf => by
  have : Infinite ℤ_[ℓ] := Infinite.of_injective _ (Nat.cast_injective (R := ℤ_[ℓ]))
  have : Finite ℤ_[ℓ] := Finite.of_injective f hf
  exact not_finite ℤ_[ℓ]

end FiniteFlatWidening.ProfiniteModule
