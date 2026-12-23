/-
The volume of a block model as a growth rate.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelMetric
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Volume

/-!
# The volume of a block model as a growth rate

The dihedral angles of a block are the parameters in the order of the opposite strands.  The growth
rate of the 6j-symbol does not see this change of order, so the volume of the model is the growth
rate of the coloured Jones invariants.

## Main results

* `VolumeConjecture.sixjTotal_comp_opposite`: the growth rate is invariant under the change to
  opposite edges.
* `FundamentalShadowLink.BlockModel.sum_volume_eq_sixjTotal`.
-/

noncomputable section

open Real

namespace VolumeConjecture

/-- The growth rate of the 6j-symbol is invariant under exchanging the opposite edges of two of
the three pairs. -/
theorem sixjTotal_comp_opposite (α : Fin 6 → ℝ) :
    sixjTotal (fun k => α ((![3, 4, 2, 0, 1, 5] : Fin 6 → Fin 6) k)) = sixjTotal α := by
  set β : Fin 6 → ℝ := fun k => α ((![3, 4, 2, 0, 1, 5] : Fin 6 → Fin 6) k)
  have hT : triadHalfSum β = triadHalfSum α ∘ (![3, 2, 1, 0] : Fin 4 → Fin 4) := by
    funext j
    fin_cases j <;> simp [triadHalfSum, β] <;> ring
  have hQ : quadHalfSum β = quadHalfSum α := by
    funext i
    fin_cases i <;> simp [quadHalfSum, β] <;> ring
  have hbij : Function.Bijective (![3, 2, 1, 0] : Fin 4 → Fin 4) := by decide
  have hphase : sixjPhase β = sixjPhase α := by
    funext y
    simp only [sixjPhase, hT, hQ, Function.comp_apply]
    rw [hbij.sum_comp fun j => Hyperbolic.lobachevsky (π / 2 - y - triadHalfSum α j)]
  have hupper : phaseUpper β = phaseUpper α := by
    simp only [phaseUpper, hT, Function.comp_apply]
    refine le_antisymm (Finset.le_inf' _ _ fun j _ => ?_) (Finset.le_inf' _ _ fun j _ => ?_)
    · obtain ⟨k, rfl⟩ := hbij.2 j
      exact Finset.inf'_le (fun j => π / 2 - triadHalfSum α (![3, 2, 1, 0] j)) (Finset.mem_univ k)
    · exact Finset.inf'_le (fun j => π / 2 - triadHalfSum α j) (Finset.mem_univ _)
  have hmax : sixjMax β = sixjMax α := by
    simp only [sixjMax, phaseLower, hQ, hphase, hupper]
  have hsum : sixjVolumeSum β = sixjVolumeSum α := by
    simp [sixjVolumeSum, β]
    ring
  rw [sixjTotal, sixjTotal, hmax, hsum]

end VolumeConjecture

namespace FundamentalShadowLink.BlockModel

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  (Y : D.BlockModel a)

open VolumeConjecture in
/-- **The volume of the model is the growth rate of the invariants.** -/
theorem sum_volume_eq_sixjTotal :
    ∑ v, 2 * (Y.tet v).volume = ∑ v, 2 * sixjTotal fun j => π * a (D.strand v j) := by
  refine Finset.sum_congr rfl fun v _ => congrArg (2 * ·) ?_
  rw [← sixjTotal_comp_opposite fun j => π * a (D.strand v j)]
  refine (Y.tet v).volume_eq_sixjTotal ?_
  rw [Y.angles_eq v]
  funext k
  rw [edgeAngle, abs_mul, abs_of_pos pi_pos]

end FundamentalShadowLink.BlockModel
