/-
The poles of the currents of a Yangian module are those of their matrix coefficients.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.Analysis.RationalSeriesPoles
import Canon.Lemmas.Checks.QuantumGroup.YangianContours

/-!
# The poles of the currents of a Yangian module

On a finite-dimensional module over the Yangian the values of `x^±_i(u)` and `ξ_i(u)` are
meromorphic functions of `u`, and the poles of the two series are the poles of these functions.

## Main results

* `QuantumGroup.Yangian.mem_xPoles_iff_meromorphicOrderAt`
* `QuantumGroup.Yangian.mem_xiPoles_iff_meromorphicOrderAt`
-/

open Filter Topology Checks.YangianContours

namespace QuantumGroup.Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] {i : I} {a : ℂ}

/-- **The poles of `x^±_i(u)`** on a finite-dimensional module are the points at which one of its
matrix coefficients, a meromorphic function, has a pole. -/
theorem mem_xPoles_iff_meromorphicOrderAt (hħ : ħ ≠ 0) {s : Bool} : a ∈ xPoles C ħ V s i ↔
    ∃ L : Module.End ℂ V →ₗ[ℂ] ℂ, meromorphicOrderAt (fun u => L (xField C ħ V s i u)) a < 0 := by
  rw [xPoles, RationalSeries.poles_const_smul hħ,
    RationalSeries.mem_poles_iff_meromorphicOrderAt (exists_isGeneratingPoly_xOp s i)]
  refine ⟨fun ⟨L, hL⟩ => ⟨ħ⁻¹ • L, ?_⟩, fun ⟨L, hL⟩ => ⟨ħ • L, ?_⟩⟩
  · simpa [xField, hħ] using hL
  · simpa [xField] using hL

/-- **The poles of `ξ_i(u)`** on a finite-dimensional module are the points at which one of its
matrix coefficients, a meromorphic function, has a pole. -/
theorem mem_xiPoles_iff_meromorphicOrderAt (hħ : ħ ≠ 0) : a ∈ xiPoles C ħ V i ↔
    ∃ L : Module.End ℂ V →ₗ[ℂ] ℂ, meromorphicOrderAt (fun u => L (xiField C ħ V i u)) a < 0 := by
  have hmer := Checks.SeriesValue.meromorphicAt_map_value (exists_isGeneratingPoly_xiOp (C := C)
    (ħ := ħ) (V := V) i)
  have key : ∀ L : Module.End ℂ V →ₗ[ℂ] ℂ,
      meromorphicOrderAt (fun u => L (xiField C ħ V i u)) a < 0 ↔
        meromorphicOrderAt (fun u => (ħ • L) (RationalSeries.value (xiOp C ħ V i) u)) a < 0 := by
    intro L
    have h : (fun u => L (xiField C ħ V i u)) =
        fun u => L 1 + (ħ • L) (RationalSeries.value (xiOp C ħ V i) u) :=
      funext fun u => by simp [xiField]
    have h1 := tendsto_nhds_iff_meromorphicOrderAt_nonneg (hmer (ħ • L) a)
    have h2 := tendsto_nhds_iff_meromorphicOrderAt_nonneg
      (show MeromorphicAt (fun u => L 1 + (ħ • L) (RationalSeries.value (xiOp C ħ V i) u)) a from
        (MeromorphicAt.const _ _).add (hmer (ħ • L) a))
    rw [h, ← not_le, ← not_le, not_iff_not, ← h1, ← h2]
    exact ⟨fun ⟨l, hl⟩ => ⟨l - L 1, by simpa using hl.sub_const (L 1)⟩,
      fun ⟨l, hl⟩ => ⟨L 1 + l, hl.const_add (L 1)⟩⟩
  rw [xiPoles, RationalSeries.poles_const_smul hħ,
    RationalSeries.mem_poles_iff_meromorphicOrderAt (exists_isGeneratingPoly_xiOp i)]
  refine ⟨fun ⟨L, hL⟩ => ⟨ħ⁻¹ • L, (key _).2 ?_⟩, fun ⟨L, hL⟩ => ⟨ħ • L, (key L).1 hL⟩⟩
  rwa [smul_inv_smul₀ hħ]

end QuantumGroup.Yangian
