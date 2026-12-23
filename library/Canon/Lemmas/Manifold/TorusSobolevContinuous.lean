/-
The Sobolev embedding of the class `L²_2` in the continuous functions on the flat three-torus.
-/
import Canon.Lemmas.Manifold.TorusCoefficients
import Canon.Lemmas.Manifold.TorusSobolevEmbedding

/-!
# Functions of class `L²_2` on the flat three-torus are continuous

In dimension three a function of Sobolev class `L²_2` agrees almost everywhere with a continuous
function.  On the flat torus this is read off the Fourier coefficients `c n`: the family
`(1 + |n|²)² |c n|²` is summable, and so is `(1 + |n|²)⁻²` over `ℤ³`, hence `|c n|` is summable
by the Cauchy-Schwarz inequality and the Fourier series converges uniformly.

## Main results

* `Manifold.FlatTorus.summable_norm_mFourierCoeff_of_memFrameL2Sobolev_two`: the Fourier
  coefficients of a function of class `L²_2` on the flat three-torus are absolutely summable.
* `Manifold.FlatTorus.exists_continuous_ae_eq_of_memFrameL2Sobolev_two`: such a function agrees
  almost everywhere with a continuous function.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The Fourier coefficients of a function of class `L²_2` on the flat three-torus are absolutely
summable. -/
theorem summable_norm_mFourierCoeff_of_memFrameL2Sobolev_two {f : FlatTorus 3 → ℂ}
    (hf : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 2 f) :
    Summable fun n : Fin 3 → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖ := by
  obtain ⟨hL2, hsum⟩ := (memFrameL2Sobolev_torusFrame_iff_summable 2).1 hf
  have h0 := summable_sq_norm_mFourierCoeff hL2
  have hK := summable_inv_one_add_sum_sq_sq
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (hK.add ((h0.add hsum).mul_left 2))
  set s : ℝ := ∑ j, (n j : ℝ) ^ 2 with hs
  set c : ℝ := ‖UnitAddTorus.mFourierCoeff f n‖ with hc
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hpos : 0 < 1 + s := by linarith
  have h1 : c = (1 + s)⁻¹ * ((1 + s) * c) := by
    field_simp
  have h2 : (1 + s)⁻¹ * ((1 + s) * c) ≤ ((1 + s)⁻¹) ^ 2 + ((1 + s) * c) ^ 2 := by
    nlinarith [sq_nonneg ((1 + s)⁻¹ - (1 + s) * c), sq_nonneg ((1 + s)⁻¹ + (1 + s) * c),
      inv_pos.2 hpos, mul_nonneg hpos.le hc0]
  have h3 : ((1 + s) * c) ^ 2 ≤ 2 * (c ^ 2 + s ^ 2 * c ^ 2) := by
    nlinarith [sq_nonneg (1 - s), sq_nonneg c, mul_nonneg (sq_nonneg (1 - s)) (sq_nonneg c)]
  calc c = (1 + s)⁻¹ * ((1 + s) * c) := h1
    _ ≤ ((1 + s)⁻¹) ^ 2 + ((1 + s) * c) ^ 2 := h2
    _ ≤ ((1 + s)⁻¹) ^ 2 + 2 * (c ^ 2 + s ^ 2 * c ^ 2) := by linarith

/-- **The Sobolev embedding `L²_2 ⊂ C⁰` on the flat three-torus**: a complex function of Sobolev
class `L²_2` agrees almost everywhere with a continuous function, the sum of its Fourier series,
which converges uniformly. -/
theorem exists_continuous_ae_eq_of_memFrameL2Sobolev_two {f : FlatTorus 3 → ℂ}
    (hf : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 2 f) :
    ∃ F : FlatTorus 3 → ℂ, Continuous F ∧ f =ᵐ[haar 3] F := by
  have hL2 : MemLp f 2 (haar 3) := ((memFrameL2Sobolev_torusFrame_iff_summable 2).1 hf).1
  have hsum := summable_norm_mFourierCoeff_of_memFrameL2Sobolev_two hf
  have hnorm : ∀ (n : Fin 3 → ℤ) (q : FlatTorus 3),
      ‖UnitAddTorus.mFourierCoeff f n * torusPhase n q‖ = ‖UnitAddTorus.mFourierCoeff f n‖ :=
    fun n q => by rw [norm_mul, norm_torusPhase, mul_one]
  refine ⟨fun q => ∑' n : Fin 3 → ℤ, UnitAddTorus.mFourierCoeff f n * torusPhase n q,
    continuous_tsum (fun n => continuous_const.mul (continuous_torusPhase n)) hsum
      (fun n q => (hnorm n q).le), ?_⟩
  obtain ⟨Fs, hFs, hae⟩ := exists_seq_tendsto_ae_sum_torusPhase hL2
  filter_upwards [hae] with q hq
  have hq' : Summable fun n : Fin 3 → ℤ => UnitAddTorus.mFourierCoeff f n * torusPhase n q :=
    Summable.of_norm (by simpa only [hnorm] using hsum)
  exact tendsto_nhds_unique hq (hq'.hasSum.comp hFs)

end FlatTorus

end Manifold
