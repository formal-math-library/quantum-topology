/-
Monopoles of one field with one rate along the ends in the screened gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeInjective
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.SequenceBounds

/-!
# Compactness of monopoles of one field with one rate along the ends

For regular data of a connected piece with ends take monopoles of one field below a level with
one rate along the ends and one-forms at a bounded distance from the reference.  Their
differences from the first are bounded with uniformly small tails, so in the screened gauge a
subsequence of conjugate monopoles has differences from the first converging in `L²_1`.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_screened_subseq_of_rate`: the subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **Monopoles of one field with one rate along the ends** have a subsequence of conjugates
whose differences from the first converge in `L²_1`. -/
theorem exists_screened_subseq_of_rate [PreconnectedSpace P.carrier] (hE : P.numEnds ≠ 0)
    {v : P.Field}
    {w : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} {T : ℝ} {tail : ℕ → ℝ≥0∞} {t : ℕ → ℝ} {c : ℝ}
    {C : ℝ≥0} (hv : IsEndField d.isFrame d.endField v)
    (hdir : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    (hlev : ∑ j, d.periods j * d.degree v j ≤ c)
    (htail : Tendsto tail atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hw : ∀ k, IsEndMonopole d.isFrame v (d.form v) d.reference (w k) ∧
      eLpNorm (fun x => (w k x).2 - (d.reference x).2) 2 (frameVolume d.frame) ≤ C ∧
      ∀ m : ℕ,
        eLpNorm (fun x => w k x - d.reference x) 2
          ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
        (∀ i, eLpNorm (fun x => frameDeriv d.frame i (w k) x -
            frameDeriv d.frame i d.reference x)
          2 ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m) ∧
        ∀ x, T + m < d.exhaustion x → ‖w k x - d.reference x‖ ≤ t m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (f : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ))
      (D : ℕ → ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) d.isFrame))
      (D₀ : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) d.isFrame)),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (f k) ∧
        (∀ x, seibergWittenAt d.isFrame v (d.form v) x
          (f k x, fun i => frameDeriv d.frame i (f k) x) = 0) ∧
        IsConjugate d.isFrame (v, w (φ k)) (v, f k) ∧
        ∀ᵐ x ∂frameVolume d.frame, (D k).1 x = (pairToTriple (f k x - w 0 x),
          fun i => frameDeriv d.frame i (fun y => pairToTriple (f k y - w 0 y)) x)) ∧
      Tendsto D atTop (𝓝 D₀) := by
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  have hend := d.isCylindricalEnd hdir
  set c₀ := w 0
  have hm := fun k => (hw k).1
  have hvol := d.frameVolume_univ hE
  have hlim₀ := d.tendsto_of_rate (f := c₀) ht fun m x hx => ((hw 0).2.2 m).2.2 x hx
  have hlim : Tendsto c₀ (comap (fun x => d.exhaustion x - max T 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rwa [d.comap_exhaustion_sub]
  have hs : 2 * Real.sqrt d.strength ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne'
  have hc := d.memLp_top_linearizationField_of_tendsto hdir hv (hm 0).contMDiff.continuous hlim₀
  obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
  have hsob := fun J => (hS J).2
  obtain ⟨B, r, hr, hb⟩ := d.exists_bound_sub_of_rate hE hv hlev htail ht hw
  have hsub := fun k => IsEndMonopole.exists_jet_sub (hm k) (hm 0)
  have htails : ∀ k m : ℕ, eLpNorm (fun x => w k x - c₀ x) 2
      ((frameVolume d.frame).restrict {x | (m : ℝ) < d.exhaustion x - max T 0}) ≤
      ENNReal.ofReal (min (r m) B).toReal := fun k m => by
    rw [ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.coe_lt_top).ne]
    exact le_min ((hb k 0).2.2 m) ((eLpNorm_restrict_le _ _ _ _).trans (hb k 0).1)
  exact exists_screened_subseq (hc := hc) hu hend hs hlim
    (hm 0).contMDiff (hm 0).equation (fun k hk => eq_zero_of_gaugeImage_eq_zero hvol hk)
    ⟨S, hsob⟩ (fun k => (hm k).contMDiff) (fun k => (hm k).equation)
    (fun k => (hsub k).2.1) (fun k => (hb k 0).1) (fun k => (hb k 0).2.1)
    (r := fun m => (min (r m) B).toReal)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => zero_le)
        fun _ => min_le_left _ _))
    htails

end SeibergWitten.TorsionSide.TorusManifold.Data
