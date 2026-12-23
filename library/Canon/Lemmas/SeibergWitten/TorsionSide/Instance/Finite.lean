/-
Finitely many monopoles of a piece below a level.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Discrete
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Hypotheses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Reduction
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Screened

/-!
# Finitely many monopoles below each level

On a connected piece with ends monopoles of one field with one rate along the ends have, in the
screened gauge, a subsequence whose differences from one of them converge in `L²_1`.  As every
monopole is non-degenerate two of them are conjugate.  So below each level there are finitely
many monopoles up to conjugation, as on a closed piece.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_isConjugate_of_rate`: one field.
* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_relClass_le`: below a level.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **Of monopoles of one field with one rate along the ends two are conjugate.** -/
theorem exists_isConjugate_of_rate [PreconnectedSpace P.carrier] (hE : P.numEnds ≠ 0) {v : P.Field}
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
    ∃ i j, i ≠ j ∧ IsConjugate d.isFrame (v, w i) (v, w j) := by
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  obtain ⟨φ, hφ, f, D, D₀, hf, hD⟩ :=
    d.exists_screened_subseq_of_rate hE hv hdir hlev htail ht hw
  have hm := fun k => (hw k).1
  have hlim₀ := d.tendsto_of_rate (f := w 0) ht fun m x hx => ((hw 0).2.2 m).2.2 x hx
  have hlim : Tendsto (w 0) (comap (fun x => d.exhaustion x - max T 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rwa [d.comap_exhaustion_sub]
  have hc := d.memLp_top_linearizationField_of_tendsto hdir hv (hm 0).contMDiff.continuous hlim₀
  obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
  obtain ⟨B₀, -, hB₀⟩ := exists_norm_tripleCross_le d.isFrame v
  obtain ⟨Q, hQ⟩ := exists_endBilin (he := d.isFrame)
    (aestronglyMeasurable_tripleCross (he := d.isFrame) hu) hB₀ fun J => (hS J).1
  have hreg : ∀ g : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ g →
      (∀ x, seibergWittenAt d.isFrame v (d.form v) x
        (g x, fun i => frameDeriv d.frame i g x) = 0) →
      ∀ G : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) d.isFrame),
        (∀ᵐ x ∂frameVolume d.frame, G.1 x = (pairToTriple (g x - w 0 x),
          fun i => frameDeriv d.frame i (fun y => pairToTriple (g y - w 0 y)) x)) →
        ∀ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) d.isFrame),
          (∀ᵐ x ∂frameVolume d.frame,
            linearizationSymbol d.isFrame v x (g x).1 (g x).2 (J.1 x) = 0) → J = 0 := by
    intro g hg heq G hG
    have hsub := hg.sub (hm 0).contMDiff
    refine d.eq_zero_of_linearizationSymbol_eq_zero hv (hm 0) hg heq ?_ fun i => ?_
    · refine (tripleToPair.comp_memLp' (Lp.memLp G.1).fst).ae_eq (hG.mono fun x hx => ?_)
      simp [hx, tripleToPair, pairToTriple, Prod.ext_iff]
    · refine (tripleToPair.comp_memLp' (MemLp.eval (Lp.memLp G.1).snd i)).ae_eq
        (hG.mono fun x hx => ?_)
      rw [Function.comp_apply, hx]
      simp only
      have hfd : frameDeriv d.frame i g x =
          frameDeriv d.frame i (fun y => g y - w 0 y) x + frameDeriv d.frame i (w 0) x := by
        rw [← frameDeriv_fun_add d.frame i (hsub.mdifferentiableAt (by simp))
          ((hm 0).contMDiff.mdifferentiableAt (by simp))]
        simp only [sub_add_cancel]
      rw [frameDeriv_clm_apply d.frame i pairToTriple (hsub.mdifferentiableAt (by simp)),
        eq_sub_iff_add_eq.2 hfd.symm]
      simp [tripleToPair, pairToTriple, Prod.ext_iff]
  have hη : ∀ i j : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun x => d.form v x ![d.frame i x, d.frame j x] := fun i j =>
    IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form v)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame j)
  have hs : 2 * Real.sqrt d.strength ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne'
  obtain ⟨i, j, hij, h⟩ := exists_ne_isConjugate (d.isCylindricalEnd hdir) hs hu hc hlim
    (hm 0).contMDiff hη (fun J => (hS J).2) finrank_euclideanSpace_fin hQ hreg
    (d.frameVolume_univ hE) (hm 0).equation (fun k => (hf k).1) (fun k => (hf k).2.1)
    (fun k => (hf k).2.2.2) hD
  exact ⟨φ i, φ j, fun h' => hij (hφ.injective h'),
    ((hf i).2.2.1.trans h).trans (hf j).2.2.1.symm⟩

/-- **Below each level a connected piece has finitely many monopoles.** -/
theorem finite_relClass_le [ConnectedSpace P.carrier] (m : P.H) (k : ℝ) :
    {z : d.Zero | b.constr ℤ d.periods (d.relClass m z) ≤ k}.Finite := by
  by_cases hP : P.numEnds = 0
  · have : IsEmpty (Fin P.numEnds) := by rw [hP]; infer_instance
    have : CompactSpace P.carrier := ⟨by simpa using P.isCompact_compl⟩
    exact d.finite_relClass_le_of_numEnds_eq_zero hP m k
  · refine d.finite_relClass_le_of_forall_exists_isConjugate hP ?_ m k
    intro v w T tail t c C hv hdir hlev htail ht hw
    exact d.exists_isConjugate_of_rate hP hv hdir hlev htail ht hw

end SeibergWitten.TorsionSide.TorusManifold.Data
