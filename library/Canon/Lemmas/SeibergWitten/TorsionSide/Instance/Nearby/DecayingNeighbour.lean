/-
Monopoles are limits of monopoles of their field which tend to the reference along the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ReadConjugation
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.CutPhase
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.ConjugationTail
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Control
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndGauge
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Energy

/-!
# Monopoles tending to the reference, dense in `L²_1`

A monopole whose field has the direction of the field of the ends there is conjugate to one in
the unitary gauge, which tends to the reference along the ends.  The conjugation tends to one, so
it may be taken back far along the ends: this gives monopoles of the same field which tend to the
reference and are as near as wished to the first one in `L²_1`.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_decaying_monopole_near`: the monopoles.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- A jet of pairs as a jet of triples has the same norm. -/
private theorem norm_jetCompL_pairToTriple {e : Fin 3 → P.Field}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (J : ↥(frameSobolevJets C₇ he)) : ‖jetCompL he pairToTriple J‖ = ‖J‖ := by
  show ‖(jetCompL he pairToTriple J).1‖ = ‖J.1‖
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [coeFn_jetCompL he pairToTriple J] with x hx
  rw [hx]
  simp [Prod.norm_def, Pi.norm_def, Prod.nnnorm_def]

/-- **Monopoles tending to the reference are dense**: as near as wished in `L²_1` to a monopole
whose field has the direction of the field of the ends there is a monopole of the same field
which tends to the reference. -/
theorem exists_decaying_monopole_near (hE : P.numEnds ≠ 0) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {g : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hg : IsEndMonopole d.isFrame u (d.form u) d.reference g) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ),
      IsEndMonopole d.isFrame u (d.form u) d.reference g' ∧
      Tendsto (fun x => g' x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) ∧
      ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) d.isFrame), ‖J‖ ≤ ε ∧
        ∀ᵐ x ∂frameVolume d.frame, J.1 x = (pairToTriple (g' x - g x),
          fun i => pairToTriple (frameDeriv d.frame i g' x - frameDeriv d.frame i g x)) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain ⟨𝓛, B, h𝓛, hd⟩ := d.exists_isControlled
  obtain ⟨E₀, hE₀⟩ := exists_energy_le_level (b := b) hE d.strength B
    (∑ j, d.periods j * IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u)
  obtain ⟨hi, hI⟩ := hE₀ 𝓛 d hd u g hu hg hdu le_rfl
  obtain ⟨T, tail, t, -, ht, hrep⟩ :=
    exists_unitary_representative (b := b) d.strength_pos h𝓛 B E₀
  obtain ⟨v, f, hc, hv, hf, hdv, hrate⟩ := hrep d hd u g hu hg hdu hi hI
  set T' := max T 1
  have hu' : ∀ x, T' < d.exhaustion x →
      direction d.isFrame u x = direction d.isFrame d.endField x :=
    fun x hx => hdu x ((le_max_right _ _).trans_lt hx)
  have hv' : ∀ x, T' < d.exhaustion x →
      direction d.isFrame v x = direction d.isFrame d.endField x :=
    fun x hx => hdv x ((le_max_left _ _).trans_lt hx)
  obtain ⟨Γ, hΓ, hΓ1, hΓc, hΓf⟩ := hc.symm
  have hlimΓ := d.tendsto_conjugation hv' hu' hf hg hΓ hΓ1 hΓc hΓf
  have hvd := contMDiff_direction d.isFrame v hv.contMDiff hv.ne_zero
  have hvn : ∀ x, direction d.isFrame v x ⬝ᵥ direction d.isFrame v x = 1 := fun x =>
    dotProduct_direction_self d.isFrame v (hv.ne_zero x)
  obtain ⟨D₁, hD₁⟩ := d.exists_bound_frameDeriv_direction_of_eq hv' hv
  obtain ⟨Jf, hJf⟩ := exists_jet_of_memLp_sub (he := d.isFrame) hf.contMDiff d.contMDiff_reference
    hf.memLp_sub hf.memLp_frameDeriv_sub
  obtain ⟨Jg, hJg⟩ := exists_jet_of_memLp_sub (he := d.isFrame) hg.contMDiff d.contMDiff_reference
    hg.memLp_sub hg.memLp_frameDeriv_sub
  set τ := fun x => d.exhaustion x - max T' 0 with hτ
  have hpos : ∀ x, 0 < τ x → T' < d.exhaustion x ∧ 0 < d.exhaustion x := fun x hx =>
    ⟨by linarith [le_max_left T' 0, hx], by linarith [le_max_right T' 0, hx]⟩
  obtain ⟨G, J, hG, hJ⟩ := exists_cut_conjugations (he := d.isFrame) (τ := τ)
    (d.isCylindricalEnd hv') hvd ⟨hu.contMDiff, hu.ne_zero⟩ (c := d.reference) (R := d.reference)
    (R₁ := 0) (b := D₁) (s := 2 * Real.sqrt d.strength)
    (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
    (fun x hx => ⟨d.reference_eq (hpos x hx).2, d.reference_eq (hpos x hx).2,
      (hv' x (hpos x hx).1).trans (hu' x (hpos x hx).1).symm⟩)
    (fun x _ => hD₁ x) hf.contMDiff hg.contMDiff
    (d := jetCompL d.isFrame tripleToPair Jf) (D := jetCompL d.isFrame tripleToPair Jg)
    (by filter_upwards [coeFn_jetCompL d.isFrame tripleToPair Jf, hJf] with x h1 h2
        rw [h1, h2]
        simp
        exact ⟨rfl, rfl⟩)
    (by filter_upwards [coeFn_jetCompL d.isFrame tripleToPair Jg, hJg] with x h1 h2
        rw [h1, h2]
        simp
        exact ⟨rfl, rfl⟩)
    hΓ hΓ1 hΓc hΓf (by rw [hτ, d.comap_exhaustion_sub]; exact hlimΓ)
  obtain ⟨k, hk⟩ := (hJ.eventually (ge_mem_nhds hε)).exists
  obtain ⟨hGs, hG1, hGc, ⟨m, hm⟩, hGJ⟩ := hG k
  set g' : P.carrier → C₇ :=
    fun x => ((f x).1 * G k x, (f x).2 + conjugationForm d.isFrame v (G k) x) with hg'def
  have hg's : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ g' :=
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf.contMDiff) hGs).prodMk_space
      (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf.contMDiff).add
        (contMDiff_conjugationForm hvd hGs))
  have hjet : ∀ᵐ x ∂frameVolume d.frame, (J k).1 x = (g' x - g x,
      fun i => frameDeriv d.frame i g' x - frameDeriv d.frame i g x) := by
    filter_upwards [hGJ] with x hx
    rw [hx, ← frameDeriv_conjugated hvd hGs hf.contMDiff x]
    rfl
  have hJ2 := Lp.memLp (J k).1
  have hcj : IsConjugate d.isFrame (v, f) (u, g') := ⟨G k, hGs, hG1, hGc, fun _ => rfl⟩
  refine ⟨g', ⟨hg's, fun x => ?_, ?_, fun i => ?_⟩, ?_, jetCompL d.isFrame pairToTriple (J k), ?_,
    ?_⟩
  · refine norm_eq_zero.1 ((hcj.norm_seibergWittenAt hvd hvn hf.contMDiff _ x).trans ?_)
    rw [d.form_eq hE u, ← d.form_eq hE v, hf.equation x, norm_zero]
  · refine (((ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇)).comp_memLp' hJ2).add
      hg.memLp_sub).ae_eq ?_
    filter_upwards [hjet] with x hx
    simp [hx]
  · refine ((((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ C₇ (Fin 3 → C₇))).comp_memLp' hJ2).add
        (hg.memLp_frameDeriv_sub i)).ae_eq ?_
    filter_upwards [hjet] with x hx
    simp [hx]
  · have hflim : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) := by
      have h := (d.tendsto_of_rate ht fun m x hx => (hrate m).2.2 x hx).sub_const
        (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)
      rw [sub_self] at h
      exact h.congr' (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono
        fun x hx => by simp only [d.reference_eq hx])
    refine hflim.congr' (((eventually_gt_atTop (m + max T' 0)).comap d.exhaustion).mono
      fun x hx => ?_)
    have hev : G k =ᶠ[𝓝 x] fun _ => 1 :=
      eventually_of_mem ((isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).mem_nhds
        (show m + max T' 0 < d.exhaustion x from hx)) fun y (hy : m + max T' 0 < d.exhaustion y) =>
          hm y (by show m < d.exhaustion y - max T' 0; linarith)
    simp [hg'def, hev.eq_of_nhds, conjugationForm_congr hev, conjugationForm_one]
  · rwa [norm_jetCompL_pairToTriple]
  · filter_upwards [coeFn_jetCompL d.isFrame pairToTriple (J k), hjet] with x h1 h2
    rw [h1, h2]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
