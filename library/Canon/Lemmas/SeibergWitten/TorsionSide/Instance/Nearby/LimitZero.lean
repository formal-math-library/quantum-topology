/-
Configurations of one field with residuals tending to zero tend to a zero of the datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndCompactness.Limit
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConjugationTransport
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Representative
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Compactness

/-!
# The limit zero

Configurations of one field with residuals tending to zero, bounded spinors and square means with
uniformly small tails have conjugates tending in square mean to a monopole of the field.  Carried
along the conjugation of this monopole to any representative of its zero which is adapted to the
ends, they tend to the representative, with bounded spinors and with square integrable
derivatives against the reference.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_limit_zero`: the zero.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace PreData

variable (d : P.PreData b)

/-- The phase of compact support of a configuration near the reference in `L²_1` leaves it so. -/
private theorem memLp_phaseGauge_sub {v : P.Field} (hv : IsEndField d.isFrame d.endField v)
    {w : P.carrier → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w) (hws : HasCompactSupport w)
    {f : P.carrier → C₇} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f)
    {D : ↥(frameSobolevJets V₈ d.isFrame)}
    (hD : ∀ᵐ x ∂frameVolume d.frame, D.1 x = (pairToTriple (f x - d.reference x),
      fun i => frameDeriv d.frame i (fun y => pairToTriple (f y - d.reference y)) x)) :
    MemLp (fun x => phaseGauge d.isFrame v w f x - d.reference x) 2 (frameVolume d.frame) ∧
      ∀ i, MemLp (fun x => frameDeriv d.frame i (phaseGauge d.isFrame v w f) x -
        frameDeriv d.frame i d.reference x) 2 (frameVolume d.frame) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set f' := phaseGauge d.isFrame v w f
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f' :=
    contMDiff_phaseGauge ⟨hv.contMDiff, hv.ne_zero⟩ hf hw
  have hev : ∀ x ∉ tsupport w, f' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hx] with y hy
    have h0 : w y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hd0 : ∀ i, frameDeriv d.frame i w y = 0 := fun i =>
      frameDeriv_eq_zero_of_eqOn (isClosed_tsupport w).isOpen_compl
        (fun z hz => image_eq_zero_of_notMem_tsupport hz) hy i
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [f', phaseGauge, h0, phaseQuat_zero]
    · simp [f', phaseGauge, hd0]
  have hd : ∀ {q : P.carrier → C₇}, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ q → ∀ i,
      Continuous fun x => frameDeriv d.frame i q x := fun hq i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i) hq).continuous
  have hLp := Lp.memLp D.1
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ fun y => f y - d.reference y :=
    hf.sub d.contMDiff_reference
  refine ⟨?_, fun i => ?_⟩
  · have h1 : MemLp (fun x => f' x - f x) 2 (frameVolume d.frame) :=
      (hf'.continuous.sub hf.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hws fun x hx => by
          rw [Pi.sub_apply, (hev x hx).eq_of_nhds, sub_self])
    have h2 : MemLp (fun x => f x - d.reference x) 2 (frameVolume d.frame) :=
      ((tripleToPair ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' hLp).ae_eq
        (hD.mono fun x hx => by simp [hx]; rfl)
    exact (h1.add h2).ae_eq (ae_of_all _ fun x => sub_add_sub_cancel _ _ _)
  · have h1 : MemLp (fun x => frameDeriv d.frame i f' x - frameDeriv d.frame i f x) 2
        (frameVolume d.frame) :=
      ((hd hf' i).sub (hd hf i)).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hws fun x hx => by
          have e : frameDeriv d.frame i f' x = frameDeriv d.frame i f x := by
            unfold frameDeriv
            rw [(hev x hx).mfderiv_eq]
            rfl
          exact sub_eq_zero.2 e)
    have h2 : MemLp (fun x => frameDeriv d.frame i f x - frameDeriv d.frame i d.reference x) 2
        (frameVolume d.frame) :=
      ((tripleToPair ∘L ContinuousLinearMap.proj i ∘L
        ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)).comp_memLp' hLp).ae_eq
        (hD.mono fun x hx => by
          have e1 := frameDeriv_fun_add d.frame i (hp.mdifferentiableAt (by simp) (x := x))
            (d.contMDiff_reference.mdifferentiableAt (by simp) (x := x))
          simp only [sub_add_cancel] at e1
          simp only [Function.comp_apply, hx, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
          rw [frameDeriv_clm_apply d.frame i pairToTriple (hp.mdifferentiableAt (by simp)),
            eq_sub_of_add_eq e1.symm]
          rfl)
    exact (h1.add h2).ae_eq (ae_of_all _ fun x => sub_add_sub_cancel _ _ _)

end PreData

namespace Data

variable (d : P.Data b)

/-- **Configurations of one field with residuals tending to zero tend to a zero** of the class
of the field: along a subsequence they have conjugates of the field of any adapted representative
tending to it in square mean, with one bound of the spinors. -/
theorem exists_limit_zero [PreconnectedSpace P.carrier] (hE : P.numEnds ≠ 0)
    {v : P.Field} (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hdir : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {f : ℕ → P.carrier → C₇} (hf : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (f k))
    (hdf : ∀ k i, MemLp (fun x => frameDeriv d.frame i (f k) x -
      frameDeriv d.frame i d.reference x) 2 (frameVolume d.frame))
    {K : ℝ} (hK : ∀ k x, ‖(f k x).1‖ ≤ K) {M : ℝ≥0}
    (hM : ∀ k, eLpNorm (fun x => f k x - d.reference x) 2 (frameVolume d.frame) ≤ M)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (htail : ∀ k (m : ℕ), eLpNorm (fun x => f k x - d.reference x) 2
      ((frameVolume d.frame).restrict {x | (m : ℝ) < d.exhaustion x - max T 0}) ≤
        ENNReal.ofReal (r m))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ k, eLpNorm (fun x => seibergWittenAt d.isFrame v (d.form d.endField) x
      (f k x, fun i => frameDeriv d.frame i (f k) x)) 2 (frameVolume d.frame) ≤
        ENNReal.ofReal (ε k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : d.Zero, (∀ m, d.relClass m z = d.fieldClass m v) ∧
      ∀ p : EndSolution d.isFrame d.endField d.form d.reference, Quot.mk _ p = z →
        (∀ x, 1 < d.exhaustion x →
          direction d.isFrame p.1.1 x = direction d.isFrame d.endField x) →
        Tendsto (fun x => p.1.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
        ∃ h : ℕ → P.carrier → C₇,
          (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (h k) ∧
            IsConjugate d.isFrame (v, f (φ k)) (p.1.1, h k) ∧ (∀ x, ‖(h k x).1‖ ≤ K) ∧
            ∀ i, MemLp (fun x => frameDeriv d.frame i (h k) x -
              frameDeriv d.frame i d.reference x) 2 (frameVolume d.frame)) ∧
          Tendsto (fun k => eLpNorm (fun x => h k x - p.1.2 x) 2 (frameVolume d.frame)) atTop
            (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  have hn : ∀ x, direction d.isFrame v x ⬝ᵥ direction d.isFrame v x = 1 := fun x =>
    dotProduct_direction_self d.isFrame v (hv.ne_zero x)
  obtain ⟨φ, hφ, f', D, D₀, hf', hlimD⟩ :=
    d.exists_screened_subseq_of_residual hE hv hdir hf hdf hK hM hr htail hε hres
  -- the limit monopole
  have hlim₀ : Tendsto d.reference (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
    tendsto_const_nhds.congr' (Filter.mem_of_superset
      (preimage_mem_comap (Ioi_mem_atTop 0)) fun x hx => (d.reference_eq hx).symm)
  have hlim : Tendsto d.reference (comap (fun x => d.exhaustion x - max T 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rwa [d.comap_exhaustion_sub]
  have hη : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun x => d.form d.endField x ![d.frame i x, d.frame j x] := fun i j =>
    (d.isSmoothForm_form _).contMDiff_apply_vectorFields
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
  obtain ⟨S, hS⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  obtain ⟨g, w, hg, hw, hwlim⟩ := exists_limit_monopole hu
    (d.memLp_top_linearizationField_of_tendsto hdir hv d.contMDiff_reference.continuous hlim₀)
    (d.isCylindricalEnd hdir) (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne')
    hlim d.contMDiff_reference finrank_euclideanSpace_fin (d.frameVolume_univ hE) hη
    ((contMDiff_seibergWittenAt_jet hu hη d.contMDiff_reference).continuous
      |>.memLp_of_hasCompactSupport (HasCompactSupport.intro (d.isCompact_le (max T 0))
        fun x hx => d.reference_equation_of_direction_eq hdir (not_le.1 hx)))
    (d.gaugeDefect_reference hv hdir).2 ⟨S, fun J => (hS J).2⟩
    (fun k => (hf' k).1) (fun k => ⟨K, (hf' k).2.1⟩) (hε.comp hφ.tendsto_atTop)
    (fun k => (eLpNorm_congr_norm_ae (ae_of_all _ (hf' k).2.2.1)).trans_le (hres (φ k)))
    (fun k => (hf' k).2.2.2.2) hlimD
  rw [← d.form_eq hE v] at hg
  set p₀ : EndSolution d.isFrame d.endField d.form d.reference := ⟨(v, g), hv, hg⟩
  refine ⟨φ, hφ, Quot.mk _ p₀, fun m => d.relClass_mk m p₀, fun p hpz hpdir hplim => ?_⟩
  have hconj : IsConjugate d.isFrame (v, g) (p.1.1, p.1.2) :=
    ((endZero_mk_eq_iff p p₀).1 hpz).symm
  -- bounds of the spinor of the limit and of the directions
  obtain ⟨Bp, hBp⟩ := d.exists_bound_of_tendsto (f := p.1.2)
    (w := (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) p.2.2.contMDiff.continuous
    (tendsto_sub_nhds_zero_iff.1 (hplim.congr'
      (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => by
        rw [d.reference_eq hx])))
  have hBg : ∀ x, ‖(g x).1‖ ≤ Bp := fun x => by
    obtain ⟨q, -, hq1, -, hqf⟩ := hconj
    have h : ‖(p.1.2 x).1‖ = ‖(g x).1‖ := by
      rw [show p.1.2 x = _ from hqf x]
      show ‖(g x).1 * q x‖ = _
      rw [norm_mul, norm_eq_one_of_normSq (hq1 x), mul_one]
    exact h.symm.trans_le ((norm_fst_le _).trans (hBp x))
  obtain ⟨Dv, hDv⟩ := d.exists_bound_frameDeriv_direction_of_eq hdir hv
  obtain ⟨Dp, hDp⟩ := d.exists_bound_frameDeriv_direction_of_eq hpdir p.2.1
  -- the conjugates carried to the field of the representative
  have hstep : ∀ k, ∃ h : P.carrier → C₇, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ h ∧
      IsConjugate d.isFrame (v, f (φ k)) (p.1.1, h) ∧ (∀ x, ‖(h x).1‖ ≤ K) ∧
      (∀ i, MemLp (fun x => frameDeriv d.frame i h x - frameDeriv d.frame i d.reference x) 2
        (frameVolume d.frame)) ∧
      ∀ x, ‖h x - p.1.2 x‖ = ‖phaseGauge d.isFrame v (w k) (f' k) x - g x‖ := fun k => by
    obtain ⟨hh₀, hdh₀⟩ := d.memLp_phaseGauge_sub hv (hw k).1 (hw k).2 (hf' k).1 (hf' k).2.2.2.2
    have hsp : ∀ x, ‖(phaseGauge d.isFrame v (w k) (f' k) x).1‖ ≤ K := fun x => by
      show ‖(f' k x).1 * phaseQuat (direction d.isFrame v x) (w k x)‖ ≤ K
      rw [norm_mul, norm_eq_one_of_normSq (normSq_phaseQuat (hn x) _), mul_one]
      exact (hf' k).2.1 x
    obtain ⟨h, hh, hc, hnorm, hspin, hd⟩ := hconj.exists_transport_memLp
      (contMDiff_direction d.isFrame v hv.contMDiff hv.ne_zero) hn
      (D := ‖imQCLM‖ * max Dv Dp)
      (fun x i => (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hDv x i).trans (le_max_left _ _)) (norm_nonneg _)))
      (fun x i => (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hDp x i).trans (le_max_right _ _)) (norm_nonneg _)))
      hg.contMDiff p.2.2.contMDiff
      (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp_memLp'
        (p.2.2.memLp_sub.sub hg.memLp_sub)).ae_eq (ae_of_all _ fun x => by simp))
      (contMDiff_phaseGauge hu (hf' k).1 (hw k).1)
      ((hh₀.sub hg.memLp_sub).ae_eq (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _))
      (fun i => ((hdh₀ i).sub (hg.memLp_frameDeriv_sub i)).ae_eq
        (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _))
      (K := K + Bp) (fun x => (norm_sub_le _ _).trans (add_le_add (hsp x) (hBg x)))
    exact ⟨h, hh, (hf' k).2.2.2.1.trans ((isConjugate_phaseGauge hu hn (hw k).1).trans hc),
      fun x => (hspin x).trans_le (hsp x),
      fun i => ((hd i).add (p.2.2.memLp_frameDeriv_sub i)).ae_eq
        (ae_of_all _ fun x => sub_add_sub_cancel _ _ _), hnorm⟩
  choose h hh hc hspin hd hnorm using hstep
  exact ⟨h, fun k => ⟨hh k, hc k, hspin k, hd k⟩,
    hwlim.congr fun k => (eLpNorm_congr_norm_ae (ae_of_all _ (hnorm k))).symm⟩

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
