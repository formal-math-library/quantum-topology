/-
Monopoles of nearby data near monopoles which are not conjugate are not conjugate.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConjugationTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeInjective
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Isolation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndSobolev
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Hypotheses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Read

/-!
# Separation of the monopoles of nearby data

As the data move to nearby classes let monopoles of the moved data tend in square mean to two
monopoles of the datum which are not conjugate.  Were two of them conjugate at a late stage, then
read in the frame of the datum the conjugation would carry the first monopole of the datum to a
monopole of the second field as near as wished to the second monopole, hence conjugate to it: for
regular data the monopoles are isolated.  So from some stage on they are not conjugate.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_forall_isConjugate_of_close`: isolation in
  the frame of regular data.
* `SeibergWitten.TorsionSide.TorusManifold.Data.eventually_not_isConjugate`: the separation.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace PreData

variable (d : P.PreData b) {α : Type*} {l : Filter α} {S : α → d.Shift}

/-- Configurations of the moved frames which tend to one of the datum in square mean do so when
they are read in the frame of the datum. -/
private theorem tendsto_eLpNorm_read_sub
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    {f : P.carrier → C₇} {a : α → P.carrier → C₇}
    (h : Tendsto (fun s => eLpNorm (fun x => a s x -
      ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 2 (frameVolume (S s).frame))
      l (𝓝 0)) :
    Tendsto (fun s => eLpNorm (fun x => ((a s x).1,
      frameMatrix (S s).isFrame d.frame x *ᵥ (a s x).2) - f x) 2 (frameVolume d.frame)) l (𝓝 0) :=
  by
  have h6 := ENNReal.Tendsto.const_mul h
    (Or.inr (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 6)) ENNReal.ofNat_ne_top :
      ENNReal.ofReal 6 * 2 ≠ ⊤))
  rw [mul_zero] at h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hw (1 / 12) (by norm_num)] with s hs
  have h12 := fun x => shiftFrame_bounds (S s).isFrame (x := x) fun m => (hs x m).1
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 6) (g := fun x => a s x -
    ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2))
    (ae_of_all _ fun x => ?_) 2).trans ?_
  · set M := frameMatrix (S s).isFrame d.frame x
    set w := (a s x).2 - frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2
    have hw' : M *ᵥ (a s x).2 - (f x).2 = M *ᵥ w := by
      rw [Matrix.mulVec_sub, frameMatrix_mulVec_mulVec (S s).isFrame d.isFrame]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    · exact (norm_fst_le (a s x - ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2))).trans
        (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
    · simp only [Prod.snd_sub, hw', Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_of_eq
        (by simp; ring : ∑ _k : Fin 3, 2 * ‖a s x -
          ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)‖ = 6 * ‖a s x -
          ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)‖)))
      rw [norm_mul]
      exact mul_le_mul ((h12 x).2.2.1 j k) ((norm_le_pi_norm w k).trans (norm_snd_le (a s x -
        ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2))))
        (norm_nonneg _) zero_le_two
  · rw [mul_assoc]
    exact mul_le_mul' le_rfl (eLpNorm_le_two_mul
      (frameVolume_le_smul_of_frameRatio_le (S s).isFrame d.isFrame fun x => (h12 x).2.2.2) _)

end PreData

namespace Data

variable (d : P.Data b) {α : Type*} {l : Filter α} {S : α → d.toPreData.Shift}

/-- **Monopoles of regular data are isolated**: near a monopole which tends to the reference every
monopole of its field with bounded spinor is conjugate to it. -/
theorem exists_forall_isConjugate_of_close [PreconnectedSpace P.carrier] (hE : P.numEnds ≠ 0)
    {v : P.Field} (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hdv : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {g : P.carrier → C₇} (hg : IsEndMonopole d.isFrame v (d.form v) d.reference g)
    (hglim : Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, IsEndMonopole d.isFrame v (d.form v) d.reference h →
      (∀ x, ‖(h x).1‖ ≤ B) →
      eLpNorm (fun x => h x - g x) 2 (frameVolume d.frame) ≤ ENNReal.ofReal δ →
      IsConjugate d.isFrame (v, h) (v, g) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have := completeSpace_frameSobolevJets (V := V₈) d.isFrame
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, v x ≠ 0 :=
    ⟨hv.contMDiff, hv.ne_zero⟩
  have hs := (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
  have hlim₀ : Tendsto g (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
    tendsto_sub_nhds_zero_iff.1 (hglim.congr' (((eventually_gt_atTop (0 : ℝ)).comap
      d.exhaustion).mono fun x hx => by rw [d.reference_eq hx]))
  have hend := d.isCylindricalEnd hdv
  have hlim : Tendsto g (comap (fun x => d.exhaustion x - max T 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rwa [d.comap_exhaustion_sub]
  have hgm := d.memLp_top_linearizationField_of_tendsto hdv hv hg.contMDiff.continuous hlim₀
  obtain ⟨C, hC⟩ :=
    (boundedLinearization d.isFrame v g hgm).antilipschitz_of_injective_of_isClosed_range
      (d.injective_boundedLinearization hv hg hgm)
      (semiFredholm_boundedLinearization hend hs hgm hlim).2
  obtain ⟨C', -, hC'⟩ := exists_norm_le_gaugeImage hgm hend hs hlim fun k hk =>
    eq_zero_of_gaugeImage_eq_zero (d.frameVolume_univ hE) hk
  obtain ⟨B', hB'⟩ := d.exists_bound_of_tendsto (f := g) hg.contMDiff.continuous hlim₀
  obtain ⟨S₄, hS⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  obtain ⟨δ, hδ, hiso⟩ := exists_forall_isConjugate_of_near (M := P.carrier) (I := 𝓡 3)
    finrank_euclideanSpace_fin (max (C : ℝ) C') S₄ (max B B')
  refine ⟨δ, hδ, fun h hh hhB hclose => hiso (he := d.isFrame) (c := g) (η := d.form v) hend hs hu
    hgm hlim hg.contMDiff (fun i j => (d.isSmoothForm_form _).contMDiff_apply_vectorFields
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)) hg.equation
    (fun J => (ZeroHomClass.bound_of_antilipschitz _ hC J).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun k => (hC' k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    (fun J => (hS J).1) ⟨S₄, fun J => (hS J).2⟩
    (fun x => ((norm_fst_le _).trans (hB' x)).trans (le_max_right _ _))
    (fun x => (hhB x).trans (le_max_left _ _)) hh.contMDiff hh.equation
    (fun i => ((hh.memLp_frameDeriv_sub i).sub (hg.memLp_frameDeriv_sub i)).ae_eq
      (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _)) hclose⟩

/-- **Non-conjugacy persists**: monopoles of nearby data which tend to two monopoles of the datum
which are not conjugate are not conjugate from some stage on. -/
theorem eventually_not_isConjugate [PreconnectedSpace P.carrier] (hE : P.numEnds ≠ 0)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    {u v : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hv : IsEndField d.isFrame d.endField v) {T : ℝ}
    (hdu : ∀ x, T < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hdv : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)
    {f g : P.carrier → C₇} (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (hflim : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hg : IsEndMonopole d.isFrame v (d.form v) d.reference g)
    (hglim : Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hne : ¬ IsConjugate d.isFrame (u, f) (v, g))
    {ua ub : α → P.Field} {a c : α → P.carrier → C₇}
    (hua : ∀ᶠ s in l, direction (S s).isFrame (ua s) = direction d.isFrame u)
    (hub : ∀ᶠ s in l, direction (S s).isFrame (ub s) = direction d.isFrame v)
    (ha : ∀ᶠ s in l, IsEndMonopole (S s).isFrame (ua s) (S s).form d.reference (a s))
    (hc : ∀ᶠ s in l, IsEndMonopole (S s).isFrame (ub s) (S s).form d.reference (c s))
    {B : ℝ} (haB : ∀ᶠ s in l, ∀ x, ‖(a s x).1‖ ≤ B)
    (hat : Tendsto (fun s => eLpNorm (fun x => a s x -
      ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 2 (frameVolume (S s).frame))
      l (𝓝 0))
    (hct : Tendsto (fun s => eLpNorm (fun x => c s x -
      ((g x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (g x).2)) 2 (frameVolume (S s).frame))
      l (𝓝 0)) :
    ∀ᶠ s in l, ¬ IsConjugate (S s).isFrame (ua s, a s) (ub s, c s) := by
  set w : C₇ := (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)
  obtain ⟨Bf, hBf⟩ := d.exists_bound_of_tendsto (f := fun x => (f x).1) (w := w.1)
    (continuous_fst.comp hf.contMDiff.continuous)
    ((continuous_fst.tendsto w).comp (tendsto_sub_nhds_zero_iff.1 (hflim.congr'
      (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => by
        rw [d.reference_eq hx]))))
  obtain ⟨δ, hδ, hiso⟩ := d.exists_forall_isConjugate_of_close hE hv hdv hg hglim Bf
  obtain ⟨Du, hDu⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  obtain ⟨Dv, hDv⟩ := d.exists_bound_frameDeriv_direction_of_eq hdv hv
  have hdist := (d.toPreData.tendsto_eLpNorm_read_sub hw hat).add
    (d.toPreData.tendsto_eLpNorm_read_sub hw hct)
  rw [add_zero] at hdist
  filter_upwards [hua, hub, ha, hc, haB, d.eventually_read_le hw 1 one_pos,
    hdist.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)] with s hsu hsv hsa hsc hsB hread hlt hconj
  set a' := fun y => ((a s y).1, frameMatrix (S s).isFrame d.frame y *ᵥ (a s y).2)
  set c' := fun y => ((c s y).1, frameMatrix (S s).isFrame d.frame y *ᵥ (c s y).2)
  obtain ⟨⟨ha2, hda⟩, -⟩ :=
    hread (a s) hsa.contMDiff hsa.memLp_sub hsa.memLp_frameDeriv_sub
  obtain ⟨⟨hc2, hdc⟩, -⟩ :=
    hread (c s) hsc.contMDiff hsc.memLp_sub hsc.memLp_frameDeriv_sub
  obtain ⟨h, hh, hfh, hhc, hh1⟩ := IsConjugate.exists_transport_monopole
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame u (hu.ne_zero x))
    (D := ‖imQCLM‖ * max Du Dv)
    (fun x i => (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hDu x i).trans (le_max_left _ _)) (norm_nonneg _)))
    (fun x i => (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hDv x i).trans (le_max_right _ _)) (norm_nonneg _)))
    (hconj.read hsu hsv) (contMDiff_read d.isFrame (S s).isFrame hsa.contMDiff) ha2 hda
    (contMDiff_read d.isFrame (S s).isFrame hsc.contMDiff) hc2 hdc hf (K := Bf + B)
    (fun x => (norm_sub_le _ _).trans (add_le_add (hBf x) (hsB x)))
  rw [d.form_eq hE u, ← d.form_eq hE v] at hh
  refine hne (hfh.trans (hiso h hh (fun x => (hh1 x).trans_le (hBf x)) (le_trans ?_ hlt.le)))
  refine (eLpNorm_mono_real (g := fun x => ‖a' x - f x‖ + ‖c' x - g x‖) fun x => ?_).trans
    ((eLpNorm_add_le (Continuous.aestronglyMeasurable ?_) (Continuous.aestronglyMeasurable ?_)
      one_le_two).trans (le_of_eq ?_))
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (c' x) _).trans (add_le_add ?_ le_rfl)
    rw [hhc x, norm_sub_rev]
  · exact ((contMDiff_read d.isFrame (S s).isFrame hsa.contMDiff).continuous.sub
      hf.contMDiff.continuous).norm
  · exact ((contMDiff_read d.isFrame (S s).isFrame hsc.contMDiff).continuous.sub
      hg.contMDiff.continuous).norm
  · rw [eLpNorm_norm, eLpNorm_norm]

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
