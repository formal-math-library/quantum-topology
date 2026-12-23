/-
Restricted perturbations and exact forms.
-/
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Restricted perturbations and exact forms

On a compact Hausdorff three-manifold without boundary with a smooth frame `e`, let `β` be a
one-form with smooth components `β l = β (e l)` and `dβ` its exterior derivative, with the
components `Manifold.frameCurl he β`.

* `SeibergWitten.exists_mem_frameSobolevJets_of_forall_contMDiff`: `β` is of class `L²_1`, with a
  jet of the frame.
* `SeibergWitten.frameTwoForm_frameCurl_mem_closedTwoForms`: `dβ` is a closed two-form of every
  Sobolev class (`SeibergWitten.closedTwoForms`).
* `SeibergWitten.exists_frameSobolevJets_curvature_add_frameCurl_iff`: a gauge field of class `L²_1`
  with `F_A + i (η + dβ) = 0` exists if and only if one with `F_A + i η = 0` exists; so
  membership in the restricted perturbation space (`SeibergWitten.restrictedPerturbations`)
  depends on the class of the form modulo exact forms only.
-/

open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The curvature of the gauge field `A₀ + i (a + b)`: the curvature of `A₀ + i a` plus the
exterior derivative of `b`. -/
theorem curvature_add (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    curvature he u x (a + b) (da + db) k l =
      curvature he u x a da k l
        + (db k l - db l k - ∑ m, structureFunction he k l m x * b m) := by
  unfold curvature
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **The jet of a smooth one-form.**  On a compact Hausdorff manifold without boundary a
one-form with smooth components `β l = β (e l)` in the frame is of class `L²_1`: there is a jet
of the frame whose components are the `β l` and whose derivatives are the `e i (β l)`, almost
everywhere. -/
theorem exists_mem_frameSobolevJets_of_forall_contMDiff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {β : Fin 3 → M → ℝ}
    (hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (β l)) :
    ∃ b ∈ frameSobolevJets (Fin 3 → ℝ) he, ∀ᵐ x ∂frameVolume e,
      (b x).1 = (fun l => β l x) ∧ (b x).2 = fun i l => frameDeriv e i (β l) x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  set B : M → Fin 3 → ℝ := fun y l => β l y with hBdef
  have hB : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ B := contMDiff_pi_space.2 fun l => hβ l
  have hcont : Continuous fun x => (B x, fun i => frameDeriv e i B x) :=
    hB.continuous.prodMk (continuous_pi fun i => (contMDiff_frameDeriv (hE i) hB).continuous)
  have hF : MemLp (fun x => (B x, fun i => frameDeriv e i B x)) 2 (frameVolume e) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdB : ∀ (i l : Fin 3) (x : M), frameDeriv e i B x l = frameDeriv e i (β l) x := by
    intro i l x
    exact (frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l)
      (hB.mdifferentiable (by simp) x)).symm
  refine ⟨hF.toLp _, ?_, ?_⟩
  · intro i
    refine (isWeakFrameDeriv_frameDeriv he i (hB.of_le (by simp))).congr ?_ ?_
    · filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
  · filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
    exact ⟨rfl, funext fun i => funext fun l => hdB i l x⟩

/-- **Exact forms and reducible monopoles.**  On a compact Hausdorff three-manifold without
boundary let `β` be a one-form with smooth components in the frame, with the exterior derivative
`dβ` (`Manifold.frameCurl`).  A gauge field of class `L²_1` with `F_A + i (η + dβ) = 0` almost
everywhere exists if and only if one with `F_A + i η = 0` exists: the two differ by `i β`. -/
theorem exists_frameSobolevJets_curvature_add_frameCurl_iff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) {β : Fin 3 → M → ℝ}
    (hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (β l))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + (η x ![e (i + 1) x, e (i + 2) x] + frameCurl he β i x) = 0) ↔
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0 := by
  obtain ⟨b, hb, hbe⟩ := exists_mem_frameSobolevJets_of_forall_contMDiff he hβ
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨a.1 + b, Submodule.add_mem _ a.2 hb⟩, ?_⟩
    filter_upwards [ha, hbe, Lp.coeFn_add a.1 b] with x hx hbx hadd i
    rw [hadd, Pi.add_apply, Prod.fst_add, Prod.snd_add, curvature_add, hbx.1, hbx.2]
    have h := hx i
    unfold frameCurl at h
    linarith
  · rintro ⟨a, ha⟩
    refine ⟨⟨a.1 - b, Submodule.sub_mem _ a.2 hb⟩, ?_⟩
    filter_upwards [ha, hbe, Lp.coeFn_sub a.1 b] with x hx hbx hsub i
    rw [hsub, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, curvature_sub, hbx.1, hbx.2]
    have h := hx i
    unfold frameCurl
    linarith

/-- **Exact forms are closed.**  On a compact Hausdorff three-manifold without boundary the
exterior derivative `dβ` of a one-form with smooth components in the frame, the two-form with
the components `Manifold.frameCurl he β`, is a closed two-form of every Sobolev class: its
components are smooth, and the integral of `dw ∧ dβ` vanishes for every smooth function `w` by
Stokes' formula. -/
theorem frameTwoForm_frameCurl_mem_closedTwoForms [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {β : Fin 3 → M → ℝ}
    (hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (β l)) :
    frameTwoForm he (fun x i => frameCurl he β i x) ∈ closedTwoForms he k := by
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have hc : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => frameCurl he β i x := by
    intro i
    unfold frameCurl
    exact ((contMDiff_frameDeriv (hE _) (hβ _)).sub (contMDiff_frameDeriv (hE _) (hβ _))).sub
      (contMDiff_finsetSum fun l _ => (contMDiff_structureFunction he _ _ l).mul (hβ l))
  refine ⟨fun i j => memFrameL2Sobolev_frameTwoForm he
    (fun i => memFrameL2Sobolev_of_contMDiff he k (hc i)) i j, fun w hw _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  exact integral_sum_mul_frameCurl he (η := fun l => frameDeriv e l w)
    (fun l => contMDiff_frameDeriv (hE l) hw) hβ (fun k x => frameCurl_frameDeriv he hw k x)

end SeibergWitten
