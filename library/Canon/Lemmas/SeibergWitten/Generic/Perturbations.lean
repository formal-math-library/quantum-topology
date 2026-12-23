/-
Perturbations by smooth co-closed one-forms.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.Generic.SliceMap
import Canon.Lemmas.SeibergWitten.Invariance.WallPath

/-!
# Perturbations by co-closed one-forms

A smooth co-closed one-form gives a smooth closed two-form, by which the equations in the slice
move by a constant.  Small combinations of finitely many of them keep a perturbation off the
wall.

## Main definitions and results

* `SeibergWitten.coclosedForms`: the forms.
* `SeibergWitten.exists_formValue`: the constant by which the equations move.
* `SeibergWitten.exists_forall_mem_restrictedPerturbations`: small combinations stay off the
  wall.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.FrameHodge Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The smooth co-closed one-forms, by their components in the frame. -/
def coclosedForms (he : IsLocalFrameOn I E ∞ e univ) : Submodule ℝ (M → Fin 3 → ℝ) where
  carrier := {κ | ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ κ ∧
    ∀ x, ∑ i, (frameDeriv e i (fun y => κ y i) x + frameDivergence he i x * κ x i) = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun x => by
    have hd : ∀ i, frameDeriv e i (fun y => a y i + b y i) x =
        frameDeriv e i (fun y => a y i) x + frameDeriv e i (fun y => b y i) x := fun i =>
      frameDeriv_fun_add e i ((contMDiff_pi_space.1 ha.1 i).mdifferentiableAt (by simp))
        ((contMDiff_pi_space.1 hb.1 i).mdifferentiableAt (by simp))
    have h1 := ha.2 x
    have h2 := hb.2 x
    simp only [Pi.add_apply, hd, Fin.sum_univ_three] at h1 h2 ⊢
    linarith⟩
  zero_mem' := ⟨contMDiff_const, fun x => by
    simp [frameDeriv_constant]⟩
  smul_mem' := fun r a ha =>
    ⟨(contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => r).smul ha.1, fun x => by
    have hd : ∀ i, frameDeriv e i (fun y => r * a y i) x =
        r * frameDeriv e i (fun y => a y i) x := fun i => by
      have := frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℝ r)
        (f := fun y => a y i) ((contMDiff_pi_space.1 ha.1 i).mdifferentiableAt (by simp)) (x := x)
      simpa using this
    have h1 := ha.2 x
    simp only [Pi.smul_apply, smul_eq_mul, hd, mul_left_comm _ r, ← mul_add, ← Finset.mul_sum]
    rw [h1, mul_zero]⟩

/-- Adding the two-form of a one-form moves the equations by that form. -/
theorem sliceEquation_add_frameTwoForm [FiniteDimensional ℝ E]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (κ : M → Fin 3 → ℝ) (x : M)
    (J : V₈ × (Fin 3 → V₈)) :
    sliceEquation he u (η + frameTwoForm he κ) x J =
      sliceEquation he u η x J + (0, -κ x, 0) := by
  simp only [sliceEquation, seibergWittenAt, pairToTriple_apply, tripleToPair_apply,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, frameTwoForm_apply_succ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext k
    simp
    ring
  · simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}

/-- The two-form of a co-closed form is closed, of every class. -/
theorem frameTwoForm_mem_closedTwoForms {κ : M → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms he) (k : ℕ) :
    frameTwoForm he κ ∈ closedTwoForms he k := by
  have hs := contMDiff_pi_space.1 hκ.1
  refine ⟨fun i j => memFrameL2Sobolev_frameTwoForm he
    (fun m => memFrameL2Sobolev_of_contMDiff he k (hs m)) i j, fun g hg _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  exact integral_sum_frameDeriv_mul_eq_zero he hg (κ := fun i x => κ x i) hs hκ.2

/-- **The constant of a perturbation**: co-closed one-forms as square integrable triples in the
target, with the sign with which they move the equations. -/
theorem exists_formValue (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ b : coclosedForms he →ₗ[ℝ] sliceRange he, ∀ κ : coclosedForms he,
      ⇑(b κ : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈) := by
  have := isFiniteMeasure_frameVolume he
  have hm : ∀ κ : coclosedForms he, MemLp
      (fun x => tripleEquiv ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈)) 2 (frameVolume e) := fun κ =>
    (tripleEquiv.continuous.comp (continuous_const.prodMk
      (κ.2.1.continuous.neg.prodMk continuous_const))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmem : ∀ κ, (hm κ).toLp _ ∈ sliceRange he := fun κ =>
    mem_sliceRange_of_pairProj (v := fun x => ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈))
      ((hm κ).coeFn_toLp.mono fun x hx => hx.trans (by simp))
  refine ⟨LinearMap.mk ⟨fun κ => ⟨(hm κ).toLp _, hmem κ⟩, fun a b => ?_⟩ (fun r a => ?_),
    fun κ => (hm κ).coeFn_toLp⟩
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [(hm (a + b)).coeFn_toLp, (hm a).coeFn_toLp, (hm b).coeFn_toLp,
      Lp.coeFn_add ((hm a).toLp _) ((hm b).toLp _)] with x h1 h2 h3 h4
    refine (h1.trans ?_).trans h4.symm
    rw [Pi.add_apply, h2, h3, ← map_add]
    simp [add_comm]
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [(hm (r • a)).coeFn_toLp, (hm a).coeFn_toLp,
      Lp.coeFn_smul r ((hm a).toLp _)] with x h1 h2 h3
    refine (h1.trans ?_).trans h3.symm
    rw [Pi.smul_apply, h2, ← map_smul]
    simp

/-- The pairing with the harmonic forms moves by the pairing of the one-form. -/
theorem wallCoord_add_frameTwoForm
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k)
    {κ : M → Fin 3 → ℝ} (hκ : Continuous κ) {b : M → Fin 3 → ℝ} (hb : Continuous b) :
    wallCoord he u (η + frameTwoForm he κ) b =
      wallCoord he u η b - ∫ x, ∑ i, κ x i * b x i ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hw := (memLp_wallForm_and_closed he hu hu0 hη).1
  have h1 : Integrable (fun x => ∑ i, wallForm he u η x i * b x i) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 hw i).integrable_mul
      (((continuous_apply i).comp hb).memLp_of_hasCompactSupport
        (p := 2) (HasCompactSupport.of_compactSpace _))
  have h2 : Integrable (fun x => ∑ i, κ x i * b x i) (frameVolume e) :=
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hκ).mul
      ((continuous_apply i).comp hb)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [wallCoord, wallCoord, ← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [wallForm, Pi.add_apply, ContinuousAlternatingMap.add_apply, frameTwoForm_apply_succ,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Small combinations stay off the wall.** -/
theorem exists_forall_mem_restrictedPerturbations
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) (s : Finset (coclosedForms he)) :
    ∃ δ > (0 : ℝ), ∀ t : s → ℝ, ‖t‖ < δ → ∀ k,
      η + frameTwoForm he ((∑ i : s, t i • (i : coclosedForms he) : coclosedForms he) :
        M → Fin 3 → ℝ) ∈ restrictedPerturbations he u k := by
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ harmonicForms he, wallCoord he u η b ≠ 0 := by
    by_contra! h
    exact (hη 0).2 ((exists_reducible_iff_wallCoord he hu hu0 (hη 0).1).2 h)
  have hbc := (contMDiff_and_signature_eq_zero hb).1.continuous
  set L : (s → ℝ) → ℝ := fun t => ∫ x, ∑ i,
    ((∑ j : s, t j • (j : coclosedForms he) : coclosedForms he) : M → Fin 3 → ℝ) x i * b x i
      ∂frameVolume e
  have hL : L = fun t => ∑ j : s, t j *
      ∫ x, ∑ i, ((j : coclosedForms he) : M → Fin 3 → ℝ) x i * b x i ∂frameVolume e := by
    have := isFiniteMeasure_frameVolume he
    funext t
    simp only [L, ← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · intro j _
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (j : coclosedForms he).2.1.continuous).mul
          ((continuous_apply i).comp hbc)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hLc : Continuous L := by
    rw [hL]
    fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : s → ℝ), wallCoord he u η b - L t ≠ 0 :=
    (continuous_const.sub hLc).continuousAt.eventually_ne (by simpa [hL] using hb0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun t ht k => ?_⟩
  set κ : coclosedForms he := ∑ i : s, t i • (i : coclosedForms he)
  have hmem : η + frameTwoForm he (κ : M → Fin 3 → ℝ) ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 1 1 (hη k).1
      (frameTwoForm_mem_closedTwoForms κ.2 k)
  refine ⟨hmem, fun hred => hball (by simpa using ht) ?_⟩
  rw [← wallCoord_add_frameTwoForm hu hu0 (hη 0).1 κ.2.1.continuous hbc]
  exact (exists_reducible_iff_wallCoord he hu hu0 hmem).1 hred b hb

end SeibergWitten

end
