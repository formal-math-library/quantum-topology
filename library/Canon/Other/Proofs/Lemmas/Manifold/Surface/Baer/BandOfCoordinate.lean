import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Bands from coordinates with values in an annulus

An injective immersion of an open set of a surface into an annulus of the plane, which extends
continuously to a compact set without new points over the annulus, is onto the annulus. Its
inverse, precomposed with the exponential, is a band.

## Main results

* `Canon.exists_annularBand_of_coordinate`: the band of the coordinate.
-/

noncomputable section

open Set Function Filter Complex
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The squeeze of the line onto an interval keeps the sign. -/
theorem sign_squeezeLine {w : ℝ} (hw : 0 < w) (t : ℝ) :
    SignType.sign (squeezeLine w t) = SignType.sign t := by
  rw [squeezeLine, sign_mul, sign_pos (by positivity : 0 < w * (2 / π)), one_mul]
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (by simpa using h)]
  · simp
  · rw [sign_pos h, sign_pos (by simpa using h)]

/-- An injective immersion into an annulus with no escape is a coordinate on a band. -/
theorem exists_annularBand_of_coordinate {V C : Set F} {G : F → ℂ} {η : ℝ} (hη : 0 < η)
    (hV : IsOpen V) (hne : V.Nonempty) (hC : IsCompact C) (hVC : V ⊆ C) (hGc : ContinuousOn G C)
    (hG : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ G V)
    (hd : ∀ p ∈ V, Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) G p)) (hinj : InjOn G V)
    (hm : ∀ p ∈ V, Real.exp (-η) < ‖G p‖ ∧ ‖G p‖ < Real.exp η)
    (hCV : ∀ p ∈ C, Real.exp (-η) < ‖G p‖ → ‖G p‖ < Real.exp η → p ∈ V) :
    ∃ e : ℝ × ℝ → F, IsAnnularBand (𝓡 2) e ∧ range e = V ∧
      ∀ s t, G (e (s, t)) = exp (squeezeLine η t + (2 * π * s : ℝ) * I) := by
  have hloc : ∀ p ∈ V, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ G p := fun p hp =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint (hV.mem_nhds hp) hG ⟨hd p hp,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (differential (𝓡 2) 𝓘(ℝ, ℂ) G p).toLinearMap)
          (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 (hd p hp)⟩
  set A : Set ℂ := {w | Real.exp (-η) < ‖w‖ ∧ ‖w‖ < Real.exp η}
  have hAeq : A = exp '' {z : ℂ | z.re ∈ Ioo (-η) η} := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      have hw : w ≠ 0 := fun e => by
        rw [e, norm_zero] at h1
        exact absurd h1 (not_lt.2 (Real.exp_pos _).le)
      refine ⟨log w, ⟨?_, ?_⟩, exp_log hw⟩ <;> rw [log_re]
      · rwa [Real.lt_log_iff_exp_lt (norm_pos_iff.2 hw)]
      · rwa [Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)]
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨by rw [norm_exp]; exact Real.exp_lt_exp.2 h1,
        by rw [norm_exp]; exact Real.exp_lt_exp.2 h2⟩
  have hA : IsPreconnected A := hAeq ▸
    ((convex_Ioo (-η) η).linear_preimage reCLM.toLinearMap).isPreconnected.image _
      Complex.continuous_exp.continuousOn
  have hopen : IsOpen (G '' V) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 := (hloc p hp).localInverse_contMDiffAt.continuousAt
    have h2 : (hloc p hp).localInverse (G p) = p :=
      (hloc p hp).localInverse_left_inv (hloc p hp).localInverse_mem_target
    filter_upwards [(hloc p hp).localInverse.open_source.mem_nhds
      (hloc p hp).localInverse_mem_source, h1.preimage_mem_nhds (hV.mem_nhds (h2.symm ▸ hp))]
      with w hw hwV
    exact ⟨_, hwV, (hloc p hp).localInverse_right_inv hw⟩
  have hsurj : A ⊆ G '' V := by
    refine hA.subset_left_of_subset_union hopen
      (hC.image_of_continuousOn hGc).isClosed.isOpen_compl ?_ ?_ ?_
    · exact disjoint_compl_right_iff_subset.2 (image_mono hVC)
    · intro w hw
      by_cases h : w ∈ G '' C
      · obtain ⟨p, hp, rfl⟩ := h
        exact .inl ⟨p, hCV p hp hw.1 hw.2, rfl⟩
      · exact .inr h
    · obtain ⟨p, hp⟩ := hne
      exact ⟨G p, hm p hp, p, hp, rfl⟩
  have : Nonempty F := ⟨hne.some⟩
  set E : ℝ × ℝ → ℂ := fun z => exp (squeezeLine η z.2 + (2 * π * z.1 : ℝ) * I) with hEdef
  have hEA : ∀ z, E z ∈ A := fun z => hAeq ▸ ⟨_, by
    simpa using abs_lt.1 (abs_squeezeLine_lt hη z.2), rfl⟩
  have hEc : ContDiff ℝ ∞ E := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => squeezeLine η z.2 :=
      (contDiff_squeezeLine η).comp contDiff_snd
    exact Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp h1).add
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const))
  set e : ℝ × ℝ → F := fun z => invFunOn G V (E z) with hedef
  have hev : ∀ z, e z ∈ V := fun z => invFunOn_mem (hsurj (hEA z))
  have hGe : ∀ z, G (e z) = E z := fun z => invFunOn_eq (hsurj (hEA z))
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun z => by
    have hl := hloc _ (hev z)
    have h2 : hl.localInverse (E z) = e z := by
      rw [← hGe]; exact hl.localInverse_left_inv hl.localInverse_mem_target
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ hl.localInverse (E z) :=
      hGe z ▸ hl.localInverse_contMDiffAt
    refine (h3.comp z hEc.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ z' in 𝓝 z, E z' ∈ hl.localInverse.source :=
      hEc.continuous.continuousAt.eventually_mem (hl.localInverse.open_source.mem_nhds
        (hGe z ▸ hl.localInverse_mem_source))
    have h5 : ∀ᶠ z' in 𝓝 z, hl.localInverse (E z') ∈ V :=
      (h3.continuousAt.comp hEc.continuous.continuousAt).eventually_mem
        (hV.mem_nhds (show hl.localInverse (E z) ∈ V from h2.symm ▸ hev z))
    filter_upwards [h4, h5] with z' h4 h5
    exact hinj (hev z') h5 ((hGe z').trans (hl.localInverse_right_inv h4).symm)
  have hexp : ∀ p q, E p = E q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := fun p q h => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 := congrArg re hn
    have h2 := congrArg im hn
    simp [squeezeLine, hη.ne'] at h1 h2
    refine ⟨h1, -n, ?_⟩
    push_cast
    have hπ : (2 * π) ≠ 0 := by positivity
    refine mul_left_cancel₀ hπ ?_
    linear_combination -h2
  refine ⟨e, ⟨hsm, fun x s => ?_, fun p q h => hexp p q (by rw [← hGe, ← hGe, h]), fun z => ?_⟩,
    Subset.antisymm (range_subset_iff.2 hev) fun p hp => ?_, fun s t => hGe (s, t)⟩
  · show invFunOn G V (E (x + 1, s)) = invFunOn G V (E (x, s))
    refine congrArg (invFunOn G V) (exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩)
    push_cast
    ring
  · -- the exponential of the strip has bijective differential
    have hE : Injective (fderiv ℝ E z) := by
      set w : ℂ := squeezeLine η z.2 + (2 * π * z.1 : ℝ) * I with hwdef
      set L : ℝ × ℝ →L[ℝ] ℂ :=
        (ofRealCLM.comp ((η * (2 / π) * (1 / (1 + z.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          I • (ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      have hw : HasFDerivAt
          (fun z : ℝ × ℝ => (squeezeLine η z.2 : ℂ) + (2 * π * z.1 : ℝ) * I) L z := by
        refine (ofRealCLM.hasFDerivAt.comp z
          (((Real.hasDerivAt_arctan z.2).const_mul (η * (2 / π))).comp_hasFDerivAt z
            hasFDerivAt_snd)).add ?_
        exact (ofRealCLM.hasFDerivAt.comp z
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (2 * π))).mul_const I
      have hEd : HasFDerivAt E (exp w • L) z :=
        (hw.cexp : HasFDerivAt E (exp w • L) z)
      rw [hEd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      replace hv : exp w * L v = 0 := hv
      have h1 := congrArg re ((mul_eq_zero.1 hv).resolve_left (exp_ne_zero _))
      have h2 := congrArg im ((mul_eq_zero.1 hv).resolve_left (exp_ne_zero _))
      have hc : η * (2 / π) * (1 / (1 + z.2 ^ 2)) ≠ 0 := by positivity
      have hπ : (2 * π) ≠ 0 := by positivity
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, add_re, add_im,
        mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_re, zero_im, zero_mul, mul_zero,
        sub_zero, add_zero, zero_add, one_mul] at h1 h2
      exact Prod.ext ((mul_eq_zero.1 h2).resolve_left hπ) ((mul_eq_zero.1 h1).resolve_left hc)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G ∘ e) z =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) G (e z)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e z) :=
      mfderiv_comp z ((hG.contMDiffAt (hV.mem_nhds (hev z))).mdifferentiableAt (by simp))
        ((hsm z).mdifferentiableAt (by simp))
    rw [show G ∘ e = E from funext hGe, mfderiv_eq_fderiv] at hcomp
    have hE' : Bijective (fderiv ℝ E z) := ⟨hE,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ E z).toLinearMap)
      (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex])).1 hE⟩
    refine ⟨fun a b h => hE ?_, fun v => ?_⟩
    · exact (DFunLike.congr_fun hcomp a).trans
        ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) G (e z)) h).trans (DFunLike.congr_fun hcomp b).symm)
    · obtain ⟨u, hu⟩ := hE'.2 (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) G (e z) v)
      exact ⟨u, hd _ (hev z) ((DFunLike.congr_fun hcomp u).symm.trans hu)⟩
  · obtain ⟨h1, h2⟩ := hm p hp
    have hne0 : G p ≠ 0 := fun e => by
      rw [e, norm_zero] at h1
      exact absurd h1 (not_lt.2 (Real.exp_pos _).le)
    have hl1 : -η < Real.log ‖G p‖ := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hne0)).2 h1
    have hl2 : Real.log ‖G p‖ < η := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hne0)).2 h2
    refine ⟨(arg (G p) / (2 * π), Real.tan (Real.log ‖G p‖ * π / (2 * η))),
      hinj (hev _) hp ((hGe _).trans ?_)⟩
    show exp _ = _
    have e1 := squeezeLine_tan hη (abs_lt.2 ⟨hl1, hl2⟩ : |Real.log ‖G p‖| < η)
    rw [e1, show 2 * π * (arg (G p) / (2 * π)) = arg (G p) by field_simp]
    exact exp_log hne0

end Canon

end
