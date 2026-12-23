/-
Sections with zeros on a flat line.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd

/-!
# Sections with zeros on a flat line

In a region in which a frame is flat the coordinate across a line of the frame, as a spinor, is a
section with zeros on the line, for every field that has the direction of the line there.

## Main result

* `SeibergWitten.VortexSurface.IsFlatRegion.exists_isSectionAt`.
-/

open Complex Filter Function Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products with the direction of a line turn the plane across it. -/
private theorem dotProduct_imQ_mul {v m : Fin 3 → ℝ} (h1 : v ⬝ᵥ v = 1) (h2 : v ⬝ᵥ m = 0)
    (h : ℍ[ℝ]) : ![(imQ v * h).imI, (imQ v * h).imJ, (imQ v * h).imK] ⬝ᵥ m =
        -(![h.imI, h.imJ, h.imK] ⬝ᵥ (v ⨯₃ m)) ∧
      ![(imQ v * h).imI, (imQ v * h).imJ, (imQ v * h).imK] ⬝ᵥ (v ⨯₃ m) =
        ![h.imI, h.imJ, h.imK] ⬝ᵥ m := by
  simp only [dotProduct, Fin.sum_univ_three] at h1 h2
  constructor <;> simp [dotProduct, Fin.sum_univ_three, cross_apply, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  · linear_combination h.re * h2
  · linear_combination (h.imI * m 0 + h.imJ * m 1 + h.imK * m 2) * h1 -
      (h.imI * v 0 + h.imJ * v 1 + h.imK * v 2) * h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
  (hf : IsFlatRegion e v m D f)
include hf

/-- The derivatives of a function that only depends on the coordinate across a flat line, to first
order. -/
private theorem pathDeriv_eq_of_fderiv {s : Y → ℍ[ℝ]} {p : ℝ × ℂ} (hp : p ∈ D)
    (hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) s (f p)) {L : ℂ →L[ℝ] ℍ[ℝ]}
    (hL : ∀ a b, fderiv ℝ (fun q => s (f q)) p (a, b) = L b) (t : ℝ) (h : ℍ[ℝ]) :
    pathDeriv e (fun _ => s) t (f p) h = (![h.imI, h.imJ, h.imK] ⬝ᵥ m) • L 1 +
      (![h.imI, h.imJ, h.imK] ⬝ᵥ (v ⨯₃ m)) • L I := by
  simp only [pathDeriv, deriv_const, smul_zero, zero_add, hf.frameDeriv_eq hp hs, hL, map_zero]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  module

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The coordinate across a flat line** gives a section with zeros on the line. -/
theorem IsFlatRegion.exists_isSectionAt (hi : InjOn f D)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hfn : ∀ p ∈ D, direction he u (f p) = n) {F : Y → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F) {x : ℝ} (hx : (x, 0) ∈ D)
    (hFv : ∀ᶠ p : ℝ × ℂ in 𝓝 (x, 0), F (f p) ⬝ᵥ F (f p) = 1 ∧ (p.2 = 0 → F (f p) = v))
    {ι : Type*} (T : ι → LinearTube e) : ∃ s : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (x, 0), (s (f p) = 0 ↔ p.2 = 0) ∧
        IsSectionAt he u F T 0 (univ ×ˢ {z | s z = 0}) (fun _ => s) (0, f p) := by
  have hv := hf.dotProduct_line
  obtain ⟨a, ha⟩ := exists_alphaPart_ne_zero v n
  obtain ⟨q, hq⟩ : ∃ q, q = alphaPart v n a := ⟨_, rfl⟩
  have hqv : imQ v * q = q * imQ n := hq ▸ imQ_mul_alphaPart hv hn
  have hnn : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  rw [← hq] at ha
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℍ[ℝ], ∀ z, L z = z.re • q - z.im • (q * imQ n) :=
    ⟨reCLM.smulRight q - imCLM.smulRight (q * imQ n), fun _ => rfl⟩
  have hLv (z : ℂ) : imQ v * L z = L z * imQ n := by
    rw [hL, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      ← mul_assoc, hqv]
  have hL0 (z : ℂ) : L z = 0 ↔ z = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    have h1 : q * (z.re • 1 - z.im • imQ n) = 0 := by
      rw [← h, hL, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
    have h2 := (mul_eq_zero.1 h1).resolve_left ha
    have h3 : z.re = 0 := by simpa [imQ_re] using congrArg QuaternionAlgebra.re h2
    rw [h3, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at h2
    refine Complex.ext h3 (h2.resolve_right fun h4 => ?_)
    rw [h4, mul_zero] at hnn
    exact one_ne_zero (neg_eq_zero.1 hnn.symm)
  obtain ⟨s₁, hs₀⟩ : ∃ s₁ : Y → ℍ[ℝ], s₁ = fun z =>
    alphaCLM (F z) (direction he u z) (L (invFunOn f D z).2) := ⟨_, rfl⟩
  have hs₁ (p : ℝ × ℂ) (hp : p ∈ D) : s₁ (f p) = alphaCLM (F (f p)) n (L p.2) := by
    simp only [hs₀, hi.leftInvOn_invFunOn hp, hfn p hp]
  have hs₂ : ∀ᶠ z in 𝓝 (f (x, 0)), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₁ z := by
    rw [hs₀]
    filter_upwards [(hf.isOpen_image he hf.isOpen subset_rfl).mem_nhds ⟨_, hx, rfl⟩]
    rintro _ ⟨p, hp, rfl⟩
    exact (contDiff_alphaCLM.contDiffAt.comp_contMDiffAt ((hF _).prodMk_space (hdir _))).clm_apply
      ((L ∘L ContinuousLinearMap.snd ℝ ℝ ℂ).contMDiff.contMDiffAt.comp _
        (hf.contMDiffAt_invFunOn he hi hp))
  obtain ⟨s, hs, hss₁⟩ := exists_contMDiff_eventuallyEq hs₂
  refine ⟨s, hs, ?_⟩
  -- the derivatives at the zeros
  have h1 (p : ℝ × ℂ) (hp : p ∈ D) (hps : s =ᶠ[𝓝 (f p)] s₁) (hp0 : p.2 = 0) (hpv : F (f p) = v)
      (t : ℝ) (h : ℍ[ℝ]) : pathDeriv e (fun _ => s) t (f p) h =
        (![h.imI, h.imJ, h.imK] ⬝ᵥ m) • L 1 + (![h.imI, h.imJ, h.imK] ⬝ᵥ (v ⨯₃ m)) • L I := by
    refine pathDeriv_eq_of_fderiv hf hp (hs.mdifferentiableAt (by simp)) (fun a b => ?_) t h
    have h2 := (hf.contMDiffAt hp).continuousAt
    have h3 : ContinuousAt (fun q => alphaCLM (F (f q)) n) p :=
      ContinuousAt.comp (g := fun z => alphaCLM (F z) n) (contDiff_alphaCLM.continuous.comp
        (hF.continuous.prodMk continuous_const)).continuousAt h2
    have h4 := hasFDerivWithinAt_clm_apply_of_eq_zero (s := univ) (f := fun q : ℝ × ℂ => L q.2)
      (L := fun q => alphaCLM (F (f q)) n) (x := p)
      ((L ∘L ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.hasFDerivWithinAt) (by simp [hp0])
      h3.continuousWithinAt
    rw [hasFDerivWithinAt_univ] at h4
    have h5 : (fun q => s (f q)) =ᶠ[𝓝 p] fun q => alphaCLM (F (f q)) n (L q.2) := by
      filter_upwards [h2.eventually hps, hf.isOpen.mem_nhds hp] with q hq hqD
      rw [hq, hs₁ q hqD]
    rw [(h4.congr_of_eventuallyEq h5).fderiv, hpv]
    exact alphaCLM_eq_self hn (hLv b)
  have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (x, 0), p ∈ D ∧ s =ᶠ[𝓝 (f p)] s₁ ∧
      (F (f p) ⬝ᵥ F (f p) = 1 ∧ (p.2 = 0 → F (f p) = v)) ∧ (s (f p) = 0 ↔ p.2 = 0) := by
    have h3 := (hf.contMDiffAt hx).continuousAt
    have h4 : ContinuousAt (fun p => imQ (F (f p)) * imQ v) (x, 0) :=
      (imQCLM.continuous.continuousAt.comp (hF.continuous.continuousAt.comp h3)).mul
        continuousAt_const
    have h5 : imQ (F (f (x, 0))) * imQ v ≠ 1 := by
      rw [hFv.self_of_nhds.2 rfl, imQ_mul_self_of_dotProduct_self hv]
      intro h
      have h6 : (-1 : ℝ) = 1 := by simpa using congrArg QuaternionAlgebra.re h
      norm_num at h6
    filter_upwards [hf.isOpen.mem_nhds hx, h3.eventually hss₁.eventuallyEq_nhds, hFv,
      h4.eventually_ne h5] with p a1 a2 a3 a4
    refine ⟨a1, a2, a3, ?_⟩
    have a5 : s (f p) = (1 / 2 : ℝ) • ((1 - imQ (F (f p)) * imQ v) * L p.2) := by
      rw [a2.self_of_nhds, hs₁ p a1, alphaCLM_apply, alphaPart, mul_assoc (imQ (F (f p))), ← hLv,
        sub_mul, one_mul, mul_assoc]
    rw [a5, smul_eq_zero, or_iff_right (by norm_num), mul_eq_zero, or_iff_right
      (sub_ne_zero.2 a4.symm), hL0]
  filter_upwards [h2.eventually_nhds] with p hp
  have hpz {P : Y → Prop} (h : ∀ᶠ q in 𝓝 p, P (f q)) : ∀ᶠ q : ℝ × Y in 𝓝 (0, f p), P q.2 := by
    rw [← eventually_map, (hf.isLocalDiffeomorphAt (he := he) hp.self_of_nhds.1).map_nhds_eq'] at h
    exact continuousAt_snd.eventually h
  refine ⟨hp.self_of_nhds.2.2.2, .of_forall fun q => hs.comp contMDiff_snd q, ?_,
    .of_forall fun q => by simp, ?_, fun h => ?_, fun i t hk => absurd rfl hk⟩
  · refine hpz (P := fun z => imQ (F z) * s z = s z * imQ (direction he u z)) ?_
    filter_upwards [hp] with q a
    rw [a.2.1.self_of_nhds, hs₁ q a.1, hfn q a.1, imQ_mul_alphaCLM a.2.2.1.1 hn]
  · refine (hpz (P := fun z => s z = 0 → ∀ t h, defect e F (fun _ => s) t z h = 0) ?_).mono
      fun q hq hqs h => hq hqs.2 _ h
    filter_upwards [hp] with q a a0 t h
    have a1 := a.2.2.2.1 a0
    have a2 := a.2.2.1.2 a1
    obtain ⟨a3, a4⟩ := dotProduct_imQ_mul hv hf.dotProduct_eq_zero h
    have a5 : imQ v * L 1 = -L I := by simp [hL, hqv]
    have a6 : imQ v * L I = L 1 := by
      rw [hLv]
      simp [hL, mul_assoc, hnn]
    rw [defect, h1 q a.1 a.2.1 a1 a2, h1 q a.1 a.2.1 a1 a2, a2, a3, a4, mul_add, mul_smul_comm,
      mul_smul_comm, a5, a6]
    module
  · have a := hp.self_of_nhds
    have a1 := a.2.2.2.1 h.2
    refine ⟨imQ m, ?_⟩
    have a2 : ![(imQ m).imI, (imQ m).imJ, (imQ m).imK] = m := by
      ext i
      fin_cases i <;> simp [imQ_imI, imQ_imJ, imQ_imK]
    rw [h1 p a.1 a.2.1 a1 (a.2.2.1.2 a1), a2, hf.dotProduct_plane, dot_cross_self, one_smul,
      zero_smul, add_zero, Ne, hL0]
    exact one_ne_zero

end SeibergWitten.VortexSurface
