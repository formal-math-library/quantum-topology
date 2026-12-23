/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.QuantumTrace.Unique.AngleWinding
import Canon.Lemmas.Skein.MullerPosition.NormalField

/-!
# The direction of a band against a normal field

Along its core the transversal of a band of a thickened surface has, modulo the velocity of the
core, two coordinates: the one along a normal field of the shadow and the vertical one.  They do
not vanish together and depend smoothly on the parameter of the core, so that they have a
smooth angle.

## Main definitions and results

* `Skein.KRel.shadowVec f s v`: the differential of `f` at `(s, 0)` applied to `v`.
* `Skein.KRel.bandVec g s v`: the same for a band of the thickened surface.
* `Skein.KRel.turnSide g Φ`, `Skein.KRel.turnUp g Φ`: the two coordinates.
* `Skein.KRel.contDiffAt_turnSide`, `Skein.KRel.contDiffAt_turnUp`, `Skein.KRel.turnCoord_eq`,
  `Skein.KRel.turnCoord_ne_zero`.
-/

open scoped Manifold ContDiff Topology
open Set Function Diagram

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The differential at `(s, 0)` of a map of the plane into the surface, applied to `v`. -/
def shadowVec (f : ℝ × ℝ → S) (s : ℝ) (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, 0) v

/-- The differential at `(s, 0)` of a band of the thickened surface, applied to `v`. -/
def bandVec (g : ℝ × ℝ → S × ℝ) (s : ℝ) (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (s, 0) v

/-- The coordinate of the transversal of the band `g` along the field `Φ`. -/
def turnSide (g : ℝ × ℝ → S × ℝ) (Φ : ℝ × ℝ → S) (s : ℝ) : ℝ :=
  planeDet (shadowVec Φ s (1, 0)) (shadowVec (fun q => (g q).1) s (0, 1)) /
    planeDet (shadowVec Φ s (1, 0)) (shadowVec Φ s (0, 1))

/-- The coordinate of the transversal of the band `g` along the velocity of the core. -/
def turnAlong (g : ℝ × ℝ → S × ℝ) (Φ : ℝ × ℝ → S) (s : ℝ) : ℝ :=
  planeDet (shadowVec (fun q => (g q).1) s (0, 1)) (shadowVec Φ s (0, 1)) /
    planeDet (shadowVec Φ s (1, 0)) (shadowVec Φ s (0, 1))

/-- The vertical coordinate of the transversal of the band `g`. -/
def turnUp (g : ℝ × ℝ → S × ℝ) (Φ : ℝ × ℝ → S) (s : ℝ) : ℝ :=
  fderiv ℝ (fun q => (g q).2) (s, 0) (0, 1) -
    turnAlong g Φ s * fderiv ℝ (fun q => (g q).2) (s, 0) (1, 0)

variable [IsManifold (𝓡∂ 2) ∞ S] {f : ℝ × ℝ → S} {g : ℝ × ℝ → S × ℝ} {Φ : ℝ × ℝ → S} {s : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Along the core the differential is the velocity of the middle line. -/
theorem shadowVec_one (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, 0)) :
    shadowVec f s (1, 0) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun r => f (r, 0)) s (1 : ℝ) := by
  have hι : HasFDerivAt (fun r : ℝ => (r, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s (0 : ℝ)
  have h := (hf.hasMFDerivAt.comp s hι.hasMFDerivAt).mfderiv
  rw [show (fun r => f (r, 0)) = f ∘ fun r : ℝ => (r, (0 : ℝ)) from rfl, h]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- An immersed map of the plane gives an independent pair. -/
theorem planeDet_shadowVec_ne_zero
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, 0))) :
    planeDet (shadowVec f s (1, 0)) (shadowVec f s (0, 1)) ≠ 0 := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, 0) with hL
  have hLinj : Injective L := hinj
  intro h
  have hd : L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0 = 0 := h
  -- a combination of the two vectors vanishes
  have h1 : ∀ i : Fin 2, L ((L (0, 1) i) • ((1 : ℝ), (0 : ℝ)) -
      (L (1, 0) i) • ((0 : ℝ), (1 : ℝ))) = 0 := fun i => by
    rw [map_sub, map_smul, map_smul]
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have h2 : ∀ i : Fin 2, L (1, 0) i = 0 := fun i => by
    have h3 := congrArg Prod.snd ((injective_iff_map_eq_zero _).1 hLinj _ (h1 i))
    simpa using h3
  have h4 : L (1, 0) = 0 := by
    ext i
    simpa using h2 i
  exact one_ne_zero (congrArg Prod.fst ((injective_iff_map_eq_zero _).1 hLinj _ h4))

/-- Two vectors with nonzero determinant span the plane. -/
theorem eq_combo_of_planeDet_ne_zero {u v : EuclideanSpace ℝ (Fin 2)} (h : planeDet u v ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (planeDet w v / planeDet u v) • u + (planeDet u w / planeDet u v) • v := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [planeDet] <;> ring

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The transversal in the frame of the velocity, the field and the vertical.** -/
theorem turnCoord_eq (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (s, 0))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0))
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0)))
    (hcore : ∀ᶠ r in 𝓝 s, (g (r, 0)).1 = Φ (r, 0)) :
    bandVec g s (0, 1) = turnAlong g Φ s • bandVec g s (1, 0) +
        (turnSide g Φ s • shadowVec Φ s (0, 1), turnUp g Φ s) := by
  have hg1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) (s, 0) := hg.fst
  have hg2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (g q).2) (s, 0) := hg.snd
  have hgd : ∀ v : ℝ × ℝ, bandVec g s v =
      (shadowVec (fun q => (g q).1) s v, fderiv ℝ (fun q => (g q).2) (s, 0) v) := by
    intro v
    rw [bandVec, show g = fun q => ((g q).1, (g q).2) from rfl, mfderiv_prodMk hg1 hg2,
      ← mfderiv_eq_fderiv]
    rfl
  have e10 : shadowVec (fun q => (g q).1) s (1, 0) = shadowVec Φ s (1, 0) := by
    rw [shadowVec_one hg1, shadowVec_one hΦ]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      (Filter.EventuallyEq.mfderiv_eq hcore)
  rw [hgd, hgd, e10, turnUp]
  refine Prod.ext ?_ ?_
  · exact eq_combo_of_planeDet_ne_zero (planeDet_shadowVec_ne_zero hinj) _
  · simp

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The two coordinates do not vanish together where the band is immersed. -/
theorem turnCoord_ne_zero (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (s, 0))
    (hgi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (s, 0)))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0))
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0)))
    (hcore : ∀ᶠ r in 𝓝 s, (g (r, 0)).1 = Φ (r, 0)) :
    turnUp g Φ s ≠ 0 ∨ turnSide g Φ s ≠ 0 := by
  by_contra h
  push Not at h
  have e := turnCoord_eq hg hΦ hinj hcore
  rw [h.1, h.2, zero_smul] at e
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (s, 0) with hL
  have e' : L (0, 1) = turnAlong g Φ s • L (1, 0) :=
    e.trans (by rw [Prod.mk_zero_zero, add_zero]; rfl)
  rw [← map_smul] at e'
  have h2 := congrArg Prod.snd ((hgi : Injective L) e')
  simp at h2

/-- The differentials along the core read in a chart. -/
theorem exists_shadowVec_chart {p : S} :
    ∃ T : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ (extChartAt (𝓡∂ 2) p).source,
        planeDet (T x (EuclideanSpace.single 0 1)) (T x (EuclideanSpace.single 1 1)) ≠ 0) ∧
      ∀ (f : ℝ × ℝ → S) (s : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, 0) →
        f (s, 0) ∈ (extChartAt (𝓡∂ 2) p).source → ∀ v,
          T (f (s, 0)) (shadowVec f s v) =
            fderiv ℝ (fun q => extChartAt (𝓡∂ 2) p (f q)) (s, 0) v := by
  refine ⟨fun x => mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) p) x,
    fun x hx => ?_, fun f s hf hfs v => ?_⟩
  · set T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) p) x with hT
    intro h
    have hTinj : Injective T := Manifold.injective_mfderiv_extChartAt hx
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective
      (f := (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) hTinj
      (EuclideanSpace.single 0 1)
    obtain ⟨w', hw'⟩ := LinearMap.surjective_of_injective
      (f := (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) hTinj
      (EuclideanSpace.single 1 1)
    have h1 := planeDet_map T w w'
    rw [h, zero_mul, show T w = _ from hw, show T w' = _ from hw'] at h1
    simp [planeDet] at h1
  · have hφ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) p)
        (f (s, 0)) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hfs)
    have h := (hφ.hasMFDerivAt.comp ((s, 0) : ℝ × ℝ) hf.hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at h
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) h).symm

/-- The differential along the core, read in a chart, depends smoothly on the parameter. -/
theorem contDiffAt_fderiv_chart {p : S}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (s, 0))
    (hfs : f (s, 0) ∈ (extChartAt (𝓡∂ 2) p).source) (v : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun r => fderiv ℝ (fun q => extChartAt (𝓡∂ 2) p (f q)) (r, 0) v) s := by
  have h1 : ContDiffAt ℝ ∞ (fun q => extChartAt (𝓡∂ 2) p (f q)) (s, 0) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (s, (0 : ℝ))
      (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hfs)) hf)
  exact ((h1.fderiv_right (m := ∞) (by simp)).comp s
    (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The height and its differentials along the core. -/
theorem contDiffAt_fderiv_height
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g (s, 0)) (v : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun r => fderiv ℝ (fun q => (g q).2) (r, 0) v) s := by
  have h1 : ContDiffAt ℝ ∞ (fun q => (g q).2) (s, 0) :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_snd.comp ((s, 0) : ℝ × ℝ) hg)
  exact ((h1.fderiv_right (m := ∞) (by simp)).comp s
    (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const

/-- Ratios of determinants of pairs of differentials along the core are smooth. -/
theorem contDiffAt_planeDet_ratio {f₁ f₂ f₃ f₄ : ℝ × ℝ → S}
    (h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f₁ (s, 0))
    (h₂ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f₂ (s, 0))
    (h₃ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f₃ (s, 0))
    (h₄ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f₄ (s, 0))
    (hcore : ∀ᶠ r in 𝓝 s, f₂ (r, 0) = f₁ (r, 0) ∧ f₃ (r, 0) = f₁ (r, 0) ∧
      f₄ (r, 0) = f₁ (r, 0))
    {v₁ v₂ v₃ v₄ : ℝ × ℝ} (hne : planeDet (shadowVec f₃ s v₃) (shadowVec f₄ s v₄) ≠ 0) :
    ContDiffAt ℝ ∞ (fun r => planeDet (shadowVec f₁ r v₁) (shadowVec f₂ r v₂) /
      planeDet (shadowVec f₃ r v₃) (shadowVec f₄ r v₄)) s := by
  set p := f₁ (s, 0) with hp
  obtain ⟨T, hT0, hT⟩ := exists_shadowVec_chart (p := p)
  have hsrc : p ∈ (extChartAt (𝓡∂ 2) p).source := mem_extChartAt_source p
  obtain ⟨e₂, e₃, e₄⟩ := hcore.self_of_nhds
  set F : (ℝ × ℝ → S) → ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun f v r =>
    fderiv ℝ (fun q => extChartAt (𝓡∂ 2) p (f q)) (r, 0) v with hF
  have hsm : ∀ f, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (s, 0) → f (s, 0) = p → ∀ v i,
      ContDiffAt ℝ ∞ (fun r => F f v r i) s := fun f hf he v i =>
    contDiffAt_euclidean.1 (contDiffAt_fderiv_chart hf (by rw [he]; exact hsrc) v) i
  have hdet : ∀ {f f' : ℝ × ℝ → S} (v v' : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (s, 0) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f' (s, 0) → f (s, 0) = p → f' (s, 0) = p →
      ContDiffAt ℝ ∞ (fun r => planeDet (F f v r) (F f' v' r)) s := fun v v' hf hf' he he' =>
    ((hsm _ hf he v 0).mul (hsm _ hf' he' v' 1)).sub ((hsm _ hf he v 1).mul (hsm _ hf' he' v' 0))
  have key : ∀ᶠ r in 𝓝 s, planeDet (shadowVec f₁ r v₁) (shadowVec f₂ r v₂) /
      planeDet (shadowVec f₃ r v₃) (shadowVec f₄ r v₄) =
      planeDet (F f₁ v₁ r) (F f₂ v₂ r) / planeDet (F f₃ v₃ r) (F f₄ v₄ r) ∧
      (r = s → planeDet (F f₃ v₃ r) (F f₄ v₄ r) ≠ 0) := by
    have hc : Continuous fun r : ℝ => ((r, 0) : ℝ × ℝ) := by fun_prop
    have hmd : ∀ {f : ℝ × ℝ → S}, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (s, 0) →
        ∀ᶠ r in 𝓝 s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (r, 0) := fun hf => by
      have h := contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp) |>.1 (hf.of_le (by simp))
      exact (hc.tendsto s).eventually (h.mono fun q hq => hq.mdifferentiableAt one_ne_zero)
    have hs1 : ∀ᶠ r in 𝓝 s, f₁ (r, 0) ∈ (extChartAt (𝓡∂ 2) p).source :=
      (h₁.continuousAt.tendsto.comp (hc.tendsto' s (s, 0) rfl)).eventually
        (extChartAt_source_mem_nhds p)
    filter_upwards [hcore, hmd h₁, hmd h₂, hmd h₃, hmd h₄, hs1]
      with r ⟨q₂, q₃, q₄⟩ d₁ d₂ d₃ d₄ hr
    have hr2 : f₂ (r, 0) ∈ (extChartAt (𝓡∂ 2) p).source := by rw [q₂]; exact hr
    have hr3 : f₃ (r, 0) ∈ (extChartAt (𝓡∂ 2) p).source := by rw [q₃]; exact hr
    have hr4 : f₄ (r, 0) ∈ (extChartAt (𝓡∂ 2) p).source := by rw [q₄]; exact hr
    simp only [hF, ← hT f₁ r d₁ hr, ← hT f₂ r d₂ hr2, ← hT f₃ r d₃ hr3, ← hT f₄ r d₄ hr4, q₂,
      q₃, q₄]
    rw [planeDet_map (T (f₁ (r, 0))) (shadowVec f₁ r v₁),
      planeDet_map (T (f₁ (r, 0))) (shadowVec f₃ r v₃)]
    refine ⟨(mul_div_mul_left _ _ (hT0 _ hr)).symm, ?_⟩
    rintro rfl
    exact mul_ne_zero (hT0 _ hr) hne
  exact ((hdet v₁ v₂ h₁ h₂ rfl e₂).div (hdet v₃ v₄ h₃ h₄ e₃ e₄)
    (key.self_of_nhds.2 rfl)).congr_of_eventuallyEq (key.mono fun r hr => hr.1)

variable (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g (s, 0))
  (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ (s, 0))
  (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0)))
  (hcore : ∀ᶠ r in 𝓝 s, (g (r, 0)).1 = Φ (r, 0))

include hg hΦ hinj hcore

/-- The coordinate along the field is smooth. -/
theorem contDiffAt_turnSide : ContDiffAt ℝ ∞ (turnSide g Φ) s :=
  contDiffAt_planeDet_ratio (f₁ := Φ) (f₂ := fun q => (g q).1) (f₃ := Φ) (f₄ := Φ) hΦ
    (contMDiffAt_fst.comp ((s, 0) : ℝ × ℝ) hg) hΦ hΦ (hcore.mono fun _ hr => ⟨hr, rfl, rfl⟩)
    (planeDet_shadowVec_ne_zero hinj)

/-- The vertical coordinate is smooth. -/
theorem contDiffAt_turnUp : ContDiffAt ℝ ∞ (turnUp g Φ) s :=
  (contDiffAt_fderiv_height hg (0, 1)).sub
    ((contDiffAt_planeDet_ratio (f₁ := fun q => (g q).1) (f₂ := Φ) (f₃ := Φ) (f₄ := Φ)
      (contMDiffAt_fst.comp ((s, 0) : ℝ × ℝ) hg) hΦ hΦ hΦ
      (hcore.mono fun _ hr => ⟨hr.symm, hr.symm, hr.symm⟩)
      (planeDet_shadowVec_ne_zero hinj)).mul (contDiffAt_fderiv_height hg (1, 0)))

end Skein.KRel
