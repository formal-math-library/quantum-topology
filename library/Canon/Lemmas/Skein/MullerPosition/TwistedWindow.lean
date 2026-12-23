/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TurnAngles
import Canon.Lemmas.Skein.MullerPosition.TurnReading
import Canon.Lemmas.Skein.MullerPosition.WindowSystem
import Canon.Lemmas.Skein.Wall.TwistCurl
import Canon.Lemmas.Skein.Wall.WindowFraming

/-!
# A turn read in the chart of a window

In a window the turning band is, up to a homotopy of the framing, the band whose transversal
turns in the chart towards the second axis, in the sense in which the normal field of the core
crosses that axis.

## Main definitions and results

* `Skein.KRel.twistForm ν h`: the band turning in the chart.
* `Skein.KRel.IsTurnWindow.exists_sense`: the sense for which it is not opposite to the
  turning band.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Manifold Diagram

noncomputable section

namespace Skein.KRel

/-- The band over the first axis with the heights `h` whose transversal turns once about it, in
the sense `ν`. -/
def twistForm (ν : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, ν * p.2 * sin (rampTurn p.1), h p.1 + p.2 * cos (rampTurn p.1)]

theorem contDiff_twistForm (ν : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (twistForm ν h) :=
  contDiff_vec3 contDiff_fst
    ((contDiff_const.mul contDiff_snd).mul (contDiff_rampTurn.comp contDiff_fst).sin)
    ((hh.comp contDiff_fst).add (contDiff_snd.mul (contDiff_rampTurn.comp contDiff_fst).cos))

/-- The differential of the turning band along the axis. -/
theorem fderiv_twistForm (ν : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (twistForm ν h) (x, 0) v =
      !₂[v.1, ν * v.2 * sin (rampTurn x), deriv h x * v.1 + v.2 * cos (rampTurn x)] := by
  have hM : HasFDerivAt (twistForm ν h) (fderiv ℝ (twistForm ν h) (x, 0)) (x, 0) :=
    ((contDiff_twistForm ν hh).differentiable (by simp) _).hasFDerivAt
  have hi : ∀ i : Fin 3, fderiv ℝ (twistForm ν h) (x, 0) v i =
      fderiv ℝ (fun q => twistForm ν h q i) (x, 0) v := fun i => by
    have h1 : HasFDerivAt (fun q => twistForm ν h q i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (fderiv ℝ (twistForm ν h) (x, 0))) (x, 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp ((x, 0) : ℝ × ℝ) hM
    rw [h1.fderiv]
    rfl
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, 0) :=
    hasFDerivAt_snd
  have hθ := (contDiff_rampTurn.differentiable (by simp) x).hasDerivAt
  have hs : HasFDerivAt (fun q : ℝ × ℝ => sin (rampTurn q.1)) _ (x, 0) :=
    hθ.sin.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.1) ((x, 0) : ℝ × ℝ) hfst
  have hc : HasFDerivAt (fun q : ℝ × ℝ => cos (rampTurn q.1)) _ (x, 0) :=
    hθ.cos.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.1) ((x, 0) : ℝ × ℝ) hfst
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => twistForm ν h q 1) _ (x, 0) := (hsnd.const_mul ν).mul hs
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => twistForm ν h q 2) _ (x, 0) :=
    ((((hh.differentiable (by simp) x).hasDerivAt).hasFDerivAt).comp
      (f := fun q : ℝ × ℝ => q.1) ((x, 0) : ℝ × ℝ) hfst).fun_add (hsnd.fun_mul hc)
  ext i
  rw [hi]
  fin_cases i
  · show fderiv ℝ (fun q : ℝ × ℝ => q.1) (x, 0) v = v.1
    rw [hfst.fderiv]
    rfl
  · show fderiv ℝ (fun q : ℝ × ℝ => twistForm ν h q 1) (x, 0) v = ν * v.2 * sin (rampTurn x)
    rw [h1.fderiv]
    simp
    ring
  · show fderiv ℝ (fun q : ℝ × ℝ => twistForm ν h q 2) (x, 0) v =
      deriv h x * v.1 + v.2 * cos (rampTurn x)
    rw [h2.fderiv]
    simp
    ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {X : Set S} {o : Manifold.Orientation (𝓡∂ 2) S}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {δ : ℝ} {Φs : Fin n ⊕ Fin m → ℝ × ℝ → S}

/-- The inclusion of the coordinates of the plane. -/
def planePoint : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

theorem planePoint_apply (p : ℝ × ℝ) : planePoint p = !₂[p.1, p.2] := by
  ext i
  fin_cases i <;> simp [planePoint]

/-- The shadow of the differential of a wall chart. -/
theorem IsWallChart.mfderiv_apply_eq {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (q w : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q w :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv (𝓡 2) (𝓡∂ 2) e.symm !₂[q 0, q 1] (!₂[w 0, w 1] : EuclideanSpace ℝ (Fin 2)),
        w 2) := by
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planePoint.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) with hP
  have hPq : ∀ w : EuclideanSpace ℝ (Fin 3), P w = !₂[w 0, w 1] := fun w => planePoint_apply _
  have he : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 2) (fun q => e.symm (P q)) q _ :=
    ((hψ.contMDiff_symm.mdifferentiable (by simp) (P q)).hasMFDerivAt).comp (f := fun q => P q) q
      P.hasFDerivAt.hasMFDerivAt
  have hh : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun q : EuclideanSpace ℝ (Fin 3) => q 2) q _ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := q)).hasMFDerivAt
  have h := he.prodMk hh
  rw [show ψ = fun q => (e.symm (P q), q 2) from funext fun q => by rw [hψ.apply_eq, hPq],
    h.mfderiv]
  refine Prod.ext ?_ rfl
  show mfderiv (𝓡 2) (𝓡∂ 2) e.symm (P q) (P w) = _
  rw [hPq, hPq]

variable {k : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **The sense of a turn in a window.**  There is a sense in which the band turning in the
chart is nowhere opposite to the turning band with `σ` times the model angle. -/
theorem IsTurnWindow.exists_sense (hw : IsTurnWindow o c a k s₀ ℓ e ψ)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ)
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    (hmid : ∀ x ∈ Icc (-4 : ℝ) 4, s₀ + ℓ * x ∈ midDom (n := n) (m := m) δ k)
    {σ : ℝ} (hσ : |σ| = 1) :
    ∃ ν : ℝ, |ν| = 1 ∧ ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → ∀ φ : Fin n ⊕ Fin m → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (φ k)) → ∀ (f : ℝ × ℝ → S × ℝ), ∀ x ∈ Icc (-3 : ℝ) 3,
        sin (φ k (s₀ + ℓ * x)) = σ * sin (rampTurn x) →
        cos (φ k (s₀ + ℓ * x)) = cos (rampTurn x) →
        (∀ᶠ p in 𝓝 ((s₀ + ℓ * x, 0) : ℝ × ℝ),
          f p = ψ (twistForm ν h ((p.1 - s₀) / ℓ, p.2))) →
        ∀ α β : ℝ, bandVec (turnBands c a δ Φs φ k) (s₀ + ℓ * x) (0, 1) =
          α • bandVec f (s₀ + ℓ * x) (1, 0) + β • bandVec f (s₀ + ℓ * x) (0, 1) → 0 < β := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (s₀ + ℓ * p.1, p.2) with hA
  set F : ℝ × ℝ → S := fun p => Φs k (A p) with hF
  set G : ℝ × ℝ → S := fun p => e.symm (planePoint p) with hG
  have hAs : ContDiff ℝ ∞ A := (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    contDiff_snd
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F := (hΦ k).contMDiff.comp hAs.contMDiff
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G :=
    hw.wallChart.contMDiff_symm.comp planePoint.contDiff.contMDiff
  set D : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
    mfderiv (𝓡 2) (𝓡∂ 2) e.symm !₂[x, 0] with hD
  have hDinj : ∀ x, Injective (D x) := fun x =>
    injective_mfderiv_of_preservesAt (hw.wallChart.preserves_symm _)
  -- the two maps of the plane along the window
  have hGv : ∀ (x : ℝ) (v : ℝ × ℝ), shadowVec G x v = D x (!₂[v.1, v.2]) := fun x v => by
    rw [shadowVec, show G = e.symm ∘ planePoint from rfl, mfderiv_comp ((x, 0) : ℝ × ℝ)
      (hw.wallChart.contMDiff_symm.mdifferentiable (by simp) _)
      planePoint.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, planePoint.fderiv]
    show mfderiv (𝓡 2) (𝓡∂ 2) e.symm (planePoint (x, 0)) (planePoint v) = _
    rw [planePoint_apply, planePoint_apply]
    rfl
  have hFv : ∀ (x : ℝ) (v : ℝ × ℝ),
      shadowVec F x v = shadowVec (Φs k) (s₀ + ℓ * x) (ℓ * v.1, v.2) := fun x v => by
    have hAd : HasFDerivAt A ((ℓ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, 0) :=
      ((hasFDerivAt_fst.const_mul ℓ).const_add s₀).prodMk hasFDerivAt_snd
    rw [shadowVec, show F = Φs k ∘ A from rfl, mfderiv_comp ((x, 0) : ℝ × ℝ)
      ((hΦ k).contMDiff.mdifferentiable (by simp) _) hAd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hAd.fderiv]
    rfl
  have hev : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ᶠ r in 𝓝 x, F (r, 0) = G (r, 0) := fun x hx => by
    filter_upwards [Icc_mem_nhds (show (-4 : ℝ) < x by linarith [hx.1])
      (show x < 4 by linarith [hx.2])] with r hr
    show Φs k (s₀ + ℓ * r, 0) = e.symm (planePoint (r, 0))
    rw [(hΦ k).core _ (hmid r hr), hw.straight r hr, planePoint_apply]
  -- the ratio of the two sides of the core
  set r : ℝ → ℝ := fun x => planeDet (shadowVec F x (1, 0)) (shadowVec F x (0, 1)) /
    planeDet (shadowVec G x (1, 0)) (shadowVec G x (0, 1)) with hr
  have hGne : ∀ x, planeDet (shadowVec G x (1, 0)) (shadowVec G x (0, 1)) ≠ 0 := fun x => by
    refine planeDet_shadowVec_ne_zero ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h1 : D x (!₂[v.1, v.2]) = 0 := (hGv x v).symm.trans hv
    have h2 := (injective_iff_map_eq_zero _).1 (hDinj x) _ h1
    exact Prod.ext (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h2 :
      v.1 = 0) (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h2 : v.2 = 0)
  have hrc : ContinuousOn r (Icc (-3) 3) := fun x hx =>
    (contDiffAt_planeDet_ratio hFs.contMDiffAt hFs.contMDiffAt hGs.contMDiffAt hGs.contMDiffAt
      ((hev x hx).mono fun _ h => ⟨rfl, h.symm, h.symm⟩) (hGne x)).continuousAt.continuousWithinAt
  have hr0 : ∀ x ∈ Icc (-3 : ℝ) 3, r x ≠ 0 := fun x hx => by
    refine div_ne_zero (planeDet_shadowVec_ne_zero ((injective_iff_map_eq_zero _).2
      fun v hv => ?_)) (hGne x)
    have h1 : shadowVec (Φs k) (s₀ + ℓ * x) (ℓ * v.1, v.2) = 0 := (hFv x v).symm.trans hv
    have h2 := (injective_iff_map_eq_zero _).1
      ((hΦ k).injective _ (hmid x ⟨by linarith [hx.1], by linarith [hx.2]⟩)) _ h1
    obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 h2
    exact Prod.ext ((mul_eq_zero.1 h3).resolve_left hw.len_pos.ne') h4
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hsame : ∀ x ∈ Icc (-3 : ℝ) 3, 0 < r 0 * r x := fun x hx => by
    rcases lt_trichotomy (r 0 * r x) 0 with h | h | h
    · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Icc (-3 : ℝ) 3, r y = 0 := by
        rcases mul_neg_iff.1 h with ⟨hp, hn⟩ | ⟨hn, hp⟩
        · exact isPreconnected_Icc.intermediate_value hx h0 hrc ⟨hn.le, hp.le⟩
        · exact isPreconnected_Icc.intermediate_value h0 hx hrc ⟨hn.le, hp.le⟩
      exact absurd hy0 (hr0 y hy)
    · exact absurd h (mul_ne_zero (hr0 0 h0) (hr0 x hx))
    · exact h
  set ν : ℝ := σ * (r 0 / |r 0|) with hν
  have hν1 : |ν| = 1 := by rw [hν, abs_mul, hσ, one_mul, abs_div, abs_abs,
    div_self (abs_ne_zero.2 (hr0 0 h0))]
  refine ⟨ν, hν1, fun h hh φ hφ f x hx hsin hcos hf α β hαβ => ?_⟩
  have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set s := s₀ + ℓ * x with hs
  set n' := shadowVec (Φs k) s (0, 1) with hn'
  -- the differential of the band in the chart
  have hfv : ∀ v : ℝ × ℝ, bandVec f s v =
      (D x !₂[v.1 / ℓ, ν * v.2 * sin (rampTurn x)],
        deriv h x * (v.1 / ℓ) + v.2 * cos (rampTurn x)) := fun v => by
    rw [bandVec, hw.wallChart.mfderiv_of_eventually_eq (x := x)
      (by simp [hs, hw.len_pos.ne']) ((contDiff_twistForm ν hh).differentiable (by simp) _) hf,
      hw.wallChart.mfderiv_apply_eq, fderiv_twistForm ν hh]
    have key : ∀ q : EuclideanSpace ℝ (Fin 2), q = !₂[x, 0] → ∀ w,
        (mfderiv (𝓡 2) (𝓡∂ 2) e.symm q w : EuclideanSpace ℝ (Fin 2)) = D x w := by
      rintro _ rfl w
      rfl
    exact Prod.ext ((key _ (by simp [twistForm]) _).trans (by simp; rfl)) (by simp)
  rw [hg.bandVec_turnBands_snd hδ hΦ hφ (hmid x hx4), hfv, hfv, hsin, hcos] at hαβ
  have e1 := congrArg Prod.fst hαβ
  have e2 := congrArg Prod.snd hαβ
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at e1 e2
  set d₀ := D x !₂[1, 0] with hd₀
  set d₁ := D x !₂[0, 1] with hd₁
  have e1' : (σ * sin (rampTurn x)) • n' =
      (α / ℓ) • d₀ + (β * (ν * sin (rampTurn x))) • d₁ := by
    refine e1.trans ?_
    rw [hd₀, hd₁, ← (D x).map_smul, ← (D x).map_smul, ← (D x).map_smul, ← (D x).map_smul,
      ← (D x).map_add, ← (D x).map_add]
    congr 1
    ext i
    fin_cases i <;> simp
    ring
  have hGF : shadowVec G x (1, 0) = shadowVec F x (1, 0) := by
    rw [shadowVec_one (hGs.mdifferentiable (by simp) _),
      shadowVec_one (hFs.mdifferentiable (by simp) _)]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      (Filter.EventuallyEq.mfderiv_eq ((hev x hx).mono fun _ h => h.symm))
  have hdet : r x * planeDet d₀ d₁ = planeDet d₀ n' := by
    have eG : shadowVec G x (1, 0) = d₀ := hGv x _
    have eG' : shadowVec G x (0, 1) = d₁ := hGv x _
    have eF : shadowVec F x (0, 1) = n' := (hFv x _).trans (by simp [hn', hs])
    have hne : planeDet d₀ d₁ ≠ 0 := by rw [← eG, ← eG']; exact hGne x
    simp only [hr, ← hGF, eG, eG', eF]
    exact div_mul_cancel₀ _ hne
  have hd : planeDet d₀ d₁ ≠ 0 := by
    rw [show d₀ = shadowVec G x (1, 0) from (hGv x (1, 0)).symm,
      show d₁ = shadowVec G x (0, 1) from (hGv x (0, 1)).symm]
    exact hGne x
  -- pair both sides with the velocity of the core
  have e3 := congrArg (planeDet d₀) e1'
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e3 hdet hd
  have e4 : sin (rampTurn x) * (σ * r x - β * ν) = 0 := by
    refine (mul_eq_zero.1 (?_ : sin (rampTurn x) * (σ * r x - β * ν) *
      (d₀ 0 * d₁ 1 - d₀ 1 * d₁ 0) = 0)).resolve_right hd
    linear_combination e3 + σ * sin (rampTurn x) * hdet
  rcases mul_eq_zero.1 e4 with h5 | h5
  · -- the transversal is vertical
    rw [h5, mul_zero, zero_smul, mul_zero, mul_zero, zero_smul, add_zero, eq_comm,
      smul_eq_zero] at e1'
    have hd0 : d₀ ≠ 0 := fun hz => hd (by simp [hz])
    have hα : α = 0 := by
      simpa [hw.len_pos.ne'] using e1'.resolve_right hd0
    have hc : cos (rampTurn x) ≠ 0 := fun hc => by
      simpa [h5, hc] using sin_sq_add_cos_sq (rampTurn x)
    subst hα
    have h6 : (β - 1) * cos (rampTurn x) = 0 := by linear_combination -e2
    have : β = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right hc)
    linarith
  · have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    have hν2 : ν * ν = 1 := by rw [← abs_mul_abs_self, hν1, one_mul]
    have hβ : β = r x * r 0 / |r 0| := by
      linear_combination (-ν) * h5 - β * hν2 + σ * r x * hν + r x * (r 0 / |r 0|) * hσ2
    rw [hβ, mul_comm]
    exact div_pos (hsame x hx) (abs_pos.2 (hr0 0 h0))

end Skein.KRel
