import Canon.Other.Proofs.Lemmas.Analysis.SurfaceJetSlice
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Degenerations
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bent parametrisations of a surface

The first jets of a bent parametrisation, the Hessian of the time in a parametrisation, and the
reading of a regular curve in a surface as the middle line of a bent parametrisation.

## Main results

* `SurfaceDegeneration.surfaceJet_bent`, `SurfaceDegeneration.time_surfaceJet_bent`;
* `SurfaceChart.exists_bent_agree`, `SurfaceChart.exists_scaled_agree`;
* `LinkCobordism.isNondegenerateCriticalPoint_iff`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

open SurfaceJet

/-- The vertical projection of space-time to the plane, as a linear map. -/
def shadowCLM : SpaceTime →L[ℝ] ℝ × ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).prod
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))

/-- The time, as a linear map. -/
def timeCLM : SpaceTime →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ

/-- The linear projection is the projection. -/
@[simp] lemma shadowCLM_apply (v : SpaceTime) : shadowCLM v = shadowPoint v := rfl

/-- The linear time is the time. -/
@[simp] lemma timeCLM_apply (v : SpaceTime) : timeCLM v = v.2 := rfl

/-- The plane part of a jet entry from its coordinates. -/
lemma shadowPoint_eq_zero_iff (v : SpaceTime) : shadowPoint v = 0 ↔ v.1 0 = 0 ∧ v.1 1 = 0 := by
  simp [shadowPoint]

namespace SurfaceDegeneration

/-- Linear maps commute with the derivatives along the line. -/
lemma iteratedDeriv_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {c : ℝ → V}
    (hc : ContDiffAt ℝ ∞ c 0) (j : ℕ) :
    iteratedDeriv j (fun s => L (c s)) 0 = L (iteratedDeriv j c 0) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun s => L (c s)) = L ∘ c from rfl,
    L.iteratedFDeriv_comp_left (hc.of_le (mod_cast le_top)) le_rfl]
  rfl

/-- Linear maps commute with second derivatives. -/
lemma fderiv_fderiv_clm {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {g : E → V} {x : E} (hg : ContDiffAt ℝ ∞ g x) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y => L (g y)) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have e : fderiv ℝ (fun y => L (g y)) =ᶠ[𝓝 x]
      fun y => ContinuousLinearMap.compL ℝ E V W L (fderiv ℝ g y) :=
    ((hg.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
      (L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have h : HasFDerivAt (fun y => ContinuousLinearMap.compL ℝ E V W L (fderiv ℝ g y))
      ((ContinuousLinearMap.compL ℝ E V W L).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.compL ℝ E V W L).hasFDerivAt.comp x hd.hasFDerivAt
  rw [e.fderiv_eq, h.fderiv]
  rfl

/-- The first two derivatives along a line through zero. -/
lemma deriv_two_line {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ ∞ F 0) (v : ℝ × ℝ) :
    deriv (fun s : ℝ => F (s • v)) 0 = fderiv ℝ F 0 v ∧
      iteratedDeriv 2 (fun s : ℝ => F (s • v)) 0 = fderiv ℝ (fderiv ℝ F) 0 v v := by
  have hl : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r • v) v s := fun s => by
    simpa using (hasDerivAt_id s).smul_const v
  have e : deriv (fun s : ℝ => F (s • v)) =ᶠ[𝓝 0] fun s => fderiv ℝ F (s • v) v :=
    ((Continuous.tendsto' (f := fun s : ℝ => s • v) (by fun_prop) 0 0 (zero_smul ℝ v)).eventually
      (eventually_differentiableAt hF)).mono fun s hs =>
        (hs.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • v) s (hl s)).deriv
  refine ⟨by simpa using e.self_of_nhds, ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_one, e.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have h := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : ℝ × ℝ))).comp_hasDerivAt_of_eq
    (f := fun r : ℝ => r • v) (0 : ℝ) (hl 0) (zero_smul ℝ v).symm)
  exact h.deriv.trans (by simp)

variable {A : Set SpaceTime} (θ : SurfaceChart A)

/-- The bent parametrisation. -/
def bent (u : ℝ × ℝ) (d : Fin 4 → ℝ × ℝ) (y : ℝ × ℝ) : SpaceTime := θ.toFun (bendPlane u d y)

variable {θ} {u : ℝ × ℝ} (hu : u ∈ θ.dom) (d : Fin 4 → ℝ × ℝ)
include hu

/-- A bent parametrisation is smooth. -/
lemma contDiffAt_bent : ContDiffAt ℝ ∞ (bent θ u d) 0 := by
  refine ContDiffAt.comp (g := θ.toFun) (0 : ℝ × ℝ) ?_
    (contDiff_bendPlane_apply u d).contDiffAt
  rw [bendPlane_zero]
  exact θ.contDiffAt_toFun hu

/-- The value and first derivatives of a bent parametrisation. -/
lemma surfaceJet_bent :
    surfaceJet (bent θ u d) 0 = θ.toFun u ∧
      surfaceJet (bent θ u d) 1 = fderiv ℝ θ.toFun u (d 0) ∧
      surfaceJet (bent θ u d) 2 = fderiv ℝ θ.toFun u (d 1) := by
  have h := HasFDerivAt.comp (g := θ.toFun) (0 : ℝ × ℝ)
    (by rw [bendPlane_zero]; exact ((θ.contDiffAt_toFun hu).differentiableAt (by simp)).hasFDerivAt)
    (hasFDerivAt_bendPlane u d)
  refine ⟨by simp [surfaceJet, bent], ?_, ?_⟩
  · show fderiv ℝ (θ.toFun ∘ bendPlane u d) 0 (0, 1) = _
    rw [h.fderiv]; simp
  · show fderiv ℝ (θ.toFun ∘ bendPlane u d) 0 (1, 0) = _
    rw [h.fderiv]; simp

/-- Where a linear functional is stationary on the surface its second derivatives are values of
its Hessian. -/
lemma clm_surfaceJet_bent (L : SpaceTime →L[ℝ] ℝ)
    (hc : fderiv ℝ (fun y => L (θ.toFun y)) u = 0) :
    let H := fderiv ℝ (fderiv ℝ fun y => L (θ.toFun y)) u
    L (surfaceJet (bent θ u d) 3) = H (d 0) (d 0) ∧ L (surfaceJet (bent θ u d) 4) = H (d 1) (d 0) ∧
      L (surfaceJet (bent θ u d) 5) = H (d 1) (d 1) := by
  have hT : ContDiffAt ℝ ∞ (fun y => L (θ.toFun y)) u :=
    L.contDiff.contDiffAt.comp u (θ.contDiffAt_toFun hu)
  have hb : ContDiffAt ℝ ∞ (fun y => bendPlane u d y) 0 :=
    (contDiff_bendPlane_apply u d).contDiffAt
  have hj := congrFun (surfaceJet_clm L (contDiffAt_bent hu d))
  obtain ⟨e3, e4, e5⟩ := surfaceJet_eq_fderiv_fderiv (g := fun y => L (bent θ u d y))
    (L.contDiff.contDiffAt.comp 0 (contDiffAt_bent hu d))
  have key : ∀ v w : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun y => L (bent θ u d y)) 0 v w =
      fderiv ℝ (fderiv ℝ fun y => L (θ.toFun y)) u
        (fderiv ℝ (bendPlane u d) 0 v) (fderiv ℝ (bendPlane u d) 0 w) := fun v w => by
    have h := Canon.fderiv_fderiv_comp_apply (g := fun y => L (θ.toFun y))
      (φ := fun y => bendPlane u d y) (p := (0 : ℝ × ℝ))
      (by rw [bendPlane_zero]; exact hT.of_le (WithTop.coe_le_coe.2 le_top))
      (hb.of_le (WithTop.coe_le_coe.2 le_top)) (by rw [bendPlane_zero]; exact hc) v w
    rw [bendPlane_zero] at h
    exact h
  rw [key, (hasFDerivAt_bendPlane u d).fderiv] at e3 e4 e5
  rw [hj] at e3 e4 e5
  simp at e3 e4 e5
  exact ⟨e3, e4, e5⟩

/-- At a critical parameter the second derivatives of the time are values of the Hessian. -/
lemma time_surfaceJet_bent (hc : fderiv ℝ (fun y => (θ.toFun y).2) u = 0) :
    let H := fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u
    (surfaceJet (bent θ u d) 3).2 = H (d 0) (d 0) ∧ (surfaceJet (bent θ u d) 4).2 = H (d 1) (d 0) ∧
      (surfaceJet (bent θ u d) 5).2 = H (d 1) (d 1) :=
  clm_surfaceJet_bent hu d timeCLM hc

omit hu in
/-- The slice of a bent plane. -/
lemma bendPlane_slice (s : ℝ) :
    bendPlane u d (0, s) = u + s • d 0 + ((1 / 2 : ℝ) * s ^ 2) • d 2 +
      ((1 / 6 : ℝ) * s ^ 3) • d 3 := by
  simp [bendPlane]

/-- A linear image of a curve agrees with that of the middle line as far as the curve does. -/
lemma agree_clm {c : ℝ → SpaceTime} {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : SpaceTime →L[ℝ] V) {ρ : ℝ → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hρ : ContDiffAt ℝ ∞ ρ 0)
    (hρ0 : ρ 0 = 0) (hag : AgreeToOrder 4 (fun s => c (ρ s)) (fun s => bent θ u d (0, s)))
    (hn : n ≤ 4) :
    AgreeToOrder n (fun s => L (c (ρ s))) (fun s => L (bent θ u d (0, s))) :=
  (hag.mono hn).comp_left L.contDiff.contDiffAt
    (ContDiffAt.comp (g := c) (0 : ℝ) (by rw [hρ0]; exact hc) hρ)
    (contDiffAt_slice (contDiffAt_bent hu d))

end SurfaceDegeneration

open SurfaceDegeneration

namespace SurfaceChart

variable {A : Set SpaceTime} {θ : SurfaceChart A}

/-- A vector of the plane is a multiple of one with a slope. -/
lemma exists_slope {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ (b : Bool) (μ r : ℝ), r ≠ 0 ∧ v = r • (if b then (1, μ) else (μ, 1)) := by
  by_cases h : v.2 = 0
  · exact ⟨true, 0, v.1, fun h1 => hv (Prod.ext h1 h), Prod.ext (by simp) (by simp [h])⟩
  · exact ⟨false, v.1 / v.2, v.2, h, Prod.ext (by simp [mul_div_cancel₀ _ h]) (by simp)⟩

/-- A regular curve agrees to order four, after a change of parameter, with the middle line of a
bent parametrisation; with the same change of parameter any second regular curve does so with some
speed. -/
theorem exists_bent_agree {c : ℝ → SpaceTime} (hc : ContDiffAt ℝ ∞ c 0) (hc' : deriv c 0 ≠ 0)
    (hs : c 0 ∈ θ.source) (hA : ∀ᶠ s in 𝓝 0, c s ∈ A) :
    ∃ (b : Bool) (μ α β : ℝ) (ρ : ℝ → ℝ), ContDiffAt ℝ ∞ ρ 0 ∧ ρ 0 = 0 ∧ deriv ρ 0 ≠ 0 ∧
      AgreeToOrder 4 (fun s => c (ρ s))
        (fun s => bent θ (θ.inv (c 0)) (curveShape b μ α β) (0, s)) := by
  obtain ⟨γ, hγ, hγ0, hdom, hcγ⟩ := θ.exists_lift hc hs hA
  set u := θ.inv (c 0)
  have hθ : ContDiffAt ℝ ∞ θ.toFun u := θ.contDiffAt_toFun (hγ0 ▸ hdom)
  have hγ' : deriv γ 0 ≠ 0 := fun h => hc' (by
    rw [hcγ.deriv_eq]
    exact (((hγ0 ▸ hθ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hγ.differentiableAt (by simp)).hasDerivAt).deriv.trans (by rw [h, map_zero]))
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (deriv γ 0).1 else (deriv γ 0).2) ≠ 0 := by
    by_cases h : (deriv γ 0).2 = 0
    · exact ⟨true, by simpa using fun h1 : (deriv γ 0).1 = 0 => hγ' (Prod.ext h1 h)⟩
    · exact ⟨false, by simpa using h⟩
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    if b then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  let f : ℝ → ℝ := fun s => L (γ s) - L u
  have hLγ : deriv f 0 = L (deriv γ 0) := ((L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hγ.differentiableAt (by simp)).hasDerivAt).sub_const (L u)).deriv
  have hf : deriv f 0 ≠ 0 := by
    rw [hLγ]
    cases b <;> simpa [L] using hb
  have hf0 : f 0 = 0 := by simp [f, hγ0]
  have hfC : ContDiffAt ℝ ∞ f 0 := (L.contDiff.contDiffAt.comp 0 hγ).sub contDiffAt_const
  obtain ⟨ρ, hρ, hρ0, hρ', hinv⟩ := exists_inverse_germ (f := f) (a := 0) hfC hf
  rw [hf0] at hρ hρ0 hρ' hinv
  let k : ℝ → ℝ × ℝ := fun s => γ (ρ s)
  have hk : ContDiffAt ℝ ∞ k 0 :=
    ContDiffAt.comp (g := γ) (0 : ℝ) (by rw [hρ0]; exact hγ) hρ
  have hk0 : k 0 = u := by simp [k, hρ0, hγ0]
  have hLk : (fun s => L (k s)) =ᶠ[𝓝 0] fun s => L u + s := hinv.mono fun s hs => by
    simp only [f] at hs; simp only [k]; linarith
  have hder : ∀ j, L (iteratedDeriv j k 0) = iteratedDeriv j (fun s : ℝ => L u + s) 0 := fun j => by
    rw [← iteratedDeriv_clm L hk, hLk.iteratedDeriv_eq]
  have h1 : L (deriv k 0) = 1 := by simpa [iteratedDeriv_one] using hder 1
  have h2 : L (iteratedDeriv 2 k 0) = 0 := by simpa [iteratedDeriv_succ'] using hder 2
  have h3 : L (iteratedDeriv 3 k 0) = 0 := by simpa [iteratedDeriv_succ'] using hder 3
  let R : ℝ × ℝ →L[ℝ] ℝ :=
    if b then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨b, R (deriv k 0), R (iteratedDeriv 2 k 0), R (iteratedDeriv 3 k 0), ρ, hρ, hρ0, hρ', ?_⟩
  have hev : (fun s => c (ρ s)) =ᶠ[𝓝 0] fun s => θ.toFun (k s) := by
    have ht : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ0] using hρ.continuousAt.tendsto
    exact ht.eventually hcγ
  refine (AgreeToOrder.of_eventuallyEq hev).trans ?_
  refine AgreeToOrder.comp_left (f := θ.toFun) (hk0 ▸ hθ) ?_ hk
    (contDiff_bendPlane_line _ _).contDiffAt
  have e : ∀ (r s : ℝ) (v : ℝ × ℝ), L v = r → R v = s → v = if b then (r, s) else (s, r) :=
    fun r s v hr hs => by cases b <;> simp_all [L, R, Prod.ext_iff]
  have hT := AgreeToOrder.taylorThree k
  have hrw : (fun s => bendPlane u (curveShape b (R (deriv k 0)) (R (iteratedDeriv 2 k 0))
      (R (iteratedDeriv 3 k 0))) (0, s)) = fun s => k 0 + s • deriv k 0 +
        ((1 / 2 : ℝ) * s ^ 2) • iteratedDeriv 2 k 0 +
        ((1 / 6 : ℝ) * s ^ 3) • iteratedDeriv 3 k 0 := by
    funext s
    rw [bendPlane_slice, hk0]
    conv_rhs => rw [e 1 _ _ h1 rfl, e 0 _ _ h2 rfl, e 0 _ _ h3 rfl]
    cases b <;> simp [curveShape]
  rw [hrw]
  exact hT

/-- A second regular curve agrees, after a given change of parameter, with the middle line of a
bent parametrisation with some speed. -/
theorem exists_scaled_agree {c : ℝ → SpaceTime} (hc : ContDiffAt ℝ ∞ c 0) (hc' : deriv c 0 ≠ 0)
    (hs : c 0 ∈ θ.source) (hA : ∀ᶠ s in 𝓝 0, c s ∈ A) {ρ : ℝ → ℝ} (hρ : ContDiffAt ℝ ∞ ρ 0)
    (hρ0 : ρ 0 = 0) (hρ' : deriv ρ 0 ≠ 0) :
    ∃ (b pos : Bool) (μ ν : ℝ) (a a' : ℝ × ℝ),
      AgreeToOrder 4 (fun s => c (ρ s))
        (fun s => bent θ (θ.inv (c 0)) (scaledShape b pos μ ν a a') (0, s)) := by
  obtain ⟨γ, hγ, hγ0, hdom, hcγ⟩ := θ.exists_lift hc hs hA
  set u := θ.inv (c 0)
  have hθ : ContDiffAt ℝ ∞ θ.toFun u := θ.contDiffAt_toFun (hγ0 ▸ hdom)
  let k : ℝ → ℝ × ℝ := fun s => γ (ρ s)
  have hk : ContDiffAt ℝ ∞ k 0 :=
    ContDiffAt.comp (g := γ) (0 : ℝ) (by rw [hρ0]; exact hγ) hρ
  have hk0 : k 0 = u := by simp [k, hρ0, hγ0]
  have hk' : deriv k 0 = deriv ρ 0 • deriv γ 0 :=
    ((hγ.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
      (hρ.differentiableAt (by simp)).hasDerivAt hρ0.symm).deriv
  have hγ' : deriv γ 0 ≠ 0 := fun h => hc' (by
    rw [hcγ.deriv_eq]
    exact (((hγ0 ▸ hθ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hγ.differentiableAt (by simp)).hasDerivAt).deriv.trans (by rw [h, map_zero]))
  obtain ⟨b, μ, r, hr, hslope⟩ := exists_slope (v := deriv k 0)
    (by rw [hk']; exact smul_ne_zero hρ' hγ')
  refine ⟨b, decide (0 < r), μ, Real.log |r|, iteratedDeriv 2 k 0, iteratedDeriv 3 k 0, ?_⟩
  have hev : (fun s => c (ρ s)) =ᶠ[𝓝 0] fun s => θ.toFun (k s) := by
    have ht : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ0] using hρ.continuousAt.tendsto
    exact ht.eventually hcγ
  refine (AgreeToOrder.of_eventuallyEq hev).trans ?_
  refine AgreeToOrder.comp_left (f := θ.toFun) (hk0 ▸ hθ) ?_ hk
    (contDiff_bendPlane_line _ _).contDiffAt
  have hsign :
      (if decide (0 < r) then Real.exp (Real.log |r|) else -Real.exp (Real.log |r|)) = r := by
    rw [Real.exp_log (abs_pos.2 hr)]
    rcases hr.lt_or_gt with h | h
    · simp [h.le.not_gt, abs_of_neg h]
    · simp [h, abs_of_pos h]
  have hrw : (fun s => bendPlane u (scaledShape b (decide (0 < r)) μ (Real.log |r|)
      (iteratedDeriv 2 k 0) (iteratedDeriv 3 k 0)) (0, s)) = fun s => k 0 + s • deriv k 0 +
        ((1 / 2 : ℝ) * s ^ 2) • iteratedDeriv 2 k 0 +
        ((1 / 6 : ℝ) * s ^ 3) • iteratedDeriv 3 k 0 := by
    funext s
    rw [bendPlane_slice, hk0, hslope]
    simp only [scaledShape, hsign, Matrix.cons_val_zero]
    rfl
  rw [hrw]
  exact AgreeToOrder.taylorThree k

end SurfaceChart

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A point in a parametrisation is critical exactly where the time has derivative zero. -/
lemma isCriticalPoint_toFun_iff (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom) :
    T.IsCriticalPoint (θ.toFun u) ↔ fderiv ℝ (fun y => (θ.toFun y).2) u = 0 := by
  have h : fderiv ℝ (fun y => (θ.toFun y).2) u = timeCLM.comp (fderiv ℝ θ.toFun u) :=
    (timeCLM.hasFDerivAt.comp u
      ((θ.contDiffAt_toFun hu).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [IsCriticalPoint, θ.tangentSpan_eq hu, h]
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => ⟨(θ.mapsTo u hu).2.1, ?_⟩⟩
  · simpa using h.2 _ ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    simpa using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) h

/-- The change of parameters to a chart: it carries the Hessian of any functional that is
stationary on the surface. -/
lemma exists_chartChange (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom)
    {f : ℝ × ℝ → SpaceTime} (hf : T.IsParamAt (θ.toFun u) f) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, Bijective D ∧
      (fderiv ℝ f 0 = (fderiv ℝ θ.toFun u).comp D) ∧
      ∀ L : SpaceTime →L[ℝ] ℝ, fderiv ℝ (fun y => L (θ.toFun y)) u = 0 → ∀ v w,
        fderiv ℝ (fderiv ℝ fun y => L (f y)) 0 v w =
          fderiv ℝ (fderiv ℝ fun y => L (θ.toFun y)) u (D v) (D w) := by
  obtain ⟨hu₁, -⟩ := θ.mapsTo u hu
  obtain ⟨h, hh, hh0, -, hfh⟩ := θ.exists_lift hf.contDiffAt (hf.apply_zero ▸ hu₁) hf.eventually_mem
  rw [hf.apply_zero, θ.left_inv u hu] at hh0
  have hθ := θ.contDiffAt_toFun hu
  have hD : fderiv ℝ f 0 = (fderiv ℝ θ.toFun u).comp (fderiv ℝ h 0) := by
    rw [hfh.fderiv_eq]
    exact ((hh0 ▸ hθ.differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ × ℝ)
      (hh.differentiableAt (by simp)).hasFDerivAt).fderiv.trans (by rw [hh0])
  have hinj : Injective (fderiv ℝ h 0) := fun a b hab => hf.injective (by simp [hD, hab])
  refine ⟨fderiv ℝ h 0, ⟨hinj, LinearMap.injective_iff_surjective (f :=
    (fderiv ℝ h 0).toLinearMap) |>.1 hinj⟩, hD, fun L hc v w => ?_⟩
  have e : fderiv ℝ (fderiv ℝ fun y => L (f y)) 0 =
      fderiv ℝ (fderiv ℝ ((fun y => L (θ.toFun y)) ∘ h)) 0 := by
    refine Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.fderiv ?_)
    exact hfh.mono fun y hy => congrArg L hy
  have hL : ContDiffAt ℝ ∞ (fun y => L (θ.toFun y)) u := L.contDiff.contDiffAt.comp u hθ
  rw [e, Canon.fderiv_fderiv_comp_apply
    (hh0.symm ▸ (hL.of_le (WithTop.coe_le_coe.2 le_top)))
    (hh.of_le (WithTop.coe_le_coe.2 le_top)) (hh0.symm ▸ hc), hh0]

/-- The Hessian in any parametrisation near a critical point. -/
lemma timeHessian_eq (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom)
    (hc : fderiv ℝ (fun y => (θ.toFun y).2) u = 0) {f : ℝ × ℝ → SpaceTime}
    (hf : T.IsParamAt (θ.toFun u) f) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, Bijective D ∧
      (fderiv ℝ f 0 = (fderiv ℝ θ.toFun u).comp D) ∧
      ∀ v w, timeHessian f v w = fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u (D v) (D w) := by
  obtain ⟨D, hD, hDf, hH⟩ := exists_chartChange θ hu hf
  exact ⟨D, hD, hDf, hH timeCLM hc⟩

/-- A critical point is non-degenerate exactly when its Hessian in a parametrisation is. -/
lemma isNondegenerateCriticalPoint_iff (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom)
    (hc : T.IsCriticalPoint (θ.toFun u)) :
    T.IsNondegenerateCriticalPoint (θ.toFun u) ↔
      Injective (fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u) := by
  have hc' := (isCriticalPoint_toFun_iff θ hu).1 hc
  constructor
  · rintro ⟨-, -, f, hf₁, hf₂, hf₃, hf₄, hf₅⟩
    obtain ⟨D, hD, -, hH⟩ := timeHessian_eq θ hu hc' ⟨hf₁, hf₂, hf₃, hf₄⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨v, rfl⟩ := hD.2 v
    have : timeHessian f v = 0 := ContinuousLinearMap.ext fun w => by simp [hH, hv]
    rw [show v = 0 from hf₅ (by simpa [timeHessian] using this), map_zero]
  · intro hinj
    have hline : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => u + y) 0 :=
      contDiffAt_const.add contDiffAt_id
    have hmem : ∀ᶠ y : ℝ × ℝ in 𝓝 0, u + y ∈ θ.dom :=
      (Continuous.tendsto' (f := fun y : ℝ × ℝ => u + y) (by fun_prop) 0 u (add_zero u)).eventually
        (θ.isOpen_dom.mem_nhds hu)
    have hfd : fderiv ℝ (fun y => θ.toFun (u + y)) 0 = fderiv ℝ θ.toFun u := by
      simp [fderiv_comp_add_left]
    refine ⟨hc, (θ.mapsTo u hu).2.2, fun y => θ.toFun (u + y),
      ContDiffAt.comp (g := θ.toFun) (0 : ℝ × ℝ)
        (by rw [add_zero]; exact θ.contDiffAt_toFun hu) hline,
      by simp, by rw [hfd]; exact θ.injective_fderiv hu,
      hmem.mono fun y hy => (θ.mapsTo _ hy).2.1, ?_⟩
    have e : (fderiv ℝ fun y => (θ.toFun (u + y)).2) =
        fun y => fderiv ℝ (fun z => (θ.toFun z).2) (u + y) := funext fun y => by
      exact fderiv_comp_add_left (f := fun z => (θ.toFun z).2) u
    rw [e, fderiv_comp_add_left, add_zero]
    exact hinj

end LinkCobordism

end Canon
