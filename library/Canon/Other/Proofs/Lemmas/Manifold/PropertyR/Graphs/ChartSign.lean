import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Charts
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EndCap
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The orientation of a vertex chart and the crossing of the core

A collar of a sphere in an oriented three-manifold and a tube in it orient the meridian discs in
the sphere: up to one sign for the whole tube, the orientation of a disc is the direction in
which the core crosses the sphere there.

## Main results

* `Canon.PropertyR.exists_sign_chartDet`
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff RealInnerProductSpace
open Canon.Manifold.RadialCollar (direction coe_direction)

namespace Canon.PropertyR

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- With two vectors orthogonal to a unit vector only the component along it of the third
counts. -/
theorem frameDet_of_orthogonal {x a b c : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1)
    (hb : ⟪x, b⟫ = 0) (hc : ⟪x, c⟫ = 0) :
    Link.frameDet a b c = ⟪x, a⟫ * Link.frameDet x b c := by
  have key : ⟪x, x⟫ * Link.frameDet a b c = ⟪x, a⟫ * Link.frameDet x b c +
      ⟪x, b⟫ * Link.frameDet a x c + ⟪x, c⟫ * Link.frameDet a b x := by
    simp only [Link.frameDet, Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  rw [hb, hc, real_inner_self_eq_norm_sq, hx] at key
  simpa using key

/-- Space as the product of the line and the plane. -/
def lineTimesPlane : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, ⟨v 1, v 2⟩)
      invFun := fun q => !₂[q.1, q.2.re, q.2.im]
      map_add' := fun u v => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun r v => by simp [Prod.ext_iff, Complex.ext_iff]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp }

theorem det_comp_lineTimesPlane (D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (D.comp (lineTimesPlane : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)).toLinearMap =
      Link.frameDet (D (1, 0)) (D (0, 1)) (D (0, Complex.I)) := by
  have h : ∀ j, lineTimesPlane (EuclideanSpace.single j (1 : ℝ)) =
      ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] j := fun j => by
    rw [show lineTimesPlane (EuclideanSpace.single j (1 : ℝ)) =
      ((EuclideanSpace.single j (1 : ℝ)) 0,
        (⟨(EuclideanSpace.single j (1 : ℝ)) 1, (EuclideanSpace.single j (1 : ℝ)) 2⟩ : ℂ)) from rfl]
    fin_cases j <;> simp [Prod.ext_iff, Complex.ext_iff]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Link.frameDet, Matrix.det_fin_three, h]
  ring

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {c : Sphere2 × ℝ → N}

/-- Up to one sign, the chart of a page of a tube in a collared sphere is oriented as the core
crosses the sphere there. -/
theorem exists_sign_chartDet (o : ManifoldOrientation (𝓡 3) N) (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) {T : ℝ × ℂ → N}
    (hT : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T) :
    ∃ e : ℤˣ, ∀ (a : ℝ) (w : ℂ) (χ : ℂ → Sphere2) (ε : ℤˣ),
      (∀ᶠ v in 𝓝 w, c (χ v, 0) = T (a, v)) →
      (∀ᶠ θ in 𝓝 a, T (θ, w) ∈ range c ∧
        (0 < Function.extend c Prod.snd 0 (T (θ, w)) ↔ 0 < ((ε : ℤ) : ℝ) * (θ - a))) →
      0 < ((e : ℤ) : ℝ) * ((ε : ℤ) : ℝ) * chartDet χ w := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set E := EuclideanSpace ℝ (Fin 3)
  set L := lineTimesPlane
  -- polar coordinates carry the collar to space without the origin
  let Ψ : E → N := fun v => c (direction v, Real.log ‖v‖)
  have hΨ : ∀ v : E, v ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ v := fun v hv =>
    (Smoothing.isLocalDiffeomorphAt_polar hv).comp (g := c) _ _ (hcd _)
  have hTL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T ∘ L) := fun v =>
    (L.toDiffeomorph.isLocalDiffeomorph v).comp (g := T) _ _ (hT _)
  obtain ⟨v₁, hv₁⟩ : ∃ v : E, v ≠ 0 := exists_ne 0
  obtain ⟨o₁, hΨo⟩ : ∃ o₁ : ManifoldOrientation (𝓡 3) N,
      ∀ v : E, v ≠ 0 → PreservesOrientationAt (standardOrientation 3) o₁ Ψ v := by
    have hconn : IsPreconnected ({0}ᶜ : Set E) :=
      (isConnected_compl_singleton_of_one_lt_rank (by
        simp [← Module.finrank_eq_rank, E]) 0).isPreconnected
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
        (bijective_differential (hΨ v₁ hv₁) hne) with h | h
    all_goals
      exact ⟨_, fun v hv => h.of_isPreconnected hconn
        (fun y hy => (hΨ y hy).contMDiffAt.of_le (by simp))
        (fun y hy => bijective_differential (hΨ y hy) hne) hv₁ hv⟩
  -- the tube in these coordinates
  let G₀ : ℝ × ℂ → E := fun q => Real.exp (invFun c (T q)).2 • ((invFun c (T q)).1 : E)
  have hpol : ∀ p : Sphere2 × ℝ, ‖Real.exp p.2 • (p.1 : E)‖ = Real.exp p.2 := fun p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hG0 : ∀ q, G₀ q ≠ 0 := fun q => norm_ne_zero_iff.1 (by
    rw [hpol]; exact (Real.exp_pos _).ne')
  have hback : ∀ q, T q ∈ range c → Ψ (G₀ q) = T q := fun q hq => by
    have h1 : direction (G₀ q) = (invFun c (T q)).1 := Subtype.ext (by
      rw [coe_direction (hG0 q), hpol, inv_smul_smul₀ (Real.exp_pos _).ne'])
    show c (direction (G₀ q), Real.log ‖G₀ q‖) = T q
    rw [h1, hpol, Real.log_exp]
    exact invFun_eq hq
  have hGd : ∀ q, T q ∈ range c → DifferentiableAt ℝ G₀ q := fun q hq => by
    have hU : T ⁻¹' range c ∈ 𝓝 q :=
      (hc.isOpen_range.preimage hT.contMDiff.continuous).mem_nhds hq
    have hev : c ∘ (invFun c ∘ T) =ᶠ[𝓝 q] T :=
      eventually_of_mem hU fun r hr => invFun_eq (f := c) hr
    have hcont : ContinuousAt (invFun c ∘ T) q :=
      hc.isEmbedding.isInducing.continuousAt_iff.2
        (hT.contMDiff.continuous.continuousAt.congr hev.symm)
    have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun c ∘ T) q :=
      (hcd _).contMDiffAt_of_comp_o hcont ((hT.contMDiff q).congr_of_eventuallyEq hev)
    have hsm : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
        fun p : Sphere2 × ℝ => Real.exp p.2 • (p.1 : E) :=
      (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
        (contMDiff_coe_sphere.comp contMDiff_fst)
    exact (contMDiffAt_iff_contDiffAt.1 ((hsm _).comp q hg)).differentiableAt hne
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, ∀ v, T (L v) ∈ range c →
      0 < ((e : ℤ) : ℝ) * LinearMap.det (fderiv ℝ (G₀ ∘ L) v).toLinearMap := by
    have hcase := preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o₁)
      (bijective_differential (hTL 0) hne)
    have hall : ∀ {o₂}, PreservesOrientationAt (standardOrientation 3) o₂ (T ∘ L) 0 →
        ∀ v, PreservesOrientationAt (standardOrientation 3) o₂ (T ∘ L) v := fun h v =>
      h.of_isPreconnected isPreconnected_univ (fun y _ => (hTL y).contMDiffAt.of_le (by simp))
        (fun y _ => bijective_differential (hTL y) hne) (mem_univ _) (mem_univ v)
    have hev : ∀ v, T (L v) ∈ range c → Ψ ∘ (G₀ ∘ L) =ᶠ[𝓝 v] T ∘ L := fun v hv =>
      eventually_of_mem ((hc.isOpen_range.preimage
        (hT.contMDiff.continuous.comp L.continuous)).mem_nhds hv) fun r hr => hback (L r) hr
    have hd : ∀ v, T (L v) ∈ range c → MDifferentiableAt (𝓡 3) (𝓡 3) (G₀ ∘ L) v := fun v hv =>
      ((hGd _ hv).comp v L.differentiableAt).mdifferentiableAt
    rcases hcase with h | h
    · refine ⟨1, fun v hv => ?_⟩
      have h1 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
          (G₀ ∘ L) v :=
        PreservesOrientationAt.of_comp_left (hΨo _ (hG0 _))
          ((hall h v).congr (hev v hv)) ((hΨ _ (hG0 _)).mdifferentiableAt hne) (hd v hv)
      simpa [GraphSplitting.preservesOrientationAt_iff_det_pos] using h1
    · refine ⟨-1, fun v hv => ?_⟩
      have h1 : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3)
          (G₀ ∘ L) v :=
        PreservesOrientationAt.of_comp_left
          (preservesOrientationAt_neg_neg_iff.2 (hΨo _ (hG0 _)))
          ((hall h v).congr (hev v hv)) ((hΨ _ (hG0 _)).mdifferentiableAt hne) (hd v hv)
      have h2 : ¬ 0 < LinearMap.det (fderiv ℝ (G₀ ∘ L) v).toLinearMap := fun hp =>
        (GraphSplitting.preservesOrientationAt_iff_det_pos.2 hp).not_neg h1
      have h3 : LinearMap.det (fderiv ℝ (G₀ ∘ L) v).toLinearMap ≠ 0 := by
        refine (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ ?_)).ne_zero
        have hb : Bijective (differential (𝓡 3) (𝓡 3) (T ∘ L) v) :=
          bijective_differential (hTL v) hne
        rw [differential, ← (hev v hv).mfderiv_eq,
          mfderiv_comp v ((hΨ _ (hG0 _)).mdifferentiableAt hne) (hd v hv)] at hb
        have hi : Injective (fderiv ℝ (G₀ ∘ L) v) := by
          rw [← mfderiv_eq_fderiv]
          exact Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) Ψ ((G₀ ∘ L) v)) hb.1
        exact ⟨hi, LinearMap.surjective_of_injective hi⟩
      have : LinearMap.det (fderiv ℝ (G₀ ∘ L) v).toLinearMap < 0 :=
        lt_of_le_of_ne (not_lt.1 h2) h3
      simpa using this
  refine ⟨e, fun a w χ ε hχ hε => ?_⟩
  have hG : ∀ᶠ v in 𝓝 w, G₀ (a, v) = (χ v).1 := hχ.mono fun v hv => by
    simp only [G₀, ← hv, leftInverse_invFun hc.injective _, Real.exp_zero, one_smul]
  have hq : T (a, w) ∈ range c := ⟨_, hχ.self_of_nhds⟩
  have hD := (hGd _ hq).hasFDerivAt
  set D := fderiv ℝ G₀ (a, w)
  have hχ' : HasFDerivAt (fun v => (χ v).1) (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w := by
    have h := hD.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) a w)
    exact h.congr_of_eventuallyEq (hG.mono fun v hv => hv.symm)
  set x : E := (χ w).1
  have hx : ‖x‖ = 1 := norm_eq_of_mem_sphere (χ w)
  have hperp : ∀ v, ⟪x, D (0, v)⟫ = 0 := fun v => by
    have := inner_fderiv_sphere hχ'.differentiableAt v
    rwa [hχ'.fderiv] at this
  have hdet : LinearMap.det (fderiv ℝ (G₀ ∘ L) (L.symm (a, w))).toLinearMap =
      ⟪x, D (1, 0)⟫ * chartDet χ w := by
    rw [L.comp_right_fderiv, L.apply_symm_apply, det_comp_lineTimesPlane,
      frameDet_of_orthogonal hx (hperp 1) (hperp Complex.I)]
    simp [chartDet, hχ'.fderiv, D, x]
  have hpos := he (L.symm (a, w)) (by rwa [L.apply_symm_apply])
  rw [hdet] at hpos
  -- the radial component is the speed of the height along the core
  set d := ⟪x, D (1, 0)⟫
  have hnorm : HasDerivAt (fun θ => ‖G₀ (θ, w)‖ ^ 2) (2 * d) a := by
    have h := (hD.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a w))).norm_sq
    simpa [hG.self_of_nhds, x, d] using h
  have hheight : ∀ᶠ θ in 𝓝 a, (1 < ‖G₀ (θ, w)‖ ^ 2 ↔ 0 < ((ε : ℤ) : ℝ) * (θ - a)) :=
    hε.mono fun θ hθ => by
      obtain ⟨⟨p, hp⟩, hiff⟩ := hθ
      rw [← hiff, ← hp, hc.injective.extend_apply,
        show ‖G₀ (θ, w)‖ = Real.exp p.2 by
          simp only [G₀, ← hp, leftInverse_invFun hc.injective p, hpol],
        one_lt_sq_iff₀ (Real.exp_pos _).le, Real.one_lt_exp_iff]
  have hone : ‖G₀ (a, w)‖ ^ 2 = 1 := by rw [hG.self_of_nhds]; simp
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hnorm).mono_left
    (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun θ (hθ : a < θ) => hθ.ne'))
  have hd : d ≠ 0 := fun h0 => by simp [d, h0] at hpos
  have hεd : 0 < ((ε : ℤ) : ℝ) * d := by
    by_contra hcon
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have hneg : d < 0 := lt_of_le_of_ne (by simpa using hcon) hd
      obtain ⟨θ, ⟨hs, hh⟩, hθ⟩ := (((hsl.eventually_lt_const (by linarith : 2 * d < 0)).and
        (hheight.filter_mono nhdsWithin_le_nhds)).and (self_mem_nhdsWithin (s := Ioi a))).exists
      have hθ' : a < θ := hθ
      rw [slope_def_field, hone, div_lt_iff₀ (sub_pos.2 hθ')] at hs
      have h1 := hh.2 (by simp [hθ'])
      linarith
    · have hneg : 0 < d := lt_of_le_of_ne (by simpa using hcon) hd.symm
      obtain ⟨θ, ⟨hs, hh⟩, hθ⟩ := (((hsl.eventually_const_lt (by linarith : 0 < 2 * d)).and
        (hheight.filter_mono nhdsWithin_le_nhds)).and (self_mem_nhdsWithin (s := Ioi a))).exists
      have hθ' : a < θ := hθ
      rw [slope_def_field, hone, lt_div_iff₀ (sub_pos.2 hθ')] at hs
      have h1 := hh.1 (by linarith)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linarith
  have hεε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have : 0 < (((e : ℤ) : ℝ) * ((ε : ℤ) : ℝ) * chartDet χ w) * (((ε : ℤ) : ℝ) * d) := by
    calc (0 : ℝ) < ((e : ℤ) : ℝ) * (d * chartDet χ w) := hpos
      _ = _ := by linear_combination -(((e : ℤ) : ℝ) * (d * chartDet χ w)) * hεε
  exact (pos_iff_pos_of_mul_pos this).2 hεd

end Canon.PropertyR
