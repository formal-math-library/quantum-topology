/-
Straightened coordinates at a seam, and the angular form read in them.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatFormula
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Image

/-!
# Straightened coordinates at a seam

In coordinates at a seam in which the height is linear the immersion is a map `G` orthogonal to a
unit vector `ν` plus the height times `ν`, and `ν` is tangent to it.  The angular form without
translation read in such coordinates is, up to a sign, the angular form of the field of
differentials `G' + ℓ ν`.  Coordinates composed with a chart in which the height becomes linear
are of this kind.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.seamDeriv`: the differential of `G + ℓ ν`.
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart`: straightened coordinates.
* `QuantisationTheory.BVBFV.ClusterLimit.fieldAngular`, `fieldPolar`: the forms of a field.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.isSeamChart_straightened`
* `QuantisationTheory.BVBFV.ClusterLimit.formInChart_angular_straightened`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Coordinates

variable {n N : ℕ}

/-- The differential of `G + ℓ ν`. -/
def seamDeriv (G : Coord (n + 1) → Coord N) (ν : Coord N) (ℓ : Coord (n + 1) →L[ℝ] ℝ)
    (x : Coord (n + 1)) : Coord (n + 1) →L[ℝ] Coord N :=
  fderiv ℝ G x + ℓ.smulRight ν

/-- **Straightened coordinates at a seam**: the horizontal part `G` is orthogonal to the unit
normal `ν`, which is tangent to the immersion `G + ℓ ν`. -/
structure IsSeamChart (G : Coord (n + 1) → Coord N) (ν : Coord N) (ℓ : Coord (n + 1) →L[ℝ] ℝ)
    (U : Set (Coord (n + 1))) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ G U
  norm_normal : ‖ν‖ = 1
  inner_eq_zero : ∀ x ∈ U, ⟪ν, G x⟫ = 0
  immersive : ∀ x ∈ U, seamDeriv G ν ℓ x ∈ AngularForm.immersive
  mem_range : ∀ x ∈ U, ν ∈ range (seamDeriv G ν ℓ x)

/-- The angular form of a field of differentials, times a function of the point. -/
def fieldAngular (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : Coord (n + 1) → ℝ)
    (A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N) (q : Coord (n + 1) × Coord N) :
    (Coord (n + 1) × Coord N) [⋀^Fin n]→L[ℝ] ℝ :=
  c q.1 • angularLocal g U A 0 q

/-- Its extension in polar coordinates. -/
def fieldPolar (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : Coord (n + 1) → ℝ)
    (A : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N)
    (p : ℝ × (Coord (n + 1) × Coord N)) : (ℝ × (Coord (n + 1) × Coord N)) [⋀^Fin n]→L[ℝ] ℝ :=
  c p.2.1 • (polarLocal g U A 0 p).compContinuousLinearMap
    (ContinuousLinearMap.snd ℝ ℝ (Coord (n + 1) × Coord N))

variable {G : Coord (n + 1) → Coord N} {ν : Coord N} {ℓ : Coord (n + 1) →L[ℝ] ℝ}
  {U : Set (Coord (n + 1))} (hF : IsSeamChart G ν ℓ U)

include hF in
/-- The differential of the horizontal part is smooth. -/
theorem IsSeamChart.contDiffOn_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ G) U :=
  hF.contDiffOn.fderiv_of_isOpen hF.isOpen le_rfl

include hF in
/-- The field of differentials is smooth. -/
theorem IsSeamChart.contDiffOn_seamDeriv : ContDiffOn ℝ ∞ (seamDeriv G ν ℓ) U :=
  hF.contDiffOn_fderiv.add contDiffOn_const

include hF in
/-- The differential of the horizontal part is orthogonal to the normal. -/
theorem IsSeamChart.inner_fderiv {w : Coord (n + 1)} (hw : w ∈ U) (d : Coord (n + 1)) :
    ⟪ν, fderiv ℝ G w d⟫ = 0 := by
  have hn : U ∈ 𝓝 w := hF.isOpen.mem_nhds hw
  have h1 : HasFDerivAt (fun x => ⟪ν, G x⟫) ((innerSL ℝ ν).comp (fderiv ℝ G w)) w :=
    (innerSL ℝ ν).hasFDerivAt.comp w
      ((hF.contDiffOn.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x => ⟪ν, G x⟫) (0 : Coord (n + 1) →L[ℝ] ℝ) w :=
    (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
      (eventually_of_mem hn fun x hx => hF.inner_eq_zero x hx)
  exact DFunLike.congr_fun (h1.unique h2) d

include hF in
/-- The height is the product with the normal. -/
theorem IsSeamChart.inner_seamDeriv {w : Coord (n + 1)} (hw : w ∈ U) (d : Coord (n + 1)) :
    ⟪ν, seamDeriv G ν ℓ w d⟫ = ℓ d := by
  rw [seamDeriv, add_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
    hF.inner_fderiv hw, inner_smul_right, real_inner_self_eq_norm_sq, hF.norm_normal]
  ring

include hF in
/-- The velocities of the image are tangent. -/
theorem IsSeamChart.rangeProj_velocity {w : Coord (n + 1)} (hw : w ∈ U) (d : Coord (n + 1))
    (τ : ℝ) :
    rangeProj (seamDeriv G ν ℓ w) (fderiv ℝ G w d + τ • ν) = fderiv ℝ G w d + τ • ν := by
  obtain ⟨u, hu⟩ := hF.mem_range w hw
  have hd : fderiv ℝ G w d + τ • ν = seamDeriv G ν ℓ w (d + (τ - ℓ d) • u) := by
    rw [map_add, map_smul, hu]
    simp only [seamDeriv, add_apply, ContinuousLinearMap.smulRight_apply]
    module
  rw [hd, rangeProj_apply_self (hF.immersive w hw)]

include hF in
/-- On a compact set the field of differentials bounds vectors below. -/
theorem IsSeamChart.exists_seamDeriv_lower {s : Set (Coord (n + 1))} (hs : IsCompact s)
    (hsU : s ⊆ U) : ∃ c, 0 < c ∧ ∀ w ∈ s, ∀ d, c * ‖d‖ ≤ ‖seamDeriv G ν ℓ w d‖ := by
  have hcont : ContinuousOn (fun p : Coord (n + 1) × Coord (n + 1) =>
      ‖seamDeriv G ν ℓ p.1 p.2‖) (s ×ˢ Metric.sphere 0 1) :=
    (((hF.contDiffOn_seamDeriv.continuousOn.mono hsU).comp continuousOn_fst
      fun p hp => hp.1).clm_apply continuousOn_snd).norm
  obtain ⟨c, hc, hcd⟩ := (hs.prod (isCompact_sphere _ _)).exists_forall_le' (a := (0 : ℝ)) hcont
    fun p hp => norm_pos_iff.2 fun h0 => by
      have := injective_of_mem_immersive (hF.immersive p.1 (hsU hp.1))
        (h0.trans (map_zero _).symm)
      simpa [this] using hp.2
  refine ⟨c, hc, fun w hw d => ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  have hmem : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : Coord (n + 1)) 1 := by
    simp [norm_smul, norm_ne_zero_iff.2 hd0]
  have := hcd (w, ‖d‖⁻¹ • d) ⟨hw, hmem⟩
  rwa [map_smul, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ (norm_pos_iff.2 hd0),
    mul_comm] at this

include hF in
/-- On a compact set the images of a separation and of a height above it bound both. -/
theorem IsSeamChart.exists_velocity_lower {s : Set (Coord (n + 1))} (hs : IsCompact s)
    (hsU : s ⊆ U) :
    ∃ c, 0 < c ∧ ∀ w ∈ s, ∀ (d : Coord (n + 1)) (τ : ℝ), |ℓ d| ≤ τ →
      c * max ‖d‖ τ ≤ ‖fderiv ℝ G w d + τ • ν‖ := by
  obtain ⟨c, hc, hlow⟩ := hF.exists_seamDeriv_lower hs hsU
  refine ⟨min c 1, lt_min hc one_pos, fun w hw d τ hτ => ?_⟩
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  have hperp : ⟪fderiv ℝ G w d, ν⟫ = 0 := by
    rw [real_inner_comm]
    exact hF.inner_fderiv (hsU hw) d
  have hsq : ∀ a : ℝ, ‖fderiv ℝ G w d + a • ν‖ ^ 2 = ‖fderiv ℝ G w d‖ ^ 2 + a ^ 2 := fun a => by
    rw [norm_add_sq_real, inner_smul_right, hperp, mul_zero, mul_zero, add_zero, norm_smul,
      hF.norm_normal, mul_one, Real.norm_eq_abs, sq_abs]
  have h1 : τ ≤ ‖fderiv ℝ G w d + τ • ν‖ :=
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (hsq τ).ge) (norm_nonneg _)
  have h2 : ‖seamDeriv G ν ℓ w d‖ ≤ ‖fderiv ℝ G w d + τ • ν‖ := by
    rw [seamDeriv, add_apply, ContinuousLinearMap.smulRight_apply]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq, hsq]
    exact add_le_add le_rfl (sq_le_sq.2 (hτ.trans (le_abs_self τ)))
  have h3 : c * ‖d‖ ≤ ‖seamDeriv G ν ℓ w d‖ := hlow w hw d
  rw [mul_max_of_nonneg _ _ (lt_min hc one_pos).le]
  exact max_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h3.trans h2))
    ((mul_le_of_le_one_left hτ0 (min_le_right _ _)).trans h1)

end Coordinates

section Straightened

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {W : Set P.M}
  (h : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (z₀ : P.M)
  {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))} (hU : IsOpen U)
  (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) z₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) U W) {ℓ : Coord (n + 2) →L[ℝ] ℝ}
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) z₀).symm (ψ x)) = ℓ x)

/-- The sign of the straightened coordinates. -/
def straightSign (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (z₀ : P.M)
    (ψ : Coord (n + 2) → Coord (n + 2)) (x : Coord (n + 2)) : ℝ :=
  A.signIn z₀ (ψ x) *
    (|LinearMap.det (fderiv ℝ ψ x).toLinearMap| / LinearMap.det (fderiv ℝ ψ x).toLinearMap)

include hinj in
/-- The change of coordinates is invertible. -/
theorem det_fderiv_ne_zero {x : Coord (n + 2)} (hx : x ∈ U) :
    LinearMap.det (fderiv ℝ ψ x).toLinearMap ≠ 0 :=
  (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ x).toLinearMap
    (hinj x hx))).ne_zero

include hU hψ hinj hψt in
/-- The sign is continuous. -/
theorem continuousOn_straightSign : ContinuousOn (straightSign A z₀ ψ) U := by
  have hdet : ContinuousOn (fun x => LinearMap.det (fderiv ℝ ψ x).toLinearMap) U :=
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := Coord (n + 2))).comp_continuousOn
      (hψ.continuousOn_fderiv_of_isOpen hU (by simp))
  exact ((A.contDiffOn_signIn z₀).continuousOn.comp hψ.continuousOn
    (hψt.mono_right interior_subset)).mul
    (hdet.abs.div hdet fun x hx => det_fderiv_ne_zero hinj hx)

include h heW hU hψ hψt hψW hℓ in
/-- The field of differentials is that of the immersion read in the coordinates. -/
theorem seamDeriv_straightened {x : Coord (n + 2)} (hx : x ∈ U) :
    seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ x =
      A.derivIn z₀ (ψ x) ∘L fderiv ℝ ψ x := by
  set φ := extChartAt (𝓡∂ (n + 2)) z₀
  set G := es ∘ φ.symm ∘ ψ
  have hn : U ∈ 𝓝 x := hU.mem_nhds hx
  have ht : φ.target ∈ 𝓝 (ψ x) := mem_interior_iff_mem_nhds.1 (hψt hx)
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    ((hψ.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (A.e ∘ φ.symm) (A.derivIn z₀ (ψ x)) (ψ x) := by
    rw [AngularForm.Data.derivIn, fderivWithin_of_mem_nhds ht]
    exact ((AngularForm.Data.contDiffOn_comp_symm A.contMDiff_e z₀).contDiffAt
      ht).differentiableAt (by simp) |>.hasFDerivAt
  have hG : HasFDerivAt G (fderiv ℝ G x) x :=
    ((((AngularForm.Data.contDiffOn_comp_symm h.contMDiff_horizontal z₀).contDiffAt ht).comp x
      (hψ.contDiffAt hn)).differentiableAt (by simp)).hasFDerivAt
  exact ((hG.add (ℓ.hasFDerivAt.smul_const ν)).congr_of_eventuallyEq
    (f₁ := (A.e ∘ φ.symm) ∘ ψ) (eventually_of_mem hn fun y hy => by
      have hy' : A.e (φ.symm (ψ y)) = es (φ.symm (ψ y)) + t (φ.symm (ψ y)) • ν := heW _ (hψW hy)
      show A.e (φ.symm (ψ y)) = es (φ.symm (ψ y)) + ℓ y • ν
      rw [hy', hℓ y hy])).unique (he.comp x hψ')

include h heW hU hψ hinj hψt hψW hℓ in
/-- The projections of the field are those of the immersion. -/
theorem rangeProj_straightened {x : Coord (n + 2)} (hx : x ∈ U) :
    rangeProj (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ x) =
      rangeProj (A.derivIn z₀ (ψ x)) := by
  rw [seamDeriv_straightened h heW z₀ hU hψ hψt hψW hℓ hx,
    ← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (fderiv ℝ ψ x)
      (det_fderiv_ne_zero hinj hx),
    rangeProj_comp (A.derivIn_mem_immersive (interior_subset (hψt hx)))]

include h heW hU hψ hinj hψt hψW hℓ in
/-- **Straightened coordinates are coordinates of a seam.** -/
theorem isSeamChart_straightened :
    IsSeamChart (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ U := by
  refine ⟨hU, (AngularForm.Data.contDiffOn_comp_symm h.contMDiff_horizontal z₀).comp hψ
    (hψt.mono_right interior_subset), h.norm_normal,
    fun x hx => h.inner_horizontal _ (hψW hx), fun x hx => ?_, fun x hx => ?_⟩
  · rw [seamDeriv_straightened h heW z₀ hU hψ hψt hψW hℓ hx]
    exact mem_immersive_of_injective ((injective_of_mem_immersive
      (A.derivIn_mem_immersive (interior_subset (hψt hx)))).comp (hinj x hx))
  · obtain ⟨u, hu⟩ := h.mem_range _ (hψW hx)
    have hν : rangeProj (A.derivIn z₀ (ψ x)) ν = ν := by
      rw [A.rangeProj_derivIn (interior_subset (hψt hx))]
      exact hu ▸ A.proj_mfderiv _ u
    refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ x).toLinearMap (hinj x hx)).symm
      (leftInv (A.derivIn z₀ (ψ x)) ν), ?_⟩
    rw [seamDeriv_straightened h heW z₀ hU hψ hψt hψW hℓ hx]
    refine (congrArg (A.derivIn z₀ (ψ x))
      ((LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ x).toLinearMap (hinj x hx)).apply_symm_apply
        _)).trans ?_
    rwa [← rangeProj_apply]

include h heW hU hψ hinj hψt hψW hℓ in
/-- **The angular form read in straightened coordinates.** -/
theorem formInChart_angular_straightened (hs : ∀ x, A.s x = 0) (u₀ : Coord N) {x : Coord (n + 2)}
    (hx : x ∈ U) {u : Coord N}
    (hu : rangeProj (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ x) u ≠ 0) :
    (Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (z₀, u₀) A.angular
        (ψ x, u)).compContinuousLinearMap
      ((fderiv ℝ ψ x).prodMap (ContinuousLinearMap.id ℝ (Coord N))) =
      fieldAngular A.g U (straightSign A z₀ ψ)
        (seamDeriv (es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ) ν ℓ) (x, u) := by
  set G := es ∘ (extChartAt (𝓡∂ (n + 2)) z₀).symm ∘ ψ
  have hF := isSeamChart_straightened h heW z₀ hU hψ hinj hψt hψW hℓ
  have hz : ψ x ∈ (extChartAt (𝓡∂ (n + 2)) z₀).target := interior_subset (hψt hx)
  have hn : U ∈ 𝓝 x := hU.mem_nhds hx
  have ht : (extChartAt (𝓡∂ (n + 2)) z₀).target ∈ 𝓝 (ψ x) :=
    mem_interior_iff_mem_nhds.1 (hψt hx)
  set T := (fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero (det_fderiv_ne_zero hinj hx)
  have hT : (T : Coord (n + 2) →L[ℝ] Coord (n + 2)) = fderiv ℝ ψ x :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  set δ := A.jetIn z₀ (ψ x)
  have hu' : rangeProj (A.derivIn z₀ (ψ x)) u ≠ 0 := by
    rwa [← rangeProj_straightened h heW z₀ hU hψ hinj hψt hψW hℓ hx]
  have htr : A.transIn z₀ = 0 := funext fun y => hs _
  have hjet : jetField U (seamDeriv G ν ℓ) 0 x = δ.precomp T := by
    have hproj : fderivWithin ℝ (fun z => rangeProj (seamDeriv G ν ℓ z)) U x =
        fderivWithin ℝ (fun z => rangeProj (A.derivIn z₀ z))
          (extChartAt (𝓡∂ (n + 2)) z₀).target (ψ x) ∘L fderiv ℝ ψ x := by
      rw [fderivWithin_of_mem_nhds hn, fderivWithin_of_mem_nhds ht,
        Filter.EventuallyEq.fderiv_eq (f := fun z => rangeProj (A.derivIn z₀ (ψ z)))
          (eventually_of_mem hn fun z hz =>
            rangeProj_straightened h heW z₀ hU hψ hinj hψt hψW hℓ hz)]
      exact fderiv_comp x ((A.contDiffOn_rangeProj_derivIn z₀).contDiffAt ht
        |>.differentiableAt (by simp)) ((hψ.contDiffAt hn).differentiableAt (by simp))
    have hA : seamDeriv G ν ℓ x = A.derivIn z₀ (ψ x) ∘L fderiv ℝ ψ x :=
      seamDeriv_straightened h heW z₀ hU hψ hψt hψW hℓ hx
    simp only [δ, AngularForm.Data.jetIn, jetField, Jet.precomp, htr, hproj, hT, hA]
    simp
  have hδ : δ.1 ∈ immersive := A.derivIn_mem_immersive hz
  set sg := |LinearMap.det (fderiv ℝ ψ x).toLinearMap| / LinearMap.det (fderiv ℝ ψ x).toLinearMap
  have hsg : sg * sg = 1 := by
    rw [div_mul_div_comm, ← abs_mul, abs_mul_self]
    exact div_self (mul_self_ne_zero.2 (det_fderiv_ne_zero hinj hx))
  have hpre : thomValue A.g (δ.precomp T) = fun v => sg •
      (thomValue A.g δ v).compContinuousLinearMap
        ((fderiv ℝ ψ x).prodMap (ContinuousLinearMap.id ℝ (Coord N))) := funext fun v => by
    rw [thomValue_precomp A.contDiff_g A.support_g hδ T v, hT]
  have hdom : (δ, u) ∈ angularDomain (n + 2) N := ⟨hδ, hu'⟩
  have hrad := radialValue_precomp (n := n + 1) 1 sg (fderiv ℝ ψ x)
    (A.continuous_thomValue_line hδ u) fun ρ hρ => thomValue_smul_eq_zero A.support_g hdom hρ
  rw [A.formInChart_angular z₀ u₀ (q := (ψ x, u)) hz (by rwa [← A.rangeProj_derivIn hz])]
  simp only [fieldAngular, angularLocal, polarLocal, hjet, hpre, hrad, straightSign, smul_smul,
    mul_assoc]
  rw [show |LinearMap.det (fderiv ℝ ψ x).toLinearMap| /
    LinearMap.det (fderiv ℝ ψ x).toLinearMap * sg = 1 from hsg, mul_one]
  rfl

end Straightened

end QuantisationTheory.BVBFV.ClusterLimit

end
