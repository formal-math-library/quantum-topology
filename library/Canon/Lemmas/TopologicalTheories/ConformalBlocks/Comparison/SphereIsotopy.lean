/-
Diffeomorphisms of the sphere without marks are isotopic to the identity.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereGeneration
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMotions

/-!
# Diffeomorphisms of the sphere without marks

A diffeomorphism of the sphere which keeps the orientation is brought, by a motion in a chart, to
one which fixes a point and the upward ray there.  That is a word in the twists at the point,
each of which is the end of a rotation of a cap.

## Main results

* `BordismB.MarkedSurface.exists_markedDiffeo_one`: fixing one point and its ray.
* `BordismB.MarkedSurface.isotopic_id_standardSphere_zero`: every diffeomorphism of the sphere
  without marks is isotopic to the identity.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- A diffeomorphism of the sphere with one mark, without the mark. -/
def forgetPoint (φ : Morphism.MarkedDiffeo (standardSphere 1) (standardSphere 1)) :
    Morphism.MarkedDiffeo (standardSphere 0) (standardSphere 0) :=
  ⟨φ.1, isMarkedDiffeo_of_meridians (n := 0) φ.1 φ.2.1 (_root_.Equiv.refl _) fun j => j.elim0⟩

/-- A point and the standard point lie in one chart, the standard point on its real axis. -/
theorem exists_chart_pair (q : (ClosedOrientedManifold.sphere 2).carrier) :
    ∃ α x : ℝ, equatorChart α (x : ℂ) = standardPoint 1 0 ∧
      ⟪Surface.equatorPoint α, q.1⟫ ≠ -1 := by
  set a := standardAngle 1 0
  by_cases h : ⟪Surface.equatorPoint a, q.1⟫ = -1
  · refine ⟨a + Real.pi / 2, Real.tan (-(Real.pi / 2) / 2), Subtype.ext ?_, ?_⟩
    · show chartVec _ _ = _
      rw [chartVec_tan _ _ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩).ne', add_neg_cancel_right, standardPoint_val]
    · have hq : q.1 = -Surface.equatorPoint a := by
        refine eq_neg_of_add_eq_zero_right (norm_eq_zero.1 ?_)
        have e := norm_add_sq_real (Surface.equatorPoint a) q.1
        rw [Surface.norm_equatorPoint, mem_sphere_zero_iff_norm.1 q.2, h] at e
        nlinarith [norm_nonneg (Surface.equatorPoint a + q.1)]
      rw [hq, inner_neg_right, Surface.inner_equatorPoint]
      simp
  · exact ⟨a, 0, equatorChart_standardAngle_zero 0, h⟩

/-- **A diffeomorphism of the sphere is isotopic to one which fixes the point and its ray.** -/
theorem exists_markedDiffeo_one
    (φ : Morphism.MarkedDiffeo (standardSphere 0) (standardSphere 0)) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere 1) (standardSphere 1),
      Morphism.Isotopic φ (forgetPoint ψ) := by
  let f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier := φ.1
  set a := standardAngle 1 0
  have hp : equatorChart a ((0 : ℝ) : ℂ) = standardPoint 1 0 := equatorChart_standardAngle_zero 0
  have hp' : equatorChart a 0 = standardPoint 1 0 := by simpa using hp
  obtain ⟨α, x, hx, hq⟩ := exists_chart_pair (f (standardPoint 1 0))
  set g : ℂ → ℂ := fun z => equatorCoord α (f (equatorChart a z)).1 with hg
  set zq := g 0 with hzq
  have hq' : ⟪Surface.equatorPoint α, (f (equatorChart a 0)).1⟫ ≠ -1 := by rwa [hp']
  have hge : ∀ᶠ z in 𝓝 (0 : ℂ), f (equatorChart a z) = equatorChart α (g z) := by
    have hc : Continuous fun z => ⟪Surface.equatorPoint α, (f (equatorChart a z)).1⟫ :=
      continuous_const.inner (continuous_subtype_val.comp
        (f.continuous.comp (contMDiff_equatorChart a).continuous))
    filter_upwards [hc.continuousAt.eventually_ne hq'] with z hz
    exact Subtype.ext
      (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 (f (equatorChart a z)).2) hz).symm
  have hgc : ContDiffAt ℝ ∞ g 0 := by
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
        fun z : ℂ => (f (equatorChart a z)).1 :=
      (contMDiff_coe_sphere (n := 2) (m := ∞)).comp (f.contMDiff.comp (contMDiff_equatorChart a))
    exact (contDiffAt_equatorCoord hq').comp (g := equatorCoord α)
      (f := fun z : ℂ => (f (equatorChart a z)).1) 0 hc.contDiff.contDiffAt
  set h : ℂ → ℂ := fun w => equatorCoord a (f.symm (equatorChart α w)).1 with hh
  have hgh : ∀ᶠ z in 𝓝 (0 : ℂ), h (g z) = z := hge.mono fun z hz => by
    show equatorCoord a (f.symm (equatorChart α (g z))).1 = z
    rw [← hz, Diffeomorph.symm_apply_apply]
    exact equatorCoord_chartVec a z
  have hhd : DifferentiableAt ℝ h zq := by
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
        fun w : ℂ => (f.symm (equatorChart α w)).1 :=
      (contMDiff_coe_sphere (n := 2) (m := ∞)).comp
        (f.symm.contMDiff.comp (contMDiff_equatorChart α))
    have hne : ⟪Surface.equatorPoint a, (f.symm (equatorChart α zq)).1⟫ ≠ -1 := by
      rw [hzq, ← hge.self_of_nhds, Diffeomorph.symm_apply_apply]
      exact inner_chartVec_ne a 0
    exact ((contDiffAt_equatorCoord hne).comp (g := equatorCoord a)
      (f := fun w : ℂ => (f.symm (equatorChart α w)).1) zq
        hc.contDiff.contDiffAt).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g 0 := hgc.differentiableAt (by simp)
  set w := fderiv ℝ g 0 Complex.I with hw
  have hw0 : w ≠ 0 := fun h0 => by
    have h1 : HasFDerivAt (h ∘ g) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hgh
    have e := (hhd.hasFDerivAt.comp (0 : ℂ) hgd.hasFDerivAt).unique h1
    have e' := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) e
    simp only [ContinuousLinearMap.comp_apply, ← hw, h0, map_zero] at e'
    exact Complex.I_ne_zero e'.symm
  set c := Real.pi / 2 - Complex.arg w with hc
  have hcw : Complex.exp ((c : ℂ) * Complex.I) * w = ‖w‖ • Complex.I := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [Complex.real_smul, mul_left_comm, ← Complex.exp_add, hc]
    congr 1
    rw [← add_mul, Complex.ofReal_sub, sub_add_cancel]
    simp
  set F : ℝ → ℂ → ℂ := fun s y => zq + s • ((x : ℂ) - zq) +
    Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) * (y - zq) with hF
  have hFs : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ univ) :=
    ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul
        contDiff_const).cexp.mul (contDiff_snd.sub contDiff_const))).contDiffOn
  have hFd : ∀ s y, HasFDerivAt (F s)
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((s * c : ℝ) : ℂ) * Complex.I))) y := fun s y =>
    (((ContinuousLinearMap.mul ℝ ℂ _).hasFDerivAt).comp y
      ((hasFDerivAt_id y).sub_const zq)).const_add _
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, hτ0, hτ1, hτI, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := {zq}) (W := univ) (O := univ) (V := ∅)
      isCompact_singleton isOpen_univ (subset_univ _) hFs (fun y _ => by simp [hF]) isOpen_univ
      isOpen_empty (fun _ y hy => (hy.1 : False).elim) (fun _ _ => injOn_singleton _ _)
      (fun s _ y _ => by
        rw [(hFd s y).fderiv]
        exact mulLeft_bijective₀ _ (Complex.exp_ne_zero _))
      (fun _ _ _ _ => .inl trivial) (A₀ := ∅) isClosed_empty
      (fun _ _ _ hy => (hy.1 : False).elim) (fun _ _ _ _ h => h.elim)
  rw [nhdsSet_singleton] at hag
  obtain ⟨Φ, hΦ, -, hΦ0, hΦe, -⟩ := exists_chartFamily α hΘ
  have ho : ∀ t, (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (Φ t) :=
    fun t => (Manifold.sphereOrientation 2).preserves_of_diffeomorph_family Φ hΦ hΦ0 t
  let ρ : ℝ → Morphism.MarkedDiffeo (standardSphere 0) (standardSphere 0) := fun t =>
    ⟨Φ t, isMarkedDiffeo_of_meridians (n := 0) (Φ t) (ho t) (_root_.Equiv.refl _)
      fun j => j.elim0⟩
  have hgag : ∀ᶠ z in 𝓝 (0 : ℂ), Θ 1 (g z) = F 1 (g z) :=
    (hgd.continuousAt.eventually hag).mono fun z hz => by rw [hz 1, hτ1]
  have hD : HasFDerivAt (fun z => Θ 1 (g z))
      ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((1 * c : ℝ) : ℂ) * Complex.I))).comp
        (fderiv ℝ g 0)) 0 :=
    ((hFd 1 (g 0)).comp 0 hgd.hasFDerivAt).congr_of_eventuallyEq hgag
  refine ⟨⟨(φ.trans (ρ 1)).1, isMarkedDiffeo_of_charts (n := 1) _ (φ.trans (ρ 1)).2.1
    (_root_.Equiv.refl _) fun j => ?_⟩, ⟨fun t => φ.trans (ρ t),
      hΦ.comp (contMDiff_fst.prodMk (f.contMDiff.comp contMDiff_snd)),
      Morphism.MarkedDiffeo.ext_apply fun p => ?_, Morphism.MarkedDiffeo.ext_apply fun _ => rfl⟩⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨a, α, 0, x, ‖w‖, fun z => Θ 1 (g z), _, norm_pos_iff.2 hw0, ?_, hp, hx, ?_, by
      rw [Complex.ofReal_zero]; exact hD, ?_⟩
    · show Complex.exp (((1 * c : ℝ) : ℂ) * Complex.I) * fderiv ℝ g 0 Complex.I = _
      rw [one_mul, ← hw, hcw]
    · show Θ 1 (g ((0 : ℝ) : ℂ)) = x
      rw [Complex.ofReal_zero, hgag.self_of_nhds]
      simp [hF, hzq]
    · rw [Complex.ofReal_zero]
      exact hge.mono fun z hz => (congrArg (Φ 1) hz).trans (hΦe 1 (g z))
  · show Φ 0 (f p) = f p
    rw [hΦ0]
    rfl

/-- A twist at the point is isotopic to the identity once the point is forgotten. -/
theorem isotopic_forgetPoint_pointTurn (j : Fin 1) (k : ℤ) :
    Morphism.Isotopic
      ⟨Diffeomorph.refl (𝓡 2) (standardSphere 0).surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl (standardSphere 0)⟩
      (forgetPoint (pointTurn 1 j k)) :=
  ⟨fun t => ⟨pointCap 1 j (2 * Real.pi * k * t), isMarkedDiffeo_of_meridians (n := 0) _
      (preserves_pointCap 1 j _) (_root_.Equiv.refl _) fun l => l.elim0⟩,
    contMDiff_pointCap_family 1 j (2 * Real.pi * k),
    Morphism.MarkedDiffeo.ext_apply fun p => by
      show pointCap 1 j (2 * Real.pi * k * 0) p = p
      rw [mul_zero]
      exact pointCap_zero 1 j p,
    Morphism.MarkedDiffeo.ext_apply fun p => by
      show pointCap 1 j (2 * Real.pi * k * 1) p = pointCap 1 j (2 * Real.pi * k) p
      rw [mul_one]⟩

/-- Forgetting the point respects isotopy. -/
theorem isotopic_forgetPoint {φ ψ : Morphism.MarkedDiffeo (standardSphere 1) (standardSphere 1)}
    (h : Morphism.Isotopic φ ψ) : Morphism.Isotopic (forgetPoint φ) (forgetPoint ψ) := by
  obtain ⟨G, hG, h0, h1⟩ := h
  exact ⟨fun t => forgetPoint (G t), hG, congrArg forgetPoint h0, congrArg forgetPoint h1⟩

/-- A word is isotopic to the identity once the point is forgotten. -/
theorem isotopic_forgetPoint_of_isWord
    {φ : Morphism.MarkedDiffeo (standardSphere 1) (standardSphere 1)} (h : IsWord φ) :
    Morphism.Isotopic
      ⟨Diffeomorph.refl (𝓡 2) (standardSphere 0).surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl (standardSphere 0)⟩ (forgetPoint φ) := by
  induction h with
  | point j k => exact isotopic_forgetPoint_pointTurn j k
  | half hn => omega
  | @comp φ ψ _ _ h₁ h₂ =>
    rw [show forgetPoint (φ.trans ψ) = (forgetPoint φ).trans (forgetPoint ψ) from
      Morphism.MarkedDiffeo.ext_apply fun _ => rfl]
    refine (h₂.trans (Eq.mpr ?_ (h₁.trans_right (forgetPoint ψ))))
    exact congrArg (fun θ => Morphism.Isotopic θ _) (Morphism.MarkedDiffeo.ext_apply fun _ => rfl)
  | @inv φ _ h =>
    have e := (h.trans_right (forgetPoint ⟨φ.1.symm, φ.2.symm⟩)).symm
    rw [show (forgetPoint φ).trans (forgetPoint ⟨φ.1.symm, φ.2.symm⟩) =
      ⟨Diffeomorph.refl (𝓡 2) (standardSphere 0).surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl (standardSphere 0)⟩ from
      Morphism.MarkedDiffeo.ext_apply fun p => Diffeomorph.symm_apply_apply φ.1 p] at e
    exact Eq.mpr (congrArg (Morphism.Isotopic _)
      (Morphism.MarkedDiffeo.ext_apply fun _ => rfl)) e
  | isotopic hiso _ h => exact h.trans (isotopic_forgetPoint hiso)

/-- **Every diffeomorphism of the sphere without marks is isotopic to the identity.** -/
theorem isotopic_id_standardSphere_zero
    (φ : Morphism.MarkedDiffeo (standardSphere 0) (standardSphere 0)) :
    Morphism.Isotopic φ
      ⟨Diffeomorph.refl (𝓡 2) (standardSphere 0).surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl (standardSphere 0)⟩ := by
  obtain ⟨ψ, hψ⟩ := exists_markedDiffeo_one φ
  exact hψ.trans (isotopic_forgetPoint_of_isWord (isWord ψ)).symm

end MarkedSurface

end BordismB
