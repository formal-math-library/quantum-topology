/-
Motions of the plane as diffeomorphisms of the standard marked sphere.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EquatorChart
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarHomotopy
import Canon.Lemmas.Port.Skein.Homotopy.SupportedIsotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Bordism.MarkedDiffeo

/-!
# From the plane to the standard marked sphere

The stereographic chart centred opposite the first standard point puts the other standard points
on the real axis, north being upward.  A motion of the plane which ends by permuting them and
keeping upward gives a diffeomorphism of the standard marked sphere, and motions with homotopic
tracks and equal final angles give isotopic ones.

## Main definitions and results

* `BordismB.MarkedSurface.markPoint m k`: the place of the standard point after `k` in the plane.
* `BordismB.MarkedSurface.Extends φ f`: `φ` is `f` in the chart and fixes the first point.
* `BordismB.MarkedSurface.exists_extends`: a motion gives a diffeomorphism.
* `BordismB.MarkedSurface.isotopic_of_homotopic`: homotopic motions give isotopic ones.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The chart is an open embedding of the plane. -/
theorem isOpenEmbedding_equatorChart (α : ℝ) : Topology.IsOpenEmbedding (equatorChart α) := by
  refine .of_continuous_injective_isOpenMap (contMDiff_equatorChart α).continuous
    (injective_equatorChart α) fun U hU => ?_
  have h : equatorChart α '' U = {p | ⟪Surface.equatorPoint α, p.1⟫ ≠ -1} ∩
      (fun p => equatorCoord α p.1) ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨inner_chartVec_ne α z, show equatorCoord α (chartVec α z) ∈ U by
        rwa [equatorCoord_chartVec]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, Subtype.ext (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 p.2) h1)⟩
  rw [h]
  have ho : IsOpen {p : (ClosedOrientedManifold.sphere 2).carrier |
      ⟪Surface.equatorPoint α, p.1⟫ ≠ -1} :=
    isOpen_ne_fun (continuous_const.inner continuous_subtype_val) continuous_const
  refine ContinuousOn.isOpen_inter_preimage (fun p hp => ?_) ho hU
  exact ((contDiffAt_equatorCoord hp).continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt

/-- The derivative of the chart is bijective. -/
theorem bijective_mfderiv_equatorChart (α : ℝ) (z : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart α) z) := by
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart α) z
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun p : (ClosedOrientedManifold.sphere 2).carrier =>
      equatorCoord α p.1) (equatorChart α z) :=
    ((contDiffAt_equatorCoord (inner_chartVec_ne α z)).contMDiffAt.mdifferentiableAt
      (by simp)).comp (g := equatorCoord α) (equatorChart α z)
        ((contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp))
  have hi : Function.Injective A := fun v w h => by
    have e : ∀ u : ℂ, mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun p : (ClosedOrientedManifold.sphere 2).carrier =>
        equatorCoord α p.1) (equatorChart α z) (A u) = u := fun u => by
      refine (mfderiv_comp_apply z hc ((contMDiff_equatorChart α).mdifferentiableAt (by simp))
        u).symm.trans ?_
      rw [show ((fun p : (ClosedOrientedManifold.sphere 2).carrier => equatorCoord α p.1) ∘
        equatorChart α) = id from funext fun y => equatorCoord_chartVec α y, mfderiv_id]
      rfl
    rw [← e v, ← e w, h]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hi⟩

/-- The place in the plane of the standard point after the `k`-th, in the chart centred opposite
the first one. -/
def markPoint (m : ℕ) (k : Fin m) : ℂ :=
  (Real.tan ((standardAngle (m + 1) k.succ - Real.pi) / 2) : ℝ)

/-- The chart puts that place on the standard point. -/
theorem equatorChart_markPoint {m : ℕ} (k : Fin m) :
    equatorChart Real.pi (markPoint m k) = standardPoint (m + 1) k.succ := by
  refine Subtype.ext ?_
  have h1 : 0 < standardAngle (m + 1) k.succ := by
    rw [standardAngle]
    exact div_pos (mul_pos Real.two_pi_pos (by simp; positivity)) (by positivity)
  have h2 : standardAngle (m + 1) k.succ < 2 * Real.pi := by
    rw [standardAngle, div_lt_iff₀ (by positivity)]
    have : ((k.succ : Fin (m + 1)) : ℕ) < m + 1 := Fin.is_lt _
    have : (((k.succ : Fin (m + 1)) : ℕ) : ℝ) < (m + 1 : ℕ) := by exact_mod_cast this
    nlinarith [Real.pi_pos]
  show chartVec Real.pi _ = _
  rw [markPoint, chartVec_tan _ _ (Real.cos_pos_of_mem_Ioo
    ⟨by linarith, by linarith⟩).ne', standardPoint_val, add_sub_cancel]

/-- The first standard point is the one point off the chart. -/
theorem eq_standardPoint_zero_or_mem_range (m : ℕ)
    (p : (ClosedOrientedManifold.sphere 2).carrier) :
    p = standardPoint (m + 1) 0 ∨ p ∈ range (equatorChart Real.pi) := by
  by_cases h : ⟪Surface.equatorPoint Real.pi, p.1⟫ = -1
  · refine .inl (Subtype.ext ?_)
    have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    have h0 : (standardPoint (m + 1) 0).1 = -Surface.equatorPoint Real.pi := by
      rw [standardPoint_val]
      ext i
      fin_cases i <;> simp [Surface.equatorPoint, standardAngle]
    rw [h0]
    have h' : ⟪-Surface.equatorPoint Real.pi, p.1⟫ = 1 := by rw [inner_neg_left, h, neg_neg]
    exact ((inner_eq_one_iff_of_norm_eq_one (by rw [norm_neg, Surface.norm_equatorPoint]) hn).1
      h').symm
  · exact .inr ⟨_, Subtype.ext (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 p.2) h)⟩

/-- The first standard point is off the chart. -/
theorem standardPoint_zero_notMem_range (m : ℕ) :
    standardPoint (m + 1) 0 ∉ range (equatorChart Real.pi) := by
  rintro ⟨z, hz⟩
  refine inner_chartVec_ne Real.pi z ?_
  rw [show chartVec Real.pi z = (standardPoint (m + 1) 0).1 from congrArg Subtype.val hz,
    standardPoint_val, Surface.inner_equatorPoint]
  simp [standardAngle]

/-- **A family of diffeomorphisms of the plane extends over the sphere**, by the identity near
the first standard point. -/
theorem exists_sphereFamily (m : ℕ) {F : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ q.1 q.2) ∧
        (∀ τ z, Φ τ (equatorChart Real.pi z) = equatorChart Real.pi (F τ z)) ∧
        (∀ τ, ∀ᶠ p in 𝓝 (standardPoint (m + 1) 0), Φ τ p = p) ∧
        ∀ τ, (∀ z, F τ z = z) → Φ τ = Diffeomorph.refl (𝓡 2) _ ∞ := by
  obtain ⟨H, hH, hl, hr⟩ := hF.exists_symm
  obtain ⟨R, hR⟩ := hF.exists_radius
  obtain ⟨S, hS⟩ := hH.exists_radius
  set e := equatorChart Real.pi with he
  have hemb := isOpenEmbedding_equatorChart Real.pi
  have hFC : ∀ τ z, z ∉ Metric.closedBall (0 : ℂ) R → F τ z = z := fun τ z hz =>
    hR τ z (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hHC : ∀ τ z, z ∉ Metric.closedBall (0 : ℂ) S → H τ z = z := fun τ z hz =>
    hS τ z (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hsF := Port.contMDiff_extendById (contMDiff_equatorChart Real.pi) hemb
    (bijective_mfderiv_equatorChart Real.pi) hF.contDiff (isCompact_closedBall 0 R) hFC
  have hsH := Port.contMDiff_extendById (contMDiff_equatorChart Real.pi) hemb
    (bijective_mfderiv_equatorChart Real.pi) hH.contDiff (isCompact_closedBall 0 S) hHC
  have hinv : ∀ (f g : ℂ → ℂ), (∀ z, g (f z) = z) →
      ∀ p, Port.extendById e g (Port.extendById e f p) = p := fun f g hfg p => by
    rcases eq_standardPoint_zero_or_mem_range m p with rfl | ⟨z, rfl⟩
    · have h : ∀ k : ℂ → ℂ, Port.extendById e k (standardPoint (m + 1) 0) = _ := fun k =>
        Function.extend_apply' _ _ _ (standardPoint_zero_notMem_range m)
      rw [h, id_eq, h, id_eq]
    · rw [Port.extendById_apply hemb.injective, Port.extendById_apply hemb.injective, hfg]
  refine ⟨fun τ =>
    { toFun := Port.extendById e (F τ)
      invFun := Port.extendById e (H τ)
      left_inv := hinv _ _ (hl τ)
      right_inv := hinv _ _ (hr τ)
      contMDiff_toFun := hsF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsH.comp (contMDiff_const.prodMk contMDiff_id) }, hsF,
    fun τ z => Port.extendById_apply hemb.injective _ z, fun τ => ?_, fun τ h => ?_⟩
  · filter_upwards [((isCompact_closedBall (0 : ℂ) R).image hemb.continuous).isClosed.isOpen_compl
      |>.mem_nhds (fun h => standardPoint_zero_notMem_range m (image_subset_range _ _ h))] with p hp
    exact Port.extendById_of_notMem hemb hFC hp
  · refine Diffeomorph.ext fun p => ?_
    show Port.extendById e (F τ) p = p
    exact (congrArg (fun f => Port.extendById e f p) (funext h)).trans (by
      rcases eq_standardPoint_zero_or_mem_range m p with rfl | ⟨z, rfl⟩
      · exact Function.extend_apply' _ _ _ (standardPoint_zero_notMem_range m)
      · exact Port.extendById_apply hemb.injective _ z)

variable {m : ℕ}

/-- The diffeomorphism of the standard marked sphere is `f` in the chart and fixes the first
point. -/
def Extends (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (f : ℂ → ℂ) : Prop :=
  φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0 ∧
    ∀ z, φ.1 (equatorChart Real.pi z) = equatorChart Real.pi (f z)

/-- The map in the chart determines the diffeomorphism. -/
theorem Extends.unique
    {φ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    {f : ℂ → ℂ} (hφ : Extends φ f) (hψ : Extends ψ f) : φ = ψ :=
  Morphism.MarkedDiffeo.ext_apply fun p => by
    rcases eq_standardPoint_zero_or_mem_range m p with rfl | ⟨z, rfl⟩
    · exact hφ.1.trans hψ.1.symm
    · exact (hφ.2 z).trans (hψ.2 z).symm

/-- A stage of a sphere family whose map in the plane carries the marks and upward is one of the
standard marked sphere. -/
theorem isMarkedDiffeo_of_carries (σ : _root_.Equiv.Perm (Fin m))
    {θ : Fin m → ℝ} (hθ : ∀ k, Complex.exp ((θ k : ℂ) * Complex.I) = 1)
    {f : ℂ → ℂ} (hf : Carries (markPoint m) (fun k => markPoint m (σ k)) θ f)
    (hfd : ∀ k, DifferentiableAt ℝ f (markPoint m k))
    (Φ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) Φ)
    (hΦ : ∀ z, Φ (equatorChart Real.pi z) = equatorChart Real.pi (f z))
    (h0 : ∀ᶠ p in 𝓝 (standardPoint (m + 1) 0), Φ p = p) :
    Morphism.IsMarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) Φ := by
  refine isMarkedDiffeo_of_charts Φ ho (_root_.Equiv.Perm.decomposeFin.symm (0, σ)) fun j => ?_
  induction j using Fin.cases with
  | zero =>
    have hx : equatorChart 0 ((0 : ℝ) : ℂ) = standardPoint (m + 1) 0 := Subtype.ext <| by
      show chartVec 0 _ = _
      have := chartVec_tan 0 0 (by simp)
      simp only [zero_div, Real.tan_zero] at this
      rw [this, standardPoint_val]
      simp [standardAngle]
    refine ⟨0, 0, 0, 0, 1, id, ContinuousLinearMap.id ℝ ℂ, one_pos, by simp, hx, ?_, rfl,
      hasFDerivAt_id _, ?_⟩
    · rw [_root_.Equiv.Perm.decomposeFin_symm_apply_zero, hx]
    · exact ((contMDiff_equatorChart 0).continuous.tendsto' _ _ hx).eventually h0
  | succ k =>
    obtain ⟨hk, c, hc, hcd⟩ := hf k
    rw [hθ, one_mul] at hcd
    refine ⟨Real.pi, Real.pi, Real.tan ((standardAngle (m + 1) k.succ - Real.pi) / 2),
      Real.tan ((standardAngle (m + 1) (σ k).succ - Real.pi) / 2), c, f, _, hc, hcd,
      equatorChart_markPoint k, ?_, hk, (hfd k).hasFDerivAt, .of_forall hΦ⟩
    rw [_root_.Equiv.Perm.decomposeFin_symm_apply_succ, _root_.Equiv.swap_self,
      _root_.Equiv.refl_apply]
    exact equatorChart_markPoint (σ k)

/-- **A motion which ends by permuting the marks and keeping upward gives a diffeomorphism of the
standard marked sphere.** -/
theorem exists_extends {F : ℝ → ℂ → ℂ} {a : Fin m → ℝ → ℝ} (hF : IsMotion (markPoint m) F a)
    (σ : _root_.Equiv.Perm (Fin m)) (hσ : ∀ k, F 1 (markPoint m k) = markPoint m (σ k))
    (hθ : ∀ k, Complex.exp ((a k 1 : ℂ) * Complex.I) = 1) :
    ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Extends φ (F 1) := by
  obtain ⟨Φ, hΦ, hΦe, hΦ0, hΦr⟩ := exists_sphereFamily m hF.toIsPlaneFamily
  refine ⟨⟨Φ 1, isMarkedDiffeo_of_carries σ hθ (fun k => ⟨hσ k, (hF.carries 1 k).2⟩)
    (fun k => hF.differentiable 1 _) (Φ 1)
    ((Manifold.sphereOrientation 2).preserves_of_diffeomorph_family Φ hΦ (hΦr 0 hF.apply_zero) 1)
    (hΦe 1) (hΦ0 1)⟩, (hΦ0 1).self_of_nhds, hΦe 1⟩

/-- Joined maps give isotopic diffeomorphisms. -/
theorem exists_isotopic_of_joined (σ : _root_.Equiv.Perm (Fin m)) {q : Fin m → ℂ}
    (hq : ∀ k, q k = markPoint m (σ k)) {θ : Fin m → ℝ}
    (hθ : ∀ k, Complex.exp ((θ k : ℂ) * Complex.I) = 1) {f g : ℂ → ℂ}
    (h : Joined (markPoint m) q θ f g)
    {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ f) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Extends ψ g ∧ Morphism.Isotopic φ ψ := by
  obtain ⟨E, hE, hEc, hE0, hE1⟩ := h
  obtain ⟨Φ, hΦ, hΦe, hΦ0, -⟩ := exists_sphereFamily m hE
  have h0 : Φ 0 = φ.1 := Diffeomorph.ext fun p => by
    rcases eq_standardPoint_zero_or_mem_range m p with rfl | ⟨z, rfl⟩
    · exact (hΦ0 0).self_of_nhds.trans hφ.1.symm
    · rw [hΦe, hE0]
      exact (hφ.2 z).symm
  have ho : ∀ τ, (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (Φ τ) :=
    fun τ => by
      have h1 := (Manifold.sphereOrientation 2).preserves_of_diffeomorph_family
        (fun u => (Φ 0).symm.trans (Φ u))
        (hΦ.comp (contMDiff_fst.prodMk ((Φ 0).symm.contMDiff.comp contMDiff_snd)))
        (Diffeomorph.ext fun p => (Φ 0).apply_symm_apply p) τ
      have h2 : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (Φ 0) :=
        h0 ▸ φ.2.1
      have h3 := h2.diffeomorph_trans h1
      exact (show (Φ 0).trans ((Φ 0).symm.trans (Φ τ)) = Φ τ from
        Diffeomorph.ext fun p => congrArg (Φ τ) ((Φ 0).symm_apply_apply p)) ▸ h3
  let G : ℝ → Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) := fun τ =>
    ⟨Φ τ, isMarkedDiffeo_of_carries σ hθ (fun k => ⟨((hEc τ k).1).trans (hq k), (hEc τ k).2⟩)
      (fun k => hE.differentiable τ _) (Φ τ) (ho τ) (hΦe τ) (hΦ0 τ)⟩
  exact ⟨G 1, ⟨(hΦ0 1).self_of_nhds, fun z => (hΦe 1 z).trans (by rw [hE1])⟩, G, hΦ,
    Subtype.ext h0, rfl⟩

/-- **Motions with homotopic tracks and equal final angles give isotopic diffeomorphisms.** -/
theorem isotopic_of_homotopic {F F' : ℝ → ℂ → ℂ} {a a' : Fin m → ℝ → ℝ}
    (hF : IsMotion (markPoint m) F a) (hF' : IsMotion (markPoint m) F' a')
    (σ : _root_.Equiv.Perm (Fin m)) (hσ : ∀ k, F 1 (markPoint m k) = markPoint m (σ k))
    (hθ : ∀ k, Complex.exp ((a k 1 : ℂ) * Complex.I) = 1)
    (hσ' : ∀ k, F' 1 (markPoint m k) = markPoint m (σ k)) (hangle : ∀ k, a' k 1 = a k 1)
    (H : Fin m → ℝ × ℝ → ℂ) (hH : ∀ k, Continuous (H k))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.Injective fun k => H k p)
    (h₀ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, H k (0, t) = F t (markPoint m k))
    (h₁ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, H k (1, t) = F' t (markPoint m k))
    (hx : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H k (s, 0) = markPoint m k)
    (hq : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H k (s, 1) = markPoint m (σ k))
    {φ φ' : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    (hφ : Extends φ (F 1)) (hφ' : Extends φ' (F' 1)) : Morphism.Isotopic φ φ' := by
  obtain ⟨g, g', h1, h2, h3⟩ := exists_joined_of_homotopic hF hF'
    (fun k => (hσ' k).trans (hσ k).symm) hangle H hH hinj h₀ h₁ hx
    (fun k s hs => (hq k s hs).trans (hσ k).symm)
  obtain ⟨ψ, hψ, i1⟩ := exists_isotopic_of_joined σ hσ hθ h1 hφ
  obtain ⟨ψ', hψ', i2⟩ := exists_isotopic_of_joined σ hσ hθ h2 hψ
  obtain ⟨ψ'', hψ'', i3⟩ := exists_isotopic_of_joined σ hσ hθ h3 hφ'
  rw [← hψ'.unique hψ''] at i3
  exact i1.trans (i2.trans i3.symm)

end MarkedSurface

end BordismB
