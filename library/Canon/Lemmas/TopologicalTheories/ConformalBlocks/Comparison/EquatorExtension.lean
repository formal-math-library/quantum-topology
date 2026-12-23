/-
Families of the plane in stereographic charts centred on the equator, and shears of the plane.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarLetters
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable
import Canon.Lemmas.Tangle.ProductClass

/-!
# Extending maps of the plane to the sphere round any point of the equator

The rotations about the polar axis carry the chart centred opposite the first standard point to
every chart centred on the equator, so a family of diffeomorphisms of the plane extends over the
sphere by the identity near the antipode of any centre.  A shear moves the real parts on a
horizontal strip by an increasing map of the line and keeps all imaginary parts.

## Main definitions and results

* `BordismB.MarkedSurface.axisTurn a`: the rotation about the polar axis by the angle `a`.
* `BordismB.MarkedSurface.equatorChart_sub_pi`: the chart at the antipode is `z ↦ -1 / z`.
* `BordismB.MarkedSurface.exists_chartFamily`: extension over the sphere;
  `BordismB.MarkedSurface.exists_chartPlaneFamily`: restriction to the plane.
* `FarTopology.ConformalBlocks.PlanarMotion.exists_shear`: the shears.
* `FarTopology.ConformalBlocks.PlanarMotion.exists_shear_interpolation`: shears through given
  values.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The rotation of the sphere about the polar axis by the angle `a`. -/
def axisTurn (a : ℝ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier where
  toEquiv := Manifold.sphereEquiv (Surface.rotAxis a)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) (Surface.rotAxis a)).of_le le_top
  contMDiff_invFun :=
    (Manifold.contMDiff_sphereEquiv (n := 2) (Surface.rotAxis a).symm).of_le le_top

/-- The rotation preserves the orientation. -/
theorem preserves_axisTurn (a : ℝ) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (axisTurn a) :=
  (Manifold.preserves_sphereEquiv_iff 2 _).2 (Surface.det_rotAxis_pos _)

/-- The rotation moves the centres of the charts. -/
theorem axisTurn_equatorChart (a α : ℝ) (z : ℂ) :
    axisTurn a (equatorChart α z) = equatorChart (α + a) z :=
  Subtype.ext (rotAxis_chartVec a α z)

/-- The inverse rotation moves the centres back. -/
theorem axisTurn_symm_equatorChart (a α : ℝ) (z : ℂ) :
    (axisTurn a).symm (equatorChart α z) = equatorChart (α - a) z := by
  conv_lhs => rw [show α = α - a + a by ring, ← axisTurn_equatorChart]
  exact (axisTurn a).symm_apply_apply _

/-- The chart centred at the antipode reads `-1 / z`. -/
theorem equatorChart_sub_pi (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    equatorChart (α - Real.pi) z = equatorChart α (-z⁻¹) := by
  refine Subtype.ext ?_
  show chartVec (α - Real.pi) z = chartVec α (-z⁻¹)
  have hn : 0 < z.re ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at this
    nlinarith
  have hre : (-z⁻¹).re = -(z.re / (z.re ^ 2 + z.im ^ 2)) := by
    simp [Complex.inv_re, Complex.normSq_apply, sq]
  have him : (-z⁻¹).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
    simp [Complex.inv_im, Complex.normSq_apply, sq, neg_div]
  rw [chartVec_apply, chartVec_apply, hre, him, Real.cos_sub_pi, Real.sin_sub_pi]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The first standard point is the antipode of `π`. -/
theorem equatorChart_zero_zero :
    equatorChart 0 0 = standardPoint (0 + 1) 0 := by
  refine Subtype.ext ?_
  have := chartVec_tan 0 0 (by simp)
  simp only [zero_div, Real.tan_zero, Complex.ofReal_zero] at this
  show chartVec 0 0 = _
  rw [this, standardPoint_val]
  simp [standardAngle]

/-- The antipode of the centre is the point off the chart. -/
theorem eq_antipode_or_mem_range (α : ℝ) (p : (ClosedOrientedManifold.sphere 2).carrier) :
    p = equatorChart (α - Real.pi) 0 ∨ p ∈ range (equatorChart α) := by
  rcases eq_standardPoint_zero_or_mem_range 0 ((axisTurn (α - Real.pi)).symm p) with h | ⟨z, hz⟩
  · left
    rw [← (axisTurn (α - Real.pi)).apply_symm_apply p, h, ← equatorChart_zero_zero,
      axisTurn_equatorChart, zero_add]
  · refine .inr ⟨z, ?_⟩
    rw [← (axisTurn (α - Real.pi)).apply_symm_apply p, ← hz, axisTurn_equatorChart,
      add_sub_cancel]

/-- The antipode of the centre is off the chart. -/
theorem antipode_notMem_range (α : ℝ) : equatorChart (α - Real.pi) 0 ∉ range (equatorChart α) := by
  rintro ⟨z, hz⟩
  refine standardPoint_zero_notMem_range 0 ⟨z, ?_⟩
  have h := congrArg (axisTurn (α - Real.pi)).symm hz
  rw [axisTurn_symm_equatorChart, axisTurn_symm_equatorChart, sub_sub_cancel, sub_self,
    equatorChart_zero_zero] at h
  exact h

/-- Points near the antipode of the centre are at infinity in the chart. -/
theorem eventually_antipode {α : ℝ} {P : (ClosedOrientedManifold.sphere 2).carrier → Prop}
    (h0 : P (equatorChart (α - Real.pi) 0)) (R : ℝ) (h : ∀ z, R ≤ ‖z‖ → P (equatorChart α z)) :
    ∀ᶠ p in 𝓝 (equatorChart (α - Real.pi) 0), P p := by
  filter_upwards [((isCompact_closedBall (0 : ℂ) R).image
    (contMDiff_equatorChart α).continuous).isClosed.isOpen_compl.mem_nhds
      fun h' => antipode_notMem_range α (image_subset_range _ _ h')] with p hp
  rcases eq_antipode_or_mem_range α p with rfl | ⟨z, rfl⟩
  · exact h0
  · refine h z (le_of_lt ?_)
    by_contra hz
    exact hp ⟨z, by simpa [Metric.mem_closedBall] using not_lt.1 hz, rfl⟩

/-- **A family of diffeomorphisms of the plane from the identity extends over the sphere** in the
chart centred at any point of the equator, by the identity near the antipode. -/
theorem exists_chartFamily (α : ℝ) {F : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F) (h0 : ∀ z, F 0 z = z) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ q.1 q.2) ∧
        (∀ τ z, Φ τ (equatorChart α z) = equatorChart α (F τ z)) ∧
        (∀ τ, ∀ᶠ p in 𝓝 (equatorChart (α - Real.pi) 0), Φ τ p = p) ∧
        (∀ τ, (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (Φ τ)) ∧
        ∀ p, Φ 0 p = p := by
  obtain ⟨Φ, hΦ, hΦe, hΦ0, hΦr⟩ := exists_sphereFamily 0 hF
  set A := axisTurn (α - Real.pi) with hA
  refine ⟨fun τ => A.symm.trans ((Φ τ).trans A), ?_, fun τ z => ?_, fun τ => ?_, fun τ => ?_,
    fun p => ?_⟩
  · exact A.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (A.symm.contMDiff.comp contMDiff_snd)))
  · show A (Φ τ (A.symm (equatorChart α z))) = _
    rw [hA, axisTurn_symm_equatorChart, sub_sub_cancel, hΦe, axisTurn_equatorChart,
      add_sub_cancel]
  · have h : A.symm (equatorChart (α - Real.pi) 0) = standardPoint (0 + 1) 0 := by
      rw [hA, axisTurn_symm_equatorChart, sub_self, equatorChart_zero_zero]
    filter_upwards [(A.symm.continuous.tendsto' _ _ h).eventually (hΦ0 τ)] with p hp
    show A (Φ τ (A.symm p)) = p
    rw [hp, A.apply_symm_apply]
  · refine (Manifold.sphereOrientation 2).preserves_of_diffeomorph_family
      (fun τ => A.symm.trans ((Φ τ).trans A))
      (A.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (A.symm.contMDiff.comp contMDiff_snd))))
      (Diffeomorph.ext fun p => ?_) τ
    show A (Φ 0 (A.symm p)) = p
    rw [hΦr 0 h0]
    exact A.apply_symm_apply p
  · show A (Φ 0 (A.symm p)) = p
    rw [hΦr 0 h0]
    exact A.apply_symm_apply p

/-- **A family of the sphere fixing a neighbourhood of the antipode of a centre is one of the
plane** in the chart at that centre. -/
theorem exists_chartPlaneFamily (α : ℝ)
    (Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Ψ q.1 q.2)
    {V : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hV : V ∈ 𝓝 (equatorChart (α - Real.pi) 0)) (hfix : ∀ τ, ∀ p ∈ V, Ψ τ p = p) :
    ∃ F, IsPlaneFamily F ∧ ∀ τ z, Ψ τ (equatorChart α z) = equatorChart α (F τ z) := by
  set A := axisTurn (α - Real.pi) with hA
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (q.1, A q.2) :=
    contMDiff_fst.prodMk (A.contMDiff.comp contMDiff_snd)
  have hA0 : A (standardPoint (0 + 1) 0) = equatorChart (α - Real.pi) 0 := by
    rw [hA, ← equatorChart_zero_zero, axisTurn_equatorChart, zero_add]
  obtain ⟨F, hF, hFe⟩ := exists_planeFamily (m := 0) (fun τ => A.trans ((Ψ τ).trans A.symm))
    (A.symm.contMDiff.comp (hΨ.comp h1)) (V := A ⁻¹' V)
    (A.continuous.continuousAt.preimage_mem_nhds (hA0.symm ▸ hV))
    (fun τ p hp => (congrArg A.symm (hfix τ (A p) hp)).trans (A.symm_apply_apply p))
  refine ⟨F, hF, fun τ z => ?_⟩
  have h : A.symm (Ψ τ (A (equatorChart Real.pi z))) = equatorChart Real.pi (F τ z) := hFe τ z
  have h' := congrArg A h
  rwa [A.apply_symm_apply, hA, axisTurn_equatorChart, axisTurn_equatorChart, add_sub_cancel] at h'

end MarkedSurface

end BordismB

namespace FarTopology.ConformalBlocks.PlanarMotion

/-- **A shear of the plane**: an increasing map of the line which fixes the points outside an
interval, applied to the real parts of a strip, is the end of a motion which keeps all imaginary
parts. -/
theorem exists_shear {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ∀ t, 0 < deriv h t) {lo hi W W' : ℝ}
    (hlh : lo ≤ hi) (hfix : ∀ t ∉ Ioo lo hi, h t = t) (hW : W < W') :
    ∃ F : ℝ → ℂ → ℂ, IsPlaneFamily F ∧ (∀ z, F 0 z = z) ∧
      (∀ z : ℂ, |z.im| ≤ W → F 1 z = ⟨h z.re, z.im⟩) ∧
      ∀ τ (z : ℂ), z.re ∉ Ioo lo hi ∨ z.im ∉ Ioo (-W') W' → F τ z = z := by
  obtain ⟨Θ, ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, -, hfixC⟩, h1, -, hout⟩ :=
    FloerAnalysis.BP.exists_supportedFamily_coordinate Complex.equivRealProdCLM hh hh' hlh hfix
      (neg_lt_neg hW) hW (O := univ) (fun _ _ _ => mem_univ _)
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  refine ⟨Θ, ⟨hs, ⟨Θ', hs', fun τ z => (hinv τ z).1, fun τ z => (hinv τ z).2⟩, R + 1,
    fun τ z hz => hfixC τ z fun hzC => ?_⟩, h0, fun z hz => ?_, hout⟩
  · linarith [hR z hzC]
  · have h2 := h1 z (abs_le.1 hz)
    refine Complex.ext ?_ ?_
    · simpa using congrArg Prod.fst h2
    · simpa using congrArg Prod.snd h2

/-- **On the strip a shear keeps upward.** -/
theorem hasFDerivAt_shear_I {θ : ℂ → ℂ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {W : ℝ}
    (hθ : ∀ z : ℂ, |z.im| ≤ W → θ z = ⟨h z.re, z.im⟩) {z : ℂ} (hz : |z.im| < W) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt θ D z ∧ D Complex.I = Complex.I := by
  refine ⟨_, HasFDerivAt.congr_of_eventuallyEq (f := fun w : ℂ =>
    Complex.equivRealProdCLM.symm (h w.re, w.im)) (Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      ((((hh.differentiable (by simp)) z.re).hasFDerivAt.comp z
        Complex.reCLM.hasFDerivAt).prodMk Complex.imCLM.hasFDerivAt)) ?_, ?_⟩
  · filter_upwards [(isOpen_lt (Complex.continuous_im.abs) continuous_const).mem_nhds hz] with w hw
    rw [hθ w hw.le]
    exact Complex.ext (by simp) (by simp)
  · exact Complex.ext (by simp) (by simp)

/-- **Shears through given values**: increasing values can be moved to increasing values by the
real parts of a shear. -/
theorem exists_shear_interpolation {L : ℕ} {a b : Fin L → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) (W : ℝ) :
    ∃ (F : ℝ → ℂ → ℂ) (h : ℝ → ℝ), IsPlaneFamily F ∧ (∀ z, F 0 z = z) ∧ ContDiff ℝ ∞ h ∧
      (∀ t, 0 < deriv h t) ∧ (∀ z : ℂ, |z.im| ≤ W → F 1 z = ⟨h z.re, z.im⟩) ∧
      ∀ k, h (a k) = b k := by
  obtain ⟨c, hc⟩ := (Set.finite_range a |>.union (Set.finite_range b)).bddBelow
  obtain ⟨B, hB⟩ := (Set.finite_range a |>.union (Set.finite_range b)).bddAbove
  have hlist : ∀ {f : Fin L → ℝ}, StrictMono f → (∀ k, c ≤ f k) → (∀ k, f k ≤ B) →
      ((c - 1) :: (List.ofFn f ++ [max B c + 1])).Pairwise (· < ·) := fun {f} hf h1 h2 => by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun x hx => ?_, List.pairwise_ofFn.2 fun i j hij => hf hij, List.pairwise_singleton _ _,
      fun x hx y hy => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        linarith [h1 k]
      · rw [List.mem_singleton.1 hx]
        linarith [le_max_right B c]
    · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      rw [List.mem_singleton.1 hy]
      linarith [h2 k, le_max_left B c]
  obtain ⟨g, ⟨hg, hg', -⟩, hgc, hgm⟩ := TangleB.exists_isIncrDiffeo_map_eq
    (List.ofFn a ++ [max B c + 1]) (List.ofFn b ++ [max B c + 1]) (c - 1) (by simp)
    (hlist ha (fun k => hc (.inl ⟨k, rfl⟩)) fun k => hB (.inl ⟨k, rfl⟩))
    (hlist hb (fun k => hc (.inr ⟨k, rfl⟩)) fun k => hB (.inr ⟨k, rfl⟩))
  rw [List.map_append, List.map_ofFn] at hgm
  obtain ⟨hga, hgB⟩ := List.append_inj hgm (by simp)
  simp only [List.map_singleton, List.cons.injEq, and_true] at hgB
  obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue hg contDiff_id hg'
    (fun t => by simp) (lt_add_one (max B c + 1)) (by rw [hgB]; simp)
  have hfix : ∀ t ∉ Ioo (c - 1) (max B c + 1 + 1), h t = t := fun t ht => by
    rcases not_and_or.1 ht with h1 | h1
    · rw [not_lt] at h1
      rw [hl t (by linarith [le_max_right B c])]
      exact hgc t h1
    · rw [not_lt] at h1
      exact hr t h1
  obtain ⟨F, hF, hF0, hF1, -⟩ := exists_shear hh hh' (W := W)
    (by linarith [le_max_right B c]) hfix (lt_add_one W)
  refine ⟨F, h, hF, hF0, hh, hh', hF1, fun k => ?_⟩
  rw [hl _ (by linarith [hB (Or.inl ⟨k, rfl⟩ : a k ∈ range a ∪ range b), le_max_left B c])]
  simpa using congrFun (List.ofFn_injective hga) k

end FarTopology.ConformalBlocks.PlanarMotion

end
