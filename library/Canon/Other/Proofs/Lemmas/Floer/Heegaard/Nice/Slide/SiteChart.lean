import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Site
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# Charts from the site of a slide

Near each point of its domain the map of a site is inverse to a positive chart, in which
horizontal lines of the site are vertical and vertical ones horizontal.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.exists_positiveChart`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

/-- The plane turned a quarter, from the axes of a crossing chart to those of a site. -/
def quarterTurn : E2 ≃L[ℝ] ℝ × ℝ :=
  Nice.pairEquiv.trans
    (((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))))

@[simp] theorem quarterTurn_apply (v : E2) : quarterTurn v = (-v 1, v 0) := by
  simp [quarterTurn]

@[simp] theorem quarterTurn_symm_apply_zero (q : ℝ × ℝ) : quarterTurn.symm q 0 = q.2 := by
  conv_rhs => rw [← quarterTurn.apply_symm_apply q, quarterTurn_apply]

@[simp] theorem quarterTurn_symm_apply_one (q : ℝ × ℝ) : quarterTurn.symm q 1 = -q.1 := by
  conv_rhs => rw [← quarterTurn.apply_symm_apply q, quarterTurn_apply]
  simp

/-- The quarter turn preserves orientation. -/
theorem preservesOrientation_quarterTurn :
    PreservesOrientation (quarterTurn : E2 →L[ℝ] ℝ × ℝ).toLinearMap (euclideanOrientation 2)
      Nice.pairOrientation := by
  set J : E2 →L[ℝ] E2 :=
    (Nice.pairEquiv.symm : ℝ × ℝ →L[ℝ] E2).comp (quarterTurn : E2 →L[ℝ] ℝ × ℝ)
  have hJ : (quarterTurn : E2 →L[ℝ] ℝ × ℝ).toLinearMap =
      Nice.pairEquiv.toLinearEquiv.toLinearMap ∘ₗ J.toLinearMap :=
    LinearMap.ext fun v => (Nice.pairEquiv.apply_symm_apply _).symm
  rw [hJ]
  refine PreservesOrientation.comp ((preservesOrientation_self_iff_det_pos _ _).2 ?_)
    (preservesOrientation_push _ _)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, J]

namespace CurveSystem.SlideSite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o)

/-- A positive chart at a point of the site, inverse to its map after a quarter turn. -/
theorem exists_positiveChart {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width) :
    ∃ c : OpenPartialHomeomorph S E2, IsPositiveChart o c ∧ site.map q ∈ c.source ∧
      c (site.map q) = 0 ∧ ∀ z ∈ c.source,
        q + quarterTurn (c z) ∈ bridgeDomain site.width ∧ site.map (q + quarterTurn (c z)) = z := by
  set g : E2 → ℝ × ℝ := fun v => q + quarterTurn v with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add quarterTurn.contDiff
  have hg0 : g 0 = q := by simp [hg]
  have hgd : ∀ v, HasFDerivAt g (quarterTurn : E2 →L[ℝ] ℝ × ℝ) v := fun v =>
    (quarterTurn.hasFDerivAt).const_add q
  set W := g ⁻¹' bridgeDomain site.width with hWdef
  have hW : IsOpen W := (isOpen_bridgeDomain _).preimage hgs.continuous
  set f : E2 → S := site.map ∘ g
  have hfs : ∀ v ∈ W, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f v := fun v hv =>
    (site.contMDiffAt _ hv).comp v hgs.contMDiff.contMDiffAt
  have hpos : ∀ v ∈ W, PreservesOrientationAt (standardOrientation 2) o f v := fun v hv => by
    refine PreservesOrientationAt.comp (site.preservesOrientationAt _ hv) ?_
      ((site.contMDiffAt _ hv).mdifferentiableAt (by simp))
      (hgs.contMDiff.mdifferentiableAt (by simp))
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, (hgd v).fderiv]
    exact preservesOrientation_quarterTurn
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 := by
    refine isLocalDiffeomorphAt_of_injOn (hW.inter (isOpen_lt
      (((EuclideanSpace.proj (1 : Fin 2)).continuous).abs) (continuous_const (y := (1 / 2 : ℝ)))))
      (fun v hv => (hfs v hv.1).contMDiffWithinAt) (fun v hv w hw he => ?_)
      (fun v hv => (hpos v hv.1).bijective) ⟨by rw [hWdef, mem_preimage, hg0]; exact hq, by simp⟩
    have hmem : ∀ u ∈ W ∩ {u : E2 | |u 1| < 1 / 2},
        g u ∈ bridgeDomain site.width ∩ {p | |p.1 - q.1| < 1 / 2} := fun u hu =>
      ⟨hu.1, by simpa [hg] using hu.2⟩
    have h := site.injOn_window q.1 (hmem v hv) (hmem w hw) he
    exact quarterTurn.injective (add_left_cancel h)
  set Φ := hloc.localInverse
  set c : OpenPartialHomeomorph S E2 :=
    Φ.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet W hW)
  have hq' : site.map q ∈ Φ.source := by
    have := hloc.localInverse_mem_source
    simpa [f, hg0] using this
  have hc0 : Φ (site.map q) = 0 := by
    have := hloc.localInverse_left_inv hloc.localInverse_mem_target
    simpa [f, hg0] using this
  have hsrc : ∀ z ∈ c.source, z ∈ Φ.source ∧ c z = Φ z ∧ c z ∈ W ∧ f (c z) = z := fun z hz =>
    ⟨hz.1, rfl, hz.2, hloc.localInverse_right_inv hz.1⟩
  refine ⟨c, ⟨c.mem_maximalAtlas_of_contMDiffOn
      (hloc.localInverse_contMDiffOn.mono fun z hz => hz.1)
      ((Φ.contMDiffOn_invFun).mono fun v hv => ?_), fun z hz => ?_⟩,
    ⟨hq', show Φ (site.map q) ∈ W by rw [hc0, hWdef, mem_preimage, hg0]; exact hq⟩, hc0,
    fun z hz => ⟨(hsrc z hz).2.2.1, (hsrc z hz).2.2.2⟩⟩
  · exact hv.2
  · obtain ⟨hzΦ, -, hzW, hfz⟩ := hsrc z hz
    have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c z :=
      ((hloc.localInverse_contMDiffOn.mono fun z hz => hz.1).contMDiffAt
        (c.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    refine PreservesOrientationAt.of_comp_left (hpos _ hzW) ?_
      ((hfs _ hzW).mdifferentiableAt (by simp)) hcd
    refine (preservesOrientationAt_id z).congr ?_
    filter_upwards [c.open_source.mem_nhds hz] with y hy
    exact (hsrc y hy).2.2.2

end CurveSystem.SlideSite

end Canon.Floer.Heegaard

end
