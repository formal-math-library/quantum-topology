/-
The joined propagator read near a point off the seam and a seam point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FacePairCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SharpFace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReadingSharp

/-!
# A seam point second

Near a point off the seam and a seam point the joined propagator is read, by a chart at the first
point, the seam coordinates and the height of the second.  With the first point in the second piece
the propagator between the pieces continues the propagator of the second piece; with it in the
first piece the propagator is zero on one side and at the seam.

## Main results

* `QuantisationTheory.BVBFV.isHalfReading_joinedEta_snd`: the reading.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ} {s : G.S}
  {N N' : Set P.M}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The chart of the first point and the seam coordinates with a height as one coordinate with a
height. -/
def heightFaceMap (e : X ≃L[ℝ] SeamVector n × PointVector n) :
    PointVector n × (SeamVector n × ℝ) →L[ℝ] X × (Unit → ℝ) :=
  (faceHeightMap e).comp (pairSwap (PointVector n) (SeamVector n × ℝ))

/-- The two points of coordinates, the point near the seam second. -/
theorem swap_facePairMap_heightFaceMap (e : X ≃L[ℝ] SeamVector n × PointVector n) (σ : ℝ)
    (w : PointVector n) (a : SeamVector n) (r : ℝ) :
    (pairSwap (PointVector n) (PointVector n)).comp (facePairMap e σ)
      (heightFaceMap e (w, (a, r))) = (w, polarPoint (σ * r) a) := by
  simp [heightFaceMap]

/-- **The propagator continued across the seam**, at a fixed chart of the second piece. -/
theorem exists_faceSharp_snd_inr [FiniteDimensional ℝ X] {κ : Type*} (b : Basis κ ℝ X)
    (e : X ≃L[ℝ] SeamVector n × PointVector n) (hflux : HasUnitFlux G B gf₁ gf₂)
    (D : SeamPointData G gf₁ gf₂ B s N) {y' : P₂.M}
    (C : ChartData (G.fold ∘ Sum.inr) (range (seamPointSnd G)) y' N') (hNN' : Disjoint N N') :
    ∃ (g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
      (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ),
      IsSharp b (e ⁻¹' (D.near ×ˢ C.T)) (1 / 4) F ∧
      ((∀ q ∈ pairQuadrant, g q = (C.cut q.1 * D.cut q.2) •
          piecePairForm c₂.gaugeData.eta y' id (seamPointSnd G s) D.Φ₂ q) ∧
        ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, C.cut r.1 = 1 ∧ D.cut r.2 = 1) →
          extDeriv g q = piecePairForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            c₂.gaugeData.eta) y' id (seamPointSnd G s) D.Φ₂ q) ∧
      (∀ z, z.2 () < 0 → F z = linearPullback
        ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e (-1))) g z) ∧
      (∀ z, (e z.1).1 ∈ D.near → 0 ≤ (e z.1).2 0 → C.cut (e z.1).2 = 1 → 0 < z.2 () →
        |z.2 ()| < D.width → F z = linearPullback
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 1))
          (fibrePairing G.seamOrientation
            (seamPairForm c₂.gaugeData.eta (seamPointSnd G) y' id)
            (seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s)
              D.Φ₁)) z) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ C.T) → z.2 () = 0 →
        F z = linearPullback
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 0)) g z ∧
        strataDeriv F z = linearPullback
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 0)) (extDeriv g) z := by
  have hj₁ := contMDiff_seamPointFst G
  have hj₂ := contMDiff_seamPointSnd G
  have hT₁ := D.leg₁.isPolarLeg.isOpen_points
  have hT₂ := D.leg₂.isPolarLeg.isOpen_points
  have hΦ₂ := D.leg₂.contDiffOn.mono D.leg₂.subset
  have hκ₁ : tsupport D.cut ⊆ D.T₁ := D.tsupport_cut.trans inter_subset_left
  have hκ₂ : tsupport D.cut ⊆ D.T₂ := D.tsupport_cut.trans inter_subset_right
  obtain ⟨g, hg, hgv, hgd⟩ := exists_pairExtension (η := c₂.gaugeData.eta)
    gf₂.isPropagator.1 C.isOpen_T hT₂ contDiffOn_id hΦ₂ C.mem_target D.leg₂.mem_target
    C.contDiff_cut D.contDiff_cut C.tsupport_cut hκ₂
    fun w hw u hu hw0 hu0 he => disjoint_left.1 hNN' (D.fold_mem_snd hu hu0)
      (he.symm ▸ C.map_mem w (C.tsupport_cut hw) hw0)
  obtain ⟨θ, hθ, hθv⟩ := exists_seamFamily_cut (η := c₂.gaugeData.eta) gf₂.isPropagator.1 hj₂
    C.isOpen_T contDiffOn_id C.mem_target C.contDiff_cut C.tsupport_cut
    (χ := fun _ : G.S => (1 : ℝ)) contMDiff_const
    fun w hw hw0 a _ he => C.notMem w (C.tsupport_cut hw) hw0 ⟨a, he.symm⟩
  let π := legPointMap e
  let ι : X →L[ℝ] PointVector n × PointVector n :=
    ((pairSwap (PointVector n) (PointVector n)).comp π).comp
      (ContinuousLinearMap.inl ℝ X (Unit → ℝ))
  let σ : ℝ := (-1 : ℝ) ^ (n * n)
  let L₀ : X → X [⋀^Fin n]→L[ℝ] ℝ := fun x => σ • σ •
    (D.cut (seamInclusion (e x).1) • familyReading θ s ((e x).2, (e x).1)
      ).compContinuousLinearMap ((pairSwap (SeamVector n) (PointVector n)).comp
        (e : X →L[ℝ] SeamVector n × PointVector n))
  let U := e ⁻¹' (D.near ×ˢ C.T)
  have hU : IsOpen U := (D.isOpen_near.prod C.isOpen_T).preimage e.continuous
  have hL : ContDiff ℝ ∞ (linearPullback ι g) := contDiffOn_univ.1
    (contDiffOn_linearPullback ι (contDiffOn_univ.2 hg) (mapsTo_univ _ _))
  have hA : HasSideLimit b univ (1 / 4) (fun z => σ • linearPullback π (fun q => D.cut q.1 •
      fibrePairing G.seamOrientation
        (seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s) D.Φ₁)
        θ q) z) L₀ :=
    (D.leg₁.hasSideLimit_leg hj₁ e hθ D.contDiff_cut D.compact_cut hκ₁ (σ := σ)
      (fun a ha => by
        rw [mul_left_comm]
        exact (congrArg (_ * ·) (hflux.fst D.leg₁ a ha)).trans (mul_one _))
      (by norm_num)).const_smul isOpen_univ _
  obtain ⟨F, hF, hp, hm, h0⟩ := HasSideLimit.exists_isSharp_face hU (δ := 1 / 4) (by norm_num)
    ((hA.mono (subset_univ U)).change_limit hU (by norm_num)
      ((D.leg₁.contDiff_legLimit e hθ D.contDiff_cut hκ₁ σ).const_smul σ) hL)
    (hasSideLimit_linearPullback_smooth (b := b) hg
      ((pairSwap (PointVector n) (PointVector n)).comp π) (by norm_num)) hL
  refine ⟨g, F, hF, ⟨hgv, hgd⟩, fun z hz => ?_, fun z ha hw hk hz hz' => ?_,
    fun z hzU hz => ?_⟩
  · rw [hm z hz]
    exact ContinuousAlternatingMap.ext fun v => by simp [linearPullback, π, comp_def]
  · rw [hp z hz]
    have hss : σ * σ = 1 := by simp [σ, ← mul_pow]
    have hl : L₀ z.1 = linearPullback ι g z.1 := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      show σ * (σ * (D.cut (seamInclusion (e z.1).1) * familyReading θ s ((e z.1).2, (e z.1).1)
        fun i => ((e (v i)).2, (e (v i)).1))) =
          g ((e z.1).2, polarPoint (0 : ℝ) (e z.1).1) fun i =>
            ((e (v i)).2, polarPoint (0 : ℝ) (e (v i)).1)
      simp only [polarPoint_zero_eq]
      rw [familyReading_cut (hθv _ hw) rfl,
        familyReading_eq_piecePairForm _ hj₂ hT₂ hΦ₂ D.leg₂.mem_target D.leg₂.mem_seam
          (D.seamInclusion_mem ha).2 _,
        hgv _ ⟨hw, (seamInclusion_zero _).ge⟩, D.cut_seamInclusion ha, one_mul, mul_one,
        ← mul_assoc, hss, one_mul]
      rfl
    have hk' : D.cut (polarPoint (z.2 ()) (e z.1).1) = 1 := D.cut_eq_one _ (by simpa using ha)
      (by simpa using hz') (by simpa using hz.le)
    have hθ' : θ (e z.1).2 =
        seamPairForm c₂.gaugeData.eta (seamPointSnd G) y' id (e z.1).2 := by
      rw [hθv _ hw, hk]
      simp only [one_mul, one_smul]
    have hwT : (e z.1).2 ∈ C.T := C.tsupport_cut (subset_tsupport _ (by
      rw [mem_support, hk]; norm_num))
    have huT : polarPoint (z.2 ()) (e z.1).1 ∈ D.T₁ := hκ₁ (subset_tsupport _ (by
      rw [mem_support, hk']; norm_num))
    have hu0 : 0 < (polarPoint (z.2 ()) (e z.1).1 : PointVector n) 0 := by simpa using hz
    have hswap := fibrePairing_swap (oS := G.seamOrientation)
      (α := seamPairForm c₂.gaugeData.eta (seamPointSnd G) y' id)
      (θ := seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s)
        D.Φ₁)
      ((e z.1).2, polarPoint (z.2 ()) (e z.1).1)
      (continuousOn_familyReading_seamPairForm gf₂.isPropagator.1 hj₂
        (C.mem_target _ hwT hw) (C.notMem _ hwT hw))
      (continuousOn_familyReading_seamPairForm
        (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm gf₁.isPropagator.1) hj₁
        (D.leg₁.mem_target _ huT hu0.le)
        (D.leg₁.notMem_range (range_comp_subset_range _ _) _ huT hu0).2)
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hl' := congrArg (fun T : X [⋀^Fin n]→L[ℝ] ℝ => T fun x => (v x).1) hl
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, comp_def,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, facePairMap_apply, π,
      legPointMap_apply, one_mul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ι] at hl' ⊢
    rw [hl', hk', one_mul]
    rw [fibrePairing_congr (oS := G.seamOrientation)
      (α := seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s)
        D.Φ₁)
      (α' := seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s)
        D.Φ₁) (q := (polarPoint (z.2 ()) (e z.1).1, (e z.1).2)) rfl hθ']
    simp [hswap, σ, comp_def]
  · obtain ⟨he, hd⟩ := h0 z hzU hz
    refine ⟨he.trans ?_, hd.trans ?_⟩
    · exact ContinuousAlternatingMap.ext fun v => by
        simp [linearPullback, ι, π, comp_def, polarPoint_zero_eq]
    · refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [extDeriv_linearPullback ι (hg.differentiable (by simp) _)]
      simp [linearPullback, ι, π, comp_def, polarPoint_zero_eq]

/-- **The propagator of the first piece**, which vanishes at the seam. -/
theorem exists_faceSharp_snd_inl {κ : Type*} (b : Basis κ ℝ X)
    (e : X ≃L[ℝ] SeamVector n × PointVector n)
    (D : SeamPointData G gf₁ gf₂ B s N) {y' : P₁.M}
    (C : ChartData (G.fold ∘ Sum.inl) (range (seamPointFst G)) y' N') (hNN' : Disjoint N N') :
    ∃ (g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
      (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ),
      IsSharp b (e ⁻¹' (D.near ×ˢ C.T)) (1 / 4) F ∧
      (∀ q ∈ pairQuadrant, g q = (C.cut q.1 * D.cut q.2) •
          piecePairForm c₁.gaugeData.eta y' id (seamPointFst G s) D.Φ₁ q) ∧
      (∀ z, z.2 () < 0 → F z = 0) ∧
      (∀ z, (e z.1).1 ∈ D.near → 0 ≤ (e z.1).2 0 → C.cut (e z.1).2 = 1 → 0 < z.2 () →
        F z = linearPullback
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 1)) g z) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ C.T) → z.2 () = 0 → F z = 0 ∧ strataDeriv F z = 0 := by
  have hT₁ := D.leg₁.isPolarLeg.isOpen_points
  have hΦ₁ := D.leg₁.contDiffOn.mono D.leg₁.subset
  have hκ₁ : tsupport D.cut ⊆ D.T₁ := D.tsupport_cut.trans inter_subset_left
  obtain ⟨g, hg, hgv, -⟩ := exists_pairExtension (η := c₁.gaugeData.eta)
    gf₁.isPropagator.1 C.isOpen_T hT₁ contDiffOn_id hΦ₁ C.mem_target D.leg₁.mem_target
    C.contDiff_cut D.contDiff_cut C.tsupport_cut hκ₁
    fun w hw u hu hw0 hu0 he => disjoint_left.1 hNN' (D.fold_mem_fst hu hu0)
      (he.symm ▸ C.map_mem w (C.tsupport_cut hw) hw0)
  let π := (pairSwap (PointVector n) (PointVector n)).comp (legPointMap e)
  let ι : X →L[ℝ] PointVector n × PointVector n :=
    π.comp (ContinuousLinearMap.inl ℝ X (Unit → ℝ))
  let U := e ⁻¹' (D.near ×ˢ C.T)
  have hU : IsOpen U := (D.isOpen_near.prod C.isOpen_T).preimage e.continuous
  have hL : ContDiff ℝ ∞ (linearPullback ι g) := contDiffOn_univ.1
    (contDiffOn_linearPullback ι (contDiffOn_univ.2 hg) (mapsTo_univ _ _))
  obtain ⟨F, hF, hp, hm, h0⟩ := HasSideLimit.exists_isSharp_face hU (δ := 1 / 4) (by norm_num)
    ((hasSideLimit_linearPullback_smooth (b := b) hg π (by norm_num)).change_limit hU
      (by norm_num) hL contDiff_const)
    (hasSideLimit_zero (b := b) (p := n) (by norm_num)) contDiff_const
  refine ⟨g, F, hF, hgv, fun z hz => (hm z hz).trans (ContinuousAlternatingMap.ext fun v => rfl),
    fun z ha hw hk hz => ?_, fun z hzU hz => ?_⟩
  · rw [hp z hz]
    have hw' : (e z.1).2 ∈ tsupport C.cut := subset_tsupport _ (by
      rw [mem_support, hk]; norm_num)
    have hl : linearPullback ι g z.1 = 0 := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      show g ((e z.1).2, polarPoint (0 : ℝ) (e z.1).1)
        (fun i => ((e (v i)).2, polarPoint (0 : ℝ) (e (v i)).1)) = 0
      simp only [polarPoint_zero_eq]
      rw [hgv _ ⟨hw, (seamInclusion_zero _).ge⟩, D.cut_seamInclusion ha, hk, one_mul, one_smul]
      have hT := (D.seamInclusion_mem ha).1
      have hne : (extChartAt (𝓡∂ (n + 1)) y').symm (e z.1).2 ≠
          seamPointFst G ((extChartAt (𝓡 n) s).symm (e z.1).1) := fun he =>
        C.notMem _ (C.tsupport_cut hw') hw ⟨_, he.symm⟩
      refine Eq.trans ?_ (eta_apply_seamPointFst G c₁ hne
        (fun i => collarTangent y' id (e z.1).2 (e (v i)).2) fun i =>
          tangentCoordChange (𝓡 n) s ((extChartAt (𝓡 n) s).symm (e z.1).1)
            ((extChartAt (𝓡 n) s).symm (e z.1).1) (e (v i)).1)
      simp only [piecePairForm]
      rw [(D.leg₁.mem_seam _ hT).2]
      refine congrArg (c₁.gaugeData.eta _) (funext fun i => Prod.ext rfl ?_)
      exact collarTangent_seamInclusion_coordinates (contMDiff_seamPointFst G) hT₁ hΦ₁
        D.leg₁.mem_target D.leg₁.mem_seam hT _
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hl' := congrArg (fun T : X [⋀^Fin n]→L[ℝ] ℝ => T fun x => (v x).1) hl
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, comp_def,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, facePairMap_apply, π,
      legPointMap_apply, one_mul, ι] at hl' ⊢
    rw [hl']
    simp
  · obtain ⟨he, hd⟩ := h0 z hzU hz
    refine ⟨he.trans (ContinuousAlternatingMap.ext fun v => rfl), hd.trans ?_⟩
    exact ContinuousAlternatingMap.ext fun v => by
      simp [linearPullback, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- **A reading at a seam point second** from a form of sharp orders and its values. -/
theorem SeamPointData.isHalfReading_snd (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (D : SeamPointData G gf₁ gf₂ B s N)
    {Q : PolarisedManifold n} {f : Q.M → P.M} {R : Set Q.M} {y' : Q.M} (C : ChartData f R y' N')
    (hNN' : Disjoint N N') (hR : ∀ w, w ∉ R → f w ∉ range G.seam)
    (e : EuclideanSpace ℝ (Fin (n + (n + 1))) ≃L[ℝ] SeamVector n × PointVector n)
    {F : EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ) →
      (EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ}
    (hF : IsSharp (finBasis ℝ (EuclideanSpace ℝ (Fin (n + (n + 1)))))
      (e ⁻¹' (D.near ×ˢ C.T)) (1 / 4) F)
    (hread : ∀ z ∈ C.domain, ∀ x ∈ D.domain V p t, seamExtendedEta G c₁ c₂ p eta (z, x) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ))
        (fun y : P.M × P.M => heightFaceMap e (C.ψ y.1, (extChartAt (𝓡 n) s (p y.2), t y.2)))
        F (z, x))
    (hstrata : ∀ z ∈ C.domain, ∀ x ∈ D.domain V p t, t x = 0 →
      leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual (z, x) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ))
        (fun y : P.M × P.M => heightFaceMap e (C.ψ y.1, (extChartAt (𝓡 n) s (p y.2), t y.2)))
        (SeamRegularisation.strataDeriv F) (z, x)) :
    IsHalfReading ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id p)
      (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
      (f y', G.seam s) fun (_ : Unit) y => t y.2 := by
  let φ : P.M × P.M → EuclideanSpace ℝ (Fin (n + (n + 1))) :=
    fun y => e.symm (extChartAt (𝓡 n) s (p y.2), C.ψ y.1)
  have hc : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) ∞ (fun x => extChartAt (𝓡 n) s (p x))
      (D.domain V p t) :=
    contMDiffOn_extChartAt.comp (hC.contMDiffOn_retraction.mono fun x hx => hx.1.1)
      fun x hx => by simpa using hx.1.2.1
  have hΘ : (fun y => (φ y, fun _ : Unit => t y.2)) = fun y : P.M × P.M =>
      heightFaceMap e (C.ψ y.1, (extChartAt (𝓡 n) s (p y.2), t y.2)) := funext fun y => by
    simp [heightFaceMap, φ]
  refine hF.isHalfReading (φ := φ) (by norm_num)
    (C.isOpen_domain.prod (D.isOpen_domain hC).1) ⟨C.mem_domain, (D.isOpen_domain hC).2⟩
    D.width_pos (fun y hy _ => hy.2.2)
    (fun _ => (hC.contMDiff_height.comp contMDiff_snd).contMDiffOn) ?_
    (fun y hy => by simpa [φ] using ⟨hy.2.1.2.2, (C.domain_spec _ hy.1).2.2.2.2.1⟩)
    (fun y _ y' _ he => congrArg (fun q : P.M × G.S =>
      e.symm (extChartAt (𝓡 n) s q.2, C.ψ q.1)) he)
    (fun y hy => ?_) (fun y hy hy0 => ?_) (fun y hy hy0 => ?_)
  · exact (e.symm : SeamVector n × PointVector n →L[ℝ] EuclideanSpace ℝ (Fin (n + (n + 1)))
      ).contMDiff.comp_contMDiffOn ((hc.comp contMDiff_snd.contMDiffOn fun y hy => hy.2
        ).prodMk_space (C.contMDiffOn.comp contMDiff_fst.contMDiffOn fun y hy => hy.1))
  · rw [hΘ]
    exact hread y.1 hy.1 y.2 hy.2
  · have hy₂ : y.2 ∉ range G.seam := fun h => hy0 () ((hC.height_eq_zero_iff hy.2.1.1).2 h)
    obtain ⟨hzN, h0, -, -, hzT, hfz, -⟩ := C.domain_spec _ hy.1
    have hy₁ : y.1 ∉ range G.seam := hfz ▸ hR _ (C.notMem _ hzT h0)
    have hne : y.1 ≠ y.2 := fun he => by
      rcases lt_or_ge 0 (t y.2) with h | h
      · obtain ⟨x', -, hx, hk, hx', -⟩ := D.exists_fst hC hy.2 h
        refine disjoint_left.1 hNN' ?_ (he ▸ hzN)
        rw [← hx, ← hx']
        exact D.fold_mem_fst (subset_tsupport _ (by rw [mem_support, hk]; norm_num))
          (by simpa [sideCoordinates] using h.le)
      · obtain ⟨x', -, hx, hk, hx', -⟩ := D.exists_snd hC hy.2 (h.lt_of_ne (hy0 ()))
        refine disjoint_left.1 hNN' ?_ (he ▸ hzN)
        rw [← hx, ← hx']
        exact D.fold_mem_snd (subset_tsupport _ (by rw [mem_support, hk]; norm_num))
          (by simpa [sideCoordinates] using h)
    exact (Manifold.extDeriv_congr_of_eventuallyEq (eventually_of_mem
      (((isClosed_range_joinedSeam G).isOpen_compl.prod
        (isClosed_range_joinedSeam G).isOpen_compl).mem_nhds
        (show y ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ from ⟨hy₁, hy₂⟩))
      fun z hz => seamExtendedEta_off G c₁ c₂ p eta hz.1 hz.2)).trans
        (hJ.extDeriv_eta hy₁ hy₂ hne)
  · rw [hΘ]
    exact hstrata y.1 hy.1 y.2 hy.2 (by obtain ⟨i, hi⟩ := hy0; exact hi)

/-- **The reading at a point off the seam and a seam point.** -/
theorem isHalfReading_joinedEta_snd (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) {y : P.M} (hy : y ∉ range G.seam) (s : G.S) :
    IsHalfReading ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id p)
      (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
      (y, G.seam s) fun (_ : Unit) z => t z.2 := by
  obtain ⟨N, N', hN, hN', hsN, hyN, hNN'⟩ := t2_separation
    (fun he => hy ⟨s, he⟩ : G.seam s ≠ y)
  obtain ⟨D⟩ := exists_seamPointData (gf₁ := gf₁) (gf₂ := gf₂) hC hpos hneg s hN hsN
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, -, -⟩ := G.isCutAlong
  let e : EuclideanSpace ℝ (Fin (n + (n + 1))) ≃L[ℝ] SeamVector n × PointVector n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hfoot : ∀ {x : P.M}, x ∈ D.domain V p t → MDifferentiableAt (𝓡∂ (n + 1))
      𝓘(ℝ, SeamVector n × ℝ) (fun z => (extChartAt (𝓡 n) s (p z), t z)) x ∧ _ :=
    fun hx => mfderiv_footHeight hC hx.1.1 hx.1.2.1
  rcases exists_fold_eq_of_notMem_seam G hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩
  · obtain ⟨C⟩ := exists_chartData (f := G.fold ∘ Sum.inl) (hπ.comp ContMDiff.inl).continuous
      (isClosed_range_seamPointFst G) hy' (isLocalDiffeomorphAt_fold_inl G hy') hN' hyN
    obtain ⟨g, F, hF, hgv, hm, hp, h0⟩ := exists_faceSharp_snd_inl c₁ (finBasis ℝ _) e D C hNN'
    refine D.isHalfReading_snd c₁ c₂ hC hJ C hNN'
      (fun w hw => inl_notMem_preimage_seam G hw) e hF (fun z hz x hx => ?_)
      (fun z hz x hx h => ?_)
    all_goals
      obtain ⟨-, hw0, -, hk', hwT, hfz, -⟩ := C.domain_spec z hz
      have hz' := C.notMem _ hwT hw0
      have hinv := C.collarTangent_eq hz (bijective_foldTangentFst G _) (fun _ => rfl)
      have hzd := (C.contMDiffOn.contMDiffAt (C.isOpen_domain.mem_nhds hz)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      obtain ⟨w, hw⟩ : ∃ w, (extChartAt (𝓡∂ (n + 1)) y').symm (C.ψ z) = w := ⟨_, rfl⟩
      rw [hw] at hfz hinv hz'
      simp only [comp_apply] at hfz
      subst hfz
      have hU : (heightFaceMap e (C.ψ (G.fold (Sum.inl w)),
          (extChartAt (𝓡 n) s (p x), t x))).1 ∈ e ⁻¹' (D.near ×ˢ C.T) := by
        simpa [heightFaceMap] using ⟨hx.1.2.2, hwT⟩
    · rcases lt_trichotomy (t x) 0 with h | h | h
      · obtain ⟨x', hx', rfl, -⟩ := D.snd_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inl w), G.fold (Sum.inr x')))
          (inl_notMem_preimage_seam G hz') (inr_notMem_preimage_seam G hx')]
        exact (hJ.eta_opposite w x' hz' hx').trans
          (pullback_eq_zero_of_apply_eq_zero (hm _ (by simpa [heightFaceMap] using h))).symm
      · rw [seamExtendedEta_inl_seam G c₁ c₂ p eta hz' ((hC.height_eq_zero_iff hx.1.1).1 h)]
        exact (pullback_eq_zero_of_apply_eq_zero
          (h0 _ hU (by simpa [heightFaceMap] using h)).1).symm
      · obtain ⟨x', hx', rfl, hk, hu, hT⟩ := D.fst_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inl w), G.fold (Sum.inl x')))
          (inl_notMem_preimage_seam G hz') (inl_notMem_preimage_seam G hx')]
        refine (hJ.eta_inl_inl hz' hx').trans (pullback_clm_eq_piece c₁.gaugeData.eta
          (heightFaceMap e) ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 1))
          hzd (hfoot hx).1
          (hp _ (by simpa [heightFaceMap] using hx.1.2.2) (by simpa [heightFaceMap] using hw0)
            (by simpa [heightFaceMap] using hk') (by simpa [heightFaceMap] using h))
          (swap_facePairMap_heightFaceMap e _ _ _ _) (fun v v' =>
            (congrArg (fun q : SeamVector n × ℝ => ((pairSwap (PointVector n)
              (PointVector n)).comp (facePairMap e 1)) (heightFaceMap e
                (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inl w)) v, q)))
              ((hfoot hx).2 v')).trans (swap_facePairMap_heightFaceMap e 1 _ _ _))
          ?_ (by rw [id_eq]; exact hw) hu
          (foldTangentFst G w).inverse (foldTangentFst G x').inverse hinv hT).symm
        rw [hgv _ ⟨hw0, by simpa using h.le⟩, hk, hk', one_mul, one_smul]
    · rw [hval.leafKernel_inl_seam hJ hz' ((hC.height_eq_zero_iff hx.1.1).1 h)]
      exact (pullback_eq_zero_of_apply_eq_zero
        (h0 _ hU (by simpa [heightFaceMap] using h)).2).symm
  · obtain ⟨C⟩ := exists_chartData (f := G.fold ∘ Sum.inr) (hπ.comp ContMDiff.inr).continuous
      (isClosed_range_seamPointSnd G) hy' (isLocalDiffeomorphAt_fold_inr G hy') hN' hyN
    obtain ⟨g, F, hF, ⟨hgv, hgd⟩, hm, hp, h0⟩ :=
      exists_faceSharp_snd_inr c₁ c₂ (finBasis ℝ _) e hflux D C hNN'
    refine D.isHalfReading_snd c₁ c₂ hC hJ C hNN'
      (fun w hw => inr_notMem_preimage_seam G hw) e hF (fun z hz x hx => ?_)
      (fun z hz x hx h => ?_)
    all_goals
      obtain ⟨-, hw0, hev, hk', hwT, hfz, -⟩ := C.domain_spec z hz
      have hz' := C.notMem _ hwT hw0
      have hinv := C.collarTangent_eq hz (bijective_foldTangentSnd G _) (fun _ => rfl)
      have hzd := (C.contMDiffOn.contMDiffAt (C.isOpen_domain.mem_nhds hz)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      obtain ⟨w, hw⟩ : ∃ w, (extChartAt (𝓡∂ (n + 1)) y').symm (C.ψ z) = w := ⟨_, rfl⟩
      rw [hw] at hfz hinv hz'
      simp only [comp_apply] at hfz
      subst hfz
      have hd : ∀ σ : ℝ, ∀ v v' : PointVector n,
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e σ)) (heightFaceMap e
            (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inr w)) v,
            mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ)
              (fun y => (extChartAt (𝓡 n) s (p y), t y)) x v')) =
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inr w)) v,
          polarPoint (σ * mvfderiv (𝓡∂ (n + 1)) t x v')
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v')) :=
        fun σ v v' => (congrArg (fun q : SeamVector n × ℝ =>
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e σ)) (heightFaceMap e
            (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inr w)) v, q)))
          ((hfoot hx).2 v')).trans (swap_facePairMap_heightFaceMap e σ _ _ _)
      have hU : (heightFaceMap e (C.ψ (G.fold (Sum.inr w)),
          (extChartAt (𝓡 n) s (p x), t x))).1 ∈ e ⁻¹' (D.near ×ˢ C.T) := by
        simpa [heightFaceMap] using ⟨hx.1.2.2, hwT⟩
    · rcases lt_trichotomy (t x) 0 with h | h | h
      · obtain ⟨x', hx', rfl, hk, hu, hT⟩ := D.snd_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inr w), G.fold (Sum.inr x')))
          (inr_notMem_preimage_seam G hz') (inr_notMem_preimage_seam G hx')]
        refine (hJ.eta_inr_inr hz' hx').trans (pullback_clm_eq_piece c₂.gaugeData.eta
          (heightFaceMap e) ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e (-1)))
          hzd (hfoot hx).1 (hm _ (by simpa [heightFaceMap] using h))
          (swap_facePairMap_heightFaceMap e _ _ _ _) (hd (-1)) ?_ (by rw [id_eq]; exact hw) hu
          (foldTangentSnd G w).inverse (foldTangentSnd G x').inverse hinv hT).symm
        rw [hgv _ ⟨hw0, by simpa using h.le⟩, hk, hk', one_mul, one_smul]
      · obtain ⟨⟨hk, -, hu⟩, -, hT⟩ := D.seam_polarPoint hC hx
        rw [seamExtendedEta_inr_seam G c₁ c₂ p eta hz' ((hC.height_eq_zero_iff hx.1.1).1 h)]
        refine (pullback_clm_eq_piece c₂.gaugeData.eta (heightFaceMap e)
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 0))
          hzd (hfoot hx).1 ((h0 _ hU (by simpa [heightFaceMap] using h)).1)
          (swap_facePairMap_heightFaceMap e _ _ _ _) (hd 0) ?_ (by rw [id_eq]; exact hw) hu
          (foldTangentSnd G w).inverse ((seamTangentSnd G (p x)).comp (footTangent G p x))
          hinv hT).symm
        rw [hgv _ ⟨hw0, by simp⟩, hk, hk', one_mul, one_smul]
      · obtain ⟨x', hx', rfl, hk, hu, hT⟩ := D.fst_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inr w), G.fold (Sum.inl x')))
          (inr_notMem_preimage_seam G hz') (inl_notMem_preimage_seam G hx')]
        refine ContinuousAlternatingMap.ext fun v => Eq.symm ?_
        refine (pullback_clm_apply (heightFaceMap e)
          ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 1)) hzd (hfoot hx).1
          (hp _ (by simpa [heightFaceMap] using hx.1.2.2) (by simpa [heightFaceMap] using hw0)
            (by simpa [heightFaceMap] using hk') (by simpa [heightFaceMap] using h)
            (by simpa [heightFaceMap] using hx.2))
          (swap_facePairMap_heightFaceMap e _ _ _ _) (hd 1) v).trans ?_
        rw [fibrePairing_seamPairForm G c₁ c₂ _ (by rw [id_eq, hw]; exact hz')
          (by rw [hu]; exact hx'), hu, id_eq, hw]
        refine Eq.trans ?_ (DFunLike.congr_fun (hJ.eta_inr_inl hz' hx') v).symm
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
          ContinuousLinearMap.coe_prodMap', Prod.map]
        exact congrArg _ (funext fun i => Prod.ext (hinv (v i).1) (hT (v i).2))
    · obtain ⟨⟨hk, -, hu⟩, -, hT⟩ := D.seam_polarPoint hC hx
      rw [hval.leafKernel_inr_seam hJ hz' ((hC.height_eq_zero_iff hx.1.1).1 h)
        fun he => hz' (he ▸ mem_range_self _)]
      refine (pullback_clm_eq_piece _ (heightFaceMap e)
        ((pairSwap (PointVector n) (PointVector n)).comp (facePairMap e 0))
        hzd (hfoot hx).1 ((h0 _ hU (by simpa [heightFaceMap] using h)).2)
        (swap_facePairMap_heightFaceMap e _ _ _ _) (hd 0) ?_ (by rw [id_eq]; exact hw) hu
        (foldTangentSnd G w).inverse ((seamTangentSnd G (p x)).comp (footTangent G p x))
        hinv hT).symm
      exact hgd _ ⟨hw0, by simp⟩
        (eventually_pair_eq_one hev (D.eventually_domain hx (by norm_num)))

end QuantisationTheory.BVBFV

end
