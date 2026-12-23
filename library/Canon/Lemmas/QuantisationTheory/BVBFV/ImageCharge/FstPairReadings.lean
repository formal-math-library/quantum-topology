/-
The joined propagator read near a seam point and a point off the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FacePairCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SharpFace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReadingSharp

/-!
# A seam point first

Near a seam point and a point off the seam the joined propagator is read, by the seam coordinates,
a chart at the second point and the height of the first.  With the second point in the first piece
the propagator between the pieces continues the propagator of the first piece; with it in the
second piece the propagator is zero on one side and at the seam.

## Main results

* `QuantisationTheory.BVBFV.isHalfReading_joinedEta_fst`: the reading.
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

/-- **The propagator continued across the seam**, at a fixed chart of the first piece. -/
theorem exists_faceSharp_fst_inl [FiniteDimensional ℝ X] {κ : Type*} (b : Basis κ ℝ X)
    (e : X ≃L[ℝ] SeamVector n × PointVector n) (hflux : HasUnitFlux G B gf₁ gf₂)
    (D : SeamPointData G gf₁ gf₂ B s N) {y' : P₁.M}
    (C : ChartData (G.fold ∘ Sum.inl) (range (seamPointFst G)) y' N') (hNN' : Disjoint N N') :
    ∃ (g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
      (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ),
      IsSharp b (e ⁻¹' (D.near ×ˢ C.T)) (1 / 4) F ∧
      ((∀ q ∈ pairQuadrant, g q = (D.cut q.1 * C.cut q.2) •
          piecePairForm c₁.gaugeData.eta (seamPointFst G s) D.Φ₁ y' id q) ∧
        ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, D.cut r.1 = 1 ∧ C.cut r.2 = 1) →
          extDeriv g q = piecePairForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            c₁.gaugeData.eta) (seamPointFst G s) D.Φ₁ y' id q) ∧
      (∀ z, 0 < z.2 () → F z = linearPullback (facePairMap e 1) g z) ∧
      (∀ z, (e z.1).1 ∈ D.near → 0 ≤ (e z.1).2 0 → C.cut (e z.1).2 = 1 → z.2 () < 0 →
        |z.2 ()| < D.width → F z = linearPullback (facePairMap e (-1))
          (fibrePairing G.seamOrientation
            (seamPairForm c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s) D.Φ₂)
            (seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) y' id)) z) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ C.T) → z.2 () = 0 →
        F z = linearPullback (facePairMap e 0) g z ∧
        strataDeriv F z = linearPullback (facePairMap e 0) (extDeriv g) z := by
  have hj₁ := contMDiff_seamPointFst G
  have hj₂ := contMDiff_seamPointSnd G
  have hT₁ := D.leg₁.isPolarLeg.isOpen_points
  have hΦ₁ := D.leg₁.contDiffOn.mono D.leg₁.subset
  have hκ₁ : tsupport D.cut ⊆ D.T₁ := D.tsupport_cut.trans inter_subset_left
  have hκ₂ : tsupport D.cut ⊆ D.T₂ := D.tsupport_cut.trans inter_subset_right
  obtain ⟨g, hg, hgv, hgd⟩ := exists_pairExtension (η := c₁.gaugeData.eta)
    gf₁.isPropagator.1 hT₁ C.isOpen_T hΦ₁ contDiffOn_id D.leg₁.mem_target C.mem_target
    D.contDiff_cut C.contDiff_cut hκ₁ C.tsupport_cut
    fun u hu w hw hu0 hw0 he => disjoint_left.1 hNN' (D.fold_mem_fst hu hu0)
      (he ▸ C.map_mem w (C.tsupport_cut hw) hw0)
  obtain ⟨θ, hθ, hθv⟩ := exists_seamFamily_cut
    (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm gf₁.isPropagator.1) hj₁ C.isOpen_T
    contDiffOn_id C.mem_target C.contDiff_cut C.tsupport_cut (χ := fun _ : G.S => (1 : ℝ))
    contMDiff_const fun w hw hw0 a _ he => C.notMem w (C.tsupport_cut hw) hw0 ⟨a, he.symm⟩
  let π := legPointMap e
  let ι : X →L[ℝ] PointVector n × PointVector n :=
    π.comp (ContinuousLinearMap.inl ℝ X (Unit → ℝ))
  let L₀ : X → X [⋀^Fin n]→L[ℝ] ℝ := fun x => (1 : ℝ) •
    (D.cut (seamInclusion (e x).1) • familyReading θ s ((e x).2, (e x).1)
      ).compContinuousLinearMap ((pairSwap (SeamVector n) (PointVector n)).comp
        (e : X →L[ℝ] SeamVector n × PointVector n))
  let U := e ⁻¹' (D.near ×ˢ C.T)
  have hU : IsOpen U := (D.isOpen_near.prod C.isOpen_T).preimage e.continuous
  have hL : ContDiff ℝ ∞ (linearPullback ι g) := contDiffOn_univ.1
    (contDiffOn_linearPullback ι (contDiffOn_univ.2 hg) (mapsTo_univ _ _))
  have hA : HasSideLimit b univ (1 / 4) (linearPullback π fun q => D.cut q.1 •
      fibrePairing G.seamOrientation
        (seamPairForm c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s) D.Φ₂) θ q) L₀ :=
    D.leg₂.hasSideLimit_leg hj₂ e hθ D.contDiff_cut D.compact_cut hκ₂
      (fun a ha => by rw [neg_one_pow_mul_self]; exact hflux.snd D.leg₂ a ha) (by norm_num)
  obtain ⟨F, hF, hp, hm, h0⟩ := HasSideLimit.exists_isSharp_face hU (by norm_num)
    (hasSideLimit_linearPullback_smooth (b := b) hg π (by norm_num))
    ((hA.mono (subset_univ U)).change_limit hU (by norm_num)
      (D.leg₂.contDiff_legLimit e hθ D.contDiff_cut hκ₂ 1) hL) hL
  refine ⟨g, F, hF, ⟨hgv, hgd⟩, fun z hz => ?_, fun z ha hw hk hz hz' => ?_,
    fun z hzU hz => ?_⟩
  · rw [hp z hz]
    exact ContinuousAlternatingMap.ext fun v => by simp [linearPullback, π, comp_def]
  · rw [hm z hz]
    have hl : L₀ z.1 = linearPullback ι g z.1 := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      show (1 : ℝ) * (D.cut (seamInclusion (e z.1).1) * familyReading θ s ((e z.1).2, (e z.1).1)
        fun i => ((e (v i)).2, (e (v i)).1)) =
          g (polarPoint (0 : ℝ) (e z.1).1, (e z.1).2) fun i =>
            (polarPoint (0 : ℝ) (e (v i)).1, (e (v i)).2)
      simp only [polarPoint_zero_eq]
      rw [familyReading_cut (hθv _ hw) rfl,
        familyReading_eq_piecePairForm _ hj₁ hT₁ hΦ₁ D.leg₁.mem_target D.leg₁.mem_seam
          (D.seamInclusion_mem ha).1 _, piecePairForm_transposeForm,
        hgv _ ⟨(seamInclusion_zero _).ge, hw⟩, D.cut_seamInclusion ha, one_mul, one_mul]
      simp only [one_mul]
      rfl
    have hk' : D.cut (polarPoint (-z.2 ()) (e z.1).1) = 1 := D.cut_eq_one _ (by simpa using ha)
      (by simpa using hz') (by simpa using hz.le)
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, comp_def,
      ContinuousLinearMap.coe_prodMap', Prod.map, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.id_apply, facePairMap_apply, π, legPointMap_apply, neg_one_mul,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply]
    rw [hl, hk', one_mul]
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hθ' : θ (e z.1).2 = seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) y' id
        (e z.1).2 := by
      rw [hθv _ hw, hk]
      simp only [one_mul, one_smul]
      rfl
    rw [fibrePairing_congr (oS := G.seamOrientation)
      (α := seamPairForm c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s) D.Φ₂)
      (α' := seamPairForm c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s) D.Φ₂)
      (q := (polarPoint (-z.2 ()) (e z.1).1, (e z.1).2)) rfl hθ']
    simp [ι, π, comp_def]
  · obtain ⟨he, hd⟩ := h0 z hzU hz
    refine ⟨he.trans ?_, hd.trans ?_⟩
    · exact ContinuousAlternatingMap.ext fun v => by
        simp [linearPullback, π, comp_def, polarPoint_zero_eq]
    · refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [extDeriv_linearPullback ι (hg.differentiable (by simp) _)]
      simp [linearPullback, ι, π, comp_def, polarPoint_zero_eq]

/-- **The propagator of the second piece**, which vanishes at the seam. -/
theorem exists_faceSharp_fst_inr {κ : Type*} (b : Basis κ ℝ X)
    (e : X ≃L[ℝ] SeamVector n × PointVector n)
    (D : SeamPointData G gf₁ gf₂ B s N) {y' : P₂.M}
    (C : ChartData (G.fold ∘ Sum.inr) (range (seamPointSnd G)) y' N') (hNN' : Disjoint N N') :
    ∃ (g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
      (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ),
      IsSharp b (e ⁻¹' (D.near ×ˢ C.T)) (1 / 4) F ∧
      (∀ q ∈ pairQuadrant, g q = (D.cut q.1 * C.cut q.2) •
          piecePairForm c₂.gaugeData.eta (seamPointSnd G s) D.Φ₂ y' id q) ∧
      (∀ z, 0 < z.2 () → F z = 0) ∧
      (∀ z, (e z.1).1 ∈ D.near → 0 ≤ (e z.1).2 0 → C.cut (e z.1).2 = 1 → z.2 () < 0 →
        F z = linearPullback (facePairMap e (-1)) g z) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ C.T) → z.2 () = 0 → F z = 0 ∧ strataDeriv F z = 0 := by
  have hT₂ := D.leg₂.isPolarLeg.isOpen_points
  have hΦ₂ := D.leg₂.contDiffOn.mono D.leg₂.subset
  have hκ₂ : tsupport D.cut ⊆ D.T₂ := D.tsupport_cut.trans inter_subset_right
  obtain ⟨g, hg, hgv, -⟩ := exists_pairExtension (η := c₂.gaugeData.eta)
    gf₂.isPropagator.1 hT₂ C.isOpen_T hΦ₂ contDiffOn_id D.leg₂.mem_target C.mem_target
    D.contDiff_cut C.contDiff_cut hκ₂ C.tsupport_cut
    fun u hu w hw hu0 hw0 he => disjoint_left.1 hNN' (D.fold_mem_snd hu hu0)
      (he ▸ C.map_mem w (C.tsupport_cut hw) hw0)
  let π := legPointMap e
  let ι : X →L[ℝ] PointVector n × PointVector n :=
    π.comp (ContinuousLinearMap.inl ℝ X (Unit → ℝ))
  let U := e ⁻¹' (D.near ×ˢ C.T)
  have hU : IsOpen U := (D.isOpen_near.prod C.isOpen_T).preimage e.continuous
  have hL : ContDiff ℝ ∞ (linearPullback ι g) := contDiffOn_univ.1
    (contDiffOn_linearPullback ι (contDiffOn_univ.2 hg) (mapsTo_univ _ _))
  obtain ⟨F, hF, hp, hm, h0⟩ := HasSideLimit.exists_isSharp_face hU (δ := 1 / 4) (by norm_num)
    (hasSideLimit_zero (b := b) (p := n) (by norm_num))
    ((hasSideLimit_linearPullback_smooth (b := b) hg π (by norm_num)).change_limit hU
      (by norm_num) hL contDiff_const) contDiff_const
  refine ⟨g, F, hF, hgv, fun z hz => hp z hz, fun z ha hw hk hz => ?_, fun z hzU hz => ?_⟩
  · rw [hm z hz]
    have hw' : (e z.1).2 ∈ tsupport C.cut := subset_tsupport _ (by
      rw [mem_support, hk]; norm_num)
    have hl : linearPullback ι g z.1 = 0 := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      show g (polarPoint (0 : ℝ) (e z.1).1, (e z.1).2)
        (fun i => (polarPoint (0 : ℝ) (e (v i)).1, (e (v i)).2)) = 0
      simp only [polarPoint_zero_eq]
      rw [hgv _ ⟨(seamInclusion_zero _).ge, hw⟩, D.cut_seamInclusion ha, hk, one_mul, one_smul]
      have hT := (D.seamInclusion_mem ha).2
      have hne : seamPointSnd G ((extChartAt (𝓡 n) s).symm (e z.1).1) ≠
          (extChartAt (𝓡∂ (n + 1)) y').symm (e z.1).2 := fun he =>
        C.notMem _ (C.tsupport_cut hw') hw ⟨_, he⟩
      refine Eq.trans ?_ (eta_apply_seamPointSnd G c₂ hne (fun i =>
          tangentCoordChange (𝓡 n) s ((extChartAt (𝓡 n) s).symm (e z.1).1)
            ((extChartAt (𝓡 n) s).symm (e z.1).1) (e (v i)).1)
        fun i => collarTangent y' id (e z.1).2 (e (v i)).2)
      simp only [piecePairForm]
      rw [(D.leg₂.mem_seam _ hT).2]
      refine congrArg (c₂.gaugeData.eta _) (funext fun i => Prod.ext ?_ rfl)
      exact collarTangent_seamInclusion_coordinates (contMDiff_seamPointSnd G) hT₂ hΦ₂
        D.leg₂.mem_target D.leg₂.mem_seam hT _
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, comp_def,
      ContinuousLinearMap.coe_prodMap', Prod.map, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.id_apply, facePairMap_apply, π, legPointMap_apply, neg_one_mul,
      neg_apply, Pi.neg_apply]
    have hl' := congrArg (fun T : X [⋀^Fin n]→L[ℝ] ℝ => T fun x => (v x).1) hl
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, ι, π,
      comp_def] at hl'
    rw [hl']
    simp
  · obtain ⟨he, hd⟩ := h0 z hzU hz
    refine ⟨he.trans (ContinuousAlternatingMap.ext fun v => rfl), hd.trans ?_⟩
    exact ContinuousAlternatingMap.ext fun v => by
      simp [linearPullback, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- **A reading at a seam point first** from a form of sharp orders and its values. -/
theorem SeamPointData.isHalfReading_fst (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (D : SeamPointData G gf₁ gf₂ B s N)
    {Q : PolarisedManifold n} {f : Q.M → P.M} {R : Set Q.M} {y' : Q.M} (C : ChartData f R y' N')
    (hNN' : Disjoint N N') (hR : ∀ w, w ∉ R → f w ∉ range G.seam)
    (e : EuclideanSpace ℝ (Fin (n + (n + 1))) ≃L[ℝ] SeamVector n × PointVector n)
    {F : EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ) →
      (EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ}
    (hF : IsSharp (finBasis ℝ (EuclideanSpace ℝ (Fin (n + (n + 1)))))
      (e ⁻¹' (D.near ×ˢ C.T)) (1 / 4) F)
    (hread : ∀ x ∈ D.domain V p t, ∀ z ∈ C.domain, seamExtendedEta G c₁ c₂ p eta (x, z) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ))
        (fun y : P.M × P.M => faceHeightMap e ((extChartAt (𝓡 n) s (p y.1), t y.1), C.ψ y.2))
        F (x, z))
    (hstrata : ∀ x ∈ D.domain V p t, t x = 0 → ∀ z ∈ C.domain,
      leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual (x, z) =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + (n + 1))) × (Unit → ℝ))
        (fun y : P.M × P.M => faceHeightMap e ((extChartAt (𝓡 n) s (p y.1), t y.1), C.ψ y.2))
        (SeamRegularisation.strataDeriv F) (x, z)) :
    IsHalfReading ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map p id)
      (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
      (G.seam s, f y') fun (_ : Unit) y => t y.1 := by
  let φ : P.M × P.M → EuclideanSpace ℝ (Fin (n + (n + 1))) :=
    fun y => e.symm (extChartAt (𝓡 n) s (p y.1), C.ψ y.2)
  have hc : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) ∞ (fun x => extChartAt (𝓡 n) s (p x))
      (D.domain V p t) :=
    contMDiffOn_extChartAt.comp (hC.contMDiffOn_retraction.mono fun x hx => hx.1.1)
      fun x hx => by simpa using hx.1.2.1
  have hΘ : (fun y => (φ y, fun _ : Unit => t y.1)) = fun y : P.M × P.M =>
      faceHeightMap e ((extChartAt (𝓡 n) s (p y.1), t y.1), C.ψ y.2) := funext fun y => by
    rw [faceHeightMap_apply]
  refine hF.isHalfReading (φ := φ) (by norm_num)
    ((D.isOpen_domain hC).1.prod C.isOpen_domain) ⟨(D.isOpen_domain hC).2, C.mem_domain⟩
    D.width_pos (fun y hy _ => hy.1.2)
    (fun _ => (hC.contMDiff_height.comp contMDiff_fst).contMDiffOn) ?_
    (fun y hy => by simpa [φ] using ⟨hy.1.1.2.2, (C.domain_spec _ hy.2).2.2.2.2.1⟩)
    (fun y _ y' _ he => congrArg (fun q : G.S × P.M =>
      e.symm (extChartAt (𝓡 n) s q.1, C.ψ q.2)) he)
    (fun y hy => ?_) (fun y hy hy0 => ?_) (fun y hy hy0 => ?_)
  · exact (e.symm : SeamVector n × PointVector n →L[ℝ] EuclideanSpace ℝ (Fin (n + (n + 1)))
      ).contMDiff.comp_contMDiffOn ((hc.comp contMDiff_fst.contMDiffOn fun y hy => hy.1
        ).prodMk_space (C.contMDiffOn.comp contMDiff_snd.contMDiffOn fun y hy => hy.2))
  · rw [hΘ]
    exact hread y.1 hy.1 y.2 hy.2
  · have hy₁ : y.1 ∉ range G.seam := fun h => hy0 () ((hC.height_eq_zero_iff hy.1.1.1).2 h)
    obtain ⟨hzN, h0, -, -, hzT, hfz, -⟩ := C.domain_spec _ hy.2
    have hy₂ : y.2 ∉ range G.seam := hfz ▸ hR _ (C.notMem _ hzT h0)
    have hne : y.1 ≠ y.2 := fun he => by
      obtain ⟨⟨hV, hs, hU⟩, hw⟩ := hy.1
      rcases lt_or_ge 0 (t y.1) with h | h
      · obtain ⟨x', -, hx, hk, hx', -⟩ := D.exists_fst hC hy.1 h
        refine disjoint_left.1 hNN' ?_ (he ▸ hzN)
        rw [← hx, ← hx']
        exact D.fold_mem_fst (subset_tsupport _ (by rw [mem_support, hk]; norm_num))
          (by simpa [sideCoordinates] using h.le)
      · obtain ⟨x', -, hx, hk, hx', -⟩ := D.exists_snd hC hy.1 (h.lt_of_ne (hy0 ()))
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
    exact hstrata y.1 hy.1 (by obtain ⟨i, hi⟩ := hy0; exact hi) y.2 hy.2

/-- **The reading at a seam point and a point off the seam.** -/
theorem isHalfReading_joinedEta_fst (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) (s : G.S) {y : P.M} (hy : y ∉ range G.seam) :
    IsHalfReading ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map p id)
      (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
      (G.seam s, y) fun (_ : Unit) z => t z.1 := by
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
    obtain ⟨g, F, hF, ⟨hgv, hgd⟩, hp, hm, h0⟩ :=
      exists_faceSharp_fst_inl c₁ c₂ (finBasis ℝ _) e hflux D C hNN'
    refine D.isHalfReading_fst c₁ c₂ hC hJ C hNN'
      (fun w hw => inl_notMem_preimage_seam G hw) e hF (fun x hx z hz => ?_)
      (fun x hx h z hz => ?_)
    all_goals
      obtain ⟨-, hw0, hev, hk', hwT, hfz, -⟩ := C.domain_spec z hz
      have hz' := C.notMem _ hwT hw0
      have hinv := C.collarTangent_eq hz (bijective_foldTangentFst G _) (fun _ => rfl)
      have hzd := (C.contMDiffOn.contMDiffAt (C.isOpen_domain.mem_nhds hz)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      obtain ⟨w, hw⟩ : ∃ w, (extChartAt (𝓡∂ (n + 1)) y').symm (C.ψ z) = w := ⟨_, rfl⟩
      rw [hw] at hfz hinv hz'
      simp only [comp_apply] at hfz
      subst hfz
      have hd : ∀ σ : ℝ, ∀ v v' : PointVector n, facePairMap e σ (faceHeightMap e
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ)
            (fun y => (extChartAt (𝓡 n) s (p y), t y)) x v,
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inl w)) v')) =
        (polarPoint (σ * mvfderiv (𝓡∂ (n + 1)) t x v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v),
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inl w)) v') := fun σ v v' =>
        (congrArg (fun q : SeamVector n × ℝ => facePairMap e σ (faceHeightMap e (q,
          mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inl w)) v')))
          ((hfoot hx).2 v)).trans (facePairMap_faceHeightMap e σ _ _ _)
      have hU : (faceHeightMap e ((extChartAt (𝓡 n) s (p x), t x),
          C.ψ (G.fold (Sum.inl w)))).1 ∈ e ⁻¹' (D.near ×ˢ C.T) := by
        simpa using ⟨hx.1.2.2, hwT⟩
    · rcases lt_trichotomy (t x) 0 with h | h | h
      · obtain ⟨x', hx', rfl, hk, hu, hT⟩ := D.snd_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inr x'), G.fold (Sum.inl w)))
          (inr_notMem_preimage_seam G hx') (inl_notMem_preimage_seam G hz')]
        refine ContinuousAlternatingMap.ext fun v => Eq.symm ?_
        refine (pullback_clm_apply (faceHeightMap e) (facePairMap e (-1)) (hfoot hx).1 hzd
          (hm _ (by simpa using hx.1.2.2) (by simpa using hw0) (by simpa using hk')
            (by simpa using h) (by simpa using hx.2))
          (facePairMap_faceHeightMap e _ _ _ _) (hd (-1)) v).trans ?_
        rw [fibrePairing_seamPairForm G c₁ c₂ _ (by rw [hu]; exact hx')
          (by rw [id_eq, hw]; exact hz'), hu, id_eq, hw]
        refine Eq.trans ?_ (DFunLike.congr_fun (hJ.eta_inr_inl hx' hz') v).symm
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
          ContinuousLinearMap.coe_prodMap', Prod.map]
        exact congrArg _ (funext fun i => Prod.ext (hT (v i).1) (hinv (v i).2))
      · obtain ⟨⟨hk, hu, -⟩, hT, -⟩ := D.seam_polarPoint hC hx
        rw [seamExtendedEta_seam_inl G c₁ c₂ p eta ((hC.height_eq_zero_iff hx.1.1).1 h) hz']
        refine (pullback_clm_eq_piece c₁.gaugeData.eta (faceHeightMap e) (facePairMap e 0)
          (hfoot hx).1 hzd ((h0 _ hU (by simpa using h)).1)
          (facePairMap_faceHeightMap e _ _ _ _) (hd 0) ?_ hu (by rw [id_eq]; exact hw)
          ((seamTangentFst G (p x)).comp (footTangent G p x)) (foldTangentFst G w).inverse
          hT hinv).symm
        rw [hgv _ ⟨by simp, hw0⟩, hk, hk', one_mul, one_smul]
      · obtain ⟨x', hx', rfl, hk, hu, hT⟩ := D.fst_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inl x'), G.fold (Sum.inl w)))
          (inl_notMem_preimage_seam G hx') (inl_notMem_preimage_seam G hz')]
        refine (hJ.eta_inl_inl hx' hz').trans (pullback_clm_eq_piece c₁.gaugeData.eta
          (faceHeightMap e) (facePairMap e 1) (hfoot hx).1 hzd (hp _ (by simpa using h))
          (facePairMap_faceHeightMap e _ _ _ _) (hd 1) ?_ hu (by rw [id_eq]; exact hw)
          (foldTangentFst G x').inverse (foldTangentFst G w).inverse hT hinv).symm
        rw [hgv _ ⟨by simpa using h.le, hw0⟩, hk, hk', one_mul, one_smul]
    · obtain ⟨⟨hk, hu, -⟩, hT, -⟩ := D.seam_polarPoint hC hx
      rw [hval.leafKernel_seam_inl hJ ((hC.height_eq_zero_iff hx.1.1).1 h) hz'
        fun he => hz' (he ▸ mem_range_self _)]
      refine (pullback_clm_eq_piece _ (faceHeightMap e) (facePairMap e 0)
        (hfoot hx).1 hzd ((h0 _ hU (by simpa using h)).2)
        (facePairMap_faceHeightMap e _ _ _ _) (hd 0) ?_ hu (by rw [id_eq]; exact hw)
        ((seamTangentFst G (p x)).comp (footTangent G p x)) (foldTangentFst G w).inverse
        hT hinv).symm
      exact hgd _ ⟨by simp, hw0⟩
        (eventually_pair_eq_one (D.eventually_domain hx (by norm_num)) hev)
  · obtain ⟨C⟩ := exists_chartData (f := G.fold ∘ Sum.inr) (hπ.comp ContMDiff.inr).continuous
      (isClosed_range_seamPointSnd G) hy' (isLocalDiffeomorphAt_fold_inr G hy') hN' hyN
    obtain ⟨g, F, hF, hgv, hp, hm, h0⟩ := exists_faceSharp_fst_inr c₂ (finBasis ℝ _) e D C hNN'
    refine D.isHalfReading_fst c₁ c₂ hC hJ C hNN'
      (fun w hw => inr_notMem_preimage_seam G hw) e hF (fun x hx z hz => ?_)
      (fun x hx h z hz => ?_)
    all_goals
      obtain ⟨-, hw0, -, hk', hwT, hfz, -⟩ := C.domain_spec z hz
      have hz' := C.notMem _ hwT hw0
      have hinv := C.collarTangent_eq hz (bijective_foldTangentSnd G _) (fun _ => rfl)
      have hzd := (C.contMDiffOn.contMDiffAt (C.isOpen_domain.mem_nhds hz)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      obtain ⟨w, hw⟩ : ∃ w, (extChartAt (𝓡∂ (n + 1)) y').symm (C.ψ z) = w := ⟨_, rfl⟩
      rw [hw] at hfz hinv hz'
      simp only [comp_apply] at hfz
      subst hfz
      have hU : (faceHeightMap e ((extChartAt (𝓡 n) s (p x), t x),
          C.ψ (G.fold (Sum.inr w)))).1 ∈ e ⁻¹' (D.near ×ˢ C.T) := by
        simpa using ⟨hx.1.2.2, hwT⟩
    · rcases lt_trichotomy (t x) 0 with h | h | h
      · obtain ⟨x', hx', rfl, hk, hu, hT⟩ := D.snd_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inr x'), G.fold (Sum.inr w)))
          (inr_notMem_preimage_seam G hx') (inr_notMem_preimage_seam G hz')]
        refine (hJ.eta_inr_inr hx' hz').trans (pullback_clm_eq_piece c₂.gaugeData.eta
          (faceHeightMap e) (facePairMap e (-1)) (hfoot hx).1 hzd
          (hm _ (by simpa using hx.1.2.2) (by simpa using hw0) (by simpa using hk')
            (by simpa using h))
          (facePairMap_faceHeightMap e _ _ _ _) (fun v v' =>
            (congrArg (fun q : SeamVector n × ℝ => facePairMap e (-1) (faceHeightMap e (q,
              mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ (G.fold (Sum.inr w)) v')))
              ((hfoot hx).2 v)).trans (facePairMap_faceHeightMap e (-1) _ _ _))
          ?_ hu (by rw [id_eq]; exact hw)
          (foldTangentSnd G x').inverse (foldTangentSnd G w).inverse hT hinv).symm
        rw [hgv _ ⟨by simpa using h.le, hw0⟩, hk, hk', one_mul, one_smul]
      · rw [seamExtendedEta_seam_inr G c₁ c₂ p eta ((hC.height_eq_zero_iff hx.1.1).1 h) hz']
        exact (pullback_eq_zero_of_apply_eq_zero (h0 _ hU (by simpa using h)).1).symm
      · obtain ⟨x', hx', rfl, -⟩ := D.fst_point hC hx h
        rw [seamExtendedEta_off G c₁ c₂ p eta
          (z := (G.fold (Sum.inl x'), G.fold (Sum.inr w)))
          (inl_notMem_preimage_seam G hx') (inr_notMem_preimage_seam G hz')]
        exact (hJ.eta_opposite x' w hx' hz').trans
          (pullback_eq_zero_of_apply_eq_zero (hp _ (by simpa using h))).symm
    · rw [hval.leafKernel_seam_inr hJ ((hC.height_eq_zero_iff hx.1.1).1 h) hz']
      exact (pullback_eq_zero_of_apply_eq_zero (h0 _ hU (by simpa using h)).2).symm

end QuantisationTheory.BVBFV

end
