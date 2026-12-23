/-
The joined propagator near two seam points as a form of sharp orders.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamPairForms
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SharpQuadrants

/-!
# Two seam points in coordinates

Near two seam points with separated feet the propagators of the pieces on pairs on one side are
smooth forms in the seam coordinates and the heights, and the propagator between the pieces is the
sum of two legs, one singular in each height.  With the propagators of the pieces on the edges
which they reach, and zero on the others and at the corner, they form a form of sharp orders.

## Main definitions

* `QuantisationTheory.BVBFV.signedPairMap`: the two points with signs of the heights.

## Main results

* `QuantisationTheory.BVBFV.exists_seamPairSharp`: the form, on every stratum.
* `QuantisationTheory.BVBFV.SeamPointData.piecePairForm_comp_seam_fst`, `piecePairForm_comp_seam_snd`:
  the vanishing at the seam.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- At height zero a polar point is a seam vector. -/
theorem polarPoint_zero_eq (a : SeamVector n) : polarPoint (0 : ℝ) a = seamInclusion a := by
  simp [polarPoint]

/-- The square of the dimension in the exponent of a sign. -/
theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ (n * n) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [(h.mul_right n).neg_one_pow, h.neg_one_pow]
  · rw [(h.mul h).neg_one_pow, h.neg_one_pow]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two points over seam coordinates at the heights times `σ` and `σ'`. -/
def signedPairMap (e : X ≃L[ℝ] SeamVector n × SeamVector n) (σ σ' : ℝ) :
    X × (Fin 2 → ℝ) →L[ℝ] PointVector n × PointVector n :=
  (legPointMap (pairParameters e)).comp (quadrantPoint σ σ')

/-- Its values. -/
@[simp] theorem signedPairMap_apply (e : X ≃L[ℝ] SeamVector n × SeamVector n) (σ σ' : ℝ)
    (z : X × (Fin 2 → ℝ)) : signedPairMap e σ σ' z =
      (polarPoint (σ * z.2 0) (e z.1).1, polarPoint (σ' * z.2 1) (e z.1).2) :=
  rfl

variable {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {gf₁ : GaugeFixing P₁}
  {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) {V : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ} {s s' : G.S} {N N' : Set P.M}

/-- The seam points near the centre lie in the neighbourhood. -/
theorem SeamPointData.seam_mem (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (D : SeamPointData G gf₁ gf₂ B s N) {a : SeamVector n} (ha : a ∈ D.near) :
    G.seam ((extChartAt (𝓡 n) s).symm a) ∈ N := by
  have h := (D.fold_mem _ (subset_tsupport _ (by
    rw [mem_support, D.cut_seamInclusion ha]; norm_num)) (seamInclusion_zero a).ge).1
  rwa [horizontal_seamInclusion, seamInclusion_zero, hC.param_zero] at h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The first propagator vanishes at a seam point as second point**, on seam vectors. -/
theorem SeamPointData.piecePairForm_comp_seam_fst (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (D : SeamPointData G gf₁ gf₂ B s N) (D' : SeamPointData G gf₁ gf₂ B s' N')
    (hNN' : Disjoint N N') {u : PointVector n} (hk : u ∈ tsupport D.cut) (hu : 0 ≤ u 0)
    {a : SeamVector n} (ha : a ∈ D'.near) (A : E →L[ℝ] PointVector n)
    (A' : E →L[ℝ] SeamVector n) :
    (piecePairForm c₁.gaugeData.eta (seamPointFst G s) D.Φ₁ (seamPointFst G s') D'.Φ₁
      (u, seamInclusion a)).compContinuousLinearMap (A.prod (seamInclusion.comp A')) = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hT := (D'.seamInclusion_mem ha).1
  have hs := (D'.leg₁.mem_seam a hT).2
  have hne : (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s)).symm (D.Φ₁ u) ≠
      seamPointFst G ((extChartAt (𝓡 n) s').symm a) := fun he => disjoint_left.1 hNN'
    (D.fold_mem_fst hk hu) (by rw [he, fold_seamPointFst]; exact D'.seam_mem hC ha)
  refine Eq.trans ?_ (eta_apply_seamPointFst G c₁ hne
    (fun i => collarTangent (seamPointFst G s) D.Φ₁ u (A (v i))) fun i =>
      tangentCoordChange (𝓡 n) s' ((extChartAt (𝓡 n) s').symm a)
        ((extChartAt (𝓡 n) s').symm a) (A' (v i)))
  simp only [piecePairForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hs]
  refine congrArg (c₁.gaugeData.eta _) (funext fun i => Prod.ext rfl ?_)
  exact collarTangent_seamInclusion_coordinates (contMDiff_seamPointFst G)
    D'.leg₁.isPolarLeg.isOpen_points (D'.leg₁.contDiffOn.mono D'.leg₁.subset)
    D'.leg₁.mem_target D'.leg₁.mem_seam hT _

/-- **The second propagator vanishes at a seam point as first point**, on seam vectors. -/
theorem SeamPointData.piecePairForm_comp_seam_snd (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (D : SeamPointData G gf₁ gf₂ B s N) (D' : SeamPointData G gf₁ gf₂ B s' N')
    (hNN' : Disjoint N N') {w : PointVector n} (hk : w ∈ tsupport D'.cut) (hw : 0 ≤ w 0)
    {a : SeamVector n} (ha : a ∈ D.near) (A : E →L[ℝ] SeamVector n)
    (A' : E →L[ℝ] PointVector n) :
    (piecePairForm c₂.gaugeData.eta (seamPointSnd G s) D.Φ₂ (seamPointSnd G s') D'.Φ₂
      (seamInclusion a, w)).compContinuousLinearMap ((seamInclusion.comp A).prod A') = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hT := (D.seamInclusion_mem ha).2
  have hs := (D.leg₂.mem_seam a hT).2
  have hne : seamPointSnd G ((extChartAt (𝓡 n) s).symm a) ≠
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s')).symm (D'.Φ₂ w) := fun he =>
    disjoint_right.1 hNN' (D'.fold_mem_snd hk hw)
      (by rw [← he, fold_seamPointSnd]; exact D.seam_mem hC ha)
  refine Eq.trans ?_ (eta_apply_seamPointSnd G c₂ hne (fun i =>
      tangentCoordChange (𝓡 n) s ((extChartAt (𝓡 n) s).symm a)
        ((extChartAt (𝓡 n) s).symm a) (A (v i)))
    fun i => collarTangent (seamPointSnd G s') D'.Φ₂ w (A' (v i)))
  simp only [piecePairForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hs]
  refine congrArg (c₂.gaugeData.eta _) (funext fun i => Prod.ext ?_ rfl)
  exact collarTangent_seamInclusion_coordinates (contMDiff_seamPointSnd G)
    D.leg₂.isPolarLeg.isOpen_points (D.leg₂.contDiffOn.mono D.leg₂.subset)
    D.leg₂.mem_target D.leg₂.mem_seam hT _

/-- A cut-off family of a propagator read at seam coordinates. -/
theorem familyReading_cut {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
    [IsManifold (𝓡 n) ∞ S]
    {α θ : PointVector n → S → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {s₀ : S} {w : PointVector n} {a : SeamVector n} {k : ℝ} {ρ : S → ℝ}
    (hθ : θ w = fun s => (k * ρ s) • α w s) (hρ : ρ ((extChartAt (𝓡 n) s₀).symm a) = 1) :
    familyReading θ s₀ (w, a) = k • familyReading α s₀ (w, a) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [familyReading, hθ, hρ, mul_one, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply]

/-- **The form near two seam points**, on every stratum. -/
theorem exists_seamPairSharp (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hflux : HasUnitFlux G B gf₁ gf₂)
    (D : SeamPointData G gf₁ gf₂ B s N) (D' : SeamPointData G gf₁ gf₂ B s' N')
    (hNN' : Disjoint N N') {χ : G.S → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ)
    (h0 : ∀ a ∈ tsupport χ, G.seam a ∉ N)
    (h1 : ∀ a ∈ tsupport (fun a => 1 - χ a), G.seam a ∉ N')
    [FiniteDimensional ℝ X] (e : X ≃L[ℝ] SeamVector n × SeamVector n) {κ₀ : Type*}
    (b : Basis κ₀ ℝ X) {U : Set X} (hU : IsOpen U)
    (hUn : ∀ x ∈ U, (e x).1 ∈ D.near ∧ (e x).2 ∈ D'.near) :
    ∃ (g₁ g₂ : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
      (F : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin n]→L[ℝ] ℝ),
      IsSharp b U (1 / 4) F ∧
      ((∀ q ∈ pairQuadrant, g₁ q = (D.cut q.1 * D'.cut q.2) • piecePairForm c₁.gaugeData.eta
          (seamPointFst G s) D.Φ₁ (seamPointFst G s') D'.Φ₁ q) ∧
        ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, D.cut r.1 = 1 ∧ D'.cut r.2 = 1) →
          extDeriv g₁ q = piecePairForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            c₁.gaugeData.eta) (seamPointFst G s) D.Φ₁ (seamPointFst G s') D'.Φ₁ q) ∧
      ((∀ q ∈ pairQuadrant, g₂ q = (D.cut q.1 * D'.cut q.2) • piecePairForm c₂.gaugeData.eta
          (seamPointSnd G s) D.Φ₂ (seamPointSnd G s') D'.Φ₂ q) ∧
        ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, D.cut r.1 = 1 ∧ D'.cut r.2 = 1) →
          extDeriv g₂ q = piecePairForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            c₂.gaugeData.eta) (seamPointSnd G s) D.Φ₂ (seamPointSnd G s') D'.Φ₂ q) ∧
      ((∀ z, 0 < z.2 0 → 0 < z.2 1 → F z = linearPullback (signedPairMap e 1 1) g₁ z) ∧
        (∀ z, z.2 0 < 0 → z.2 1 < 0 → F z = linearPullback (signedPairMap e (-1) (-1)) g₂ z) ∧
        (∀ z, 0 < z.2 0 → z.2 1 < 0 → F z = 0) ∧
        ∀ z, z.1 ∈ U → z.2 0 < 0 → 0 < z.2 1 → |z.2 0| < D.width → |z.2 1| < D'.width →
          F z = (fibrePairing G.seamOrientation
            (seamPairForm c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s) D.Φ₂)
            (seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s')
              D'.Φ₁) (signedPairMap e (-1) 1 z)).compContinuousLinearMap
              (signedPairMap e (-1) 1)) ∧
      ((∀ z, z.1 ∈ U → z.2 0 = 0 → 0 < z.2 1 →
          F z = linearPullback (signedPairMap e 0 1) g₁ z ∧
          strataDeriv F z = linearPullback (signedPairMap e 0 1) (extDeriv g₁) z) ∧
        (∀ z, z.1 ∈ U → z.2 0 < 0 → z.2 1 = 0 →
          F z = linearPullback (signedPairMap e (-1) 0) g₂ z ∧
          strataDeriv F z = linearPullback (signedPairMap e (-1) 0) (extDeriv g₂) z) ∧
        ∀ z, z.1 ∈ U → ((z.2 0 = 0 ∧ z.2 1 < 0) ∨ (0 < z.2 0 ∧ z.2 1 = 0) ∨
          (z.2 0 = 0 ∧ z.2 1 = 0)) → F z = 0 ∧ strataDeriv F z = 0) := by
  classical
  let j₁ := seamPointFst G
  let j₂ := seamPointSnd G
  have hj₁ := contMDiff_seamPointFst G
  have hj₂ := contMDiff_seamPointSnd G
  have hT₁ := D.leg₁.isPolarLeg.isOpen_points
  have hT₂ := D.leg₂.isPolarLeg.isOpen_points
  have hT₁' := D'.leg₁.isPolarLeg.isOpen_points
  have hT₂' := D'.leg₂.isPolarLeg.isOpen_points
  have hΦ₁ := D.leg₁.contDiffOn.mono D.leg₁.subset
  have hΦ₂ := D.leg₂.contDiffOn.mono D.leg₂.subset
  have hΦ₁' := D'.leg₁.contDiffOn.mono D'.leg₁.subset
  have hΦ₂' := D'.leg₂.contDiffOn.mono D'.leg₂.subset
  have hκ₁ : tsupport D.cut ⊆ D.T₁ := D.tsupport_cut.trans inter_subset_left
  have hκ₂ : tsupport D.cut ⊆ D.T₂ := D.tsupport_cut.trans inter_subset_right
  have hκ₁' : tsupport D'.cut ⊆ D'.T₁ := D'.tsupport_cut.trans inter_subset_left
  have hκ₂' : tsupport D'.cut ⊆ D'.T₂ := D'.tsupport_cut.trans inter_subset_right
  have hχ0 : ∀ a ∈ D.near, χ ((extChartAt (𝓡 n) s).symm a) = 0 := fun a ha =>
    image_eq_zero_of_notMem_tsupport fun h => h0 _ h (D.seam_mem hC ha)
  have hχ1 : ∀ a ∈ D'.near, χ ((extChartAt (𝓡 n) s').symm a) = 1 := fun a ha => by
    have h := image_eq_zero_of_notMem_tsupport (f := fun a => 1 - χ a)
      fun h => h1 _ h (D'.seam_mem hC ha)
    linarith
  -- the smooth forms
  obtain ⟨g₁, hg₁, hg₁v, hg₁d⟩ := exists_pairExtension (η := c₁.gaugeData.eta)
    gf₁.isPropagator.1 hT₁ hT₁' hΦ₁ hΦ₁' D.leg₁.mem_target D'.leg₁.mem_target D.contDiff_cut
    D'.contDiff_cut hκ₁ hκ₁'
    fun u hu w hw hu0 hw0 he => disjoint_left.1 hNN' (D.fold_mem_fst hu hu0)
      (he ▸ D'.fold_mem_fst hw hw0)
  obtain ⟨g₂, hg₂, hg₂v, hg₂d⟩ := exists_pairExtension (η := c₂.gaugeData.eta)
    gf₂.isPropagator.1 hT₂ hT₂' hΦ₂ hΦ₂' D.leg₂.mem_target D'.leg₂.mem_target D.contDiff_cut
    D'.contDiff_cut hκ₂ hκ₂'
    fun u hu w hw hu0 hw0 he => disjoint_left.1 hNN' (D.fold_mem_snd hu hu0)
      (he ▸ D'.fold_mem_snd hw hw0)
  -- the smooth families of the legs
  let α₂ := seamPairForm c₂.gaugeData.eta j₂ (j₂ s) D.Φ₂
  let α₁ := seamPairForm (transposeForm c₁.gaugeData.eta) j₁ (j₁ s') D'.Φ₁
  have hη₁t : IsSmoothOnTwoPoints P₁ (transposeForm c₁.gaugeData.eta) :=
    FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm gf₁.isPropagator.1
  obtain ⟨θ₁, hθ₁, hθ₁v⟩ := exists_seamFamily_cut hη₁t hj₁ hT₁' hΦ₁' D'.leg₁.mem_target
    D'.contDiff_cut hκ₁' (χ := fun a => 1 - χ a) (contMDiff_const.sub hχ)
    fun w hw hw0 a ha he => h1 a ha (by
      rw [← fold_seamPointFst G a, ← he]; exact D'.fold_mem_fst hw hw0)
  obtain ⟨θ₂, hθ₂, hθ₂v⟩ := exists_seamFamily_cut (η := c₂.gaugeData.eta) gf₂.isPropagator.1 hj₂
    hT₂ hΦ₂ D.leg₂.mem_target D.contDiff_cut hκ₂ hχ
    fun u hu hu0 a ha he => h0 a ha (by
      rw [← fold_seamPointSnd G a, ← he]; exact D.fold_mem_snd hu hu0)
  -- the sides
  let e' := e.trans (ContinuousLinearEquiv.prodComm ℝ (SeamVector n) (SeamVector n))
  let π := legPointMap (pairParameters e)
  let π' := legPointMap (pairParameters e')
  let A₀ : (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ :=
    linearPullback π fun q => D.cut q.1 • fibrePairing G.seamOrientation α₂ θ₁ q
  let A₁ : (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
    (-1 : ℝ) ^ (n * n) • linearPullback π'
      (fun q => D'.cut q.1 • fibrePairing G.seamOrientation α₁ θ₂ q) z
  let limit : G.S → (PointVector n → ℝ) → (X ≃L[ℝ] SeamVector n × SeamVector n) →
      (PointVector n → G.S → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) → ℝ →
      X × ℝ → (X × ℝ) [⋀^Fin n]→L[ℝ] ℝ := fun s₀ κ f θ σ x =>
    σ • (κ (seamInclusion (pairParameters f x).1) • familyReading θ s₀
      ((pairParameters f x).2, (pairParameters f x).1)).compContinuousLinearMap
        ((pairSwap (SeamVector n) (PointVector n)).comp
          (pairParameters f : X × ℝ →L[ℝ] SeamVector n × PointVector n))
  let L₀ := limit s D.cut e θ₁ 1
  let L₁ : X × ℝ → (X × ℝ) [⋀^Fin n]→L[ℝ] ℝ := fun x =>
    (-1 : ℝ) ^ (n * n) • limit s' D'.cut e' θ₂ ((-1) ^ (n * n)) x
  have hA₀ : HasSideLimit (b.prod (Basis.singleton Unit ℝ)) univ (1 / 4) A₀ L₀ :=
    D.leg₂.hasSideLimit_leg hj₂ (pairParameters e) hθ₁ D.contDiff_cut D.compact_cut hκ₂
      (fun a ha => by rw [neg_one_pow_mul_self]; exact hflux.snd D.leg₂ a ha) (by norm_num)
  have hA₁ : HasSideLimit (b.prod (Basis.singleton Unit ℝ)) univ (1 / 4) A₁ L₁ :=
    (D'.leg₁.hasSideLimit_leg hj₁ (pairParameters e') hθ₂ D'.contDiff_cut D'.compact_cut hκ₁'
      (σ := (-1) ^ (n * n)) (fun a ha => by
        rw [mul_left_comm]
        exact (congrArg (_ * ·) (hflux.fst D'.leg₁ a ha)).trans (mul_one _))
      (by norm_num)).const_smul isOpen_univ _
  let inl := ContinuousLinearMap.inl ℝ (X × ℝ) (Unit → ℝ)
  let fa : X × ℝ →L[ℝ] SeamVector n := ((ContinuousLinearMap.fst ℝ (SeamVector n) _).comp
    (e : X →L[ℝ] SeamVector n × SeamVector n)).comp (ContinuousLinearMap.fst ℝ X ℝ)
  let fa' : X × ℝ →L[ℝ] SeamVector n := ((ContinuousLinearMap.snd ℝ _ (SeamVector n)).comp
    (e : X →L[ℝ] SeamVector n × SeamVector n)).comp (ContinuousLinearMap.fst ℝ X ℝ)
  let fu : X × ℝ →L[ℝ] PointVector n :=
    (ContinuousLinearMap.fst ℝ (PointVector n) (PointVector n)).comp (π.comp axisEdge)
  let fw : X × ℝ →L[ℝ] PointVector n :=
    (ContinuousLinearMap.snd ℝ (PointVector n) (PointVector n)).comp (π.comp inl)
  have hedge : π.comp axisEdge = fu.prod (seamInclusion.comp fa') :=
    ContinuousLinearMap.ext fun z => Prod.ext rfl (polarPoint_zero_eq _)
  have hedge' : π'.comp axisEdge = fw.prod (seamInclusion.comp fa) :=
    ContinuousLinearMap.ext fun z => Prod.ext rfl (polarPoint_zero_eq _)
  have hinl : π.comp inl = (seamInclusion.comp fa).prod fw :=
    ContinuousLinearMap.ext fun z => Prod.ext (polarPoint_zero_eq _) rfl
  obtain ⟨F, hF, ⟨hpp, hmm, hpm, hmp⟩, hstrata⟩ := exists_isSharp_quadrants hU (δ := 1 / 4)
    (by norm_num) (by norm_num) π hg₁ hg₂ (hA₀.mono (subset_univ _)) (hA₁.mono (subset_univ _))
    (D.leg₂.contDiff_legLimit (pairParameters e) hθ₁ D.contDiff_cut hκ₂ 1).contDiffOn
    ((D'.leg₁.contDiff_legLimit (pairParameters e') hθ₂ D'.contDiff_cut hκ₁'
      ((-1) ^ (n * n))).const_smul _).contDiffOn
    (fun x hx r hr => by
      rw [hedge]
      refine ContinuousAlternatingMap.ext fun v => ?_
      set u := polarPoint r (e x).1
      have hu : 0 ≤ u 0 := by simpa [u] using hr
      show g₁ (u, seamInclusion (e x).2) _ = 0
      rw [hg₁v _ ⟨hu, (seamInclusion_zero _).ge⟩]
      by_cases hk : D.cut u = 0
      · simp [hk]
      exact mul_eq_zero_of_right _ (congrArg (fun T : (X × ℝ) [⋀^Fin n]→L[ℝ] ℝ => T v)
        (D.piecePairForm_comp_seam_fst c₁ hC D' hNN' (subset_tsupport _ hk) hu (hUn x hx).2
          fu fa')))
    (fun x hx r hr => by
      rw [hinl]
      refine ContinuousAlternatingMap.ext fun v => ?_
      set w := polarPoint r (e x).2
      have hw : 0 ≤ w 0 := by simpa [w] using hr
      show g₂ (seamInclusion (e x).1, w) _ = 0
      rw [hg₂v _ ⟨(seamInclusion_zero _).ge, hw⟩]
      by_cases hk : D'.cut w = 0
      · simp [hk]
      exact mul_eq_zero_of_right _ (congrArg (fun T : (X × ℝ) [⋀^Fin n]→L[ℝ] ℝ => T v)
        (D.piecePairForm_comp_seam_snd c₂ hC D' hNN' (subset_tsupport _ hk) hw (hUn x hx).1 fa fw)))
    (fun x hx r hr => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      set u := polarPoint r (e x).1
      show D.cut u • fibrePairing G.seamOrientation α₂ θ₁ (u, polarPoint 0 (e x).2)
        (fun i => (π.comp axisEdge) (v i)) = 0
      by_cases hk : D.cut u = 0
      · simp [hk]
      have hu0 : 0 < u 0 := by simpa [u] using hr
      have hT := hκ₂ (subset_tsupport _ hk)
      rw [hedge, polarPoint_zero_eq]
      exact mul_eq_zero_of_right _ (congrArg (fun T : (X × ℝ) [⋀^Fin n]→L[ℝ] ℝ => T v)
        (fibrePairing_comp_seam_eq_zero hj₁ (fun a b => pullback_transpose_seam_eq_zero G gf₁)
          hT₁' hΦ₁' D'.leg₁.mem_target D'.leg₁.mem_seam hθ₁ (D'.seamInclusion_mem (hUn x hx).2).1
          (ρ := fun a => 1 - χ a) (sub_eq_zero.2 (hχ1 _ (hUn x hx).2).symm)
          (hθ₁v _ (seamInclusion_zero _).ge) u fu fa'
          (continuousOn_familyReading_seamPairForm gf₂.isPropagator.1 hj₂
            (D.leg₂.mem_target u hT hu0.le)
            (D.leg₂.notMem_range (range_comp_subset_range _ _) u hT hu0).2))))
    (fun x hx r hr => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      set w := polarPoint r (e x).2
      show (-1 : ℝ) ^ (n * n) * (D'.cut w • fibrePairing G.seamOrientation α₁ θ₂
        (w, polarPoint 0 (e x).1) (fun i => (π'.comp axisEdge) (v i))) = 0
      by_cases hk : D'.cut w = 0
      · simp [hk]
      have hw0 : 0 < w 0 := by simpa [w] using hr
      have hT := hκ₁' (subset_tsupport _ hk)
      rw [hedge', polarPoint_zero_eq]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (congrArg (fun T : (X × ℝ) [⋀^Fin n]→L[ℝ] ℝ => T v)
        (fibrePairing_comp_seam_eq_zero hj₂ (fun a b => pullback_seam_eq_zero G gf₂)
          hT₂ hΦ₂ D.leg₂.mem_target D.leg₂.mem_seam hθ₂ (D.seamInclusion_mem (hUn x hx).1).2
          (ρ := χ) (hχ0 _ (hUn x hx).1) (hθ₂v _ (seamInclusion_zero _).ge) w fw fa
          (continuousOn_familyReading_seamPairForm hη₁t hj₁
            (D'.leg₁.mem_target w hT hw0.le)
            (D'.leg₁.notMem_range (range_comp_subset_range _ _) w hT hw0).2)))))
    (fun x hx r hr => by
      obtain ⟨ha, ha'⟩ := hUn x hx
      set w := polarPoint r (e x).2
      have hw : 0 ≤ w 0 := by simpa [w] using hr
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hinl]
      show (1 : ℝ) * (D.cut (seamInclusion (e x).1) * familyReading θ₁ s (w, (e x).1)
        fun i => (polarPoint (v i).2 (e (v i).1).2, (e (v i).1).1)) =
          g₁ (seamInclusion (e x).1, w) fun i => (seamInclusion (fa (v i)), fw (v i))
      rw [familyReading_cut (hθ₁v w hw) (sub_eq_self.2 (hχ0 _ ha)),
        familyReading_eq_piecePairForm _ hj₁ hT₁ hΦ₁ D.leg₁.mem_target D.leg₁.mem_seam
          (D.seamInclusion_mem ha).1 w, piecePairForm_transposeForm,
        hg₁v _ ⟨(seamInclusion_zero _).ge, hw⟩, D.cut_seamInclusion ha, one_mul, one_mul]
      simp only [one_mul]
      rfl)
    fun x hx r hr => by
      obtain ⟨ha, ha'⟩ := hUn x hx
      set u := polarPoint r (e x).1
      have hu : 0 ≤ u 0 := by simpa [u] using hr
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hedge]
      show (-1 : ℝ) ^ (n * n) * ((-1 : ℝ) ^ (n * n) * (D'.cut (seamInclusion (e x).2) *
        familyReading θ₂ s' (u, (e x).2)
          fun i => (polarPoint (v i).2 (e (v i).1).1, (e (v i).1).2))) =
          g₂ (u, seamInclusion (e x).2) fun i => (fu (v i), seamInclusion (fa' (v i)))
      rw [familyReading_cut (hθ₂v u hu) (hχ1 _ ha'),
        familyReading_eq_piecePairForm _ hj₂ hT₂' hΦ₂' D'.leg₂.mem_target D'.leg₂.mem_seam
          (D'.seamInclusion_mem ha').2 u, hg₂v _ ⟨hu, (seamInclusion_zero _).ge⟩,
        D'.cut_seamInclusion ha', one_mul, mul_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
      rfl
  refine ⟨g₁, g₂, F, hF, ⟨hg₁v, hg₁d⟩, ⟨hg₂v, hg₂d⟩,
    ⟨hpp, hmm, hpm, fun z hzU h h' hw hw' => ?_⟩, hstrata⟩
  obtain ⟨ha, ha'⟩ := hUn _ hzU
  set q := signedPairMap e (-1) 1 z with hq
  have hu0 : 0 < q.1 0 := by simp [hq, h]
  have hw0 : 0 < q.2 0 := by simp [hq, h']
  have hk : D.cut q.1 = 1 := D.cut_eq_one _ (by simpa [hq] using ha)
    (by simpa [hq] using hw) hu0.le
  have hk' : D'.cut q.2 = 1 := D'.cut_eq_one _ (by simpa [hq] using ha')
    (by simpa [hq] using hw') hw0.le
  have hT := hκ₂ (subset_tsupport _ (show D.cut q.1 ≠ 0 by rw [hk]; norm_num))
  have hT' := hκ₁' (subset_tsupport _ (show D'.cut q.2 ≠ 0 by rw [hk']; norm_num))
  have hsplit := fibrePairing_split_swap (oS := G.seamOrientation) (α := α₂) (θ := α₁)
    (α' := θ₂) (θ' := θ₁) q hχ.continuous
    (continuousOn_familyReading_seamPairForm gf₂.isPropagator.1 hj₂
      (D.leg₂.mem_target _ hT hu0.le)
      (D.leg₂.notMem_range (range_comp_subset_range _ _) _ hT hu0).2)
    (continuousOn_familyReading_seamPairForm hη₁t hj₁ (D'.leg₁.mem_target _ hT' hw0.le)
      (D'.leg₁.notMem_range (range_comp_subset_range _ _) _ hT' hw0).2)
    (by rw [hθ₂v _ hu0.le]; simp only [hk, one_mul]; rfl)
    (by rw [hθ₁v _ hw0.le]; simp only [hk', one_mul]; rfl)
  have hs₀ : ∀ y : X × (Fin 2 → ℝ),
      π (signedAxis ![false, true] 0 y) = signedPairMap e (-1) 1 y := fun y => by
    simp [π, signedAxis, axisIndex, signedProjection]
  have hs₁ : ∀ y : X × (Fin 2 → ℝ),
      π' (signedAxis ![false, true] 1 y) = (signedPairMap e (-1) 1 y).swap := fun y => by
    simp [π', e', signedAxis, axisIndex, signedProjection]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [hmp z h h']
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hsplit]
  simp only [A₀, A₁, linearPullback, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    comp_def, hs₀, hs₁, ← hq, hk, hk', Prod.swap, one_smul]
  rfl

end QuantisationTheory.BVBFV

end
