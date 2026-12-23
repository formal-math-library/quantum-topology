/-
The joined propagator on small spheres about points off the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairRegion
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GluingData
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ChargeForms
import Canon.Lemmas.FieldTheoryResults.BV.BlownGlue

/-!
# The joined propagator on small spheres

Let an orientation preserving map, a local diffeomorphism at an interior point, pull a form on
pairs back to one which is smooth on the blown-up pairs, has a smooth differential and is
normalised on small spheres.  The latter differs near the diagonal point from the mean of the
charge of the pulled-back data by a smooth form and an exact one, which small spheres do not
see, so the form is normalised at the image point as well.  So the joined propagator is normalised
at the interior points off the seam, as the propagators of the pieces are.

## Main results

* `QuantisationTheory.BVBFV.tendsto_integral_spherePair_of_pullback`: the transport.
* `QuantisationTheory.BVBFV.IsJoinedForms.tendsto_integral_spherePair_eta`: the joined propagator.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (thomPullback transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Spheres

variable {m : ℕ} {P : PolarisedManifold m} {y : P.M} {O : Set (P.M × P.M)}

/-- Limits over small spheres are linear on forms smooth near the centre off the diagonal. -/
theorem tendsto_integral_spherePair_add_smul (hy : (𝓡∂ (m + 1)).IsInteriorPoint y)
    (hO : O ∈ 𝓝 (y, y)) {α β : P.PairForm m}
    (hα : Manifold.IsSmoothFormOn ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (O ∩ {z | z.1 ≠ z.2}) α)
    (hβ : Manifold.IsSmoothFormOn ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (O ∩ {z | z.1 ≠ z.2}) β)
    (c : ℝ) {L L' : ℝ}
    (hL : Tendsto (fun r => _root_.BVBFV.chartSign P y *
      Manifold.integral (𝓡 m) (Manifold.sphereOrientation m)
        (Manifold.pullback (𝓡 m) ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (spherePair P y r) α))
      (𝓝[>] 0) (𝓝 L))
    (hL' : Tendsto (fun r => _root_.BVBFV.chartSign P y *
      Manifold.integral (𝓡 m) (Manifold.sphereOrientation m)
        (Manifold.pullback (𝓡 m) ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (spherePair P y r) β))
      (𝓝[>] 0) (𝓝 L')) :
    Tendsto (fun r => _root_.BVBFV.chartSign P y *
      Manifold.integral (𝓡 m) (Manifold.sphereOrientation m)
        (Manifold.pullback (𝓡 m) ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (spherePair P y r) (α + c • β)))
      (𝓝[>] 0) (𝓝 (L + c * L')) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  refine (hL.add (hL'.const_mul c)).congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy,
    SeamRegularisation.eventually_spherePair_mem hO] with r hr hm
  set g := spherePair P y r
  have hs : ∀ {γ : P.PairForm m},
      Manifold.IsSmoothFormOn ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (O ∩ {z | z.1 ≠ z.2}) γ →
        Manifold.IsSmoothForm (𝓡 m) (Manifold.pullback (𝓡 m) _ g γ) := fun hγ =>
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun u =>
      Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun u' => hr.1 u')
        (hγ _ ⟨hm u, hr.2 u⟩)
  rw [Manifold.pullback_add, Manifold.pullback_smul]
  refine Eq.trans ?_ (congrArg (_root_.BVBFV.chartSign P y * ·)
    (Manifold.integral_add_of_continuousInCharts (I := 𝓡 m) (Manifold.sphereOrientation m)
      (hs hα).continuousInCharts ((hs hβ).const_smul c).continuousInCharts
      finrank_euclideanSpace_fin.symm).symm)
  rw [Manifold.LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm]
  ring

end Spheres

variable {n N : ℕ} {Q P : PolarisedManifold (n + 1)}

/-- Small spheres about an interior point do not see the differential of a form smooth near it off
the diagonal. -/
theorem tendsto_integral_spherePair_extDeriv {y : P.M} (hy : (𝓡∂ (n + 2)).IsInteriorPoint y)
    {O : Set (P.M × P.M)} (hO : IsOpen O) (hyO : (y, y) ∈ O) {β : P.PairForm n}
    (hβ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (O ∩ {z | z.1 ≠ z.2}) β) :
    Tendsto (fun r => _root_.BVBFV.chartSign P y *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
          (Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) β)))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy,
    SeamRegularisation.eventually_spherePair_mem (hO.mem_nhds hyO)] with r hr hm
  have hmaps : MapsTo (spherePair P y r) univ (O ∩ {z | z.1 ≠ z.2}) :=
    fun u _ => ⟨hm u, hr.2 u⟩
  have hp : Manifold.IsSmoothForm (𝓡 (n + 1))
      (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r) β) :=
    (hβ.pullback isOpen_univ (fun u _ => hr.1 u) hmaps).isSmoothForm
  rw [show Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
      (Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) β) =
    Manifold.extDeriv (𝓡 (n + 1)) (Manifold.pullback (𝓡 (n + 1))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r) β) from
      funext fun u => (hβ.extDeriv_pullback isOpen_univ (fun u _ => hr.1 u) hmaps
        (mem_univ u)).symm,
    Manifold.integral_extDeriv_eq_zero _ finrank_euclideanSpace_fin.symm hp, mul_zero]

/-- **Normalisation through a local diffeomorphism.** -/
theorem tendsto_integral_spherePair_of_pullback (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
    (hAo : A.orientation = P.orientation) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) f x))
    (hfo : Q.orientation.Preserves P.orientation f) {a : Q.M}
    (hloc : IsLocalDiffeomorphAt (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ f a)
    (ha : (𝓡∂ (n + 2)).IsInteriorPoint a) {θ : Q.PairForm (n + 1)} (hθ : IsSmoothOnTwoPoints Q θ)
    {τ : Q.PairForm (n + 2)}
    (hτ : Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) τ)
    (hdθ : ∀ q : Q.M × Q.M, q.1 ≠ q.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) θ q = τ q)
    (hθ1 : ∀ b : Q.M, (𝓡∂ (n + 2)).IsInteriorPoint b →
      Tendsto (fun r => _root_.BVBFV.chartSign Q b *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair Q b r) θ))
      (𝓝[>] 0) (𝓝 1))
    {η : P.PairForm (n + 1)} {U : Set P.M} (hU : IsOpen U) (haU : f a ∈ U)
    (hη : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      ((U ×ˢ U) ∩ {z | z.1 ≠ z.2}) η)
    {W : Set (Q.M × Q.M)} (hW : IsOpen W) (haW : (a, a) ∈ W)
    (hpull : ∀ q ∈ W, q.1 ≠ q.2 → Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map f f) η q = θ q) :
    Tendsto (fun r => _root_.BVBFV.chartSign P (f a) *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P (f a) r) η))
      (𝓝[>] 0) (𝓝 1) := by
  set II := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))
  obtain ⟨B, hBe, hBs, hBg, hBo⟩ := exists_pullbackData A hf hfd
  have hm : Manifold.pullback II II (Prod.map f f) (meanPullback A A.e A.e) =
      meanPullback B B.e B.e := by
    rw [pullback_meanPullback A B hf hfd (by rw [hBo, hAo]; exact hfo) hBe hBs hBg A.contMDiff_e
      A.contMDiff_e, hBe]
  -- a region of pairs of interior points where the mean is smooth on the blown-up pairs
  obtain ⟨O₀, hO₀, hd₀, hsep⟩ := SeamRegularisation.exists_separatedRegion (A := B)
  obtain ⟨b, hb0, hb1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) II
    hO₀.isClosed_compl (isClosed_singleton (x := (a, a)))
    (disjoint_left.2 fun q hq hq' => hq (hq'.symm ▸ hd₀ a))
  have hbO : tsupport (b : Q.M × Q.M → ℝ) ⊆ O₀ := fun q hq => by
    by_contra h'
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hb0) q h') hq
  set V := ((𝓡∂ (n + 2)).interior Q.M ×ˢ (𝓡∂ (n + 2)).interior Q.M) ∩ W ∩
    interior {q | b q = 1}
  have hI : IsOpen ((𝓡∂ (n + 2)).interior Q.M) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hV : IsOpen V := ((hI.prod hI).inter hW).inter isOpen_interior
  have haV : (a, a) ∈ V := ⟨⟨⟨ha, ha⟩, haW⟩,
    mem_interior_iff_mem_nhds.2 ((eventually_nhdsSet_iff_forall.1 hb1) (a, a) rfl)⟩
  have hV₀ : ∀ q ∈ V, q.1 ≠ q.2 → B.proj q.2 (B.e q.1 - B.e q.2) ≠ 0 ∧
      B.proj q.1 (B.e q.2 - B.e q.1) ≠ 0 := fun q hq hne =>
    hsep q (hbO (subset_tsupport _ (by
      simp [show b q = 1 from interior_subset (s := {q | b q = 1}) hq.2]))) hne
  have hmean : IsSmoothOnTwoPointsIn Q V (meanPullback B B.e B.e) :=
    ((isSmoothOnTwoPointsIn_univ_iff.2 (SeamRegularisation.isSmoothOnTwoPoints_smul_meanPullback
      (A := B) b.contMDiff fun q hq hne => hsep q (hbO hq) hne)).mono (subset_univ V)).congr hV
      fun q hq _ => by
        show meanPullback B B.e B.e q = b q • meanPullback B B.e B.e q
        rw [show b q = 1 from interior_subset (s := {q | b q = 1}) hq.2, one_smul]
  have hθV : IsSmoothOnTwoPointsIn Q V θ :=
    (isSmoothOnTwoPointsIn_univ_iff.2 hθ).mono (subset_univ V)
  have hvan : ∀ {j : ℕ} (μ : Q.PairForm j), VanishesOnParts Q V μ := fun μ =>
    ⟨fun z _ _ _ h => absurd h.1.1.1 fun hi =>
        ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (isBoundaryPoint_incl Q z),
      fun z _ _ _ h => absurd h.1.1.2 fun hi =>
        ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (isBoundaryPoint_incl Q z)⟩
  set τ₁ : Q.PairForm (n + 2) := τ - (-(2⁻¹ : ℝ)) • (thomPullback B B.e B.e +
    (-1 : ℝ) ^ (n + 1 + 1) • transposeForm (thomPullback B B.e B.e))
  have hτ₁ : FieldTheoryResults.BV.IsRegular Q V τ₁ :=
    ⟨((hτ.sub (((FieldTheoryResults.BVBFV.isSmoothForm_thomPullback B B.contMDiff_e B.contMDiff_e).add
      (((FieldTheoryResults.BVBFV.isSmoothForm_thomPullback B B.contMDiff_e B.contMDiff_e).pullback
        FieldTheoryResults.BVBFV.contMDiff_swap).const_smul _)).const_smul _))).isSmoothFormOn V,
      hvan _⟩
  have hlim : ∀ y : Q.M, (𝓡∂ (n + 2)).IsInteriorPoint y → (y, y) ∈ V →
      Tendsto (fun s => _root_.BVBFV.chartSign Q y *
        Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
          (Manifold.pullback (𝓡 (n + 1)) II (spherePair Q y s)
            (θ - meanPullback B B.e B.e))) (𝓝[>] 0) (𝓝 0) := fun y hy hyV => by
    have h := tendsto_integral_spherePair_add_smul hy (hV.mem_nhds hyV) hθV.1 hmean.1 (-1)
      (hθ1 y hy) (SeamRegularisation.tendsto_integral_spherePair_of_eq_mean_add (A := B) (E := 0)
        hBo hy isOpen_univ (mem_univ _) Manifold.isSmoothFormOn_zero
        fun q _ _ => (add_zero _).symm)
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    simpa using h
  obtain ⟨O, hO, haO, hOV, σ, hσ, β, hβ, heq⟩ := FieldTheoryResults.BV.exists_splitsOn_of_tendsto
    (δ := θ - meanPullback B B.e B.e) (τ := τ₁) hV ⟨hθV.sub hmean, hvan _⟩ hτ₁
    (fun q hq hne => by
      rw [hθV.1.extDeriv_sub hmean.1 ⟨hq, hne⟩, hdθ q hne,
        SeamRegularisation.extDeriv_meanPullback (A := B) (hV₀ q hq hne).1 (hV₀ q hq hne).2]
      rfl) hlim
    (isCompact_singleton (x := ((a, a) : Q.M × Q.M))) (singleton_subset_iff.2 haV)
  -- carried to the manifold by the local inverse
  set g := hloc.localInverse
  set G : P.M × P.M → Q.M × Q.M := Prod.map g g
  have hga : g (f a) = a := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hgs : IsOpen ((U ∩ g.source) ×ˢ (U ∩ g.source)) :=
    (hU.inter g.open_source).prod (hU.inter g.open_source)
  have hG : ∀ q ∈ (U ∩ g.source) ×ˢ (U ∩ g.source), ContMDiffAt II II ∞ G q := fun q hq =>
    (g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hq.1.2)).prodMap'
      (g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hq.2.2))
  set O' := ((U ∩ g.source) ×ˢ (U ∩ g.source)) ∩ G ⁻¹' O
  have hO' : IsOpen O' := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hG q hq).continuousAt.continuousWithinAt) hgs hO
  have haO' : (f a, f a) ∈ O' :=
    ⟨⟨⟨haU, hloc.localInverse_mem_source⟩, ⟨haU, hloc.localInverse_mem_source⟩⟩, by
      show (g (f a), g (f a)) ∈ O
      rw [hga]
      exact haO rfl⟩
  have hne' : ∀ q ∈ O', q.1 ≠ q.2 → (G q).1 ≠ (G q).2 := fun q hq hne e => hne (by
    rw [← hloc.localInverse_right_inv hq.1.1.2, ← hloc.localInverse_right_inv hq.1.2.2]
    exact congrArg f e)
  -- the maps compose to the identity
  have hback : ∀ {j : ℕ} (μ : P.PairForm j), ∀ q ∈ O',
      Manifold.pullback II II G (Manifold.pullback II II (Prod.map f f) μ) q = μ q := by
    intro j μ q hq
    rw [Manifold.pullback_pullback_at (((hf.prodMap hf) (G q)).mdifferentiableAt (by simp))
      ((hG q hq.1).mdifferentiableAt (by simp))]
    exact Manifold.LocalCohomology.pullback_apply_of_eventuallyEq_id
      (eventually_of_mem (hgs.mem_nhds hq.1) fun z hz => Prod.ext
        (hloc.localInverse_right_inv hz.1.2) (hloc.localInverse_right_inv hz.2.2)) μ
  set σ' : P.PairForm (n + 1) := Manifold.pullback II II G σ
  set β' : P.PairForm n := Manifold.pullback II II G β
  have hσ' : Manifold.IsSmoothFormOn II O' σ' :=
    hσ.smooth.pullback hO' (fun q hq => hG q hq.1) fun q hq => hq.2
  have hmaps : MapsTo G (O' ∩ {z | z.1 ≠ z.2}) (O ∩ {z | z.1 ≠ z.2}) :=
    fun q hq => ⟨hq.1.2, hne' q hq.1 hq.2⟩
  have hOd : IsOpen (O' ∩ {z | z.1 ≠ z.2}) := isOpen_inter_offDiagonal hO'
  have hβ' : Manifold.IsSmoothFormOn II (O' ∩ {z | z.1 ≠ z.2}) β' :=
    hβ.smooth.1.pullback hOd (fun q hq => hG q hq.1.1) hmaps
  have hsum : ∀ q ∈ O', q.1 ≠ q.2 →
      η q = (meanPullback A A.e A.e + σ' + Manifold.extDeriv II β') q := fun q hq hne => by
    have hGq := hne' q hq hne
    have h1 : (Manifold.pullback II II (Prod.map f f) η) (G q) =
        (meanPullback B B.e B.e + σ + Manifold.extDeriv II β) (G q) := by
      rw [hpull _ (hOV hq.2).1.2 hGq]
      exact (eq_add_of_sub_eq' (heq _ hq.2 hGq)).trans (add_assoc _ _ _).symm
    rw [← hback η q hq, Manifold.BoundaryKernel.pullback_congr_apply (f := G) h1,
      Manifold.pullback_add, Manifold.pullback_add, ← hm, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, Pi.add_apply, hback _ q hq,
      hβ.smooth.1.extDeriv_pullback hOd (fun q hq => hG q hq.1.1) hmaps ⟨hq, hne⟩]
  have hy : (𝓡∂ (n + 2)).IsInteriorPoint (f a) := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      Union.isBoundaryPoint_apply_iff_of_isLocalDiffeomorphAt hloc,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact ha
  -- the mean is the propagator less two forms which small spheres do not see
  have hms : Manifold.IsSmoothFormOn II (O' ∩ {z | z.1 ≠ z.2})
      (meanPullback A A.e A.e + σ') :=
    ((((hη.mono (inter_subset_inter_left _ fun q hq => ⟨hq.1.1.1, hq.1.2.1⟩)).sub
      (hβ'.extDeriv hOd)).congr hOd fun q hq => by
        rw [Pi.sub_apply, hsum q hq.1 hq.2]
        exact (add_sub_cancel_right _ _).symm))
  have h := tendsto_integral_spherePair_add_smul hy (hO'.mem_nhds haO') hms (hβ'.extDeriv hOd) 1
    (SeamRegularisation.tendsto_integral_spherePair_of_eq_mean_add (A := A) hAo hy hO' haO' hσ'
      fun q _ _ => rfl)
    (tendsto_integral_spherePair_extDeriv hy hO' haO' hβ')
  rw [one_smul, mul_zero, add_zero] at h
  exact SeamRegularisation.tendsto_integral_spherePair_congr hy (hO'.mem_nhds haO') hsum h

variable {P₁ P₂ : PolarisedManifold (n + 1)}

/-- The kernel of the representatives of a gauge fixing is smooth and is the differential of its
propagator. -/
theorem propagatorKernel_properties {gf : GaugeFixing Q} (c : ResidualBases gf)
    (hdeg : ∀ r, c.gaugeData.deg r ≤ n + 2) :
    Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (leafKernel c.gaugeData.deg hdeg c.gaugeData.chi c.gaugeData.chiDual) ∧
      ∀ q : Q.M × Q.M, q.1 ≠ q.2 →
        Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) gf.propagator q =
          leafKernel c.gaugeData.deg hdeg c.gaugeData.chi c.gaugeData.chiDual q := by
  refine ⟨?_, fun q hq => ContinuousAlternatingMap.ext fun w =>
    (c.extDeriv_propagator q hq w).trans (leafKernel_apply _ _ _ _ q w).symm⟩
  refine (Manifold.isSmoothFormOn_sum (U := univ) _ fun R _ =>
    (isSmoothFormOn_castForm _ ?_).smul _).isSmoothForm
  exact (isSmoothFormOn_externalWedge isOpen_univ isOpen_univ
    ((gf.repA _ (c.basisA R.1 R.2)).1.2.1.isSmoothFormOn univ)
    ((gf.repB _ (c.basisB R.1 R.2)).1.2.1.isSmoothFormOn univ)).mono (by simp)

variable {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta : P.PairForm (n + 1)}

/-- **The joined propagator is normalised on small spheres off the seam.** -/
theorem IsJoinedForms.tendsto_integral_spherePair_eta
    (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (hAo : A.orientation = P.orientation)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) {y : P.M}
    (hy : (𝓡∂ (n + 2)).IsInteriorPoint y) (hys : y ∉ range G.seam) :
    Tendsto (fun r => _root_.BVBFV.chartSign P y *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r) eta))
      (𝓝[>] 0) (𝓝 1) := by
  have hs := (isClosed_range_joinedSeam G).isOpen_compl
  have heta := hJ.isSmoothOnTwoPointsIn_eta.1
  rcases exists_fold_eq_of_notMem_seam G hys with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hloc := isLocalDiffeomorphAt_fold_inl G hx
    obtain ⟨hk, hd⟩ := propagatorKernel_properties c₁ fun r => Nat.lt_succ_iff.1 r.1.isLt
    have hxi : (𝓡∂ (n + 2)).IsInteriorPoint x := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        ← Union.isBoundaryPoint_apply_iff_of_isLocalDiffeomorphAt hloc,
        ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact hy
    exact tendsto_integral_spherePair_of_pullback A hAo G.contMDiff_fold_inl
      (bijective_foldTangentFst G)
      (fun z => (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ z).2
        (G.preserves_fold (Sum.inl z)))
      hloc hxi gf₁.isPropagator.1 hk hd gf₁.isPropagator.2.2.2.2 hs hys heta
      ((isClosed_range_seamPointFst G).isOpen_compl.prod
        (isClosed_range_seamPointFst G).isOpen_compl) ⟨hx, hx⟩
      fun q hq _ => hJ.pullback_eta_fst hq.1 hq.2
  · have hloc := isLocalDiffeomorphAt_fold_inr G hx
    obtain ⟨hk, hd⟩ := propagatorKernel_properties c₂ fun r => Nat.lt_succ_iff.1 r.1.isLt
    have hxi : (𝓡∂ (n + 2)).IsInteriorPoint x := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        ← Union.isBoundaryPoint_apply_iff_of_isLocalDiffeomorphAt hloc,
        ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact hy
    exact tendsto_integral_spherePair_of_pullback A hAo G.contMDiff_fold_inr
      (bijective_foldTangentSnd G)
      (fun z => (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ z).2
        (G.preserves_fold (Sum.inr z)))
      hloc hxi gf₂.isPropagator.1 hk hd gf₂.isPropagator.2.2.2.2 hs hys heta
      ((isClosed_range_seamPointSnd G).isOpen_compl.prod
        (isClosed_range_seamPointSnd G).isOpen_compl) ⟨hx, hx⟩
      fun q hq _ => hJ.pullback_eta_snd hq.1 hq.2

end QuantisationTheory.BVBFV

end
