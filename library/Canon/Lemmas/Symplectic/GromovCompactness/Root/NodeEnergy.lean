/-
The energy near the nodes of a Gromov limit.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleMass
import Canon.Lemmas.Symplectic.GromovCompactness.EnergyMeasure
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Frames

/-!
# The energy at the nodes

Maps that converge off finitely many points of concentration eventually carry, on a bounded set
with none of the points on its frontier, the energy of the limit there and the amounts at the
points inside.  So small neighbourhoods of such a point carry in the limit its amount, and
neighbourhoods of infinity carry what is left of the total after the limit and all amounts.  The
balls about the nodes of a Gromov limit, read in the chart of a side, are such neighbourhoods.

## Main definition

* `Symplectic.GromovCompactness.chartBall S x ε`: a ball about a node read on a side.

## Main results

* `Symplectic.GromovCompactness.tendsto_energyOn_add_sum`: the energy of a bounded set.
* `Symplectic.GromovCompactness.exists_nodeEnergy_point`: the energy at a node towards a child.
* `Symplectic.GromovCompactness.exists_nodeEnergy_infty`: the energy at a node towards the parent.
-/

open Set Filter Metric MeasureTheory JHolomorphic Matrix
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

section Chart

/-- The ball of radius `ε` about the point `x` of the sphere, read in the chart of the side `S`. -/
def chartBall (S : Set (ℝ × ℝ)) (x : OnePoint ℂ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {z | sideChart S • planePoint z ∈ nodeBall x ε}

/-- The points of the plane lie openly in the sphere. -/
theorem isOpenEmbedding_planePoint : Topology.IsOpenEmbedding planePoint :=
  OnePoint.isOpenEmbedding_coe.comp
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding

/-- The points near infinity of the plane are near infinity in the sphere. -/
theorem tendsto_planePoint_cocompact :
    Tendsto planePoint (cocompact (ℝ × ℝ)) (𝓝 OnePoint.infty) :=
  (coclosedCompact_eq_cocompact (X := ℂ) ▸ OnePoint.tendsto_coe_infty).comp
    Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact

/-- A ball about a node read in a chart is open. -/
theorem isOpen_chartBall (S : Set (ℝ × ℝ)) (x : OnePoint ℂ) (ε : ℝ) : IsOpen (chartBall S x ε) :=
  (isOpen_nodeBall x ε).preimage
    ((OnePoint.continuous_gl_smul _).comp isOpenEmbedding_planePoint.continuous)

/-- It is a neighbourhood of the point that the chart takes to the node. -/
theorem chartBall_mem_nhds (S : Set (ℝ × ℝ)) (z : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    chartBall S (sideChart S • planePoint z) ε ∈ 𝓝 z :=
  ((OnePoint.continuous_gl_smul _).comp isOpenEmbedding_planePoint.continuous).continuousAt.preimage_mem_nhds
    (nodeBall_mem_nhds _ hε)

/-- Small balls about the image of a point lie near the point. -/
theorem eventually_chartBall_subset (S : Set (ℝ × ℝ)) (z : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), chartBall S (sideChart S • planePoint z) ε ⊆ closedBall z r := by
  set g := sideChart S
  have hU : (fun y : OnePoint ℂ => g⁻¹ • y) ⁻¹' (planePoint '' ball z r) ∈ 𝓝 (g • planePoint z) :=
    ((isOpenEmbedding_planePoint.isOpenMap _ isOpen_ball).preimage
      (OnePoint.continuous_gl_smul _)).mem_nhds ⟨z, mem_ball_self hr, (inv_smul_smul g _).symm⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := exists_nodeBall_subset _ hU
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε y hy
  obtain ⟨y', hy', he⟩ := hsub ε hε hy
  simp only [g, inv_smul_smul] at he
  exact isOpenEmbedding_planePoint.injective he ▸ ball_subset_closedBall hy'

/-- The complement of a ball about the image of infinity is compact. -/
theorem isCompact_compl_chartBall (S : Set (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IsCompact (chartBall S (sideChart S • OnePoint.infty) ε)ᶜ := by
  have h : chartBall S (sideChart S • OnePoint.infty) ε ∈ cocompact (ℝ × ℝ) :=
    (((OnePoint.continuous_gl_smul _).tendsto OnePoint.infty).comp tendsto_planePoint_cocompact)
      (nodeBall_mem_nhds _ hε)
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.1 h
  exact hK.of_isClosed_subset (isOpen_chartBall _ _ _).isClosed_compl
    (compl_subset_comm.1 hsub)

/-- Small balls about the image of infinity leave out any given square. -/
theorem eventually_closedBall_subset_compl_chartBall (S : Set (ℝ × ℝ)) (R : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      closedBall 0 R ⊆ (chartBall S (sideChart S • OnePoint.infty) ε)ᶜ := by
  set g := sideChart S
  have hU : (fun y : OnePoint ℂ => g⁻¹ • y) ⁻¹' (planePoint '' closedBall 0 R)ᶜ ∈
      𝓝 (g • (OnePoint.infty : OnePoint ℂ)) := by
    refine (((isCompact_closedBall _ _).image
      isOpenEmbedding_planePoint.continuous).isClosed.isOpen_compl.preimage
        (OnePoint.continuous_gl_smul _)).mem_nhds ?_
    simp [planePoint]
  obtain ⟨ε₀, hε₀, hsub⟩ := exists_nodeBall_subset _ hU
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε y hy hy'
  exact hsub ε hε hy' ⟨y, hy, (inv_smul_smul g _).symm⟩

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Set (ℝ × ℝ)} {i : ℕ → Option ℕ} {j : Option ℕ} {Dn : ℕ → Set (ℝ × ℝ)}
  {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The energy of small neighbourhoods of a point tends to zero. -/
theorem tendsto_energyOn_nhds_zero {u : ℝ × ℝ → X} (hfin : energyOn Ω e S u univ ≠ ⊤)
    {z : ℝ × ℝ} {A : ℝ → Set (ℝ × ℝ)}
    (hA : ∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε ⊆ closedBall z r) :
    Tendsto (fun ε => (energyOn Ω e S u (A ε)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have := isFiniteMeasure_energyMeasure (D := univ) u hfin
  set μ := energyMeasure Ω e S univ u
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have h0 : Tendsto (fun r => μ.real (closedBall z r)) (𝓝 0) (𝓝 (μ.real (closedBall z 0))) :=
    ((continuousOn_real_closedBall μ (energyMeasure_sphere u)).comp
      (Continuous.prodMk_right z)).tendsto 0
  have hz : μ.real (closedBall z 0) = 0 := by
    simp [μ, measureReal_def, closedBall_zero, ← sphere_zero, energyMeasure_sphere]
  rw [hz] at h0
  obtain ⟨r, hr, hr0⟩ := (((h0.eventually_lt_const hη).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  filter_upwards [hA r hr0] with ε hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  refine lt_of_le_of_lt ?_ hr
  rw [measureReal_def, energyMeasure_apply_of_subset u measurableSet_closedBall (subset_univ _)]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (energyOn_mono (subset_univ _)))
    (energyOn_mono hε)

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The energy of sets that exhaust the plane tends to the energy of the plane. -/
theorem tendsto_energyOn_exhaust {u : ℝ × ℝ → X} (hfin : energyOn Ω e S u univ ≠ ⊤)
    {A : ℝ → Set (ℝ × ℝ)} (hA : ∀ R, ∀ᶠ ε in 𝓝[>] (0 : ℝ), closedBall 0 R ⊆ A ε) :
    Tendsto (fun ε => (energyOn Ω e S u (A ε)).toReal) (𝓝[>] 0)
      (𝓝 (energyOn Ω e S u univ).toReal) := by
  set μ := energyMeasure Ω e S univ u
  have hballs : Tendsto (fun R : ℝ => (energyOn Ω e S u (closedBall 0 R)).toReal) atTop
      (𝓝 (energyOn Ω e S u univ).toReal) := by
    refine ((ENNReal.tendsto_toReal hfin).comp ?_)
    have h := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun R : ℝ => closedBall (0 : ℝ × ℝ) R) fun a b hab => closedBall_subset_closedBall hab
    rw [eq_univ_of_forall fun x : ℝ × ℝ => mem_iUnion.2 ⟨‖x‖, by simp⟩] at h
    simpa [μ, Function.comp_def, energyMeasure_apply_of_subset, measurableSet_closedBall] using h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun ε => ?_⟩
  · obtain ⟨R, hR⟩ := (hballs.eventually_const_lt ha).exists
    filter_upwards [hA R] with ε hε
    exact hR.trans_le (ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (energyOn_mono (subset_univ _)))
      (energyOn_mono hε))
  · exact lt_of_le_of_lt (ENNReal.toReal_mono hfin (energyOn_mono (subset_univ _))) ha

open Classical in
/-- **The energy of a bounded set.**  If no point of concentration lies on its frontier, it
eventually carries the energy of the limit there and the amounts at the points inside. -/
theorem tendsto_energyOn_add_sum (h : IsCurveSetting L e Ω J) (hS : IsSideSet S)
    (hv : ∀ n, IsHolomorphicOn L (J (i n)) S (Dn n) (v n))
    (hDn : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ Dn n)
    (hw : IsHolomorphicOn L (J j) S univ w)
    (hconv : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e S v z (mass z)) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hAB : ∀ z ∈ B, z ∉ frontier A) :
    Tendsto (fun n => (energyOn Ω e S (v n) A).toReal) atTop
      (𝓝 ((energyOn Ω e S w A).toReal + ∑ z ∈ B with z ∈ A, mass z)) := by
  set Bin := B.filter fun z => z ∈ A with hBin
  obtain ⟨C, hC, hAC⟩ : ∃ C, IsCompact C ∧ A ⊆ C := ⟨_, hAb.isCompact_closure, subset_closure⟩
  have hwfin : ∀ r z, energyOn Ω e S w (closedBall z r) ≠ ⊤ := fun r z =>
    energyOn_ne_top_of_isCompact hw h.target.contMDiff h.continuous_form hS
      (isCompact_closedBall z r) (subset_univ _)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set k : ℝ := 3 * ((Bin.card : ℝ) + 1)
  have hηk : 0 < η / k := by positivity
  have hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ z ∈ Bin, closedBall z r ⊆ A) ∧
      (∀ z ∈ B, z ∉ A → Disjoint (ball z r) A) ∧
      ((Bin : Set (ℝ × ℝ)).PairwiseDisjoint fun z => closedBall z r) ∧
      (∀ z ∈ Bin, (energyOn Ω e S w (closedBall z r)).toReal < η / k) ∧
      ∀ z ∈ Bin, ∀ᶠ n in atTop,
        |(energyOn Ω e S (v n) (closedBall z r)).toReal - mass z| ≤ η / k := by
    refine (((eventually_all_finset Bin).2 fun z hz => ?_).and <|
      ((eventually_all_finset B).2 fun z hz => ?_).and <| Eventually.and ?_ <|
      ((eventually_all_finset Bin).2 fun z hz => ?_).and
        ((eventually_all_finset Bin).2 fun z hz => ?_))
    · obtain ⟨hzB, hzA⟩ := Finset.mem_filter.1 hz
      have hint : z ∈ interior A := by
        by_contra hn
        exact hAB z hzB ⟨subset_closure hzA, hn⟩
      obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (mem_interior_iff_mem_nhds.1 hint)
      filter_upwards [Ioc_mem_nhdsGT hr] with r' hr'
      exact (closedBall_subset_closedBall hr'.2).trans hsub
    · by_cases hzA : z ∈ A
      · exact Eventually.of_forall fun r hn => absurd hzA hn
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
        (isClosed_closure.isOpen_compl.mem_nhds (x := z) fun hc =>
          hAB z hz ⟨hc, fun hi => hzA (interior_subset hi)⟩)
      filter_upwards [Ioc_mem_nhdsGT hr] with r' hr' _
      exact disjoint_left.2 fun x hx hxA => hsub (ball_subset_ball hr'.2 hx) (subset_closure hxA)
    · have hpairs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ (Bin : Set (ℝ × ℝ)) ×ˢ (Bin : Set (ℝ × ℝ)),
          x.1 = x.2 ∨ 2 * r < dist x.1 x.2 :=
        ((Bin.finite_toSet.prod Bin.finite_toSet).eventually_all).2 fun x _ => by
          rcases eq_or_ne x.1 x.2 with hx | hx
          · exact Eventually.of_forall fun r => Or.inl hx
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (dist_pos.2 hx)))]
              with r hr
            exact Or.inr (by linarith [mem_Iio.1 hr])
      filter_upwards [hpairs] with r hr z hz z' hz' hne
      exact closedBall_disjoint_closedBall
        (by linarith [(hr (z, z') ⟨hz, hz'⟩).resolve_left hne])
    · set μ := energyMeasure Ω e S (ball z 1) w
      have : IsFiniteMeasure μ := isFiniteMeasure_energyMeasure w
        (ne_top_of_le_ne_top (hwfin 1 z) (energyOn_mono ball_subset_closedBall))
      have h0 : Tendsto (fun r => μ.real (closedBall z r)) (𝓝 0) (𝓝 (μ.real (closedBall z 0))) :=
        ((continuousOn_real_closedBall μ (energyMeasure_sphere w)).comp
          (Continuous.prodMk_right z)).tendsto 0
      have hz0 : μ.real (closedBall z 0) = 0 := by
        simp [μ, measureReal_def, closedBall_zero, ← sphere_zero, energyMeasure_sphere]
      rw [hz0] at h0
      filter_upwards [(h0.eventually_lt_const hηk).filter_mono nhdsWithin_le_nhds,
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r hr hr1
      rwa [measureReal_def, energyMeasure_apply_of_subset w measurableSet_closedBall
        (closedBall_subset_ball hr1)] at hr
    · obtain ⟨δ, hδ, hm⟩ := hmass z (Finset.mem_filter.1 hz).1 _ hηk
      filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
      exact hm r hr
  obtain ⟨r, ⟨hin, hout, hdisj, hwsmall, hvmass⟩, hr0⟩ :=
    (hgood.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set K := C \ ⋃ z ∈ B, ball z r
  set A' := A \ ⋃ z ∈ Bin, closedBall z r
  have hU : MeasurableSet (⋃ z ∈ Bin, closedBall z r) :=
    Bin.measurableSet_biUnion fun z _ => measurableSet_closedBall
  have hA'K : A' ⊆ K := fun x hx => ⟨hAC hx.1, fun hxU => by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxU
    by_cases hzA : z ∈ A
    · exact hx.2 (mem_biUnion (Finset.mem_filter.2 ⟨hz, hzA⟩) (ball_subset_closedBall hxz))
    · exact disjoint_left.1 (hout z hz hzA) hxz hx.1⟩
  have hKc : IsCompact K := hC.diff (isOpen_biUnion fun z _ => isOpen_ball)
  have hlim := tendsto_energyOn h hS hv hw hconv hKc (subset_univ _)
    (fun x hx hxB => hx.2 (mem_biUnion hxB (mem_ball_self hr0))) (hDn K hKc)
    (hA.diff hU) hA'K
  have hsplit : ∀ u : ℝ × ℝ → X, energyOn Ω e S u A ≠ ⊤ → (energyOn Ω e S u A).toReal =
      (energyOn Ω e S u A').toReal + ∑ z ∈ Bin, (energyOn Ω e S u (closedBall z r)).toReal := by
    intro u hu
    set μ := energyMeasure Ω e S univ u
    have hμ : ∀ {s : Set (ℝ × ℝ)}, MeasurableSet s → μ.real s = (energyOn Ω e S u s).toReal :=
      fun hs => by rw [measureReal_def, energyMeasure_apply_of_subset u hs (subset_univ _)]
    have hAfin : μ A ≠ ⊤ := by rwa [energyMeasure_apply_of_subset u hA (subset_univ _)]
    rw [← hμ hA, ← hμ (hA.diff hU), ← Finset.sum_congr rfl fun z _ => hμ measurableSet_closedBall,
      ← measureReal_biUnion_finset hdisj (fun z _ => measurableSet_closedBall)
        (fun z hz => measure_ne_top_of_subset (hin z hz) hAfin)]
    conv_lhs => rw [← measureReal_sdiff_add_inter hU hAfin,
      inter_eq_right.2 (iUnion₂_subset hin)]
  have hwA : energyOn Ω e S w A ≠ ⊤ := ne_top_of_le_ne_top
    (energyOn_ne_top_of_isCompact hw h.target.contMDiff h.continuous_form hS hC (subset_univ _))
    (energyOn_mono hAC)
  filter_upwards [Metric.tendsto_nhds.1 hlim _ hηk, hDn C hC,
    (eventually_all_finset Bin).2 hvmass] with n hn hCn hm
  have hvA : energyOn Ω e S (v n) A ≠ ⊤ := ne_top_of_le_ne_top
    (energyOn_ne_top_of_isCompact (hv n) h.target.contMDiff h.continuous_form hS hC hCn)
    (energyOn_mono hAC)
  rw [Real.dist_eq] at hn ⊢
  rw [hsplit _ hvA, hsplit _ hwA]
  have h1 : |(∑ z ∈ Bin, (energyOn Ω e S (v n) (closedBall z r)).toReal) - ∑ z ∈ Bin, mass z| ≤
      Bin.card * (η / k) := by
    rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
  have h2 : ∑ z ∈ Bin, (energyOn Ω e S w (closedBall z r)).toReal ≤ Bin.card * (η / k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz => (hwsmall z hz).le
  have h3 : 0 ≤ ∑ z ∈ Bin, (energyOn Ω e S w (closedBall z r)).toReal :=
    Finset.sum_nonneg fun z _ => ENNReal.toReal_nonneg
  have h4 : (2 * (Bin.card : ℝ) + 1) * (η / k) < η := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    simp only [k]
    nlinarith
  rw [abs_lt] at hn ⊢
  rw [abs_le] at h1
  constructor <;> linarith [hn.1, hn.2, h1.1, h1.2]

/-- **The energy at a node towards a child.**  Sets that shrink to a point of concentration carry
in the limit its amount. -/
theorem exists_nodeEnergy_point (h : IsCurveSetting L e Ω J) (hS : IsSideSet S)
    (hv : ∀ n, IsHolomorphicOn L (J (i n)) S (Dn n) (v n))
    (hDn : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ Dn n)
    (hw : IsHolomorphicOn L (J j) S univ w) (hfin : energyOn Ω e S w univ ≠ ⊤)
    (hconv : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e S v z (mass z)) {z : ℝ × ℝ} (hz : z ∈ B) {f : ℝ → ℕ → ℝ}
    (hf : ∀ ε > 0, Bornology.IsBounded (chartBall S (sideChart S • planePoint z) ε) →
      ∀ᶠ n in atTop, f ε n =
        (energyOn Ω e S (v n) (chartBall S (sideChart S • planePoint z) ε)).toReal) :
    ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ, (∀ ε ∈ Ioo 0 ε₀, Tendsto (f ε) atTop (𝓝 (m ε))) ∧
      Tendsto m (𝓝[>] 0) (𝓝 (mass z)) := by
  classical
  set A := chartBall S (sideChart S • planePoint z) with hA
  obtain ⟨r, hr, hsep⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((B.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show z ∈ ((B.erase z : Finset _) : Set (ℝ × ℝ))ᶜ by simp))
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_chartBall_subset S z hr)
  refine ⟨ε₀, hε₀, fun ε => (energyOn Ω e S w (A ε)).toReal + mass z, fun ε hε => ?_, ?_⟩
  · have hAε : A ε ⊆ closedBall z r := hsub ⟨hε.1, hε.2.le⟩
    have hb : Bornology.IsBounded (A ε) := isBounded_closedBall.subset hAε
    have hzA : A ε ∈ 𝓝 z := chartBall_mem_nhds S z hε.1
    have hother : ∀ y ∈ B, y ∈ closedBall z r → y = z := fun y hy hyr => by
      by_contra hne
      exact hsep hyr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hy⟩))
    refine Tendsto.congr' (EventuallyEq.symm (hf ε hε.1 hb)) ?_
    have hlim := tendsto_energyOn_add_sum h hS hv hDn hw hconv hmass
      (isOpen_chartBall S _ ε).measurableSet hb fun y hy hyf => by
        obtain rfl := hother y hy (closure_minimal hAε isClosed_closedBall hyf.1)
        exact hyf.2 (mem_interior_iff_mem_nhds.2 hzA)
    have hfil : (B.filter fun y => y ∈ A ε) = {z} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hy => hother y hy.1 (hAε hy.2), fun hy => hy ▸ ⟨hz, mem_of_mem_nhds hzA⟩⟩
    rwa [hfil, Finset.sum_singleton] at hlim
  · simpa using (tendsto_energyOn_nhds_zero hfin
      fun r hr => eventually_chartBall_subset S z hr).add_const (mass z)

/-- **The energy at a node towards the parent.**  Neighbourhoods of infinity carry in the limit
what is left of the total after the limit and all the amounts. -/
theorem exists_nodeEnergy_infty (h : IsCurveSetting L e Ω J) (hS : IsSideSet S)
    (hv : ∀ n, IsHolomorphicOn L (J (i n)) S (Dn n) (v n))
    (hDn : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ Dn n)
    (hw : IsHolomorphicOn L (J j) S univ w) (hfin : energyOn Ω e S w univ ≠ ⊤)
    (hconv : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e S v z (mass z)) {total : ℕ → ℝ} {T : ℝ}
    (htotal : Tendsto total atTop (𝓝 T)) {f : ℝ → ℕ → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, f ε n = total n -
      (energyOn Ω e S (v n) (chartBall S (sideChart S • OnePoint.infty) ε)ᶜ).toReal) :
    ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ, (∀ ε ∈ Ioo 0 ε₀, Tendsto (f ε) atTop (𝓝 (m ε))) ∧
      Tendsto m (𝓝[>] 0)
        (𝓝 (T - ((energyOn Ω e S w univ).toReal + ∑ z ∈ B, mass z))) := by
  classical
  set K : ℝ → Set (ℝ × ℝ) := fun ε => (chartBall S (sideChart S • OnePoint.infty) ε)ᶜ with hK
  obtain ⟨R, hR⟩ := B.finite_toSet.isBounded.subset_ball 0
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_closedBall_subset_compl_chartBall S R)
  refine ⟨ε₀, hε₀, fun ε => T - ((energyOn Ω e S w (K ε)).toReal + ∑ z ∈ B, mass z),
    fun ε hε => ?_, ?_⟩
  · have hball : closedBall 0 R ⊆ K ε := hsub ⟨hε.1, hε.2.le⟩
    have hint : ∀ z ∈ B, z ∈ interior (K ε) := fun z hz =>
      interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball (hR hz)
    refine Tendsto.congr' (EventuallyEq.symm (hf ε hε.1)) (htotal.sub ?_)
    have hlim := tendsto_energyOn_add_sum h hS hv hDn hw hconv hmass
      (isOpen_chartBall S _ ε).measurableSet.compl (isCompact_compl_chartBall S hε.1).isBounded
      fun z hz hzf => hzf.2 (hint z hz)
    simp only [hK] at hint
    convert hlim using 4
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun hz => ⟨hz, interior_subset (hint z hz)⟩, fun hz => hz.1⟩
  · exact ((tendsto_energyOn_exhaust hfin (eventually_closedBall_subset_compl_chartBall S)).add_const
      _).const_sub T

end Symplectic.GromovCompactness
