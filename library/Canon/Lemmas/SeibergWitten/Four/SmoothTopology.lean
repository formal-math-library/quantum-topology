/-
The smooth topology on Seiberg-Witten configurations in dimension four.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Canon.Lemmas.Manifold.SmoothFormTopology.ChartChange
import Canon.Lemmas.Riemannian.Geometrisation.CompositionFamily
import Canon.SeibergWitten.Four.Moduli

/-!
# The smooth topology on configurations

Configurations converge when their connection forms and spinor coordinates converge with all
derivatives uniformly on compact sets in every frame and chart.  It is enough that they converge
with all derivatives near every point in one frame and one chart there: a change of frame moves a
connection form by a form that does not depend on the connection and multiplies spinor
coordinates by a smooth matrix, and a change of chart pulls back by a diffeomorphism.  Hence on a
closed manifold finitely many coordinate balls determine the topology, which is therefore
pseudometrisable; in particular sequentially compact sets of configurations are compact.

## Main results

* `Manifold.SpincStructureFour.Configuration.tendsto_nhds_iff_readings`: convergence.
* `Manifold.SpincStructureFour.Configuration.tendsto_nhds_of_local`: convergence is local.
* `Manifold.SpincStructureFour.Configuration.pseudoMetrizableSpace`: the topology of a closed
  manifold.
* `Manifold.SpincStructureFour.compactSpace_moduliSpace_of_subseq`: compactness of the moduli
  space from convergent subsequences of representatives.
-/

open Set Filter Metric Bundle Matrix
open scoped Manifold ContDiff Topology Matrix Uniformity UniformConvergence

noncomputable section

namespace Manifold.SpincStructureFour

open FloerAnalysis.PathSpace (change changeDomain)
open SmoothConvergence (TendstoNear tendstoNear_const)

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The part of a chart over the domain of a frame is open. -/
theorem isOpen_chartDomain (S : SpincStructureFour g o) (i : S.Index) (x₀ : M) :
    IsOpen (S.chartDomain i x₀) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (S.isOpen_baseSet i)

/-- The coordinates of a point in a chart lie in the part of the chart over a frame defined at
the point. -/
theorem extChartAt_mem_chartDomain {i : S.Index} {x₀ x : M}
    (hx : x ∈ (extChartAt (𝓡 4) x₀).source) (hi : x ∈ S.baseSet i) :
    extChartAt (𝓡 4) x₀ x ∈ S.chartDomain i x₀ :=
  ⟨(extChartAt (𝓡 4) x₀).map_source hx,
    by rwa [mem_preimage, (extChartAt (𝓡 4) x₀).left_inv hx]⟩

namespace DeterminantConnection

/-- Two connections differ by the same one-form in all frames. -/
theorem form_sub_form_eq (A A' : DeterminantConnection S) {i j : S.Index} {x : M}
    (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j) (v : Fin 1 → TangentSpace (𝓡 4) x) :
    A.form i x v - A'.form i x v = A.form j x v - A'.form j x v := by
  have hv : v = ![v 0] := funext fun k => by fin_cases k; rfl
  have hne : (S.coordPlus i j x).det ≠ 0 := fun h0 => by
    have h := Matrix.det_of_mem_unitary (S.coordPlus_mem_unitaryGroup i j x ⟨hi, hj⟩)
    rw [Unitary.mem_iff_star_mul_self, h0, mul_zero] at h
    exact zero_ne_one h
  have h := (A.mfderiv_det_coordPlus i j x ⟨hi, hj⟩ (v 0)).symm.trans
    (A'.mfderiv_det_coordPlus i j x ⟨hi, hj⟩ (v 0))
  have h' : A.form j x ![v 0] - A.form i x ![v 0] = A'.form j x ![v 0] - A'.form i x ![v 0] :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hne h))
  rw [hv]
  linarith

end DeterminantConnection

namespace Configuration

/-- The connection form of the frame `i` read in the chart at `x₀`. -/
abbrev formRead (c : Configuration S) (i : S.Index) (x₀ : M) : E4 → E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  formInChartB (𝓡 4) x₀ (c.connection.form i)

/-- The coordinates of the spinor in the frame `i` read in the chart at `x₀`. -/
abbrev spinorRead (c : Configuration S) (i : S.Index) (x₀ : M) : E4 → Fin 2 → ℂ :=
  fun z => S.plusCoord i c.spinor.1 ((extChartAt (𝓡 4) x₀).symm z)

/-- The readings of a connection form are smooth. -/
theorem contDiffOn_formRead (c : Configuration S) (i : S.Index) (x₀ : M) :
    ContDiffOn ℝ ∞ (c.formRead i x₀) (S.chartDomain i x₀) :=
  c.connection.contDiffOn_form i x₀

/-- The readings of a spinor are smooth. -/
theorem contDiffOn_spinorRead (c : Configuration S) (i : S.Index) (x₀ : M) :
    ContDiffOn ℝ ∞ (c.spinorRead i x₀) (S.chartDomain i x₀) :=
  contMDiffOn_iff_contDiffOn.1 ((c.spinor.2 i).comp
    ((contMDiffOn_extChartAt_symm x₀).mono fun _ hz => hz.1) fun _ hz => hz.2)

/-- **Convergence of configurations** is uniform convergence of all derivatives of the readings
on compact sets. -/
theorem tendsto_nhds_iff_readings {α : Type*} {l : Filter α} {F : α → Configuration S}
    {c : Configuration S} :
    Tendsto F l (𝓝 c) ↔
      ∀ (i : S.Index) (x₀ : M) (j : ℕ) (K : Set E4), IsCompact K → K ⊆ S.chartDomain i x₀ →
        TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ j ((F n).formRead i x₀) (S.chartDomain i x₀))
          (iteratedFDerivWithin ℝ j (c.formRead i x₀) (S.chartDomain i x₀)) l K ∧
        TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ j ((F n).spinorRead i x₀) (S.chartDomain i x₀))
          (iteratedFDerivWithin ℝ j (c.spinorRead i x₀) (S.chartDomain i x₀)) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff,
    Prod.tendsto_iff]
  refine forall₃_congr fun i x₀ j => ?_
  refine (and_congr (UniformOnFun.tendsto_iff_tendstoUniformlyOn)
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn)).trans ?_
  exact ⟨fun h K hK hKs => ⟨h.1 K ⟨hK, hKs⟩, h.2 K ⟨hK, hKs⟩⟩,
    fun h => ⟨fun K hK => (h K hK.1 hK.2).1, fun K hK => (h K hK.1 hK.2).2⟩⟩

/-- Convergence near every point of a domain gives uniform convergence on its compact subsets. -/
theorem tendstoUniformlyOn_of_tendstoNear {α : Type*} {l : Filter α} {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E4} (hU : IsOpen U) {f : α → E4 → G}
    {w : E4 → G} (h : ∀ p ∈ U, TendstoNear l f w p) (j : ℕ) {K : Set E4} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ j (f n) U)
      (iteratedFDerivWithin ℝ j w U) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hK.induction_on (p := fun s => ∀ᶠ n in l, ∀ x ∈ s, x ∈ U →
    dist (iteratedFDerivWithin ℝ j w U x) (iteratedFDerivWithin ℝ j (f n) U x) < ε)
    (by simp) (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x))
    (fun p hp => ?_) |>.mono fun n hn x hx => hn x hx (hKU hx)
  obtain ⟨V, hV, hVd⟩ := (h p (hKU hp)).tendstoUniformlyOn_iteratedFDeriv
  refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hVd j) ε hε] with n hn x hx hxU
  rw [iteratedFDerivWithin_of_isOpen j hU hxU, iteratedFDerivWithin_of_isOpen j hU hxU]
  exact hn x hx

/-- **Convergence is local.**  Configurations converge if near every point, in some frame and
some chart there, connection forms and spinor coordinates converge with all derivatives. -/
theorem tendsto_nhds_of_local {α : Type*} {l : Filter α} {F : α → Configuration S}
    {c : Configuration S}
    (h : ∀ x : M, ∃ (i : S.Index) (x₀ : M), x ∈ S.baseSet i ∧
      x ∈ (extChartAt (𝓡 4) x₀).source ∧
      TendstoNear l (fun n => (F n).formRead i x₀) (c.formRead i x₀) (extChartAt (𝓡 4) x₀ x) ∧
      TendstoNear l (fun n => (F n).spinorRead i x₀) (c.spinorRead i x₀)
        (extChartAt (𝓡 4) x₀ x)) :
    Tendsto F l (𝓝 c) := by
  refine tendsto_nhds_iff_readings.2 fun i x₀ j K hK hKs => ?_
  have : FiniteDimensional ℝ (E4 [⋀^Fin 1]→L[ℝ] ℝ) := by
    have := FloerAnalysis.SmoothAscoli.finiteDimensional_cmm (E := E4) (F := ℝ) 1
    exact FiniteDimensional.of_injective
      (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E4) (F := ℝ)
        (ι := Fin 1)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  have key : ∀ p ∈ S.chartDomain i x₀,
      TendstoNear l (fun n => (F n).formRead i x₀) (c.formRead i x₀) p ∧
      TendstoNear l (fun n => (F n).spinorRead i x₀) (c.spinorRead i x₀) p := by
    intro p hp
    obtain ⟨i', x₁, hi', hx₁, hform, hspin⟩ := h ((extChartAt (𝓡 4) x₀).symm p)
    let σ := (extChartAt (𝓡 4) x₀).symm
    set W : Set E4 := S.chartDomain i x₀ ∩ changeDomain E4 x₀ x₁ ∩ S.chartDomain i' x₀ with hWdef
    have hW : IsOpen W := ((S.isOpen_chartDomain i x₀).inter
      (FloerAnalysis.PathSpace.isOpen_changeDomain x₀ x₁)).inter (S.isOpen_chartDomain i' x₀)
    have hpW : p ∈ W := ⟨⟨hp, hp.1, hx₁⟩, hp.1, hi'⟩
    have hWc : W ⊆ changeDomain E4 x₀ x₁ := fun y hy => hy.1.2
    have hchange : ContDiffOn ℝ ∞ (change x₀ x₁) W :=
      (FloerAnalysis.PathSpace.contDiffOn_change x₀ x₁).mono hWc
    have hbase : ∀ y ∈ W, σ y ∈ S.baseSet i ∧ σ y ∈ S.baseSet i' :=
      fun y hy => ⟨hy.1.1.2, hy.2.2⟩
    have hsymm : ∀ y ∈ W, (extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y) = σ y :=
      fun y hy => (extChartAt (𝓡 4) x₁).left_inv (hWc hy).2
    have hdom : ∀ y ∈ W, change x₀ x₁ y ∈ S.chartDomain i x₁ ∧
        change x₀ x₁ y ∈ S.chartDomain i' x₁ := fun y hy =>
      ⟨⟨(FloerAnalysis.PathSpace.change_mem (hWc hy)).1,
          by rw [mem_preimage, hsymm y hy]; exact (hbase y hy).1⟩,
        (FloerAnalysis.PathSpace.change_mem (hWc hy)).1,
          by rw [mem_preimage, hsymm y hy]; exact (hbase y hy).2⟩
    have hg : TendstoNear l (fun _ : α => change x₀ x₁) (change x₀ x₁) p :=
      tendstoNear_const hW hpW hchange
    have hid : TendstoNear l (fun _ : α => (id : E4 → E4)) id p :=
      tendstoNear_const hW hpW contDiffOn_id
    constructor
    · set d : E4 → E4 [⋀^Fin 1]→L[ℝ] ℝ := fun z => c.formRead i x₁ z - c.formRead i' x₁ z
      have hd : ContDiffOn ℝ ∞ (fun y => d (change x₀ x₁ y)) W :=
        ((c.contDiffOn_formRead i x₁).comp hchange fun y hy => (hdom y hy).1).sub
          ((c.contDiffOn_formRead i' x₁).comp hchange fun y hy => (hdom y hy).2)
      have hΦ : ContDiffOn ℝ ∞ (fun q : E4 × (E4 [⋀^Fin 1]→L[ℝ] ℝ) =>
          changePullback ℝ 1 x₀ x₁ q.1 (q.2 + d (change x₀ x₁ q.1))) (W ×ˢ univ) :=
        (((contDiffOn_changePullback ℝ 1 x₀ x₁).mono hWc).comp contDiffOn_fst
          fun q hq => hq.1).clm_apply
          (contDiffOn_snd.add (hd.comp contDiffOn_fst fun q hq => hq.1))
      refine ((hid.prodMk (hg.comp_family hform)).comp (hW.prod isOpen_univ) hΦ
        ⟨hpW, mem_univ _⟩).congr (hW.mem_nhds hpW)
        (Eventually.of_forall fun n y hy => ?_) fun y hy => ?_
      all_goals
        simp only [Function.comp_apply, id_eq, d, formRead]
        rw [formInChart_change _ (hWc hy)]
      · refine congrArg _ ?_
        refine ContinuousAlternatingMap.ext fun v => ?_
        have := (F n).connection.form_sub_form_eq c.connection (hdom y hy).1.2 (hdom y hy).2.2
          fun k => tangentCoordChange (𝓡 4) x₁ ((extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y))
            ((extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y)) (v k)
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
          formInChart_apply] at this ⊢
        linarith
      · simp
    · have hL : ContDiffOn ℝ ∞ (fun y => fun a b => S.coordPlus i i' (σ y) a b) W := by
        refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
        exact contMDiffOn_iff_contDiffOn.1 ((S.contMDiffOn_coordPlus i i' a b).comp
          ((contMDiffOn_extChartAt_symm x₀).mono fun _ hz => hz.1.1.1) hbase)
      have hΦ : ContDiffOn ℝ ∞ (fun q : E4 × (Fin 2 → ℂ) =>
          fun a => ∑ b, S.coordPlus i i' (σ q.1) a b * q.2 b) (W ×ˢ univ) := by
        refine contDiffOn_pi.2 fun a => ContDiffOn.sum fun b _ => ?_
        exact ((contDiffOn_pi.1 (contDiffOn_pi.1 hL a) b).comp contDiffOn_fst
          fun q hq => hq.1).mul ((contDiff_apply ℝ ℂ b).comp contDiff_snd).contDiffOn
      have hval : ∀ (e : Configuration S), ∀ y ∈ W, e.spinorRead i x₀ y =
          fun a => ∑ b, S.coordPlus i i' (σ y) a b * e.spinorRead i' x₁ (change x₀ x₁ y) b := by
        intro e y hy
        have hc := S.coordPlus_mul i i' (S.indexAt (σ y)) (σ y)
          ⟨⟨(hbase y hy).1, (hbase y hy).2⟩, S.mem_baseSet_at _⟩
        simp only [spinorRead, hsymm y hy, plusCoord]
        change S.coordPlus i (S.indexAt (σ y)) (σ y) *ᵥ e.spinor.1 (σ y) =
          S.coordPlus i i' (σ y) *ᵥ (S.coordPlus i' (S.indexAt (σ y)) (σ y) *ᵥ e.spinor.1 (σ y))
        rw [mulVec_mulVec, hc]
      exact ((hid.prodMk (hg.comp_family hspin)).comp (hW.prod isOpen_univ) hΦ
        ⟨hpW, mem_univ _⟩).congr (hW.mem_nhds hpW)
        (Eventually.of_forall fun n y hy => hval (F n) y hy) fun y hy => hval c y hy
  exact ⟨tendstoUniformlyOn_of_tendstoNear (S.isOpen_chartDomain i x₀)
      (fun p hp => (key p hp).1) j hK hKs,
    tendstoUniformlyOn_of_tendstoNear (S.isOpen_chartDomain i x₀)
      (fun p hp => (key p hp).2) j hK hKs⟩

/-- Uniform convergence of all derivatives on a ball gives convergence near its centre. -/
theorem tendstoNear_of_tendstoUniformlyOn {α : Type*} {l : Filter α} {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U V : Set E4} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {f : α → E4 → G} {w : E4 → G} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hw : ContDiffOn ℝ ∞ w U)
    (h : ∀ j, TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ j (f n) U)
      (iteratedFDerivWithin ℝ j w U) l V) {p : E4} (hp : p ∈ V) : TendstoNear l f w p := by
  refine ⟨V, hV, hp, Eventually.of_forall fun n => (hf n).mono hVU, hw.mono hVU,
    fun k j _ ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h j) ε hε] with n hn x hx
  have hxU := hU.mem_nhds (hVU hx)
  rw [iteratedFDeriv_sub_apply (((hf n).contDiffAt hxU).of_le (by exact_mod_cast le_top))
    ((hw.contDiffAt hxU).of_le (by exact_mod_cast le_top)), ← dist_eq_norm, dist_comm,
    ← iteratedFDerivWithin_of_isOpen j hU (hVU hx), ← iteratedFDerivWithin_of_isOpen j hU (hVU hx)]
  exact hn x hx

/-- On a closed manifold finitely many coordinate balls determine the smooth topology on
configurations, so it is pseudometrisable. -/
theorem pseudoMetrizableSpace [CompactSpace M] (S : SpincStructureFour g o) :
    TopologicalSpace.PseudoMetrizableSpace (Configuration S) := by
  classical
  have hr : ∀ x : M, ∃ r > 0,
      closedBall (extChartAt (𝓡 4) x x) r ⊆ S.chartDomain (S.indexAt x) x := fun x =>
    nhds_basis_closedBall.mem_iff.1 ((S.isOpen_chartDomain (S.indexAt x) x).mem_nhds
      (extChartAt_mem_chartDomain (mem_extChartAt_source x) (S.mem_baseSet_at x)))
  choose r hr0 hrs using hr
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (extChartAt (𝓡 4) x).source ∩
      extChartAt (𝓡 4) x ⁻¹' ball (extChartAt (𝓡 4) x x) (r x))
    (fun x => (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  -- the uniformity of the finitely many balls
  let P : M × ℕ → UniformSpace (Configuration S) := fun q =>
    UniformSpace.comap
      (fun c : Configuration S =>
        (UniformOnFun.ofFun {closedBall (extChartAt (𝓡 4) q.1 q.1) (r q.1)}
          (iteratedFDerivWithin ℝ q.2 (c.formRead (S.indexAt q.1) q.1)
            (S.chartDomain (S.indexAt q.1) q.1)),
        UniformOnFun.ofFun {closedBall (extChartAt (𝓡 4) q.1 q.1) (r q.1)}
          (iteratedFDerivWithin ℝ q.2 (c.spinorRead (S.indexAt q.1) q.1)
            (S.chartDomain (S.indexAt q.1) q.1))))
      inferInstance
  let u : UniformSpace (Configuration S) := ⨅ q : {x // x ∈ t} × ℕ, P (q.1.1, q.2)
  have hcg : ∀ q, (@uniformity _ (P q)).IsCountablyGenerated := fun q => by
    have h1 : ∀ {G : Type} [NormedAddCommGroup G] (K : Set E4),
        (uniformity (E4 →ᵤ[{K}] G)).IsCountablyGenerated := fun K =>
      UniformOnFun.isCountablyGenerated_uniformity {K} (t := fun _ => K) (fun _ => rfl)
        monotone_const fun s hs => ⟨0, subset_of_eq hs⟩
    have := h1 (G := ContinuousMultilinearMap ℝ (fun _ : Fin q.2 => E4) (E4 [⋀^Fin 1]→L[ℝ] ℝ))
      (closedBall (extChartAt (𝓡 4) q.1 q.1) (r q.1))
    have := h1 (G := ContinuousMultilinearMap ℝ (fun _ : Fin q.2 => E4) (Fin 2 → ℂ))
      (closedBall (extChartAt (𝓡 4) q.1 q.1) (r q.1))
    exact Filter.comap.isCountablyGenerated _ _
  refine ⟨⟨u, ?_, ?_⟩⟩
  · refine le_antisymm (le_of_nhds_le_nhds fun c => Filter.tendsto_id'.1 ?_) ?_
    · refine tendsto_nhds_of_local fun x => ?_
      obtain ⟨x₀, hx₀t, hx₀s, hx₀b⟩ : ∃ x₀ ∈ t, x ∈ (extChartAt (𝓡 4) x₀).source ∧
          extChartAt (𝓡 4) x₀ x ∈ ball (extChartAt (𝓡 4) x₀ x₀) (r x₀) := by
        obtain ⟨x₀, h₁, h₂, h₃⟩ : ∃ x₀, x ∈ (extChartAt (𝓡 4) x₀).source ∧ x₀ ∈ t ∧
            extChartAt (𝓡 4) x₀ x ∈ ball (extChartAt (𝓡 4) x₀ x₀) (r x₀) := by
          simpa using ht (mem_univ x)
        exact ⟨x₀, h₂, h₁, h₃⟩
      have hi : x ∈ S.baseSet (S.indexAt x₀) := by
        have h := (hrs x₀ (ball_subset_closedBall hx₀b)).2
        rwa [mem_preimage, (extChartAt (𝓡 4) x₀).left_inv hx₀s] at h
      have hj : ∀ j : ℕ, @nhds _ u.toTopologicalSpace c ≤
          @nhds _ (P (x₀, j)).toTopologicalSpace c := fun j => by
        have hle : u.toTopologicalSpace ≤ (P (x₀, j)).toTopologicalSpace :=
          UniformSpace.toTopologicalSpace_mono (iInf_le _ ((⟨x₀, hx₀t⟩ : {x // x ∈ t}), j))
        exact nhds_mono hle
      have hP := fun j : ℕ => (Filter.tendsto_id'.2 (hj j))
      simp only [P, nhds_induced,
        Filter.tendsto_comap_iff, Prod.tendsto_iff,
        UniformOnFun.tendsto_iff_tendstoUniformlyOn, mem_singleton_iff, forall_eq] at hP
      refine ⟨S.indexAt x₀, x₀, hi, hx₀s, ?_, ?_⟩
      · exact tendstoNear_of_tendstoUniformlyOn (S.isOpen_chartDomain _ _) isOpen_ball
          (ball_subset_closedBall.trans (hrs x₀)) (fun e => e.contDiffOn_formRead _ _)
          (c.contDiffOn_formRead _ _) (fun j => (hP j).1.mono ball_subset_closedBall) hx₀b
      · exact tendstoNear_of_tendstoUniformlyOn (S.isOpen_chartDomain _ _) isOpen_ball
          (ball_subset_closedBall.trans (hrs x₀)) (fun e => e.contDiffOn_spinorRead _ _)
          (c.contDiffOn_spinorRead _ _) (fun j => (hP j).2.mono ball_subset_closedBall) hx₀b
    · simp only [u, P, UniformSpace.toTopologicalSpace_iInf, UniformSpace.toTopologicalSpace_comap]
      refine le_iInf fun q => continuous_iff_le_induced.1 (continuous_iff_continuousAt.2 fun c => ?_)
      have h := fun K => tendsto_nhds_iff_readings.1 (tendsto_id (x := 𝓝 c))
        (S.indexAt q.1.1) q.1.1 q.2 K
      simp only [ContinuousAt, Prod.tendsto_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn,
        mem_singleton_iff, forall_eq]
      exact h _ (isCompact_closedBall _ _) (hrs q.1.1)
  · rw [iInf_uniformity]
    exact @iInf.isCountablyGenerated _ _ _ _ fun q => hcg _

end Configuration

/-- **Compactness from representatives.**  If every sequence of solutions has, up to gauge, a
subsequence that converges to a solution, the moduli space is compact. -/
theorem compactSpace_moduliSpace_of_subseq [CompactSpace M] (S : SpincStructureFour g o)
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (K : Set {c : Configuration S // c.IsMonopole η})
    (hrep : ∀ c : {c : Configuration S // c.IsMonopole η}, ∃ c' ∈ K,
      Quot.mk (fun a b : {c : Configuration S // c.IsMonopole η} =>
        Configuration.GaugeEquivalent a.1 b.1) c' = Quot.mk _ c)
    (hK : ∀ c : ℕ → Configuration S, (∀ n, ∃ h : (c n).IsMonopole η, ⟨c n, h⟩ ∈ K) →
      ∃ (φ : ℕ → ℕ) (w : Configuration S) (h : w.IsMonopole η), StrictMono φ ∧
        ⟨w, h⟩ ∈ K ∧ Tendsto (c ∘ φ) atTop (𝓝 w)) :
    CompactSpace (S.moduliSpace η) := by
  have := Configuration.pseudoMetrizableSpace S
  have : TopologicalSpace.PseudoMetrizableSpace {c : Configuration S // c.IsMonopole η} :=
    Topology.IsInducing.subtypeVal.pseudoMetrizableSpace
  have hseq : IsSeqCompact K := by
    intro c hc
    obtain ⟨φ, w, h, hφ, hwK, hlim⟩ := hK (fun n => (c n).1) fun n => ⟨(c n).2, hc n⟩
    exact ⟨⟨w, h⟩, hwK, φ, hφ, tendsto_subtype_rng.2 hlim⟩
  refine ⟨?_⟩
  convert hseq.isCompact.image (continuous_quot_mk (r := fun a b :
    {c : Configuration S // c.IsMonopole η} => Configuration.GaugeEquivalent a.1 b.1))
  refine (eq_univ_of_forall fun q => ?_).symm
  induction q using Quot.ind with
  | mk c => exact hrep c

end Manifold.SpincStructureFour
