/-
Grafting a limit metric onto almost isometric images.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Geometrisation.PinchedLimit
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimit
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Global.LocalComparison
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Grafting a limit metric onto almost isometric images

Let maps `F i` embed an open subset `U` of `(X, gH)` into `M` and pull metrics `h i` back to forms
that tend to `gH` with all derivatives.  Blending `h i` with the transported `gH` by one cutoff of
compact support gives metrics on `M` for which `F i` is an isometry near a given compact set, that
are ever closer to `h i` and whose scalar curvature loses ever less of a common lower bound.

* `Riemannian.exists_graft`: the blended metric of one embedding.
* `Riemannian.eventually_le_scal_graft`: its scalar curvature along a sequence.
* `Riemannian.exists_graft_isometric`: the grafted metrics.
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology
open SmoothConvergence (TendstoNear tendstoNear_const)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {X M : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

omit [IsManifold (𝓡 n) ∞ X] in
/-- A blend of two fields of forms is read as the blend of their readings. -/
theorem chartMetric_blend
    (A B G : (x : X) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) (s : X → ℝ)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n))
    (hG : ∀ u v, G (e.symm z) u v =
      (1 - s (e.symm z)) * A (e.symm z) u v + s (e.symm z) * B (e.symm z) u v) :
    chartMetric G e z =
      chartMetric A e z + s (e.symm z) • (chartMetric B e z - chartMetric A e z) := by
  ext u v
  refine (hG _ _).trans ?_
  show (1 - s (e.symm z)) * chartMetric A e z u v + s (e.symm z) * chartMetric B e z u v =
    chartMetric A e z u v + s (e.symm z) * (chartMetric B e z u v - chartMetric A e z u v)
  ring

/-- A convex combination of positive numbers is positive. -/
theorem blend_pos {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1; simpa using hb
  · nlinarith [ht.1, mul_pos (sub_pos.2 h1) ha]

/-- A convex combination of `a` and `b` is as close to `a` as `b` is. -/
theorem blend_bounds {D t a b : ℝ} (hD : 1 < D) (ht : t ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (ha : a ∈ Icc ((1 - (1 - D⁻¹)) * b) ((1 + (1 - D⁻¹)) * b)) :
    (1 - t) * a + t * b ≤ D * a ∧ a ≤ D * ((1 - t) * a + t * b) := by
  obtain ⟨h1, h2⟩ := ha
  have hD0 : 0 < D := by linarith
  rw [sub_sub_cancel, inv_mul_le_iff₀ hD0] at h1
  have h3 : D⁻¹ * D = 1 := inv_mul_cancel₀ hD0.ne'
  have ha0 : 0 ≤ a := by nlinarith
  have h4 : a ≤ D * b := h2.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg (inv_nonneg.2 hD0.le) (sq_nonneg (D - 1))]) hb)
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht.2)
      (mul_nonneg (sub_nonneg.2 hD.le) ha0)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 ht.2)
      (mul_nonneg (sub_nonneg.2 hD.le) ha0)]

/-- **The graft of one embedding.** -/
theorem exists_graft [T2Space M]
    (gH : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {Φ : OpenPartialHomeomorph X M} (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    {χ : X → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (h01 : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    {L : Set X} (hL : IsCompact L) (hLU : L ⊆ Φ.source) (hχ0 : ∀ a, a ∉ L → χ a = 0) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), (∀ y, y ∉ Φ '' L → g'.inner y = h.inner y) ∧
      ∀ a ∈ Φ.source, ∀ u v, comapForm Φ g' a u v =
        (1 - χ a) * comapForm Φ h a u v + χ a * gH.inner a u v := by
  classical
  have hmd : Φ.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hΦ.mdifferentiableOn (by simp), hΦ'.mdifferentiableOn (by simp)⟩
  set ρ : M → ℝ := fun y => if y ∈ Φ.target then χ (Φ.symm y) else 0 with hρ
  set P : (y : M) → TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ :=
    fun y => comapForm Φ.symm gH y with hP
  set G : (y : M) → TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ :=
    fun y => h.inner y + ρ y • (P y - h.inner y) with hGdef
  have hG : ∀ y u v, G y u v = (1 - ρ y) * h.inner y u v + ρ y * P y u v := fun y u v => by
    show h.inner y u v + ρ y * (P y u v - h.inner y u v) = _
    ring
  have h0 : ∀ y, y ∉ Φ '' L → ρ y = 0 := fun y hy => by
    by_cases ht : y ∈ Φ.target
    · simp only [hρ, if_pos ht]
      exact hχ0 _ fun ha => hy ⟨_, ha, Φ.right_inv ht⟩
    · simp only [hρ, if_neg ht]
  have hoff : ∀ y, y ∉ Φ '' L → G y = h.inner y := fun y hy => by
    simp only [hGdef, h0 y hy, zero_smul, add_zero]
  have hρ01 : ∀ y, ρ y ∈ Icc (0 : ℝ) 1 := fun y => by
    simp only [hρ]
    split_ifs
    · exact h01 _
    · exact ⟨le_rfl, zero_le_one⟩
  have hpos : ∀ y v, v ≠ 0 → 0 < G y v v := fun y v hv => by
    by_cases ht : y ∈ Φ.target
    · rw [hG]
      refine blend_pos (hρ01 y) (h.pos y v hv) (gH.pos (Φ.symm y) _ fun h' => hv ?_)
      exact (hmd.symm.mfderiv_injective ht) (h'.trans (map_zero _).symm)
    · rw [hoff y fun ⟨a, ha, he⟩ => ht (he ▸ Φ.map_source (hLU ha))]
      exact h.pos y v hv
  have hsymm : ∀ y v w, G y v w = G y w v := fun y v w => by
    rw [hG, hG, h.symm y v w]
    congr 2
    exact gH.symm (Φ.symm y) _ _
  have hclosed : IsClosed (Φ '' L) :=
    (hL.image_of_continuousOn (Φ.continuousOn.mono hLU)).isClosed
  have hsm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ z ∈ e.target,
      ContDiffAt ℝ ∞ (chartMetric G e) z := by
    intro e he z hz
    have hh : ContDiffAt ℝ ∞ (chartMetric h.inner e) z :=
      (contDiffOn_chartMetric h he).contDiffAt (e.open_target.mem_nhds hz)
    by_cases hy : e.symm z ∈ Φ.target
    · have he' := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (Φ.symm (e.symm z))
      obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap P gH.inner (f := Φ.symm) he he' hz
        (mem_chart_source _ _) Φ.open_target hy hΦ' fun x _ v w => rfl
      have hP' : ContDiffAt ℝ ∞ (chartMetric P e) z :=
        contDiffAt_of_pullsBackNear hτ ((contDiffOn_chartMetric gH he').contDiffAt
          ((chartAt _ _).open_target.mem_nhds
            ((chartAt _ _).map_source (mem_chart_source _ _)))) hp
      have hs : ContDiffAt ℝ ∞ (fun w => χ (Φ.symm (e.symm w))) z :=
        contMDiffAt_iff_contDiffAt.1 <| (hχ _).comp z <|
          (hΦ'.contMDiffAt (Φ.open_target.mem_nhds hy)).comp z <|
            (contMDiffOn_symm_of_mem_maximalAtlas
              (IsManifold.subset_maximalAtlas he)).contMDiffAt (e.open_target.mem_nhds hz)
      refine (hh.add (hs.smul (hP'.sub hh))).congr_of_eventuallyEq ?_
      filter_upwards [(e.continuousAt_symm hz).preimage_mem_nhds (Φ.open_target.mem_nhds hy)]
        with w hw
      rw [chartMetric_blend h.inner P G ρ e w (hG _)]
      simp only [hρ, if_pos (show e.symm w ∈ Φ.target from hw)]
      rfl
    · refine hh.congr_of_eventuallyEq ?_
      filter_upwards [(e.continuousAt_symm hz).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds
        fun ⟨a, ha, he'⟩ => hy (he' ▸ Φ.map_source (hLU ha)))] with w hw
      ext u v
      exact DFunLike.congr_fun (DFunLike.congr_fun (hoff (e.symm w) hw) _) _
  obtain ⟨g', hg'⟩ := exists_metric_of_form G hsymm hpos hsm
  refine ⟨g', fun y hy => ?_, fun a ha u v => ?_⟩
  · ext v w
    rw [hg', hoff y hy]
  · have hid : ∀ u : EuclideanSpace ℝ (Fin n),
        mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a u) = u := fun u =>
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
        (hmd.symm_comp_deriv ha)
    refine (hg' (Φ a) _ _).trans ((hG _ _ _).trans ?_)
    simp only [hρ, if_pos (Φ.map_source ha), Φ.left_inv ha]
    congr 2
    show gH.inner (Φ.symm (Φ a)) (mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ a) _)
      (mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ a) _) = _
    exact (congrArg₂ (fun a' b' : EuclideanSpace ℝ (Fin n) => gH.inner (Φ.symm (Φ a)) a' b')
      (hid u) (hid v)).trans (form_congr gH.inner (Φ.left_inv ha) u v)

/-- The scalar curvature at a point depends only on the metric near it. -/
theorem scal_congr_of_eventuallyEq
    (g g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {y : M}
    (he : ∀ᶠ z in 𝓝 y, g.inner z = g'.inner z) : Global.scal g y = Global.scal g' y := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) y
  have hy : Global.chartPt y ∈ c.target := c.map_source (mem_chart_source _ y)
  refine Coord.scal_pullback (τ := id) (isMetricOn_chartMetric g (chart_mem_atlas _ y))
    (isMetricOn_chartMetric g' (chart_mem_atlas _ y)) hy hy contDiffAt_id ?_
  have hl : c.symm (Global.chartPt y) = y := c.left_inv (mem_chart_source _ y)
  rw [← hl] at he
  filter_upwards [(c.continuousAt_symm hy).eventually he] with z hz u v
  rw [fderiv_id]
  exact DFunLike.congr_fun (DFunLike.congr_fun hz _) _

variable {ι : Type*} {l : Filter ι}
  (gH : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : X => TangentSpace (𝓡 n) x))
  (h : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {F : ι → X → M} {U : Set X}

/-- **The scalar curvature of grafts.** Where the pulled back metrics tend to `gH`, every blend of
them with `gH` has scalar curvature eventually at least a bound of that of `gH`, less `ε`. -/
theorem eventually_le_scal_graft (hU : IsOpen U)
    (hF : ∀ᶠ i in l, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (F i) U)
    (hlow : ∀ᶠ i in l, ∀ a ∈ U, ∀ v : TangentSpace (𝓡 n) a, v ≠ 0 →
      0 < comapForm (F i) (h i) a v v)
    (hconv : ∀ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X, ∀ z ∈ e.target, e.symm z ∈ U →
      TendstoNear l (fun i => chartMetric (comapForm (F i) (h i)) e) (chartMetric gH.inner e) z)
    {χ : X → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (h01 : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    {L : Set X} (hL : IsCompact L) (hLU : L ⊆ U) {c ε : ℝ} (hε : 0 < ε)
    (hc : ∀ a ∈ U, c ≤ Global.scal gH a) :
    ∀ᶠ i in l, ∀ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x),
      (∀ a ∈ U, ∀ u v, comapForm (F i) g' a u v =
        (1 - χ a) * comapForm (F i) (h i) a u v + χ a * gH.inner a u v) →
      ∀ a ∈ L, c - ε ≤ Global.scal g' (F i a) := by
  suffices key : ∀ a₀ ∈ L, ∀ᶠ p in l ×ˢ 𝓝 a₀,
      ∀ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
        (∀ a ∈ U, ∀ u v, comapForm (F p.1) g' a u v =
          (1 - χ a) * comapForm (F p.1) (h p.1) a u v + χ a * gH.inner a u v) →
        c - ε ≤ Global.scal g' (F p.1 p.2) by
    obtain ⟨pi, hpi, pa, hpa, hp⟩ := eventually_prod_iff.1 (hL.mem_prod_nhdsSet_of_forall key)
    exact hpi.mono fun i hi g' hg' a ha => hp hi (hpa.self_of_nhdsSet a ha) g' hg'
  intro a₀ ha₀
  set e := chartAt (EuclideanSpace ℝ (Fin n)) a₀
  have hea : a₀ ∈ e.source := mem_chart_source _ a₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X := chart_mem_atlas _ a₀
  have hz₀ : e a₀ ∈ e.target := e.map_source hea
  have hT := hconv e (IsManifold.subset_maximalAtlas he) (e a₀) hz₀
    (by rw [e.left_inv hea]; exact hLU ha₀)
  obtain ⟨V, hV, hzV, hAV, -⟩ := hT
  replace hT := hconv e (IsManifold.subset_maximalAtlas he) (e a₀) hz₀
    (by rw [e.left_inv hea]; exact hLU ha₀)
  set Γ : ι → (a : X) → TangentSpace (𝓡 n) a →L[ℝ] TangentSpace (𝓡 n) a →L[ℝ] ℝ := fun i a =>
    comapForm (F i) (h i) a + χ a • (gH.inner a - comapForm (F i) (h i) a) with hΓ
  have hΓ' : ∀ i a u v, Γ i a u v =
      (1 - χ a) * comapForm (F i) (h i) a u v + χ a * gH.inner a u v := fun i a u v => by
    show comapForm (F i) (h i) a u v + χ a * (gH.inner a u v - comapForm (F i) (h i) a u v) = _
    ring
  set U' := e.target ∩ e.symm ⁻¹' U ∩ V
  have hU' : IsOpen U' := (e.isOpen_inter_preimage_symm hU).inter hV
  have hzU' : e a₀ ∈ U' := ⟨⟨hz₀, by rw [mem_preimage, e.left_inv hea]; exact hLU ha₀⟩, hzV⟩
  have hs : ContDiffOn ℝ ∞ (χ ∘ e.symm) e.target := Global.contDiffOn_comp_symm he hχ
  have hg := contDiffOn_chartMetric gH he
  have hmet : ∀ᶠ i in l, IsMetricOn (chartMetric (Γ i) e) U' := by
    filter_upwards [hAV, hlow] with i hA hp
    refine ⟨hU', ?_, fun z u v => ?_, fun z hz u hu => ?_⟩
    · have hsub : U' ⊆ e.target := fun z hz => hz.1.1
      refine ((hA.mono inter_subset_right).add ((hs.mono hsub).smul ((hg.mono hsub).sub
        (hA.mono inter_subset_right)))).congr fun z _ => ?_
      exact chartMetric_blend _ _ _ χ e z (hΓ' i _)
    · refine (hΓ' i _ _ _).trans (Eq.trans ?_ (hΓ' i _ _ _).symm)
      exact congrArg₂ (fun p q : ℝ => (1 - χ (e.symm z)) * p + χ (e.symm z) * q)
        ((h i).symm (F i (e.symm z)) _ _) (gH.symm (e.symm z) _ _)
    · have hne : mfderiv (𝓡 n) (𝓡 n) e.symm z u ≠ 0 := fun h0 => hu
        (((mdifferentiable_of_mem_atlas (I := 𝓡 n) he).symm.mfderiv_injective hz.1.1)
          (h0.trans (map_zero _).symm))
      exact (blend_pos (h01 _) (hp _ hz.1.2 _ hne) (gH.pos _ _ hne)).trans_eq (hΓ' i _ _ _).symm
  have hconvΓ : TendstoNear l (fun i => chartMetric (Γ i) e) (chartMetric gH.inner e) (e a₀) := by
    refine (((hT.prodMk ((tendstoNear_const e.open_target hz₀ hs).prodMk
      (tendstoNear_const e.open_target hz₀ hg))).comp isOpen_univ
      (Φ := fun p : Coord.Form n × ℝ × Coord.Form n => p.1 + p.2.1 • (p.2.2 - p.1))
      ?_ (mem_univ _))).congr (hU'.mem_nhds hzU')
      (Eventually.of_forall fun i z _ => chartMetric_blend _ _ _ χ e z (hΓ' i _))
      fun z _ => ?_
    · exact (contDiff_fst.add ((contDiff_fst.comp contDiff_snd).smul
        ((contDiff_snd.comp contDiff_snd).sub contDiff_fst))).contDiffOn
    · simp
  have hgm : IsMetricOn (chartMetric gH.inner e) U' :=
    { isMetricOn_chartMetric gH he with
      isOpen := hU'
      contDiffOn := hg.mono fun z hz => hz.1.1
      pos := fun z hz => (isMetricOn_chartMetric gH he).pos z hz.1.1 }
  have hlim : ∀ᶠ p in l ×ˢ 𝓝 (e a₀),
      c - ε ≤ Coord.scal (chartMetric (Γ p.1) e) p.2 ∧ p.2 ∈ U' := by
    have h0 : c ≤ Coord.scal (chartMetric gH.inner e) (e a₀) :=
      Global.scal_eq gH he hea ▸ hc a₀ (hLU ha₀)
    refine (((Coord.tendstoNear_scal hconvΓ hmet hgm hzU').tendsto_prod).eventually
      (Ioi_mem_nhds (show c - ε < Coord.scal (chartMetric gH.inner e) (e a₀) by linarith))).and
      (tendsto_snd.eventually (hU'.mem_nhds hzU')) |>.mono fun p hp => ⟨le_of_lt hp.1, hp.2⟩
  filter_upwards [(tendsto_id.prodMap (e.continuousAt hea)).eventually hlim,
    (hF.and hmet).prod_inl _, tendsto_snd.eventually (e.open_source.mem_nhds hea)]
    with p hp hi hps g' hg'
  obtain ⟨hle, hpU⟩ : c - ε ≤ Coord.scal (chartMetric (Γ p.1) e) (e p.2) ∧ e p.2 ∈ U' := hp
  have hpa : p.2 ∈ U := by simpa [e.left_inv hps] using hpU.1.2
  have he' := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (F p.1 p.2)
  have hl : e.symm (e p.2) = p.2 := e.left_inv hps
  obtain ⟨hτ, hq⟩ := pullsBackNear_chartMetric_comap (Γ p.1) g'.inner (f := F p.1) he he'
    hpU.1.1 (by rw [hl]; exact mem_chart_source _ _) hU hpU.1.2 hi.1
    fun x hx v w => ((hΓ' _ _ _ _).trans (hg' x hx v w).symm)
  have hval : (chartAt (EuclideanSpace ℝ (Fin n)) (F p.1 p.2) ∘ F p.1 ∘ e.symm) (e p.2) =
      Global.chartPt (F p.1 p.2) := by
    simp only [comp_apply, hl]
    rfl
  have hsc := Coord.scal_pullback hi.2 (isMetricOn_chartMetric g' he') hpU
    (by rw [hval]; exact (chartAt _ _).map_source (mem_chart_source _ _))
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hq
  rw [hval] at hsc
  exact hle.trans_eq hsc

/-- **The grafted metrics.** Let embeddings `F i` of `U` pull `h i` back to forms that tend to
`gH`, and let the scalar curvature of `gH` be at least `c` and that of `h i` be eventually almost
so.  Then for a neighbourhood `W` of a compact `K ⊆ U` there are eventually metrics that are as
close to `h i` as wished, of scalar curvature almost at least `c`, for which `F i` is an isometry
on `W`. -/
theorem exists_graft_isometric [T2Space X] [SecondCountableTopology X] [T2Space M] (hU : IsOpen U)
    (hΦ : ∀ᶠ i in l, ∃ Φ : OpenPartialHomeomorph X M, ⇑Φ = F i ∧ Φ.source = U ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ ε > 0, ∀ᶠ i in l, ∀ a ∈ U, ∀ v : TangentSpace (𝓡 n) a,
      (h i).inner (F i a) (mfderiv (𝓡 n) (𝓡 n) (F i) a v) (mfderiv (𝓡 n) (𝓡 n) (F i) a v) ∈
        Icc ((1 - ε) * gH.inner a v v) ((1 + ε) * gH.inner a v v))
    (hconv : ∀ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X, ∀ z ∈ e.target, e.symm z ∈ U →
      TendstoNear l (fun i => chartMetric (comapForm (F i) (h i)) e) (chartMetric gH.inner e) z)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) {c : ℝ}
    (hh : ∀ ε > 0, ∀ᶠ i in l, ∀ y, c - ε ≤ Global.scal (h i) y)
    (hH : ∀ a ∈ U, c ≤ Global.scal gH a) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∀ ε > 0, ∀ C > 1, ∀ᶠ i in l,
      ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
        (∀ y, c - ε ≤ Global.scal g' y) ∧
        (∀ y (v : TangentSpace (𝓡 n) y), g'.inner y v v ≤ C ^ 2 * (h i).inner y v v ∧
          (h i).inner y v v ≤ C ^ 2 * g'.inner y v v) ∧
        ∀ a ∈ W, ∀ u v, comapForm (F i) g' a u v = gH.inner a u v := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  obtain ⟨L₁, hL₁, hKL₁, hL₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨L, hL, hL₁L, hLU⟩ := exists_compact_between hL₁ hU hL₁U
  obtain ⟨χ, hχ0, hχ1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 n)
    isOpen_interior.isClosed_compl hL₁.isClosed
    (disjoint_compl_left_iff_subset.2 hL₁L)
  refine ⟨interior L₁, isOpen_interior, hKL₁, interior_subset.trans hL₁U,
    fun ε hε C hC => ?_⟩
  have hC2 : 1 < C ^ 2 := one_lt_pow₀ hC two_ne_zero
  set δ := 1 - (C ^ 2)⁻¹ with hδ
  have hδ0 : 0 < δ := by rw [hδ, sub_pos]; exact inv_lt_one_of_one_lt₀ hC2
  have hlow : ∀ᶠ i in l, ∀ a ∈ U, ∀ v : TangentSpace (𝓡 n) a, v ≠ 0 →
      0 < comapForm (F i) (h i) a v v := by
    filter_upwards [hiso (1 / 2) one_half_pos] with i hi a ha v hv
    exact lt_of_lt_of_le (mul_pos (by norm_num) (gH.pos a v hv)) (hi a ha v).1
  have hsm : ∀ᶠ i in l, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (F i) U := by
    filter_upwards [hΦ] with i ⟨Φ, hF, hs, hΦs, _⟩
    rw [← hF, ← hs]
    exact hΦs
  filter_upwards [hΦ, hiso δ hδ0, hh ε hε, eventually_le_scal_graft gH h hU hsm hlow hconv
    χ.contMDiff h01 hL hLU hε hH] with i ⟨Φ, hF, hs, hΦs, hΦt⟩ hi hhi hscal
  obtain ⟨g', hoff, hon⟩ := exists_graft gH (h i) hΦs hΦt χ.contMDiff h01 hL (hs ▸ hLU)
    fun a ha => hχ0 fun ha' => ha (interior_subset ha')
  rw [hs] at hon
  refine ⟨g', fun y => ?_, fun y v => ?_, fun a ha u v => ?_⟩
  · by_cases hy : y ∈ Φ '' L
    · obtain ⟨a, ha, rfl⟩ := hy
      rw [hF]
      exact hscal g' (fun a ha u v => by simpa only [hF] using hon a ha u v) a ha
    · have hcl : IsClosed (Φ '' L) :=
        (hL.image_of_continuousOn (Φ.continuousOn.mono (hs ▸ hLU))).isClosed
      rw [scal_congr_of_eventuallyEq g' (h i)
        (Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds hy) fun z hz => hoff z hz)]
      exact hhi y
  · by_cases hy : y ∈ Φ '' L
    · obtain ⟨a, ha, rfl⟩ := hy
      have hmd : Φ.MDifferentiable (𝓡 n) (𝓡 n) :=
        ⟨hΦs.mdifferentiableOn (by simp), hΦt.mdifferentiableOn (by simp)⟩
      obtain ⟨w, rfl⟩ := (hmd.mfderiv_bijective (hs.symm ▸ hLU ha)).surjective v
      have hw := hi a (hLU ha) w
      rw [← hF] at hw
      have hon' := hon a (hLU ha) w w
      change g'.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a w) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
        (1 - χ a) * (h i).inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a w)
          (mfderiv (𝓡 n) (𝓡 n) Φ a w) + χ a * gH.inner a w w at hon'
      rw [hon']
      exact blend_bounds hC2 (h01 a) (Global.inner_apply_self_nonneg (h := gH) a w) hw
    · rw [hoff y hy]
      have : 0 ≤ (h i).inner y v v := Global.inner_apply_self_nonneg (h := h i) y v
      constructor <;> nlinarith
  · have h1 : χ a = 1 := hχ1 (interior_subset ha)
    have := hon a (hL₁U (interior_subset ha)) u v
    rw [h1, hF] at this
    simpa using this

end Riemannian
