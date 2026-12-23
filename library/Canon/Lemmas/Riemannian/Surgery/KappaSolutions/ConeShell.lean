/-
A flat cone over an interval is developed from a round shell of Euclidean space.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Riemannian.ConstantCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeChart
import Canon.Lemmas.Topology.GermContinuation

/-!
# Flat cones over an interval

Let `g` be a flat metric on a connected manifold `M` and `f : M → I` into an open interval of
positive numbers, proper over compact intervals, with `Hess f = g` and `|df|² = 2 f`.  Near each
point there is an isometry into Euclidean space with `f = |x|² / 2`, and two differ by an
orthogonal map.  The shell `|x|² / 2 ∈ I` is simply connected in dimension at least three, so
the inverse charts continue to a local isometry `D` of the shell onto `M`.

* `Riemannian.FlatCone.exists_developing`: the local isometry of the shell onto `M`.
* `Riemannian.FlatCone.exists_fixed_of_det_pos`: a rotation of space has an axis.
-/

open Set Metric Filter Function Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Riemannian.Coord (Space)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.FlatCone

variable {n : ℕ}

/-- The round shell of the points with `|x|² / 2` in `I`. -/
def shell (n : ℕ) (I : Set ℝ) : Set (Space n) :=
  {x | ‖x‖ ^ 2 / 2 ∈ I}

/-- The shell is open. -/
theorem isOpen_shell {I : Set ℝ} (hI : IsOpen I) : IsOpen (shell n I) :=
  hI.preimage (by fun_prop : Continuous fun x : (Space n) => ‖x‖ ^ 2 / 2)

/-- The shell of dimension at least three over an interval of positive numbers is simply
connected. -/
theorem simplyConnectedSpace_shell {I : Set ℝ} (hn : 3 ≤ n) (hIc : I.OrdConnected)
    (hI0 : I ⊆ Ioi 0) (hne : I.Nonempty) : SimplyConnectedSpace (shell n I) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let J : Set ℝ := {r | 0 < r ∧ r ^ 2 / 2 ∈ I}
  have hJ : J.OrdConnected := ⟨fun r hr s hs t ht =>
    ⟨hr.1.trans_le ht.1, hIc.out hr.2 hs.2
      ⟨by nlinarith [hr.1, ht.1], by nlinarith [hr.1.trans_le ht.1, ht.2]⟩⟩⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (by omega)
  have : ContractibleSpace J := hJ.convex.contractibleSpace <| by
    obtain ⟨c, hc⟩ := hne
    exact ⟨√(2 * c), Real.sqrt_pos.2 (by linarith [show 0 < c from hI0 hc]), by
      rwa [Real.sq_sqrt (by linarith [show 0 < c from hI0 hc]), mul_div_cancel_left₀ c two_ne_zero]⟩
  have : SimplyConnectedSpace J := SimplyConnectedSpace.ofContractible _
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × J) :=
    SimplyConnectedSpace.prod
  have hne0 : ∀ x : shell (k + 1) I, ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 0 := fun x h => by
    have := hI0 x.2
    rw [h] at this
    norm_num at this
  let e : shell (k + 1) I ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × J :=
    { toFun := fun x => (⟨‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
            (x : EuclideanSpace ℝ (Fin (k + 1))), by
          simp [norm_smul, inv_mul_cancel₀ (hne0 x)]⟩,
        ⟨‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖,
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hne0 x)), x.2⟩)
      invFun := fun p => ⟨(p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin (k + 1))), by
        have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
        show _ ∈ I
        rw [norm_smul, h1, mul_one, Real.norm_of_nonneg p.2.2.1.le]
        exact p.2.2.2⟩
      left_inv := fun x => Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ (hne0 x)])
      right_inv := fun p => by
        have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
        have h2 : 0 < (p.2 : ℝ) := p.2.2.1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
          simp [norm_smul, h1, abs_of_pos h2, smul_smul, inv_mul_cancel₀ h2.ne']
      continuous_toFun := by
        refine .prodMk (.subtype_mk ?_ _) (.subtype_mk (by fun_prop) _)
        exact ((continuous_norm.comp continuous_subtype_val).inv₀ hne0).smul continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)} {f : M → ℝ} {D D' : Space n → M}
  {z : Space n}

/-- The hypotheses of a flat cone: `g` is flat, `f` is smooth, `Hess f = g` and `|df|² = 2 f`. -/
structure IsFlatCone (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)) (f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
  /-- The metric is flat. -/
  flat : ∀ e ∈ atlas (Space n) M, ∀ y ∈ e.target, ∀ u v w,
    curvature (chartMetric g.inner e) y u v w = 0
  /-- The Hessian of the function is the metric. -/
  hess_eq : ∀ e ∈ atlas (Space n) M, ∀ y ∈ e.target, ∀ i j,
    Coord.hess (chartMetric g.inner e) (fun z => f (e.symm z)) i j y =
      Coord.gram (chartMetric g.inner e) y i j
  /-- The square of the differential is twice the function. -/
  gradInner_eq : ∀ e ∈ atlas (Space n) M, ∀ y ∈ e.target,
    Coord.gradInner (chartMetric g.inner e) (fun z => f (e.symm z)) (fun z => f (e.symm z)) y =
      2 * f (e.symm y)

/-- Near `z` the map `D` from Euclidean space is a smooth isometry with `f ∘ D = |x|² / 2`. -/
def IsConeMap (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)) (f : M → ℝ) (D : (Space n) → M) (z : Space n) : Prop :=
  ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 n) (𝓡 n) ∞ D y ∧ f (D y) = ‖y‖ ^ 2 / 2 ∧ ∀ v w : Space n,
    g.inner (D y) (mfderiv (𝓡 n) (𝓡 n) D y v) (mfderiv (𝓡 n) (𝓡 n) D y w) = ⟪v, w⟫

/-- A chart into Euclidean space that is an isometry and takes `f` to `|x|² / 2`. -/
def IsConeChart (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)) (f : M → ℝ)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Space n) ∞) : Prop :=
  ∀ p ∈ Φ.source, f p = ‖Φ p‖ ^ 2 / 2 ∧ ∀ v w : Space n,
    ⟪(mfderiv (𝓡 n) (𝓡 n) Φ p v : Space n), mfderiv (𝓡 n) (𝓡 n) Φ p w⟫ = g.inner p v w

/-- The property depends only on the germ. -/
theorem IsConeMap.congr (h : IsConeMap g f D z) (he : D =ᶠ[𝓝 z] D') : IsConeMap g f D' z := by
  filter_upwards [h, he.eventually_nhds] with y hy hey
  have hey' : D =ᶠ[𝓝 y] D' := hey
  refine ⟨hy.1.congr_of_eventuallyEq hey'.symm, ?_, fun v w => ?_⟩
  · rw [← hey'.self_of_nhds]
    exact hy.2.1
  · rw [← hey'.mfderiv_eq, ← hey'.self_of_nhds]
    exact hy.2.2 v w

/-- A cone map is continuous. -/
theorem IsConeMap.continuousAt (h : IsConeMap g f D z) : ContinuousAt D z :=
  h.self_of_nhds.1.continuousAt

/-- Read in a cone chart a cone map is orthogonal. -/
theorem IsConeMap.exists_eq_linearIsometryEquiv (h : IsConeMap g f D z)
    {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Space n) ∞} (hΦ : IsConeChart g f Φ)
    (hz : D z ∈ Φ.source) :
    ∃ O : Space n ≃ₗᵢ[ℝ] Space n, ∀ᶠ y in 𝓝 z, D y ∈ Φ.source ∧ Φ (D y) = O y := by
  have hs : ∀ᶠ y in 𝓝 z, D y ∈ Φ.source :=
    h.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hz)
  obtain ⟨O, hO⟩ := exists_linearIsometryEquiv (h := fun y => Φ (D y)) (z := z) (by
    filter_upwards [h, hs] with y hy hys
    have hΦy : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ (D y) :=
      Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hys)
    have h1 := mfderiv_comp y (hΦy.mdifferentiableAt (by simp))
      (hy.1.mdifferentiableAt (by simp))
    refine ⟨contMDiffAt_iff_contDiffAt.1 (hΦy.comp y hy.1), ?_, fun u v => ?_⟩
    · have h2 : ‖Φ (D y)‖ ^ 2 = ‖y‖ ^ 2 := by linarith [(hΦ _ hys).1, hy.2.1]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
    · have key : ∀ u : Space n, fderiv ℝ (fun y => Φ (D y)) y u =
          mfderiv (𝓡 n) (𝓡 n) Φ (D y) (mfderiv (𝓡 n) (𝓡 n) D y u) := fun u => by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun L : Space n →L[ℝ] Space n => L u) h1
      rw [key u, key v]
      exact ((hΦ _ hys).2 _ _).trans (hy.2.2 u v))
  exact ⟨O, hs.and hO⟩

/-- A cone chart inverted and composed with an orthogonal map is a cone map. -/
theorem isConeMap_symm_comp {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Space n) ∞}
    (hΦ : IsConeChart g f Φ) (O : Space n ≃ₗᵢ[ℝ] Space n) (hz : O z ∈ Φ.target) :
    IsConeMap g f (fun y => Φ.symm (O y)) z := by
  filter_upwards [O.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hz)]
    with y hy
  have hOs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ O y :=
    (O.toContinuousLinearEquiv : Space n →L[ℝ] Space n).contDiff.contMDiff.contMDiffAt
  have hΦy : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ.symm (O y) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hy)
  have hp : Φ.symm (O y) ∈ Φ.source := Φ.map_target hy
  have hid : (Φ ∘ Φ.symm) =ᶠ[𝓝 (O y)] id :=
    eventually_of_mem (Φ.open_target.mem_nhds hy) fun b hb => Φ.right_inv hb
  refine ⟨hΦy.comp y hOs, ?_, fun v w => ?_⟩
  · rw [(hΦ _ hp).1, show Φ (Φ.symm (O y)) = O y from Φ.right_inv hy, O.norm_map]
  have key : ∀ u : Space n, mfderiv (𝓡 n) (𝓡 n) Φ (Φ.symm (O y))
      (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ.symm (O y)) y u) = O u := fun u => by
    have h1 := mfderiv_comp y (hΦy.mdifferentiableAt (by simp))
      (hOs.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (O y) (Φ.mdifferentiableAt (by simp) hp)
      (hΦy.mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id] at h2
    have h3 : mfderiv (𝓡 n) (𝓡 n) O y u = O u := by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : Space n →L[ℝ] Space n => L u)
        (O.toContinuousLinearEquiv : Space n →L[ℝ] Space n).fderiv
    refine Eq.trans
      (congrArg (fun L : Space n →L[ℝ] Space n => mfderiv (𝓡 n) (𝓡 n) Φ _ (L u)) h1) ?_
    exact (congrArg (fun L : Space n →L[ℝ] Space n => L (mfderiv (𝓡 n) (𝓡 n) O y u))
      h2).symm.trans h3
  refine ((hΦ _ hp).2 _ _).symm.trans ?_
  rw [key v, key w]
  exact O.inner_map_map v w

/-- Orthogonal maps that agree near a point are equal. -/
theorem eq_of_eventually_eq {O O' : Space n ≃ₗᵢ[ℝ] Space n} (h : ∀ᶠ y in 𝓝 z, O y = O' y) :
    O = O' := by
  let L : Space n →L[ℝ] Space n := O.toContinuousLinearEquiv
  let L' : Space n →L[ℝ] Space n := O'.toContinuousLinearEquiv
  have : L = L' := (L.hasFDerivAt (x := z)).unique
    ((L'.hasFDerivAt (x := z)).congr_of_eventuallyEq h)
  exact LinearIsometryEquiv.ext fun u => congrArg (fun A : Space n →L[ℝ] Space n => A u) this

/-- **Cone charts.** A flat cone has a cone chart about each point. -/
theorem IsFlatCone.exists_coneChart (hC : IsFlatCone g f) (q : M) :
    ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Space n) ∞, q ∈ Φ.source ∧ IsConeChart g f Φ := by
  set e := chartAt (Space n) q
  have he : e ∈ atlas (Space n) M := chart_mem_atlas (Space n) q
  have hm := isMetricOn_chartMetric g he
  have hφ : ContDiffOn ℝ ∞ (fun z => f (e.symm z)) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hC.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))
  obtain ⟨r, hr, hrU, F, hF, hF'⟩ := exists_isometry hm (hC.flat e he) hφ
    (fun y hy => hess_apply hm hy hφ (hC.hess_eq e he y hy))
    (fun y hy => (sharp_apply hm hy).trans (hC.gradInner_eq e he y hy))
    (e.map_source (mem_chart_source (Space n) q))
  let V : Set M := e.source ∩ e ⁻¹' ball (e q) r
  have hVo : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hqV : q ∈ V := ⟨mem_chart_source (Space n) q, mem_ball_self hr⟩
  have hFs : ∀ p ∈ V, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F ∘ e) p := fun p hp =>
    (hF.contDiffAt (isOpen_ball.mem_nhds hp.2)).contMDiffAt.comp p
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hp.1)
  have hinner : ∀ p ∈ V, ∀ v w : Space n, ⟪(mfderiv (𝓡 n) (𝓡 n) (F ∘ e) p v : Space n),
      mfderiv (𝓡 n) (𝓡 n) (F ∘ e) p w⟫ = g.inner p v w := fun p hp v w => by
    have key : ∀ u : Space n, mfderiv (𝓡 n) (𝓡 n) (F ∘ e) p u =
        fderiv ℝ F (e p) (mfderiv (𝓡 n) (𝓡 n) e p u) := fun u => by
      refine (mfderiv_comp_apply p
        ((hF.contDiffAt (isOpen_ball.mem_nhds hp.2)).differentiableAt
          (by simp)).mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
          hp.1).mdifferentiableAt (n := ∞) (by simp)) u).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
    rw [key v, key w]
    exact ((hF' _ hp.2).2 _ _).trans (chartMetric_apply_mfderiv g he hp.1 v w)
  have hbij : Bijective (mfderiv (𝓡 n) (𝓡 n) (F ∘ e) q) := by
    let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) (F ∘ e) q
    have hinj : Injective (A : Space n →ₗ[ℝ] Space n) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra h0
      have h1 := hinner q hqV v v
      rw [show mfderiv (𝓡 n) (𝓡 n) (F ∘ e) q v = (0 : Space n) from hv] at h1
      exact (g.pos q v h0).ne ((inner_zero_left (0 : Space n)).symm.trans h1)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (A : Space n →ₗ[ℝ] Space n)) hinj⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hVo.mem_nhds hqV) hFs) hbij
  let e' := Φ.toOpenPartialHomeomorph.restrOpen V hVo
  let Φ' : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Space n) ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨Φ', ⟨hqΦ, hqV⟩, fun p hp => ?_⟩
  have hev : (F ∘ e) =ᶠ[𝓝 p] Φ := eventually_of_mem (Φ.open_source.mem_nhds hp.1) hΦ
  refine ⟨?_, fun v w => ?_⟩
  · show f p = ‖Φ p‖ ^ 2 / 2
    rw [← hev.self_of_nhds]
    exact (congrArg f (e.left_inv hp.2.1)).symm.trans ((hF' _ hp.2.2).1)
  · have := hinner p hp.2 v w
    rw [hev.mfderiv_eq] at this
    exact this

/-- Two cone maps with one germ at a point of a preconnected set agree on the set. -/
theorem IsFlatCone.eqOn_of_isConeMap [T2Space M] (hC : IsFlatCone g f) {U : Set (Space n)}
    (hU : IsPreconnected U) (hD : ∀ y ∈ U, IsConeMap g f D y)
    (hD' : ∀ y ∈ U, IsConeMap g f D' y) {y₀ : Space n} (hy₀ : y₀ ∈ U) (h : D =ᶠ[𝓝 y₀] D') :
    EqOn D D' U := by
  suffices hs : U ⊆ {y | D =ᶠ[𝓝 y] D'} from fun y hy => (hs hy).self_of_nhds
  refine hU.subset_of_closure_inter_subset ?_ ⟨y₀, hy₀, h⟩ ?_
  · exact isOpen_iff_mem_nhds.2 fun y hy => (eventually_eventually_nhds.2 hy :)
  rintro w ⟨hwc, hwU⟩
  have hfw : D w = D' w := by
    by_contra hne
    obtain ⟨P, Q, hP, hQ, hfP, hfQ, hPQ⟩ := t2_separation hne
    obtain ⟨a, ⟨haP, haQ⟩, ha⟩ := mem_closure_iff_nhds.1 hwc _
      (inter_mem ((hD w hwU).continuousAt.preimage_mem_nhds (hP.mem_nhds hfP))
        ((hD' w hwU).continuousAt.preimage_mem_nhds (hQ.mem_nhds hfQ)))
    have ha' : D a = D' a := (ha : D =ᶠ[𝓝 a] D').eq_of_nhds
    exact Set.disjoint_left.1 hPQ (show D a ∈ P from haP) (ha' ▸ haQ)
  obtain ⟨Φ, hwΦ, hΦ⟩ := hC.exists_coneChart (D w)
  obtain ⟨O, hO⟩ := (hD w hwU).exists_eq_linearIsometryEquiv hΦ hwΦ
  obtain ⟨O', hO'⟩ := (hD' w hwU).exists_eq_linearIsometryEquiv hΦ (hfw ▸ hwΦ)
  obtain ⟨N, hN, hNo, hwN⟩ := _root_.eventually_nhds_iff.1 (hO.and hO')
  obtain ⟨a, haN, ha⟩ := mem_closure_iff_nhds.1 hwc N (hNo.mem_nhds hwN)
  have hOO : O = O' := eq_of_eventually_eq (z := a) (by
    filter_upwards [(ha : D =ᶠ[𝓝 a] D'), hNo.mem_nhds haN] with y hy hyN
    rw [← (hN y hyN).1.2, ← (hN y hyN).2.2, hy])
  show D =ᶠ[𝓝 w] D'
  filter_upwards [hO, hO'] with y hy hy'
  exact Φ.toPartialEquiv.injOn hy.1 hy'.1 (hy.2.trans (hOO ▸ hy'.2.symm))

/-- Cone charts of a uniform size about the points of a compact set. -/
theorem IsFlatCone.exists_uniform_coneChart (hC : IsFlatCone g f) {K : Set M}
    (hK : IsCompact K) :
    ∃ r > 0, ∀ p ∈ K, ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Space n) ∞,
      p ∈ Φ.source ∧ IsConeChart g f Φ ∧ ball (Φ p) r ⊆ Φ.target := by
  choose Φ hq hΦ using hC.exists_coneChart
  have hR : ∀ q, ∃ ρ > 0, ball (Φ q q) ρ ⊆ (Φ q).target := fun q =>
    Metric.isOpen_iff.1 (Φ q).open_target _ ((Φ q).map_source (hq q))
  choose ρ hρ hball using hR
  let O : M → Set M := fun q => (Φ q).source ∩ Φ q ⁻¹' ball (Φ q q) (ρ q / 2)
  have hO : ∀ q, O q ∈ 𝓝 q := fun q =>
    ((Φ q).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hq q, mem_ball_self (half_pos (hρ q))⟩
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover O fun q _ => hO q
  obtain ⟨r, hr, hrle⟩ : ∃ r > 0, ∀ q ∈ t, r ≤ ρ q / 2 := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by simp [h] at hq⟩
    · exact ⟨t.inf' h fun q => ρ q / 2, (Finset.lt_inf'_iff h).2 fun q _ => half_pos (hρ q),
        fun q hq => Finset.inf'_le _ hq⟩
  refine ⟨r, hr, fun p hp => ?_⟩
  obtain ⟨q, hqt, hp1, hp2⟩ := mem_iUnion₂.1 (ht hp)
  refine ⟨Φ q, hp1, hΦ q, fun y hy => hball q ?_⟩
  have h1 := dist_triangle y (Φ q p) (Φ q q)
  have h2 := hrle q hqt
  rw [mem_ball] at hy ⊢
  have h3 : dist (Φ q p) (Φ q q) < ρ q / 2 := hp2
  linarith

variable [T2Space M] [ConnectedSpace M]

/-- **The developing map of a flat cone.** -/
theorem IsFlatCone.exists_developing (hC : IsFlatCone g f) (hn : 3 ≤ n) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : I.OrdConnected) (hI0 : I ⊆ Ioi 0) (hrange : ∀ p, f p ∈ I)
    (hproper : ∀ s ∈ I, ∀ t ∈ I, IsCompact (f ⁻¹' Icc s t)) :
    ∃ D : (Space n) → M, (∀ x ∈ shell n I, IsConeMap g f D x) ∧
      D '' shell n I = univ := by
  set S := shell n I
  have hSo : IsOpen S := isOpen_shell hIo
  have := simplyConnectedSpace_shell hn hIc hI0 ⟨_, hrange (Classical.arbitrary M)⟩
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  obtain ⟨q⟩ := (inferInstance : Nonempty M)
  let ext : (S → M) → (Space n) → M := fun φ x => open scoped Classical in
    if h : x ∈ S then φ ⟨x, h⟩ else q
  have hext : ∀ (φ : S → M) (z : S), ext φ z = φ z := fun φ z => dif_pos z.2
  have hev : ∀ (φ φ' : S → M) (z : S), φ =ᶠ[𝓝 z] φ' ↔ ext φ =ᶠ[𝓝 (z : Space n)] ext φ' := by
    intro φ φ' z
    rw [← hSo.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    exact eventually_congr (Eventually.of_forall fun w => by rw [hext, hext]) |>.trans
      eventually_map.symm
  obtain ⟨Φ₀, hqΦ, hΦ₀⟩ := hC.exists_coneChart q
  have hx₀ : Φ₀ q ∈ S := by
    show _ ∈ I
    rw [← (hΦ₀ q hqΦ).1]
    exact hrange q
  have h₀ : IsConeMap g f (ext fun w : S => Φ₀.symm (w : Space n)) (Φ₀ q) := by
    refine (isConeMap_symm_comp hΦ₀ (LinearIsometryEquiv.refl ℝ (Space n)) (z := Φ₀ q)
      (Φ₀.map_source hqΦ)).congr ?_
    filter_upwards [hSo.mem_nhds hx₀] with x hx
    simp [ext, hx]
  obtain ⟨F, hF, -⟩ := GermContinuation.exists_continuation (X := S)
    (P := fun z φ => IsConeMap g f (ext φ) (z : Space n))
    (fun z φ φ' he h => h.congr ((hev φ φ' z).1 he))
    (fun x₀ => by
      set c := ‖(x₀ : Space n)‖ ^ 2 / 2
      obtain ⟨δ, hδ, hδI⟩ := (Metric.nhds_basis_closedBall (x := c)).mem_iff.1
        (hIo.mem_nhds (show c ∈ I from x₀.2))
      rw [Real.closedBall_eq_Icc] at hδI
      obtain ⟨r, hr, hchart⟩ := hC.exists_uniform_coneChart
        (hproper (c - δ) (hδI ⟨le_rfl, by linarith⟩) (c + δ) (hδI ⟨by linarith, le_rfl⟩))
      obtain ⟨ρ, hρ, hρI⟩ : ∃ ρ > 0, ∀ y ∈ ball (x₀ : Space n) ρ,
          c - δ < ‖y‖ ^ 2 / 2 ∧ ‖y‖ ^ 2 / 2 < c + δ :=
        Metric.eventually_nhds_iff_ball.1 ((isOpen_Ioo.preimage
          (by fun_prop : Continuous fun y : (Space n) => ‖y‖ ^ 2 / 2)).mem_nhds
            ⟨show _ < c by linarith, show c < _ by linarith⟩)
      set B := ball (x₀ : Space n) (min ρ (r / 2))
      have hBS : B ⊆ S := fun y hy => by
        obtain ⟨h1, h2⟩ := hρI y (ball_subset_ball (min_le_left _ _) hy)
        exact hδI ⟨h1.le, h2.le⟩
      refine ⟨Subtype.val ⁻¹' B, isOpen_ball.preimage continuous_subtype_val,
        mem_ball_self (lt_min hρ (half_pos hr)), fun y hy φ hφ => ?_,
        fun φ φ' hφ hφ' y hy he => ?_⟩
      · have hyK : ext φ y ∈ f ⁻¹' Icc (c - δ) (c + δ) := by
          obtain ⟨h1, h2⟩ := hρI y (ball_subset_ball (min_le_left _ _) hy)
          rw [mem_preimage, hφ.self_of_nhds.2.1]
          exact ⟨h1.le, h2.le⟩
        obtain ⟨Φ, hyΦ, hΦ, hball⟩ := hchart _ hyK
        obtain ⟨O, hO⟩ := hφ.exists_eq_linearIsometryEquiv hΦ hyΦ
        have hmem : ∀ w ∈ B, O w ∈ Φ.target := fun w hw => by
          refine hball ?_
          rw [mem_ball, hO.self_of_nhds.2, O.dist_map]
          have h1 : dist w (x₀ : Space n) < r / 2 := hw.out.trans_le (min_le_right _ _)
          have h2 : dist (y : Space n) (x₀ : Space n) < r / 2 :=
            (mem_ball.1 hy).trans_le (min_le_right _ _)
          linarith [dist_triangle w (x₀ : Space n) y, dist_comm (x₀ : Space n) y]
        have hg : ∀ w : S, ext (fun w : S => Φ.symm (O (w : Space n))) =ᶠ[𝓝 (w : Space n)]
            fun x => Φ.symm (O x) := fun w => by
          filter_upwards [hSo.mem_nhds w.2] with x hx
          simp [ext, hx]
        refine ⟨fun w => Φ.symm (O (w : Space n)), ?_, fun w hw =>
          (isConeMap_symm_comp hΦ O (hmem w hw)).congr (hg w).symm⟩
        refine (hev _ _ y).2 ?_
        filter_upwards [hg y, hO] with x hx hx'
        rw [hx, ← hx'.2]
        exact Φ.left_inv hx'.1
      · intro w hw
        rw [← hext φ w, ← hext φ' w]
        exact hC.eqOn_of_isConeMap (U := B) (convex_ball _ _).isPreconnected
          (fun p hp => hφ ⟨p, hBS hp⟩ hp) (fun p hp => hφ' ⟨p, hBS hp⟩ hp) hy
          ((hev φ φ' y).1 he) hw)
    (x₀ := ⟨Φ₀ q, hx₀⟩) (f₀ := fun w : S => Φ₀.symm (w : Space n)) h₀
  refine ⟨ext F, fun x hx => hF ⟨x, hx⟩, ?_⟩
  -- each chart neighbourhood is inside or outside the image
  have hstep : ∀ p, ∃ W ∈ 𝓝 p, (W ∩ ext F '' S).Nonempty → W ⊆ ext F '' S := fun p => by
    obtain ⟨Φ, hpΦ, hΦ⟩ := hC.exists_coneChart p
    obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hpΦ)
    refine ⟨Φ.source ∩ Φ ⁻¹' ball (Φ p) ρ,
      (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨hpΦ, mem_ball_self hρ⟩, ?_⟩
    rintro ⟨_, ⟨hys, hyb⟩, y, hy, rfl⟩
    obtain ⟨O, hO⟩ := (hF ⟨y, hy⟩).exists_eq_linearIsometryEquiv hΦ hys
    set B := ball (O.symm (Φ p)) ρ
    have hB : ∀ w ∈ B, O w ∈ ball (Φ p) ρ := fun w hw => by
      rw [mem_ball, ← O.apply_symm_apply (Φ p), O.dist_map]
      exact hw
    have hBS : B ⊆ S := fun w hw => by
      have this := (hΦ _ (Φ.map_target (hρt (hB w hw)))).1.trans (congrArg (fun t : ℝ => t ^ 2 / 2)
        ((congrArg norm (Φ.right_inv (hρt (hB w hw)))).trans (O.norm_map w)))
      show _ ∈ I
      rw [← this]
      exact hrange _
    have hyB : y ∈ B := by
      rw [mem_ball, ← O.dist_map, O.apply_symm_apply, ← hO.self_of_nhds.2]
      exact hyb
    have heq := hC.eqOn_of_isConeMap (convex_ball (O.symm (Φ p)) ρ).isPreconnected
      (fun w hw => hF ⟨w, hBS hw⟩) (fun w hw => isConeMap_symm_comp hΦ O (hρt (hB w hw))) hyB
      (by
        filter_upwards [hO] with w hw
        rw [← hw.2]
        exact (Φ.left_inv hw.1).symm)
    rintro p' ⟨hp's, hp'b⟩
    have hmem : O.symm (Φ p') ∈ B := by
      rw [mem_ball, O.symm.dist_map]
      exact hp'b
    refine ⟨O.symm (Φ p'), hBS hmem, (heq hmem).trans ?_⟩
    show Φ.symm (O (O.symm (Φ p'))) = p'
    rw [O.apply_symm_apply]
    exact Φ.left_inv hp's
  refine IsClopen.eq_univ ⟨?_, isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
    ((Set.nonempty_of_mem hx₀).image _)
  · refine ⟨isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
    obtain ⟨W, hW, hWs⟩ := hstep p
    exact mem_of_superset hW fun x hx hxr => hp (hWs ⟨x, hx, hxr⟩ (mem_of_mem_nhds hW))
  · obtain ⟨W, hW, hWs⟩ := hstep p
    exact mem_of_superset hW (hWs ⟨p, mem_of_mem_nhds hW, hp⟩)

/-- An orthogonal map of space of positive determinant fixes a nonzero vector. -/
theorem exists_fixed_of_det_pos (O : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (h : 0 < LinearMap.det (O.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)) :
    ∃ v : Space 3, v ≠ 0 ∧ O v = v := by
  let bb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set T : Space 3 →ₗ[ℝ] Space 3 := (O.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)
  set A := LinearMap.toMatrix bb bb T
  have hA : A.transpose * A = 1 := by
    ext i j
    have hcol : ∀ k l, A k l = O (EuclideanSpace.single l 1) k := fun k l => by
      simp [A, T, bb, LinearMap.toMatrix_apply]
    have := O.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol]
    rw [PiLp.inner_apply] at this
    simpa [Matrix.one_apply, EuclideanSpace.inner_single_left, mul_comm, eq_comm] using this
  have hdet : LinearMap.det T = A.det := (LinearMap.det_toMatrix bb T).symm
  have h1 : A.det = 1 := by
    have := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith [hdet ▸ h]
  have h0 : (A - 1).det = 0 := by
    have e : A.transpose * (A - 1) = -(A - 1).transpose := by
      rw [Matrix.mul_sub, hA, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one]
      abel
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_transpose, h1, one_mul, Matrix.det_neg,
      Matrix.det_transpose, Fintype.card_fin] at this
    linarith
  have h2 : LinearMap.det (T - 1) = 0 := by
    rw [← LinearMap.det_toMatrix bb, map_sub, LinearMap.toMatrix_one]
    exact h0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero h2).ne'
  exact ⟨v, hv0, sub_eq_zero.1 (show T v - v = 0 from hv)⟩

end Riemannian.FlatCone
