/-
The developing map of a complete flat manifold.
-/
import Canon.Lemmas.Riemannian.Flat.Chart
import Canon.Riemannian.Complete
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The developing map of a complete flat manifold

Let `g` be a complete flat metric on a connected manifold `M`.  A germ of a local isometry from
Euclidean space to `M` extends to every ball about its point: near a boundary point of a ball the
local isometry converges, as it does not increase distances, and is the inverse of an isometric
chart after an affine isometry.

* `Riemannian.Flat.PullsBack g f z`: near `z` the map `f` pulls `g` back to the inner product.
* `Riemannian.Flat.eqOn_of_pullsBack`: such maps are determined by a germ.
* `Riemannian.Flat.riemannianEDist_le_edist`: they do not increase distances.
* `Riemannian.Flat.exists_developing`: there is one on all of `ℝⁿ`, and it is surjective.
* `Riemannian.Flat.exists_deck`: two points of a fibre differ by an affine isometry that the map
  does not see.
-/

open Set Metric Filter MeasureTheory Manifold
open scoped ContDiff RealInnerProductSpace Topology ENNReal Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Flat

open Coord (Space)

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {f f' : EuclideanSpace ℝ (Fin n) → M} {z : EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Near `z` the map `f` from Euclidean space is smooth and pulls `g` back to the inner
product. -/
def PullsBack (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (f : Space n → M) (z : Space n) : Prop :=
  ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ∀ v w : (Space n),
    g.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) = inner ℝ v w

/-- The property depends only on the germ of the map. -/
theorem PullsBack.congr (h : PullsBack g f z) (he : f =ᶠ[𝓝 z] f') : PullsBack g f' z := by
  filter_upwards [h, he.eventually_nhds] with y hy hey
  have hey' : f =ᶠ[𝓝 y] f' := hey
  refine ⟨hy.1.congr_of_eventuallyEq hey'.symm, fun v w => ?_⟩
  rw [← hey'.mfderiv_eq, ← hey'.self_of_nhds]
  exact hy.2 v w

/-- A local isometry is continuous. -/
theorem PullsBack.continuousAt (h : PullsBack g f z) : ContinuousAt f z :=
  h.self_of_nhds.1.continuousAt

/-- An isometric chart inverted after an affine isometry is a local isometry. -/
theorem IsIsometricChart.pullsBack_symm_comp {Φ : OpenPartialHomeomorph M (Space n)}
    (hΦ : IsIsometricChart g Φ) (A : (Space n) ≃ᵃⁱ[ℝ] (Space n)) (hz : A z ∈ Φ.target) :
    PullsBack g (fun y => Φ.symm (A y)) z := by
  filter_upwards [A.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hz)]
    with y hy
  have hΦy : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ.symm (A y) :=
    hΦ.contMDiffOn_symm.contMDiffAt (Φ.open_target.mem_nhds hy)
  have hA : ContDiff ℝ ∞ (A : Space n → (Space n)) := A.contDiff
  refine ⟨hΦy.comp y hA.contMDiff.contMDiffAt, fun v w => ?_⟩
  have hd : mfderiv (𝓡 n) (𝓡 n) A y =
      (A.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap : Space n →L[ℝ] (Space n)) := by
    rw [mfderiv_eq_fderiv]
    exact (A.hasFDerivAt y).fderiv
  have h1 := mfderiv_comp y (hΦy.mdifferentiableAt (by simp))
    (hA.contMDiff.mdifferentiableAt (x := y) (by simp))
  have key : ∀ u : (Space n), mfderiv (𝓡 n) (𝓡 n) (fun y => Φ.symm (A y)) y u =
      mfderiv (𝓡 n) (𝓡 n) Φ.symm (A y) (mfderiv (𝓡 n) (𝓡 n) A y u) :=
    fun u => congrArg (fun L : Space n →L[ℝ] (Space n) => L u) h1
  rw [key v, key w]
  refine (hΦ.metric_symm_eq hy _ _).trans ?_
  rw [hd]
  exact A.linearIsometryEquiv.inner_map_map v w

/-- A local isometry after an affine isometry is a local isometry. -/
theorem PullsBack.comp_affineIsometry (A : (Space n) ≃ᵃⁱ[ℝ] (Space n)) (h : PullsBack g f (A z)) :
    PullsBack g (f ∘ A) z := by
  filter_upwards [A.continuous.continuousAt.eventually h] with y hy
  have hA : ContDiff ℝ ∞ (A : Space n → (Space n)) := A.contDiff
  refine ⟨hy.1.comp y hA.contMDiff.contMDiffAt, fun v w => ?_⟩
  have hd : mfderiv (𝓡 n) (𝓡 n) A y =
      (A.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap : Space n →L[ℝ] (Space n)) := by
    rw [mfderiv_eq_fderiv]
    exact (A.hasFDerivAt y).fderiv
  have h1 := mfderiv_comp y (hy.1.mdifferentiableAt (by simp))
    (hA.contMDiff.mdifferentiableAt (x := y) (by simp))
  have key : ∀ u : (Space n), mfderiv (𝓡 n) (𝓡 n) (f ∘ A) y u =
      mfderiv (𝓡 n) (𝓡 n) f (A y) (mfderiv (𝓡 n) (𝓡 n) A y u) :=
    fun u => congrArg (fun L : Space n →L[ℝ] (Space n) => L u) h1
  rw [key v, key w]
  refine (hy.2 _ _).trans ?_
  rw [hd]
  exact A.linearIsometryEquiv.inner_map_map v w

/-- Read in an isometric chart a local isometry is affine on a connected open set. -/
theorem exists_affineIsometry_chart {Φ : OpenPartialHomeomorph M (Space n)}
    (hΦ : IsIsometricChart g Φ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz : z ∈ U) (hf : ∀ y ∈ U, PullsBack g f y)
    (hmaps : MapsTo f U Φ.source) :
    ∃ A : (Space n) ≃ᵃⁱ[ℝ] (Space n), EqOn (Φ ∘ f) A U := by
  have hs : ∀ y ∈ U, ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ (f y) := fun y hy =>
    hΦ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hmaps hy))
  refine exists_affineIsometryEquiv_eqOn hU hUc hz (fun y hy =>
    (contMDiffAt_iff_contDiffAt.1 ((hs y hy).comp y (hf y hy).self_of_nhds.1)).contDiffWithinAt)
    fun y hy v w => ?_
  obtain ⟨h1, h2⟩ := (hf y hy).self_of_nhds
  have hd := mfderiv_comp y ((hs y hy).mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))
  have key : ∀ u : (Space n), fderiv ℝ (Φ ∘ f) y u =
      mfderiv (𝓡 n) (𝓡 n) Φ (f y) (mfderiv (𝓡 n) (𝓡 n) f y u) := fun u => by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun L : Space n →L[ℝ] (Space n) => L u) hd
  rw [key v, key w]
  exact (hΦ.metric_eq _ (hmaps hy) _ _).trans (h2 v w)

/-- The extended norm of a tangent vector. -/
theorem enorm_eq (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (v : TangentSpace (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ‖v‖ₑ = ENNReal.ofReal √(g.inner x v v) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- The velocity of a curve pushed forward by a local isometry has the length it has in Euclidean
space. -/
theorem enorm_mfderiv_comp {σ : ℝ → (Space n)} {t : ℝ} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hf : PullsBack g f (σ t)) (hσ : DifferentiableWithinAt ℝ σ s t) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ σ) s t 1‖ₑ = ‖derivWithin σ s t‖ₑ := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h1, h2⟩ := hf.self_of_nhds
  have hc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ σ) s t =
      (mfderiv (𝓡 n) (𝓡 n) f (σ t)).comp (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ s t) :=
    mfderiv_comp_mfderivWithin t (h1.mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2 hσ) hs.uniqueMDiffWithinAt
  have hu : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) σ s t 1 : Space n) = derivWithin σ s t := by
    rw [mfderivWithin_eq_fderivWithin]
    exact fderivWithin_derivWithin
  rw [enorm_eq, hc, ← ofReal_norm, norm_eq_sqrt_real_inner]
  refine congrArg (fun r => ENNReal.ofReal √r) ?_
  exact (congrArg₂ (fun a b : (Space n) => g.inner (f (σ t)) (mfderiv (𝓡 n) (𝓡 n) f (σ t) a)
    (mfderiv (𝓡 n) (𝓡 n) f (σ t) b)) hu hu).trans (h2 _ _)

/-- **A local isometry does not increase distances** on a convex set. -/
theorem riemannianEDist_le_edist (hU : Convex ℝ U) (hf : ∀ y ∈ U, PullsBack g f y) {a b : Space n}
    (ha : a ∈ U) (hb : b ∈ U) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    riemannianEDist (𝓡 n) (f a) (f b) ≤ edist a b := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let σ := ContinuousAffineMap.lineMap (R := ℝ) a b
  have hσU : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U := fun t ht => hU.lineMap_mem ha hb ht
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (f ∘ σ) (Icc 0 1) := fun t ht =>
    (((hf _ (hσU t ht)).self_of_nhds.1.of_le (by simp)).comp t
      σ.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  refine (riemannianEDist_le_pathELength hγ (x := f a) (y := f b)
    (by simp [σ, ContinuousAffineMap.coe_lineMap_eq])
    (by simp [σ, ContinuousAffineMap.coe_lineMap_eq])
    zero_le_one).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_fderiv_lineMap_eq_edist]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [enorm_mfderiv_comp (uniqueDiffOn_Icc zero_lt_one t ht) (hf _ (hσU t ht))
    σ.differentiableAt.differentiableWithinAt]
  exact congrArg _ fderivWithin_derivWithin.symm

variable [T2Space M]

/-- Two local isometries with one germ at a point of a connected open set agree on the set. -/
theorem eqOn_of_pullsBack (hg : HasConstantCurvature g 0)
    (hU : IsPreconnected U) (hf : ∀ y ∈ U, PullsBack g f y) (hf' : ∀ y ∈ U, PullsBack g f' y)
    (hz : z ∈ U) (h : f =ᶠ[𝓝 z] f') : EqOn f f' U := by
  suffices hs : U ⊆ {y | f =ᶠ[𝓝 y] f'} from fun y hy => (hs hy).self_of_nhds
  refine hU.subset_of_closure_inter_subset ?_ ⟨z, hz, h⟩ ?_
  · exact isOpen_iff_mem_nhds.2 fun y hy => (eventually_eventually_nhds.2 hy :)
  rintro w ⟨hwc, hwU⟩
  have hfw : f w = f' w := by
    by_contra hne
    obtain ⟨P, Q, hP, hQ, hfP, hfQ, hPQ⟩ := t2_separation hne
    obtain ⟨a, ⟨haP, haQ⟩, ha⟩ := mem_closure_iff_nhds.1 hwc _
      (inter_mem ((hf w hwU).continuousAt.preimage_mem_nhds (hP.mem_nhds hfP))
        ((hf' w hwU).continuousAt.preimage_mem_nhds (hQ.mem_nhds hfQ)))
    have ha' : f a = f' a := (ha : f =ᶠ[𝓝 a] f').eq_of_nhds
    exact Set.disjoint_left.1 hPQ (show f a ∈ P from haP) (ha' ▸ haQ)
  obtain ⟨Φ, hΦ, hwΦ⟩ := exists_isIsometricChart hg (f w)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_eventually_nhds.2 (hf w hwU)).and ((eventually_eventually_nhds.2 (hf' w hwU)).and
      ((show ∀ᶠ y in 𝓝 w, f y ∈ Φ.source from
          (hf w hwU).continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hwΦ)).and
        (show ∀ᶠ y in 𝓝 w, f' y ∈ Φ.source from
          (hf' w hwU).continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds (hfw ▸ hwΦ))))))
  have hc := (convex_ball w ρ).isPreconnected
  obtain ⟨A, hA⟩ := exists_affineIsometry_chart hΦ isOpen_ball hc (mem_ball_self hρ)
    (fun y hy => (hball y hy).1) (fun y hy => (hball y hy).2.2.1)
  obtain ⟨A', hA'⟩ := exists_affineIsometry_chart hΦ isOpen_ball hc (mem_ball_self hρ)
    (fun y hy => (hball y hy).2.1) (fun y hy => (hball y hy).2.2.2)
  obtain ⟨a, haρ, ha⟩ := mem_closure_iff_nhds.1 hwc _ (ball_mem_nhds w hρ)
  have hAA : A = A' := AffineIsometryEquiv.eq_of_eventuallyEq (z := a) <| by
    filter_upwards [isOpen_ball.mem_nhds haρ, (ha : f =ᶠ[𝓝 a] f')] with y hy hye
    rw [← hA hy, ← hA' hy, Function.comp_apply, Function.comp_apply, hye]
  show f =ᶠ[𝓝 w] f'
  filter_upwards [ball_mem_nhds w hρ] with y hy
  exact Φ.injOn (hball y hy).2.2.1 (hball y hy).2.2.2 ((hA hy).trans (hAA ▸ (hA' hy).symm))

/-- Extensions of one germ to all balls about its point give a map on the large ball. -/
theorem exists_pullsBack_ball (hg : HasConstantCurvature g 0) {R : ℝ}
    (h : ∀ r ∈ Ioo 0 R, ∃ F, (∀ y ∈ ball z r, PullsBack g F y) ∧ F =ᶠ[𝓝 z] f) (hR : 0 < R) :
    ∃ F, (∀ y ∈ ball z R, PullsBack g F y) ∧ F =ᶠ[𝓝 z] f := by
  have : Nonempty M := ⟨f z⟩
  choose! F hF hFf using h
  let r : Space n → ℝ := fun y => (dist y z + R) / 2
  have hr : ∀ y ∈ ball z R, r y ∈ Ioo 0 R ∧ dist y z < r y := fun y hy => by
    rw [mem_ball] at hy
    simp only [r, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [dist_nonneg (x := y) (y := z)]
  have key : ∀ y ∈ ball z R, ∀ s ∈ Ioo 0 R, dist y z < s → F (r y) y = F s y := by
    intro y hy s hs hys
    obtain ⟨hry, hyr⟩ := hr y hy
    exact eqOn_of_pullsBack hg (convex_ball z (min (r y) s)).isPreconnected
      (fun w hw => hF _ hry w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF _ hs w (ball_subset_ball (min_le_right _ _) hw))
      (mem_ball_self (lt_min hry.1 hs.1)) ((hFf _ hry).trans (hFf _ hs).symm)
      (mem_ball.2 (lt_min hyr hys))
  have hloc : ∀ y ∈ ball z R, (fun w => F (r w) w) =ᶠ[𝓝 y] F (r y) := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy, isOpen_ball.mem_nhds (mem_ball.2 (hr y hy).2)]
      with w hw hw'
    exact key w hw _ (hr y hy).1 hw'
  exact ⟨fun w => F (r w) w,
    fun y hy => (hF _ (hr y hy).1 y (mem_ball.2 (hr y hy).2)).congr (hloc y hy).symm,
    (hloc z (mem_ball_self hR)).trans (hFf _ (hr z (mem_ball_self hR)).1)⟩

/-- **A local isometry on a ball extends near each boundary point**, as the metric is complete. -/
theorem exists_extension_near (hgc : IsComplete g) (hg : HasConstantCurvature g 0) {R : ℝ}
    (hR : 0 < R) (hf : ∀ y ∈ ball z R, PullsBack g f y) {b : Space n} (hb : b ∈ sphere z R) :
    ∃ ε > 0, ∃ G : Space n → M, (∀ y ∈ ball b ε, PullsBack g G y) ∧
      EqOn f G (ball b ε ∩ ball z R) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Space n) M
  have : IsContinuousRiemannianBundle (Space n) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have : CompleteSpace M := by
    refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨x, hx⟩ := hgc u fun ε hε => by
      obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
      exact ⟨N, fun m hm k hk => hN m hm k hk⟩
    refine ⟨x, EMetric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    obtain ⟨N, hN⟩ := hx δ (ENNReal.ofReal_pos.1 hδ)
    exact ⟨N, fun m hm => (hN m hm).trans hδε⟩
  have hlip : LipschitzOnWith 1 f (ball z R) := fun x hx y hy => by
    rw [ENNReal.coe_one, one_mul]
    exact riemannianEDist_le_edist (convex_ball z R) hf hx hy
  have hbc : b ∈ closure (ball z R) := by
    rw [closure_ball z hR.ne']
    exact mem_closedBall.2 (mem_sphere.1 hb).le
  have : (𝓝[ball z R] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hbc
  obtain ⟨q, hq⟩ := CompleteSpace.complete
    ((((cauchy_nhds (a := b)).mono inf_le_left) : Cauchy (𝓝[ball z R] b)).map_of_le
      hlip.uniformContinuousOn inf_le_right)
  have hq : Tendsto f (𝓝[ball z R] b) (𝓝 q) := hq
  obtain ⟨Φ, hΦ, hqΦ⟩ := exists_isIsometricChart hg q
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
    (hq.eventually (Φ.open_source.mem_nhds hqΦ))
  obtain ⟨a, ha⟩ := mem_closure_iff_nhds.1 hbc _ (ball_mem_nhds b hε)
  obtain ⟨A, hA⟩ := exists_affineIsometry_chart hΦ (isOpen_ball.inter isOpen_ball)
    ((convex_ball b ε).inter (convex_ball z R)).isPreconnected ha
    (fun y hy => hf y hy.2) (fun y hy => hεs hy)
  have hAb : A b = Φ q := tendsto_nhds_unique_of_eventuallyEq
    ((A.continuous.tendsto b).mono_left nhdsWithin_le_nhds)
    (((Φ.continuousAt hqΦ).tendsto.comp hq))
    (by filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hε), self_mem_nhdsWithin]
          with y hy hy'
        exact (hA ⟨hy, hy'⟩).symm)
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 (Φ.open_target.preimage A.continuous) b
    (show A b ∈ Φ.target from hAb ▸ Φ.map_source hqΦ)
  refine ⟨min ε δ, lt_min hε hδ, fun y => Φ.symm (A y),
    fun y hy => hΦ.pullsBack_symm_comp A (hδt (ball_subset_ball (min_le_right _ _) hy)),
    fun y hy => ?_⟩
  have hy' : y ∈ ball b ε ∩ ball z R := ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
  show f y = Φ.symm (A y)
  rw [← hA hy', Function.comp_apply, Φ.left_inv (hεs hy')]

/-- **A local isometry on a ball extends to a larger ball.** -/
theorem exists_extension (hgc : IsComplete g) (hg : HasConstantCurvature g 0) {R : ℝ}
    (hR : 0 < R) (hf : ∀ y ∈ ball z R, PullsBack g f y) :
    ∃ R' > R, ∃ F, (∀ y ∈ ball z R', PullsBack g F y) ∧ EqOn f F (ball z R) := by
  classical
  choose ε hε G hG hfG using fun b : sphere z R => exists_extension_near hgc hg hR hf b.2
  -- two extensions agree where their half balls meet
  have hGG : ∀ b b' : sphere z R, ∀ w, w ∈ ball (b : Space n) (ε b / 2) →
      w ∈ ball (b' : Space n) (ε b' / 2) → G b w = G b' w := by
    intro b b' w hw hw'
    wlog hle : ε b' ≤ ε b generalizing b b'
    · exact (this b' b hw' hw (le_of_lt (not_le.1 hle))).symm
    have hb' : (b' : Space n) ∈ ball (b : Space n) (ε b) ∩ ball (b' : Space n) (ε b') := by
      refine ⟨?_, mem_ball_self (hε b')⟩
      rw [mem_ball] at hw hw' ⊢
      linarith [dist_triangle (b' : Space n) w b, dist_comm w (b' : Space n)]
    have hbc : (b' : Space n) ∈ closure (ball z R) := by
      rw [closure_ball z hR.ne']
      exact mem_closedBall.2 (mem_sphere.1 b'.2).le
    obtain ⟨a, ha, haR⟩ := mem_closure_iff_nhds.1 hbc _
      ((isOpen_ball.inter isOpen_ball).mem_nhds hb')
    refine eqOn_of_pullsBack hg ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (fun y hy => hG b y hy.1) (fun y hy => hG b' y hy.2) ha ?_
      ⟨ball_subset_ball (by linarith [hε b]) hw, ball_subset_ball (by linarith [hε b']) hw'⟩
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ha, isOpen_ball.mem_nhds haR]
      with y hy hyR
    exact (hfG b ⟨hy.1, hyR⟩).symm.trans (hfG b' ⟨hy.2, hyR⟩)
  let F : Space n → M := fun w =>
    if h : w ∉ ball z R ∧ ∃ b : sphere z R, w ∈ ball (b : Space n) (ε b / 2) then G h.2.choose w
    else f w
  have hFf : EqOn f F (ball z R) := fun w hw =>
    by
    have h : ¬(w ∉ ball z R ∧ ∃ b : sphere z R, w ∈ ball (b : Space n) (ε b / 2)) := fun h => h.1 hw
    simp only [F, dif_neg h]
  have hFG : ∀ b : sphere z R, EqOn F (G b) (ball (b : Space n) (ε b / 2)) := fun b w hw => by
    by_cases hwR : w ∈ ball z R
    · exact (hFf hwR).symm.trans
        (hfG b ⟨ball_subset_ball (by linarith [hε b]) hw, hwR⟩)
    · have h : w ∉ ball z R ∧ ∃ b : sphere z R, w ∈ ball (b : Space n) (ε b / 2) := ⟨hwR, b, hw⟩
      exact (dif_pos h).trans (hGG _ b w h.2.choose_spec hw)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall z R).exists_thickening_subset_open
    (isOpen_ball.union (isOpen_iUnion fun b : sphere z R => isOpen_ball))
    (show closedBall z R ⊆ ball z R ∪ ⋃ b : sphere z R, ball (b : Space n) (ε b / 2) from
      fun w hw => (lt_or_eq_of_le (mem_closedBall.1 hw)).elim (fun h => Or.inl h)
        fun h => Or.inr (mem_iUnion.2 ⟨⟨w, h⟩, mem_ball_self (half_pos (hε _))⟩))
  rw [thickening_closedBall hδ hR.le] at hsub
  refine ⟨δ + R, by linarith, F, fun y hy => ?_, hFf⟩
  rcases hsub hy with hy | hy
  · exact (hf y hy).congr (eventually_of_mem (isOpen_ball.mem_nhds hy) hFf)
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    exact (hG b y (ball_subset_ball (by linarith [hε b]) hb)).congr
      (eventually_of_mem (isOpen_ball.mem_nhds hb) fun w hw => (hFG b hw).symm)

/-- **A germ of a local isometry extends to all of Euclidean space.** -/
theorem exists_continuation (hgc : IsComplete g) (hg : HasConstantCurvature g 0)
    (hf : PullsBack g f z) : ∃ F, (∀ y, PullsBack g F y) ∧ F =ᶠ[𝓝 z] f := by
  let S : Set ℝ := {r | 0 < r ∧ ∃ F, (∀ y ∈ ball z r, PullsBack g F y) ∧ F =ᶠ[𝓝 z] f}
  have hdown : ∀ r ∈ S, ∀ s ∈ Ioc 0 r, s ∈ S := by
    rintro r ⟨-, F, hF, hFf⟩ s hs
    exact ⟨hs.1, F, fun y hy => hF y (ball_subset_ball hs.2 hy), hFf⟩
  obtain ⟨r₀, hr₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_eventually_nhds.2 hf)
  have h₀ : r₀ ∈ S := ⟨hr₀, f, hb, EventuallyEq.rfl⟩
  have hall : ∀ r, 0 < r → r ∈ S := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₁, hr₁, hr₁S⟩ := hcon
    have hbdd : BddAbove S := ⟨r₁, fun r hr => le_of_not_gt fun hlt =>
      hr₁S (hdown r hr r₁ ⟨hr₁, hlt.le⟩)⟩
    have hR : 0 < sSup S := hr₀.trans_le (le_csSup hbdd h₀)
    obtain ⟨F, hF, hFf⟩ := exists_pullsBack_ball hg (f := f) (z := z) (R := sSup S) (fun r hr => by
      obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup ⟨r₀, h₀⟩ hr.2
      exact (hdown s hs r ⟨hr.1, hrs.le⟩).2) hR
    obtain ⟨R', hR', F', hF', hFF'⟩ := exists_extension hgc hg hR hF
    exact hR'.not_ge (le_csSup hbdd ⟨hR.trans hR', F', hF',
      (show F' =ᶠ[𝓝 z] F from
        eventually_of_mem (ball_mem_nhds z hR) fun w hw => (hFF' hw).symm).trans hFf⟩)
  choose F hF hFf using fun k : ℕ => (hall (k + 1) (by positivity)).2
  have key : ∀ (y : Space n) (k m : ℕ), dist y z < k + 1 → dist y z < m + 1 → F k y = F m y :=
    fun y k m hk hm => eqOn_of_pullsBack hg
      (convex_ball z (min (k + 1 : ℝ) (m + 1))).isPreconnected
      (fun w hw => hF k w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF m w (ball_subset_ball (min_le_right _ _) hw))
      (mem_ball_self (lt_min (by positivity) (by positivity)))
      ((hFf k).trans (hFf m).symm) (mem_ball.2 (lt_min hk hm))
  let m : Space n → ℕ := fun y => ⌈dist y z⌉₊
  have hm : ∀ y, dist y z < m y + 1 := fun y => by linarith [Nat.le_ceil (dist y z)]
  have hloc : ∀ y, (fun w => F (m w) w) =ᶠ[𝓝 y] F (m y) := fun y => by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 (hm y))] with w hw
    exact key w _ _ (hm w) (mem_ball.1 hw)
  exact ⟨fun w => F (m w) w, fun y => (hF _ y (mem_ball.2 (hm y))).congr (hloc y).symm,
    (hloc z).trans (hFf _)⟩

variable {F : EuclideanSpace ℝ (Fin n) → M}

/-- A local isometry of all of Euclidean space is, over a ball of an isometric chart, the inverse
of the chart after an affine isometry. -/
theorem exists_affineIsometry_over_ball (hg : HasConstantCurvature g 0)
    (hF : ∀ y, PullsBack g F y) {Φ : OpenPartialHomeomorph M (Space n)} (hΦ : IsIsometricChart g Φ)
    {c : Space n} {ρ : ℝ} (hρ : ball c ρ ⊆ Φ.target) {a : Space n} (haΦ : F a ∈ Φ.source)
    (ha : Φ (F a) ∈ ball c ρ) :
    ∃ A : (Space n) ≃ᵃⁱ[ℝ] (Space n), A a = Φ (F a) ∧ ∀ y, A y ∈ ball c ρ → F y = Φ.symm (A y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hF a).continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds haΦ))
  obtain ⟨A, hA⟩ := exists_affineIsometry_chart hΦ isOpen_ball (convex_ball a δ).isPreconnected
    (mem_ball_self hδ) (fun y _ => hF y) hball
  have hAa : Φ (F a) = A a := hA (mem_ball_self hδ)
  refine ⟨A, hAa.symm, fun y hy => eqOn_of_pullsBack hg (z := a) (U := A ⁻¹' ball c ρ)
    ((convex_ball c ρ).affine_preimage A.toAffineEquiv.toAffineMap).isPreconnected
    (fun w _ => hF w) (fun w hw => hΦ.pullsBack_symm_comp A (hρ hw))
    (show A a ∈ ball c ρ from hAa ▸ ha) ?_ hy⟩
  filter_upwards [ball_mem_nhds a hδ] with w hw
  exact ((congrArg Φ.symm (hA hw)).symm.trans (Φ.left_inv (hball w hw))).symm

/-- A local isometry of all of Euclidean space is onto a connected manifold. -/
theorem surjective_of_pullsBack [ConnectedSpace M] (hg : HasConstantCurvature g 0)
    (hF : ∀ y, PullsBack g F y) : Function.Surjective F := by
  rw [← range_eq_univ]
  have hnhd : ∀ q : M, ∃ V ∈ 𝓝 q, ∀ x ∈ V, x ∈ range F → V ⊆ range F := fun q => by
    obtain ⟨Φ, hΦ, hqΦ⟩ := exists_isIsometricChart hg q
    obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hqΦ)
    refine ⟨Φ.source ∩ Φ ⁻¹' ball (Φ q) ρ,
      inter_mem (Φ.open_source.mem_nhds hqΦ)
        ((Φ.continuousAt hqΦ).preimage_mem_nhds (ball_mem_nhds _ hρ)), ?_⟩
    rintro _ hx ⟨a, rfl⟩ w hw
    obtain ⟨A, -, hA⟩ := exists_affineIsometry_over_ball hg hF hΦ hρt hx.1 hx.2
    refine ⟨A.symm (Φ w), ?_⟩
    rw [hA _ (by simpa using hw.2), A.apply_symm_apply, Φ.left_inv hw.1]
  refine IsClopen.eq_univ ⟨?_, ?_⟩ (range_nonempty F)
  · refine isClosed_of_closure_subset fun q hq => ?_
    obtain ⟨V, hV, hVr⟩ := hnhd q
    obtain ⟨x, hxV, hx⟩ := mem_closure_iff_nhds.1 hq V hV
    exact hVr x hxV hx (mem_of_mem_nhds hV)
  · refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨V, hV, hVr⟩ := hnhd q
    exact mem_of_superset hV (hVr q (mem_of_mem_nhds hV) hq)

/-- **Developing map.** A complete connected flat manifold has a surjective local isometry from
Euclidean space. -/
theorem exists_developing [ConnectedSpace M] (hgc : IsComplete g)
    (hg : HasConstantCurvature g 0) :
    ∃ F : Space n → M, (∀ y, PullsBack g F y) ∧ Function.Surjective F := by
  obtain ⟨q⟩ := (inferInstance : Nonempty M)
  obtain ⟨Φ, hΦ, hqΦ⟩ := exists_isIsometricChart hg q
  obtain ⟨F, hF, -⟩ := exists_continuation hgc hg (z := Φ q)
    (f := fun y => Φ.symm (AffineIsometryEquiv.refl ℝ (Space n) y))
    (hΦ.pullsBack_symm_comp _ (Φ.map_source hqΦ))
  exact ⟨F, hF, surjective_of_pullsBack hg hF⟩

/-- **Deck isometries.** Two points of a fibre of a local isometry of all of Euclidean space differ
by an affine isometry that the map does not see. -/
theorem exists_deck (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y) {a b : Space n}
    (h : F a = F b) : ∃ T : (Space n) ≃ᵃⁱ[ℝ] (Space n), T a = b ∧ ∀ y, F (T y) = F y := by
  obtain ⟨Φ, hΦ, haΦ⟩ := exists_isIsometricChart hg (F a)
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source haΦ)
  obtain ⟨A, hAa, hA⟩ := exists_affineIsometry_over_ball hg hF hΦ hρt haΦ (mem_ball_self hρ)
  obtain ⟨B, hBb, hB⟩ := exists_affineIsometry_over_ball hg hF hΦ hρt (a := b) (h ▸ haΦ)
    (h ▸ mem_ball_self hρ)
  refine ⟨A.trans B.symm, ?_, fun y => eqOn_of_pullsBack hg (z := a)
    isPreconnected_univ (fun w _ => (hF _).comp_affineIsometry (f := F) (A.trans B.symm))
    (fun w _ => hF w) (mem_univ a) ?_ (mem_univ y)⟩
  · show B.symm (A a) = b
    rw [hAa, h, ← hBb, B.symm_apply_apply]
  · filter_upwards [A.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show A a ∈ ball (Φ (F a)) ρ from hAa ▸ mem_ball_self hρ))] with w hw
    show F (B.symm (A w)) = F w
    rw [hA w hw, hB _ (by rwa [B.apply_symm_apply]), B.apply_symm_apply]

/-- A local isometry is injective near each point. -/
theorem exists_injOn (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y) (a : Space n) :
    ∃ N ∈ 𝓝 a, InjOn F N := by
  obtain ⟨Φ, hΦ, haΦ⟩ := exists_isIsometricChart hg (F a)
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source haΦ)
  obtain ⟨A, hAa, hA⟩ := exists_affineIsometry_over_ball hg hF hΦ hρt haΦ (mem_ball_self hρ)
  refine ⟨A ⁻¹' ball (Φ (F a)) ρ, A.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (hAa ▸ mem_ball_self hρ)), fun v hv w hw hvw => A.injective ?_⟩
  exact Φ.symm.injOn (hρt hv) (hρt hw) ((hA v hv).symm.trans (hvw.trans (hA w hw)))

/-- A deck isometry with a fixed point is the identity. -/
theorem eq_refl_of_fixed (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y)
    {T : (Space n) ≃ᵃⁱ[ℝ] (Space n)} (hT : ∀ y, F (T y) = F y) {p : Space n} (hp : T p = p) :
    T = AffineIsometryEquiv.refl ℝ (Space n) := by
  obtain ⟨N, hN, hinj⟩ := exists_injOn hg hF p
  refine AffineIsometryEquiv.eq_of_eventuallyEq (z := p) ?_
  filter_upwards [hN, T.continuous.continuousAt.preimage_mem_nhds (by rwa [hp])] with y hy hy'
  exact hinj hy' hy (hT y)

omit [T2Space M] in
/-- The length of a curve in an isometric chart bounds the distance of the ends. -/
theorem edist_chart_le_pathELength {Φ : OpenPartialHomeomorph M (Space n)}
    (hΦ : IsIsometricChart g Φ)
    {γ : ℝ → M} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc t₀ t₁))
    (hmaps : MapsTo γ (Icc t₀ t₁) Φ.source) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    edist (Φ (γ t₀)) (Φ (γ t₁)) ≤ pathELength (𝓡 n) γ t₀ t₁ := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  set σ : ℝ → (Space n) := Φ ∘ γ
  have hσ : ContDiffOn ℝ 1 σ (Icc t₀ t₁) :=
    contMDiffOn_iff_contDiffOn.1 ((hΦ.contMDiffOn.of_le (by simp)).comp hγ hmaps)
  rw [edist_comm, edist_eq_enorm_sub, pathELength_eq_lintegral_mfderivWithin_Icc]
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hσ ht).trans_eq
    (setLIntegral_congr_fun measurableSet_Icc fun t htI => ?_)
  have hid : PullsBack g (fun y => Φ.symm (AffineIsometryEquiv.refl ℝ (Space n) y)) (σ t) :=
    hΦ.pullsBack_symm_comp _ (Φ.map_source (hmaps htI))
  have hev : ∀ s ∈ Icc t₀ t₁, Φ.symm (σ s) = γ s := fun s hs => Φ.left_inv (hmaps hs)
  rw [← enorm_mfderiv_comp (uniqueDiffOn_Icc ht' t htI) hid
    ((hσ t htI).differentiableWithinAt one_ne_zero)]
  rw [enorm_eq, enorm_eq]
  have hd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc t₀ t₁) t = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n)
      ((fun y => Φ.symm (AffineIsometryEquiv.refl ℝ (Space n) y)) ∘ σ) (Icc t₀ t₁) t :=
    mfderivWithin_congr (fun s hs => (hev s hs).symm) (hev t htI).symm
  rw [hd]
  have hpt : ∀ x' : M, x' = γ t → ∀ u v : (Space n), g.inner x' u v = g.inner (γ t) u v := by
    rintro _ rfl u v
    rfl
  exact congrArg (fun r => ENNReal.ofReal √r) (hpt _ (hev t htI) _ _)

/-- **Short paths lift.** A point at distance less than `r` from the image of `a` is the image of a
point at distance less than `r` from `a`. -/
theorem exists_lift (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y) (a : Space n)
    {q : M} {r : ℝ} (hr : 0 < r)
    (h : letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨g.toRiemannianMetric⟩
      riemannianEDist (𝓡 n) (F a) q < ENNReal.ofReal r) :
    ∃ b, F b = q ∧ dist a b < r := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt h
  let S : Set ℝ := {t | ∀ s ∈ Icc 0 t, ∃ b, F b = γ s ∧ edist a b ≤ pathELength (𝓡 n) γ 0 s}
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  have hall : Icc (0 : ℝ) 1 ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · refine isClosed_of_closure_subset fun t ht => ⟨fun s hs => ?_,
        closure_minimal inter_subset_right isClosed_Icc ht⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc ht
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · obtain ⟨t', ht't, ht'⟩ := mem_closure_iff_nhds.1 ht (Ioi s) (Ioi_mem_nhds hlt)
        exact ht'.1 s ⟨hs.1, le_of_lt ht't⟩
      · by_cases hmem : s ∈ S ∩ Icc 0 1
        · exact hmem.1 s ⟨hs.1, le_rfl⟩
        -- all parameters of the set lie below `s`
        obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.1 ht
        have hult : ∀ k, u k < s := fun k => lt_of_not_ge fun hle => hmem
          ⟨fun v hv => (hu k).1 v ⟨hv.1, hv.2.trans hle⟩, htI⟩
        choose b hbγ hbd using fun k => (hu k).1 (u k) ⟨(hu k).2.1, le_rfl⟩
        obtain ⟨C, hC, hCr⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, b k ∈ closedBall a C := by
          refine ⟨r, hr.le, fun k => mem_closedBall'.2 ?_⟩
          have hle := (hbd k).trans ((pathELength_mono le_rfl (hu k).2.2).trans hlen.le)
          rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hle
        obtain ⟨b₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall a C).tendsto_subseq hCr
        refine ⟨b₀, ?_, le_of_tendsto ((tendsto_const_nhds.edist hlim)) ?_⟩
        · refine tendsto_nhds_unique ((hF b₀).continuousAt.tendsto.comp hlim) ?_
          refine (((hγc s htI).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨hus, .of_forall fun k => (hu k).2⟩)).comp
              hφ.tendsto_atTop).congr fun k => (hbγ (φ k)).symm
        · exact .of_forall fun k => (hbd (φ k)).trans (pathELength_mono le_rfl (hult (φ k)).le)
    · intro t ht
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact ⟨a, hγ0.symm, by simp⟩
    · rintro t ⟨htS, ht0, ht1⟩
      obtain ⟨b, hbγ, hbd⟩ := htS t ⟨ht0, le_rfl⟩
      obtain ⟨Φ, hΦ, hbΦ⟩ := exists_isIsometricChart hg (F b)
      obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hbΦ)
      obtain ⟨A, hAb, hA⟩ := exists_affineIsometry_over_ball hg hF hΦ hρt hbΦ (mem_ball_self hρ)
      have hev : ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ Φ.source ∩ Φ ⁻¹' ball (Φ (F b)) ρ :=
        (hγc t ⟨ht0, ht1.le⟩).eventually_mem <| hbγ ▸ inter_mem (Φ.open_source.mem_nhds hbΦ)
          ((Φ.continuousAt hbΦ).preimage_mem_nhds (ball_mem_nhds _ hρ))
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
      filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right t hε) ht1)] with s hs
      intro v hv
      rcases le_or_gt v t with hvt | hvt
      · exact htS v ⟨hv.1, hvt⟩
      have hsub : MapsTo γ (Icc t v) (Φ.source ∩ Φ ⁻¹' ball (Φ (F b)) ρ) := fun w hw => by
        refine hεs ⟨?_, ht0.trans hw.1, (hw.2.trans hv.2).trans (hs.2.le.trans (min_le_right _ _))⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.1, hw.2, hv.2, hs.2.trans_le (min_le_left (t + ε) 1)]
      have hv1 := hsub (right_mem_Icc.2 hvt.le)
      refine ⟨A.symm (Φ (γ v)), ?_, ?_⟩
      · rw [hA _ (by simpa using hv1.2), A.apply_symm_apply, Φ.left_inv hv1.1]
      · refine (edist_triangle a b _).trans ?_
        rw [← pathELength_add ht0 hvt.le]
        refine add_le_add hbd ?_
        rw [← A.isometry.edist_eq, A.apply_symm_apply, hAb, hbγ]
        refine edist_chart_le_pathELength hΦ hvt.le (hγ.mono (Icc_subset_Icc ht0 ?_))
          fun w hw => (hsub hw).1
        exact hv.2.trans (hs.2.le.trans (min_le_right _ _))
  obtain ⟨b, hb, hd⟩ := hall (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨b, hb.trans hγ1, ?_⟩
  have := hd.trans_lt hlen
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at this

end Riemannian.Flat
