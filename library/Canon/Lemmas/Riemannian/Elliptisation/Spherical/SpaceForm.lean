/-
Closed manifolds of constant positive curvature are spherical space forms.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart
import Canon.Lemmas.Topology.GermContinuation
import Canon.Riemannian.SphericalSpaceForm

/-!
# The Killing–Hopf theorem in positive curvature

Let `g` be a metric of constant curvature `κ > 0` on a closed connected manifold `M` of dimension
at least two.  A germ of a local isometry from the unit sphere to `(M, κ g)` extends to every
connected open set in a ball of one fixed radius, as the charts into the sphere have a uniform
size and a local isometry of the sphere is orthogonal.  The sphere is simply connected, so the
germs give a local isometry of the whole sphere onto `M`.  The orthogonal maps that commute with
it form a finite group that acts freely, and the fibres are its orbits.

## Main result

* `Riemannian.SphereGeometry.isSphericalSpaceForm_of_hasConstantCurvature`.
-/

open Set Metric Filter Function Bundle
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.SphereGeometry

variable {n : ℕ}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ} {f f' : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M} {z : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}

/-- Near `z` the map `f` from the unit sphere is smooth and pulls `κ g` back to the round
metric. -/
def PullsBack (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (κ : ℝ) (f : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → M) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Prop :=
  ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ∀ v w : (EuclideanSpace ℝ (Fin n)),
    κ * g.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) =
      ⟪inclusionDeriv y v, inclusionDeriv y w⟫

/-- The property depends only on the germ of the map. -/
theorem PullsBack.congr (h : PullsBack g κ f z) (he : f =ᶠ[𝓝 z] f') : PullsBack g κ f' z := by
  filter_upwards [h, he.eventually_nhds] with y hy hey
  have hey' : f =ᶠ[𝓝 y] f' := hey
  refine ⟨hy.1.congr_of_eventuallyEq hey'.symm, fun v w => ?_⟩
  rw [← hey'.mfderiv_eq, ← hey'.self_of_nhds]
  exact hy.2 v w

/-- A local isometry to `M` is continuous. -/
theorem PullsBack.continuousAt (h : PullsBack g κ f z) : ContinuousAt f z :=
  h.self_of_nhds.1.continuousAt

/-- Read in an isometric chart a local isometry is orthogonal. -/
theorem PullsBack.exists_linearIsometryEquiv (h : PullsBack g κ f z)
    {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞} (hΦ : IsDevChart g κ Φ) (hz : f z ∈ Φ.source) :
    ∃ O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1))), ∀ᶠ y in 𝓝 z, f y ∈ Φ.source ∧ Φ (f y) = sphereMap O y := by
  have hs : ∀ᶠ y in 𝓝 z, f y ∈ Φ.source :=
    h.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hz)
  obtain ⟨O, hO⟩ := exists_eventually_eq_linearIsometryEquiv (h := fun y => Φ (f y)) (x := z) (by
    filter_upwards [h, hs] with y hy hys
    have hΦy : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ (f y) :=
      Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hys)
    refine ⟨hΦy.comp y hy.1, fun v w => ?_⟩
    have h1 := mfderiv_comp y (hΦy.mdifferentiableAt (by simp))
      (hy.1.mdifferentiableAt (by simp))
    have key : ∀ u : (EuclideanSpace ℝ (Fin n)), mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (f y)) y u =
        mfderiv (𝓡 n) (𝓡 n) Φ (f y) (mfderiv (𝓡 n) (𝓡 n) f y u) :=
      fun u => congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L u) h1
    rw [key v, key w]
    exact (hΦ _ hys _ _).trans (hy.2 v w))
  exact ⟨O, hs.and hO⟩

/-- An isometric chart inverted and composed with an orthogonal map is a local isometry. -/
theorem pullsBack_symm_comp_sphereMap {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞}
    (hΦ : IsDevChart g κ Φ) (O : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) (hz : sphereMap O z ∈ Φ.target) :
    PullsBack g κ (fun y => Φ.symm (sphereMap O y)) z := by
  filter_upwards [(contMDiff_sphereMap O).continuous.continuousAt.preimage_mem_nhds
    (Φ.open_target.mem_nhds hz)] with y hy
  have hΦy : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Φ.symm (sphereMap O y) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hy)
  refine ⟨hΦy.comp y (contMDiff_sphereMap O y), fun v w => ?_⟩
  have h1 := mfderiv_comp y (hΦy.mdifferentiableAt (by simp))
    ((contMDiff_sphereMap O).mdifferentiableAt (by simp))
  have key : ∀ u : (EuclideanSpace ℝ (Fin n)), mfderiv (𝓡 n) (𝓡 n) (fun y => Φ.symm (sphereMap O y)) y u =
      mfderiv (𝓡 n) (𝓡 n) Φ.symm (sphereMap O y) (mfderiv (𝓡 n) (𝓡 n) (sphereMap O) y u) :=
    fun u => congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L u) h1
  rw [key v, key w]
  refine (hΦ.inner_mfderiv_symm hy _ _).trans ?_
  rw [inclusionDeriv_mfderiv_sphereMap, inclusionDeriv_mfderiv_sphereMap]
  exact O.inner_map_map _ _

/-- Two local isometries with one germ at a point of a connected open set agree on the set. -/
theorem eqOn_of_pullsBack [T2Space M] (hg : HasConstantCurvature g κ) (hκ : 0 < κ) {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hU : IsPreconnected U) (hf : ∀ y ∈ U, PullsBack g κ f y)
    (hf' : ∀ y ∈ U, PullsBack g κ f' y) {y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy₀ : y₀ ∈ U) (h : f =ᶠ[𝓝 y₀] f') :
    EqOn f f' U := by
  suffices hs : U ⊆ {y | f =ᶠ[𝓝 y] f'} from fun y hy => (hs hy).self_of_nhds
  refine hU.subset_of_closure_inter_subset ?_ ⟨y₀, hy₀, h⟩ ?_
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
  obtain ⟨Φ, hwΦ, hΦ⟩ := exists_devChart hg hκ (f w)
  obtain ⟨O, hO⟩ := (hf w hwU).exists_linearIsometryEquiv hΦ hwΦ
  obtain ⟨O', hO'⟩ := (hf' w hwU).exists_linearIsometryEquiv hΦ (hfw ▸ hwΦ)
  obtain ⟨N, hN, hNo, hwN⟩ := _root_.eventually_nhds_iff.1 (hO.and hO')
  obtain ⟨a, haN, ha⟩ := mem_closure_iff_nhds.1 hwc N (hNo.mem_nhds hwN)
  obtain ⟨N', hN', hN'o, haN'⟩ :=
    _root_.eventually_nhds_iff.1 ((ha : f =ᶠ[𝓝 a] f').and (hNo.mem_nhds haN))
  have hOO : O = O' := eq_of_eqOn_isOpen hN'o haN' fun y hy => by
    obtain ⟨⟨-, h1⟩, -, h2⟩ := hN y (hN' y hy).2
    rw [← h1, ← h2, (hN' y hy).1]
  show f =ᶠ[𝓝 w] f'
  filter_upwards [hO, hO'] with y hy hy'
  exact Φ.toPartialEquiv.injOn hy.1 hy'.1 (hy.2.trans (hOO ▸ hy'.2.symm))

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- **Killing–Hopf in positive curvature.** A closed connected manifold of dimension at least two
with a metric of constant positive curvature is a spherical space form. -/
theorem isSphericalSpaceForm_of_hasConstantCurvature (hn : 2 ≤ n) (hκ : 0 < κ)
    (hg : HasConstantCurvature g κ) : IsSphericalSpaceForm n M := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  obtain ⟨r, hr, hchart⟩ := exists_uniform_devChart hg hκ
  -- a first local isometry
  obtain ⟨q⟩ := (inferInstance : Nonempty M)
  obtain ⟨Φ₀, hqΦ, hΦ₀, -⟩ := hchart q
  have h₀ : PullsBack g κ (fun y => Φ₀.symm (sphereMap 1 y)) (Φ₀ q) := by
    refine pullsBack_symm_comp_sphereMap hΦ₀ 1 ?_
    exact (show sphereMap (1 : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) (Φ₀ q) = Φ₀ q from Subtype.ext rfl) ▸
      Φ₀.map_source hqΦ
  -- its continuation to the sphere
  obtain ⟨F, hF, -⟩ := GermContinuation.exists_continuation (P := fun z f => PullsBack g κ f z)
    (fun z f f' he h => h.congr he)
    (fun x₀ => by
      refine ⟨connectedComponentIn (ball x₀ (r / 2)) x₀, isOpen_ball.connectedComponentIn,
        mem_connectedComponentIn (mem_ball_self (half_pos hr)), fun y hy f hf => ?_,
        fun f f' hf hf' y hy he => eqOn_of_pullsBack hg hκ
          isPreconnected_connectedComponentIn hf hf' hy he⟩
      obtain ⟨Φ, hyΦ, hΦ, hball⟩ := hchart (f y)
      obtain ⟨O, hO⟩ := hf.exists_linearIsometryEquiv hΦ hyΦ
      have hmem : ∀ w ∈ connectedComponentIn (ball x₀ (r / 2)) x₀,
          sphereMap O w ∈ Φ.target := fun w hw => by
        refine hball ?_
        rw [mem_ball, hO.self_of_nhds.2, dist_sphereMap]
        have h1 := connectedComponentIn_subset _ _ hw
        have h2 := connectedComponentIn_subset _ _ hy
        rw [mem_ball] at h1 h2
        linarith [dist_triangle w x₀ y, dist_comm x₀ y]
      refine ⟨fun w => Φ.symm (sphereMap O w), ?_,
        fun w hw => pullsBack_symm_comp_sphereMap hΦ O (hmem w hw)⟩
      filter_upwards [hO] with w hw
      rw [← hw.2]
      exact Φ.left_inv hw.1) h₀
  -- it is a local diffeomorphism onto `M`
  have hld : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F := fun y => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint ((hF y).mono fun w hw => hw.1) ?_
    let A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) F y
    have hinj : Injective (A : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := (hF y).self_of_nhds.2 v v
      have hv' : mfderiv (𝓡 n) (𝓡 n) F y v = (0 : EuclideanSpace ℝ (Fin n)) := hv
      rw [hv', real_inner_self_eq_norm_sq] at h1
      have h2 : ‖inclusionDeriv y v‖ ^ 2 = 0 := by
        rw [← h1]
        exact mul_eq_zero_of_right κ
          (DFunLike.congr_fun (map_zero (g.inner (F y))) _)
      exact inclusionDeriv_injective y
        ((norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)).trans (map_zero _).symm)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (A : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))) hinj⟩
  have hcont : Continuous F := hld.contMDiff.continuous
  have hsurj : Surjective F := by
    rw [← range_eq_univ]
    refine IsClopen.eq_univ ⟨(isCompact_range hcont).isClosed, hld.isOpen_range⟩ ?_
    exact range_nonempty F
  -- the group
  let Γ : Subgroup ((EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) :=
    { carrier := {O | ∀ y : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), F (sphereMap O y) = F y}
      one_mem' := fun y => rfl
      mul_mem' := fun {a b} ha hb y =>
        (show sphereMap (a * b) y = sphereMap a (sphereMap b y) from Subtype.ext rfl) ▸
          (ha _).trans (hb y)
      inv_mem' := fun {a} ha y => by
        have h1 : sphereMap a (sphereMap a⁻¹ y) = y := Subtype.ext (a.apply_symm_apply _)
        exact (ha _).symm.trans (congrArg F h1) }
  have hfree : ∀ O ∈ Γ, ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), sphereMap O p = p → O = 1 := by
    intro O hO p hp
    obtain ⟨N, hNo, hpN, hN⟩ : ∃ N, IsOpen N ∧ p ∈ N ∧ InjOn F N := by
      obtain ⟨Φ, hpΦ, hΦ⟩ := hld p
      exact ⟨Φ.source, Φ.open_source, hpΦ, Φ.toPartialEquiv.injOn.congr hΦ.symm⟩
    refine eq_of_eqOn_isOpen (z := p)
      (hNo.inter (hNo.preimage (contMDiff_sphereMap O).continuous))
      ⟨hpN, (by rwa [hp] : sphereMap O p ∈ N)⟩
      fun y hy => ?_
    exact (hN hy.2 hy.1 (hO y)).trans (Subtype.ext rfl)
  have hfibre : ∀ a b, F a = F b ↔ ∃ O ∈ Γ, sphereMap O a = b := by
    refine fun a b => ⟨fun hab => ?_, ?_⟩
    · obtain ⟨Φ, hΦs, hΦ⟩ := exists_devChart hg hκ (F a)
      obtain ⟨Oa, hOa⟩ := (hF a).exists_linearIsometryEquiv hΦ hΦs
      obtain ⟨Ob, hOb⟩ := (hF b).exists_linearIsometryEquiv hΦ (hab ▸ hΦs)
      set O := Ob⁻¹ * Oa with hOdef
      have hval : ∀ y, sphereMap Ob (sphereMap O y) = sphereMap Oa y := fun y =>
        Subtype.ext (Ob.apply_symm_apply _)
      have hinjb : Injective (sphereMap Ob) := fun y y' h =>
        Subtype.ext (Ob.injective (congrArg Subtype.val h))
      have hab' : sphereMap O a = b := hinjb <| by
        rw [hval, ← hOa.self_of_nhds.2, ← hOb.self_of_nhds.2, hab]
      refine ⟨O, fun y => ?_, hab'⟩
      have hcomp : ∀ y, PullsBack g κ (F ∘ sphereMap O) y := fun y => by
        filter_upwards [(contMDiff_sphereMap O).continuous.continuousAt.eventually
          (hF (sphereMap O y))] with w hw
        refine ⟨hw.1.comp w (contMDiff_sphereMap O w), fun v v' => ?_⟩
        have h1 := mfderiv_comp w (hw.1.mdifferentiableAt (by simp))
          ((contMDiff_sphereMap O).mdifferentiableAt (by simp))
        have key : ∀ u : (EuclideanSpace ℝ (Fin n)), mfderiv (𝓡 n) (𝓡 n) (F ∘ sphereMap O) w u =
            mfderiv (𝓡 n) (𝓡 n) F (sphereMap O w) (mfderiv (𝓡 n) (𝓡 n) (sphereMap O) w u) :=
          fun u => congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L u) h1
        rw [key v, key v']
        refine (hw.2 _ _).trans ?_
        rw [inclusionDeriv_mfderiv_sphereMap, inclusionDeriv_mfderiv_sphereMap]
        exact O.inner_map_map _ _
      refine eqOn_of_pullsBack hg hκ isPreconnected_univ (fun y _ => hcomp y) (fun y _ => hF y)
        (mem_univ a) ?_ (mem_univ y)
      filter_upwards [hOa, ((contMDiff_sphereMap O).continuous.tendsto' a b hab').eventually hOb]
        with w hw hw'
      exact Φ.toPartialEquiv.injOn hw'.1 hw.1 (hw'.2.trans ((hval w).trans hw.2.symm))
    · rintro ⟨O, hO, rfl⟩
      exact (hO a).symm
  have hfin : Finite Γ := by
    have a : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := Φ₀ q
    have hfib : (F ⁻¹' {F a}).Finite := by
      have hd : ∀ y, ∃ N ∈ 𝓝 y, InjOn F N := fun y => by
        obtain ⟨Φ, hyΦ, hΦ⟩ := hld y
        exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ, Φ.toPartialEquiv.injOn.congr hΦ.symm⟩
      choose N hN hNi using hd
      obtain ⟨t, htK, ht⟩ := ((isClosed_singleton.preimage hcont).isCompact (s := F ⁻¹' {F a}))
        |>.elim_nhds_subcover N (fun y _ => hN y)
      refine t.finite_toSet.subset fun y hy => ?_
      obtain ⟨w, hwt, hyw⟩ := mem_iUnion₂.1 (ht hy)
      exact hNi w hyw (mem_of_mem_nhds (hN w)) (hy.trans (htK w hwt).symm) ▸ hwt
    have := hfib.to_subtype
    refine Finite.of_injective (fun O : Γ => (⟨sphereMap O.1 a, O.2 a⟩ : F ⁻¹' {F a}))
      fun O O' h => ?_
    have h' : sphereMap O.1 a = sphereMap O'.1 a := congrArg Subtype.val h
    have h1 : sphereMap (O'.1⁻¹ * O.1) a = a := Subtype.ext (by
      show O'.1.symm (O.1 a) = (a : EuclideanSpace ℝ (Fin (n + 1)))
      rw [show O.1 a = O'.1 a from congrArg Subtype.val h', O'.1.symm_apply_apply])
    exact Subtype.ext (inv_mul_eq_one.1
      (hfree _ (Γ.mul_mem (Γ.inv_mem O'.2) O.2) a h1)).symm
  refine ⟨Γ, hfin, fun O hO p hp => hfree O hO p (Subtype.ext hp), F, hsurj, hld, fun a b => ?_⟩
  rw [hfibre]
  exact exists_congr fun O => and_congr_right fun _ => Subtype.ext_iff

end Riemannian.SphereGeometry
