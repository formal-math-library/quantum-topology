/-
Orientable quotients of the round cylinder.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeShell
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CylinderIsometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.DeckOrientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientable quotients of the round cylinder

Let `ρ` be a map of punctured space to a manifold that pulls `Q g` back to the round cylinder.
Two points with one image differ by a local isometry of the cylinder, which is a dilation of an
orthogonal map or an inversion composed with one, and which commutes with `ρ` everywhere.  If one
of the dilations changes the norm, the image is that of an annulus.  Otherwise, if the manifold is
orientable, the only one is the identity and there is at most one inversion, `x ↦ -c x / |x|²`.

* `Riemannian.Surgery.IsCylinderMap`.
* `Riemannian.Surgery.IsCylinderMap.eqOn`: it is determined by a germ.
* `Riemannian.Surgery.IsCylinderMap.exists_deck`.
* `Riemannian.Surgery.IsCylinderMap.injOn_or_antipodal_or_periodic`: the trichotomy.
-/

open Bundle Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Neck

open Surgery (cylinder)
open Coord (Space)

variable {h h' : Space 3 → Space 3} {z : Space 3}

/-- Local isometries of the cylinder compose. -/
theorem IsCylinderIsometryAt.comp (h1 : IsCylinderIsometryAt h' (h z))
    (h2 : IsCylinderIsometryAt h z) : IsCylinderIsometryAt (h' ∘ h) z := by
  filter_upwards [h2, h2.self_of_nhds.1.continuousAt.eventually h1]
    with y ⟨hd, hy, hhy, hiso⟩ ⟨hd', _, hhy', hiso'⟩
  refine ⟨hd'.comp y hd, hy, hhy', fun u v => ?_⟩
  rw [fderiv_comp y (hd'.differentiableAt (by simp)) (hd.differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, hiso', hiso, Function.comp_apply]
  field_simp [norm_ne_zero_iff.2 hhy]

/-- A dilation of an orthogonal map is an isometry of the cylinder. -/
theorem isCylinderIsometryAt_dilation {c : ℝ} (hc : c ≠ 0) (O : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hz : z ≠ 0) :
    IsCylinderIsometryAt (fun y => c • O y) z := by
  filter_upwards [eventually_ne_nhds hz] with y hy
  let A : Space 3 →L[ℝ] Space 3 := c • (O.toContinuousLinearEquiv : Space 3 →L[ℝ] Space 3)
  refine ⟨A.contDiff.contDiffAt, hy, smul_ne_zero hc fun h => hy (O.map_eq_zero_iff.1 h),
    fun u v => ?_⟩
  rw [show fderiv ℝ (fun y => c • O y) y = A from A.fderiv]
  show ⟪c • O u, c • O v⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, O.inner_map_map, norm_smul, O.norm_map, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp [norm_ne_zero_iff.2 hy]

/-- The inversion in the unit sphere is an isometry of the cylinder. -/
theorem isCylinderIsometryAt_unitInversion (hz : z ≠ 0) :
    IsCylinderIsometryAt unitInversion z := by
  filter_upwards [eventually_ne_nhds hz] with y hy
  refine ⟨contDiffAt_unitInversion hy, hy, unitInversion_ne_zero hy, fun u v => ?_⟩
  rw [inner_fderiv_unitInversion hy, norm_unitInversion]
  field_simp

/-- An inversion composed with an orthogonal map is an isometry of the cylinder. -/
theorem isCylinderIsometryAt_inversion {c : ℝ} (hc : c ≠ 0) (O : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hz : z ≠ 0) :
    IsCylinderIsometryAt (fun y => (c / ‖y‖ ^ 2) • O y) z := by
  have h := (isCylinderIsometryAt_dilation hc O (unitInversion_ne_zero hz)).comp
    (isCylinderIsometryAt_unitInversion hz)
  have he : (fun y => c • O y) ∘ unitInversion = fun y => (c / ‖y‖ ^ 2) • O y := by
    funext y
    simp [unitInversion, smul_smul, div_eq_mul_inv]
  rwa [he] at h

/-- No inversion is the identity near a point. -/
theorem not_eventually_inversion_eq {c : ℝ} (hc : 0 < c) (O : Space 3 ≃ₗᵢ[ℝ] Space 3)
    {a : Space 3} (ha : a ≠ 0)
    (h : ∀ᶠ y in 𝓝 a, (c / ‖y‖ ^ 2) • O y = y) : False := by
  have hn : ∀ y : Space 3, y ≠ 0 → (c / ‖y‖ ^ 2) • O y = y → ‖y‖ ^ 2 = c := fun y hy he => by
    have := congrArg norm he
    rw [norm_smul, O.norm_map, Real.norm_of_nonneg (by positivity)] at this
    field_simp at this
    linarith
  have ht : Tendsto (fun t : ℝ => t • a) (𝓝[>] 1) (𝓝 a) :=
    ((by fun_prop : Continuous fun t : ℝ => t • a).tendsto' 1 a (one_smul ℝ a)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, htA, ht1⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have ht1' : (1 : ℝ) < t := ht1
  have h1 := hn (t • a) (smul_ne_zero (by positivity) ha) htA
  have h2 := hn a ha h.self_of_nhds
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2] at h1
  nlinarith [mul_pos hc (sub_pos.2 ht1')]

/-- A dilation of an orthogonal map that is the identity near a point is the identity. -/
theorem dilation_eq_id {c : ℝ} {O : Space 3 ≃ₗᵢ[ℝ] Space 3} {a : Space 3}
    (h : ∀ᶠ y in 𝓝 a, c • O y = y) :
    ∀ y, c • O y = y := by
  let A : Space 3 →L[ℝ] Space 3 := c • (O.toContinuousLinearEquiv : Space 3 →L[ℝ] Space 3)
  have : A = ContinuousLinearMap.id ℝ (Space 3) := (A.hasFDerivAt (x := a)).unique
    ((hasFDerivAt_id a).congr_of_eventuallyEq h)
  exact fun y => congrArg (fun L : Space 3 →L[ℝ] Space 3 => L y) this

end Riemannian.Neck

namespace Riemannian.Surgery

open Neck (IsCylinderIsometryAt)
open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {Q : ℝ} {ρ ρ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The map `ρ` pulls `Q g` back to the round cylinder on punctured space. -/
structure IsCylinderMap (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (Q : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The scale is positive. -/
  scale_pos : 0 < Q
  /-- The map is smooth off the origin. -/
  contMDiffAt : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ ρ x
  /-- The rescaled pullback is the cylinder. -/
  pullback_eq : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → Q • pullback g ρ x = cylinder x

/-- The defining equation, applied to vectors. -/
theorem IsCylinderMap.inner_eq (h : IsCylinderMap g Q ρ) {x : Space 3} (hx : x ≠ 0)
    (u v : Space 3) :
    Q * g.inner (ρ x) (mfderiv (𝓡 3) (𝓡 3) ρ x u) (mfderiv (𝓡 3) (𝓡 3) ρ x v) =
      2 / ‖x‖ ^ 2 * ⟪u, v⟫ := by
  rw [← cylinder_apply, ← h.pullback_eq x hx]
  rfl

/-- The differential of a cylinder map is bijective. -/
theorem IsCylinderMap.bijective_mfderiv (h : IsCylinderMap g Q ρ) {x : Space 3} (hx : x ≠ 0) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) ρ x) := by
  let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) ρ x
  have hinj : Injective (A : Space 3 →ₗ[ℝ] Space 3) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := h.inner_eq hx v v
    rw [show mfderiv (𝓡 3) (𝓡 3) ρ x v = (0 : Space 3) from hv] at h1
    have h0 : g.inner (ρ x) (0 : Space 3) (0 : Space 3) = 0 :=
      DFunLike.congr_fun (map_zero (g.inner (ρ x))) _
    rw [h0, mul_zero, eq_comm, mul_eq_zero,
      or_iff_right (div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)))] at h1
    exact inner_self_eq_zero.1 h1
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (A : Space 3 →ₗ[ℝ] Space 3)) hinj⟩

/-- A cylinder map has smooth local inverses. -/
theorem IsCylinderMap.exists_localInverse (h : IsCylinderMap g Q ρ) {x : Space 3} (hx : x ≠ 0) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (Space 3) M ∞, x ∈ Φ.source ∧
      (∀ y ∈ Φ.source, y ≠ 0) ∧ EqOn ρ Φ Φ.source := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    ((eventually_ne_nhds hx).mono fun y hy => h.contMDiffAt y hy) (h.bijective_mfderiv hx)
  let e := Φ.toOpenPartialHomeomorph.restrOpen {0}ᶜ isOpen_compl_singleton
  let Φ' : PartialDiffeomorph (𝓡 3) (𝓡 3) (Space 3) M ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  exact ⟨Φ', ⟨hxΦ, hx⟩, fun y hy => hy.2, hΦ.mono inter_subset_left⟩

/-- Read through a local inverse of one cylinder map, another of the same scale is a local isometry
of the cylinder. -/
theorem IsCylinderMap.isCylinderIsometryAt_symm_comp (h : IsCylinderMap g Q ρ)
    (h' : IsCylinderMap g Q ρ') {Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (Space 3) M ∞}
    (hΦ0 : ∀ y ∈ Φ.source, y ≠ 0) (hΦ : EqOn ρ Φ Φ.source) {x : Space 3} (hx : x ≠ 0)
    (hxΦ : ρ' x ∈ Φ.target) : IsCylinderIsometryAt (fun y => Φ.symm (ρ' y)) x := by
  have hev : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ ρ' y ∈ Φ.target := (eventually_ne_nhds hx).and
    ((h'.contMDiffAt x hx).continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hxΦ))
  filter_upwards [hev, hev.eventually_nhds] with y ⟨hy, hyt⟩ hy'
  have hs : Φ.symm (ρ' y) ∈ Φ.source := Φ.map_target hyt
  have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => Φ.symm (ρ' y)) y :=
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hyt)).comp y (h'.contMDiffAt y hy)
  refine ⟨contMDiffAt_iff_contDiffAt.1 hd, hy, hΦ0 _ hs, fun u v => ?_⟩
  have hcomp : (ρ ∘ fun y => Φ.symm (ρ' y)) =ᶠ[𝓝 y] ρ' := hy'.mono fun w hw =>
    (hΦ (Φ.map_target hw.2)).trans (Φ.right_inv hw.2)
  have h1 := mfderiv_comp y ((h.contMDiffAt _ (hΦ0 _ hs)).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))
  rw [hcomp.mfderiv_eq] at h1
  have key : ∀ w : Space 3, (mfderiv (𝓡 3) (𝓡 3) ρ' y w : Space 3) =
      mfderiv (𝓡 3) (𝓡 3) ρ (Φ.symm (ρ' y))
      (fderiv ℝ (fun y => Φ.symm (ρ' y)) y w) := fun w => by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun L : Space 3 →L[ℝ] Space 3 => L w) h1
  have h2 := h.inner_eq (hΦ0 _ hs) (fderiv ℝ (fun y => Φ.symm (ρ' y)) y u)
    (fderiv ℝ (fun y => Φ.symm (ρ' y)) y v)
  rw [← key u, ← key v, show ρ (Φ.symm (ρ' y)) = ρ' y from hcomp.self_of_nhds,
    h'.inner_eq hy] at h2
  have hn := norm_ne_zero_iff.2 (hΦ0 _ hs)
  have hn' := norm_ne_zero_iff.2 hy
  field_simp at h2 ⊢
  linarith

/-- **A cylinder map is determined by a germ.** -/
theorem IsCylinderMap.eqOn [T2Space M] (h : IsCylinderMap g Q ρ) (h' : IsCylinderMap g Q ρ')
    {x₀ : Space 3} (hx₀ : x₀ ≠ 0) (he : ρ =ᶠ[𝓝 x₀] ρ') : EqOn ρ ρ' {0}ᶜ := by
  suffices hs : ({0}ᶜ : Set (Space 3)) ⊆ {y | ρ =ᶠ[𝓝 y] ρ'} from fun y hy => (hs hy).self_of_nhds
  have hconn : IsPreconnected ({0}ᶜ : Set (Space 3)) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
  refine hconn.subset_of_closure_inter_subset ?_ ⟨x₀, hx₀, he⟩ ?_
  · exact isOpen_iff_mem_nhds.2 fun y hy => (eventually_eventually_nhds.2 hy :)
  rintro w ⟨hwc, hw0⟩
  have hw : w ≠ 0 := hw0
  have hfw : ρ w = ρ' w := by
    by_contra hne
    obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := t2_separation hne
    obtain ⟨a, ⟨haU, haV⟩, ha⟩ := mem_closure_iff_nhds.1 hwc _
      (inter_mem ((h.contMDiffAt w hw).continuousAt.preimage_mem_nhds (hU.mem_nhds hwU))
        ((h'.contMDiffAt w hw).continuousAt.preimage_mem_nhds (hV.mem_nhds hwV)))
    exact Set.disjoint_left.1 hUV (show ρ a ∈ U from haU) ((ha : ρ =ᶠ[𝓝 a] ρ').eq_of_nhds ▸ haV)
  obtain ⟨Φ, hwΦ, hΦ0, hΦ⟩ := h.exists_localInverse hw
  have hwt : ρ' w ∈ Φ.target := by
    rw [← hfw, hΦ hwΦ]
    exact Φ.map_source hwΦ
  obtain ⟨c, O, hc, hform⟩ :=
    Neck.exists_dilation_or_inversion (h.isCylinderIsometryAt_symm_comp h' hΦ0 hΦ hw hwt)
  have hev : ∀ᶠ y in 𝓝 w, y ∈ Φ.source ∧ ρ' y ∈ Φ.target :=
    (Φ.open_source.eventually_mem hwΦ).and
      ((h'.contMDiffAt w hw).continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hwt))
  have hid : ∀ᶠ y in 𝓝 w, ρ =ᶠ[𝓝 y] ρ' → Φ.symm (ρ' y) = y := hev.mono fun y hy he => by
    rw [← he.eq_of_nhds, hΦ hy.1]
    exact Φ.left_inv hy.1
  suffices hfix : ∀ᶠ y in 𝓝 w, Φ.symm (ρ' y) = y by
    show ρ =ᶠ[𝓝 w] ρ'
    filter_upwards [hev, hfix] with y hy hfy
    conv_lhs => rw [← hfy]
    exact (hΦ (Φ.map_target hy.2)).trans (Φ.right_inv hy.2)
  rcases hform with hform | hform
  · obtain ⟨N, hN, hNo, hwN⟩ := _root_.eventually_nhds_iff.1 (hform.and hid)
    obtain ⟨a, haN, ha⟩ := mem_closure_iff_nhds.1 hwc N (hNo.mem_nhds hwN)
    have := Neck.dilation_eq_id (c := c) (O := O) (a := a) (by
      filter_upwards [hNo.mem_nhds haN, (ha : ρ =ᶠ[𝓝 a] ρ').eventually_nhds] with y hy hy'
      rw [← (hN y hy).1]
      exact (hN y hy).2 hy')
    exact hform.mono fun y hy => hy.trans (this y)
  · exfalso
    obtain ⟨N, hN, hNo, hwN⟩ :=
      _root_.eventually_nhds_iff.1 ((hform.and hid).and (eventually_ne_nhds hw))
    obtain ⟨a, haN, ha⟩ := mem_closure_iff_nhds.1 hwc N (hNo.mem_nhds hwN)
    refine Neck.not_eventually_inversion_eq hc O (hN a haN).2 ?_
    filter_upwards [hNo.mem_nhds haN, (ha : ρ =ᶠ[𝓝 a] ρ').eventually_nhds] with y hy hy'
    rw [← (hN y hy).1.1]
    exact (hN y hy).1.2 hy'

/-- A cylinder map composed with an isometry of the cylinder is a cylinder map. -/
theorem IsCylinderMap.comp (h : IsCylinderMap g Q ρ) {σ : Space 3 → Space 3}
    (hσ : ∀ x ≠ 0, IsCylinderIsometryAt σ x) : IsCylinderMap g Q (ρ ∘ σ) where
  scale_pos := h.scale_pos
  contMDiffAt x hx := (h.contMDiffAt _ (hσ x hx).self_of_nhds.2.2.1).comp x
    (hσ x hx).self_of_nhds.1.contMDiffAt
  pullback_eq x hx := by
    obtain ⟨hd, -, hσx, hiso⟩ := (hσ x hx).self_of_nhds
    ext u v
    show Q * g.inner (ρ (σ x)) (mfderiv (𝓡 3) (𝓡 3) (ρ ∘ σ) x u)
      (mfderiv (𝓡 3) (𝓡 3) (ρ ∘ σ) x v) = _
    have key : ∀ w : Space 3, (mfderiv (𝓡 3) (𝓡 3) (ρ ∘ σ) x w : Space 3) =
        mfderiv (𝓡 3) (𝓡 3) ρ (σ x) (fderiv ℝ σ x w) := fun w => by
      rw [mfderiv_comp x ((h.contMDiffAt _ hσx).mdifferentiableAt (by simp))
        (hd.contMDiffAt.mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) ρ (σ x))
        (congrArg (fun L : Space 3 →L[ℝ] Space 3 => L w) (mfderiv_eq_fderiv (f := σ) (x := x)))
    rw [key u, key v, h.inner_eq hσx, hiso, cylinder_apply]
    field_simp [norm_ne_zero_iff.2 hσx]

/-- **Deck maps.** Two points with one image differ by a dilation of an orthogonal map or an
inversion composed with one that commutes with the cylinder map. -/
theorem IsCylinderMap.exists_deck [T2Space M] (h : IsCylinderMap g Q ρ) {x y : Space 3} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : ρ x = ρ y) :
    ∃ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c ∧
      ((c • O x = y ∧ ∀ w ≠ 0, ρ (c • O w) = ρ w) ∨
        ((c / ‖x‖ ^ 2) • O x = y ∧ ∀ w ≠ 0, ρ ((c / ‖w‖ ^ 2) • O w) = ρ w)) := by
  obtain ⟨Φ, hyΦ, hΦ0, hΦ⟩ := h.exists_localInverse hy
  have hxt : ρ x ∈ Φ.target := by
    rw [hxy, hΦ hyΦ]
    exact Φ.map_source hyΦ
  obtain ⟨c, O, hc, hform⟩ :=
    Neck.exists_dilation_or_inversion (h.isCylinderIsometryAt_symm_comp h hΦ0 hΦ hx hxt)
  have hback : ∀ᶠ w in 𝓝 x, ρ (Φ.symm (ρ w)) = ρ w := by
    filter_upwards [(h.contMDiffAt x hx).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hxt)] with w hw
    exact (hΦ (Φ.map_target hw)).trans (Φ.right_inv hw)
  have hx' : Φ.symm (ρ x) = y := by
    rw [hxy, hΦ hyΦ]
    exact Φ.left_inv hyΦ
  refine ⟨c, O, hc, hform.imp (fun hf => ⟨hf.self_of_nhds.symm.trans hx', ?_⟩)
    fun hf => ⟨hf.self_of_nhds.symm.trans hx', ?_⟩⟩
  · refine (h.comp fun w hw => Neck.isCylinderIsometryAt_dilation hc.ne' O hw).eqOn h hx ?_
    filter_upwards [hf, hback] with w hw hw'
    rwa [Function.comp_apply, ← hw]
  · refine (h.comp fun w hw => Neck.isCylinderIsometryAt_inversion hc.ne' O hw).eqOn h hx ?_
    filter_upwards [hf, hback] with w hw hw'
    rwa [Function.comp_apply, ← hw]

/-- A deck map with a fixed point is the identity near it. -/
theorem IsCylinderMap.eventually_eq_self (h : IsCylinderMap g Q ρ) {σ : Space 3 → Space 3}
    {z : Space 3}
    (hz : z ≠ 0) (hσz : σ z = z) (hσ : ContinuousAt σ z) (hρ : ∀ w ≠ 0, ρ (σ w) = ρ w) :
    ∀ᶠ w in 𝓝 z, σ w = w := by
  obtain ⟨Φ, hzΦ, hΦ0, hΦ⟩ := h.exists_localInverse hz
  have hmem : ∀ᶠ w in 𝓝 z, σ w ∈ Φ.source :=
    hσ.preimage_mem_nhds (by rw [hσz]; exact Φ.open_source.mem_nhds hzΦ)
  filter_upwards [hmem, Φ.open_source.eventually_mem hzΦ] with w hw hw'
  exact Φ.toPartialEquiv.injOn hw hw' ((hΦ hw).symm.trans ((hρ w (hΦ0 w hw')).trans (hΦ hw')))

/-- **Orientable quotients of the cylinder.** Either the map is injective, or its fibres are the
pairs `x, -c x / |x|²`, or the image is that of an annulus. -/
theorem IsCylinderMap.injOn_or_antipodal_or_periodic [T2Space M] (h : IsCylinderMap g Q ρ)
    (ho : Manifold.IsOrientableB (𝓡 3) M) :
    InjOn ρ {0}ᶜ ∨
      (∃ c > (0 : ℝ), ∀ x ≠ 0, ∀ y ≠ 0, ρ x = ρ y ↔ y = x ∨ y = -((c / ‖x‖ ^ 2) • x)) ∨
      ∃ c > (1 : ℝ), ρ '' {0}ᶜ ⊆ ρ '' {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ c} := by
  by_cases hA : ∃ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c ∧ c ≠ 1 ∧ ∀ w ≠ 0, ρ (c • O w) = ρ w
  · refine .inr (.inr ?_)
    obtain ⟨c, O, hc, hρ⟩ : ∃ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 1 < c ∧ ∀ w ≠ 0,
        ρ (c • O w) = ρ w := by
      obtain ⟨c, O, hc, hc1, hρ⟩ := hA
      rcases hc1.lt_or_gt with hlt | hgt
      · refine ⟨c⁻¹, O.symm, one_lt_inv₀ hc |>.2 hlt, fun w hw => ?_⟩
        have := hρ (c⁻¹ • O.symm w) (smul_ne_zero (inv_ne_zero hc.ne')
          fun he => hw (O.symm.map_eq_zero_iff.1 he))
        rw [map_smul, O.apply_symm_apply, smul_inv_smul₀ hc.ne'] at this
        exact this.symm
      · exact ⟨c, O, hgt, hρ⟩
    refine ⟨c, hc, ?_⟩
    have hc0 : 0 < c := one_pos.trans hc
    have hiter : ∀ (k : ℕ) (w : Space 3), w ≠ 0 → ∃ v : Space 3, ‖v‖ = c ^ k * ‖w‖ ∧ ρ v = ρ w := by
      intro k w hw
      induction k with
      | zero => exact ⟨w, by simp, rfl⟩
      | succ k ih =>
        obtain ⟨v, hv, hvw⟩ := ih
        refine ⟨c • O v, ?_, (hρ v fun h0 => ?_).trans hvw⟩
        · rw [norm_smul, O.norm_map, hv, Real.norm_of_nonneg hc0.le, pow_succ]
          ring
        · rw [h0, norm_zero, eq_comm, mul_eq_zero] at hv
          exact hv.elim (pow_ne_zero k hc0.ne') (norm_ne_zero_iff.2 hw)
    rintro _ ⟨w, hw, rfl⟩
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    rcases le_or_gt 1 ‖w‖ with hge | hlt
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hge hc
      have hback : ∀ (j : ℕ) (v : Space 3), v ≠ 0 →
          ∃ u : Space 3, ‖u‖ = ‖v‖ / c ^ j ∧ ρ u = ρ v := by
        intro j v hv
        induction j with
        | zero => exact ⟨v, by simp, rfl⟩
        | succ j ih =>
          obtain ⟨u, hu, huv⟩ := ih
          have hu0 : u ≠ 0 := fun h0 => by
            rw [h0, norm_zero, eq_comm, div_eq_zero_iff] at hu
            exact hu.elim (norm_ne_zero_iff.2 hv) (pow_ne_zero j hc0.ne')
          have hne : c⁻¹ • O.symm u ≠ 0 := smul_ne_zero (inv_ne_zero hc0.ne')
            fun he => hu0 (O.symm.map_eq_zero_iff.1 he)
          refine ⟨c⁻¹ • O.symm u, ?_, ?_⟩
          · rw [norm_smul, O.symm.norm_map, hu, Real.norm_of_nonneg (inv_nonneg.2 hc0.le),
              pow_succ]
            field_simp
          · rw [← hρ _ hne, map_smul, O.apply_symm_apply, smul_inv_smul₀ hc0.ne', huv]
      obtain ⟨u, hu, huw⟩ := hback k w hw
      refine ⟨u, ⟨?_, ?_⟩, huw⟩
      · rw [hu, le_div_iff₀ (by positivity), one_mul]
        exact hk1
      · rw [hu, div_le_iff₀ (by positivity), ← pow_succ']
        exact hk2.le
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_inv₀ hwn).2 hlt.le) hc
      obtain ⟨v, hv, hvw⟩ := hiter (k + 1) w hw
      refine ⟨v, ⟨?_, ?_⟩, hvw⟩
      · rw [hv]
        rw [inv_lt_iff_one_lt_mul₀ hwn] at hk2
        exact hk2.le
      · rw [hv, pow_succ]
        have := mul_le_mul_of_nonneg_right hk1 hwn.le
        rw [inv_mul_cancel₀ hwn.ne'] at this
        nlinarith
  simp only [not_exists, not_and] at hA
  -- a dilation that commutes with `ρ` is the identity
  have hdil : ∀ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c → (∀ w ≠ 0, ρ (c • O w) = ρ w) →
      c = 1 ∧ ∀ w, O w = w := by
    intro c O hc hρ
    obtain rfl : c = 1 := by_contra fun h1 => hA c O hc h1 hρ
    simp only [one_smul] at hρ
    obtain ⟨v, hv, hOv⟩ := FlatCone.exists_fixed_of_det_pos O
      (Manifold.det_pos_of_comp_eq ho isOpen_compl_singleton
        (isConnected_compl_singleton_of_one_lt_rank
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
            0).isPreconnected
        (fun x hx => (h.contMDiffAt x hx).of_le (WithTop.coe_le_coe.2 le_top))
        (fun x hx => h.bijective_mfderiv hx) O.toContinuousLinearEquiv
        (fun x hx he => hx (O.map_eq_zero_iff.1 he)) hρ
        (x := EuclideanSpace.single 0 1) (by simp))
    have := h.eventually_eq_self hv hOv O.continuous.continuousAt hρ
    refine ⟨rfl, fun w => ?_⟩
    simpa using Neck.dilation_eq_id (c := 1) (O := O) (this.mono fun y hy => by simpa using hy) w
  -- an inversion that commutes with `ρ` is antipodal
  have hinv : ∀ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c →
      (∀ w ≠ 0, ρ ((c / ‖w‖ ^ 2) • O w) = ρ w) → ∀ w, O w = -w := by
    intro c O hc hρ
    have h2 : ∀ w, O (O w) = w := (hdil 1 (O.trans O) one_pos fun w hw => by
      have hne : (c / ‖w‖ ^ 2) • O w ≠ 0 := smul_ne_zero (by positivity)
        fun he => hw (O.map_eq_zero_iff.1 he)
      rw [one_smul, ← hρ w hw, ← hρ _ hne]
      congr 1
      rw [map_smul, norm_smul, O.norm_map, Real.norm_of_nonneg (by positivity), smul_smul]
      show O (O w) = _ • O (O w)
      field_simp
      rw [one_smul]).2
    intro w
    by_contra hne
    set u := w + O w
    have hu : u ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_right h0)
    have hOu : O u = u := by rw [map_add, h2, add_comm]
    set z := (√c / ‖u‖) • u
    have hzn : ‖z‖ ^ 2 = c := by
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu),
        Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
    have hz : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hzn
      simp at hzn
      linarith
    have hfix : (c / ‖z‖ ^ 2) • O z = z := by
      rw [hzn, div_self hc.ne', one_smul, map_smul, hOu]
    refine Neck.not_eventually_inversion_eq hc O hz (h.eventually_eq_self
      (σ := fun w => (c / ‖w‖ ^ 2) • O w) hz hfix ?_ hρ)
    exact (Neck.isCylinderIsometryAt_inversion hc.ne' O hz).self_of_nhds.1.continuousAt
  by_cases hI : ∃ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c ∧ ∀ w ≠ 0,
      ρ ((c / ‖w‖ ^ 2) • O w) = ρ w
  · refine .inr (.inl ?_)
    obtain ⟨c, O, hc, hρ⟩ := hI
    have hO := hinv c O hc hρ
    refine ⟨c, hc, fun x hx y hy => ⟨fun hxy => ?_, ?_⟩⟩
    · obtain ⟨d, P, hd, ⟨hy', hP⟩ | ⟨hy', hP⟩⟩ := h.exists_deck hx hy hxy
      · obtain ⟨rfl, hPid⟩ := hdil d P hd hP
        exact .inl (by rw [← hy', one_smul, hPid])
      · have hPneg := hinv d P hd hP
        obtain ⟨hdc, -⟩ := hdil (d / c) (LinearIsometryEquiv.refl ℝ (Space 3)) (div_pos hd hc)
          fun w hw => by
            have hne : (c / ‖w‖ ^ 2) • O w ≠ 0 := smul_ne_zero (by positivity)
              fun he => hw (O.map_eq_zero_iff.1 he)
            rw [← hρ w hw, ← hP _ hne]
            congr 1
            rw [map_smul, norm_smul, O.norm_map, Real.norm_of_nonneg (by positivity), smul_smul,
              hPneg, hO, neg_neg, LinearIsometryEquiv.coe_refl, id_eq]
            congr 1
            field_simp
        obtain rfl : d = c := (div_eq_one_iff_eq hc.ne').1 hdc
        exact .inr (by rw [← hy', hPneg, smul_neg])
    · rintro (rfl | rfl)
      · rfl
      · rw [← hρ x hx, hO, smul_neg]
  · simp only [not_exists, not_and] at hI
    refine .inl fun x hx y hy hxy => ?_
    obtain ⟨d, P, hd, ⟨hy', hP⟩ | ⟨-, hP⟩⟩ := h.exists_deck hx hy hxy
    · obtain ⟨rfl, hPid⟩ := hdil d P hd hP
      rw [← hy', one_smul, hPid]
    · exact absurd hP (hI d P hd)

end Riemannian.Surgery
