import Canon.Bridge.Proofs.SimplyConnectedFour.SpinCores
import Canon.Bridge.Proofs.Spin.LoopClassMap
import Canon.Lemmas.Manifold.HalfSpaceSphereModel
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.BoundingDisc

/-!
# Spin near a point of a plane in the frontier

Let `S` be a simply connected open set and `e` a chart in which `S` is the complement of the plane
`z = 0`. Two classes odd on turns, over `S` and over the chart, differ on the overlap by a class
which is fixed by its value on one circle round the plane, and `S` stays spin with the chart added
exactly if that value is zero. So along a connected part of such planes the property is constant.

## Main definitions

* `SimplyConnectedFour.IsSpinNear`: the set is spin with a neighbourhood of a point added.

## Main results

* `SimplyConnectedFour.isSpinOn_range_planes`, `SimplyConnectedFour.isSpinOn_range_sphereTube`:
  charts and sphere tubes are spin.
* `SimplyConnectedFour.apply_eq_zero_of_isSpinNear`: spin near one point of the plane kills the
  difference of the classes.
* `SimplyConnectedFour.isSpinNear_congr`: constancy along connected sets.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {Z : ClosedFour} {S : Set Z.carrier}

/-- The set stays spin with some neighbourhood of the point added. -/
def IsSpinNear (Z : ClosedFour) (S : Set Z.carrier) (y : Z.carrier) : Prop :=
  ∃ B, IsOpen B ∧ y ∈ B ∧ IsSpinOn Z.orientation (S ∪ B)

/-- The tangent spaces have dimension four. -/
private theorem hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-! ### Spin models -/

/-- An embedding of the plane pair carries some constant orientation to that of the manifold. -/
theorem exists_orientation_preserves {e : ℂ × ℂ → Z.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) :
    ∃ o, (planesOrientation o).Preserves Z.orientation e := by
  let o := (finBasis ℝ (ℂ × ℂ)).orientation
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (planesOrientation o)
    Z.orientation (n := ∞) (by simp) isPreconnected_univ (fun z _ => he z) with h | h
  · exact ⟨o, fun z => h z trivial⟩
  · refine ⟨-o, fun z => ?_⟩
    have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h z trivial)
    rwa [Manifold.Orientation.neg_neg] at this

/-- The image of the plane pair by an embedding is spin. -/
theorem isSpinOn_range_planes {e : ℂ × ℂ → Z.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hei : Injective e) :
    IsSpinOn Z.orientation (range e) := by
  obtain ⟨o, ho⟩ := exists_orientation_preserves he
  obtain ⟨L, hL⟩ := exists_linearEquiv_preserves o
  rw [← L.surjective.range_comp e]
  exact isSpinOn_range (fun v => IsLocalDiffeomorphAt.comp _ _
    (L.toDiffeomorph.isLocalDiffeomorph v) (he _)) (hei.comp L.injective) fun v =>
    Manifold.Orientation.PreservesAt.comp (ho _) (hL v) (he.contMDiff.mdifferentiableAt (by simp))
      (L.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))

/-- The range of a sphere tube is spin: it embeds in four-space. -/
theorem isSpinOn_range_sphereTube {T : SphereModel → Z.carrier} (hT : IsSphereTube Z T) :
    IsSpinOn Z.orientation (range T) := by
  have : Nonempty SphereModel := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let o := (Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)
  have hc : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Manifold.HalfSpace.SphereModel.coord :=
    fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => Manifold.HalfSpace.SphereModel.contMDiff_coord q)
      (Manifold.HalfSpace.SphereModel.bijective_mfderiv_coord p)
  have hinv : invFun T ∘ T = id := invFun_comp hT.injective
  have hd : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ (invFun T) (T q) := fun q =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (hT.isLocalDiffeomorph q) (hinv ▸
      (Diffeomorph.refl ((𝓡 2).prod (𝓡 2)) SphereModel ∞).isLocalDiffeomorph q)
  have hpull : ∀ g : SphereModel → EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ g →
      o.Preserves (Manifold.Orientation.euclidean 4) g → IsSpinOn Z.orientation (range T) := by
    intro g hg hgo
    refine isSpinOn_euclidean.pull hT.isLocalDiffeomorph.isOpen_range (g := g ∘ invFun T) ?_ ?_
      (mapsTo_univ _ _)
    · rintro _ ⟨q, rfl⟩
      exact ((hg.contMDiff.contMDiffAt.comp _ (hd q).contMDiffAt).of_le
        (by simp)).contMDiffWithinAt
    · rintro _ ⟨q, rfl⟩
      refine Manifold.Orientation.PreservesAt.of_comp_right (hT.preserves q) ?_
        ((hg.contMDiff.contMDiffAt.comp _ (hd q).contMDiffAt).mdifferentiableAt (by simp))
        (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      rw [comp_assoc, hinv]
      exact hgo q
  have : PreconnectedSpace SphereModel := by
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
        zero_le_one).isConnected.isPreconnected
    infer_instance
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o (Manifold.Orientation.euclidean 4)
    (n := ∞) (by simp) isPreconnected_univ (fun z _ => hc z) with h | h
  · exact hpull _ hc fun q => h q trivial
  · let r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
    have hr := r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
    exact hpull (r ∘ Manifold.HalfSpace.SphereModel.coord)
      (fun q => IsLocalDiffeomorphAt.comp _ _ (hc q) (hr _)) fun q =>
        Manifold.Orientation.PreservesAt.comp (preservesAt_neg_reflection_four _) (h q trivial)
          (r.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
          ((hc q).contMDiffAt.mdifferentiableAt (by simp))

/-- The image of the plane pair by an embedding is simply connected. -/
theorem isSimplyConnected_image_convex {e : ℂ × ℂ → Z.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hei : Injective e) {D : Set (ℂ × ℂ)}
    (hD : Convex ℝ D) (hne : D.Nonempty) : SimplyConnectedSpace ↥(e '' D) := by
  have : ContractibleSpace ↥D := hD.contractibleSpace hne
  exact ((he.isLocalHomeomorph.isOpenEmbedding_of_injective hei).isEmbedding.homeomorphImage
    D).symm.toHomotopyEquiv.simplyConnectedSpace

/-! ### Classes on the overlap -/

/-- A class of a set killing the feet of all closed curves of frames is zero. -/
theorem eq_zero_of_apply_foot {T : Set Z.carrier} (δ : singularHomology 1 ↥T →+ ZMod 2)
    (h : ∀ γ : C(Circle, ↥(framesOn Z.orientation T)),
      δ (closedCurveClass ((footOn Z.orientation T).comp γ)) = 0) : δ = 0 := by
  have h0 : δ.comp (singularHomologyMap 1 (footOn Z.orientation T)) = 0 :=
    addMonoidHom_ext_closedCurveClass fun γ => by
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, h γ]
      rfl
  refine addMonoidHom_ext_closedCurveClass fun c => ?_
  obtain ⟨p, hp⟩ := Manifold.OrientedFrameBundle.exists_proj_eq Z.orientation
    (by rw [hE]; norm_num) (c 1).1
  have hpT : Manifold.OrientedFrameBundle.otherHomeomorph hE p ∈ framesOn Z.orientation T := by
    show Canon.PositiveFrames.foot Z.orientation.toOther 4 _ ∈ T
    rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
    exact (show Manifold.OrientedFrameBundle.proj p = _ from hp).symm ▸ (c 1).2
  let p₀ : ↥(framesOn Z.orientation T) := ⟨_, hpT⟩
  have hx : footOn Z.orientation T p₀ = c 1 := Subtype.ext (by
    show Canon.PositiveFrames.foot Z.orientation.toOther 4 _ = _
    rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
    exact hp)
  have hg := FundamentalGroup.representsLoop_cast_circleLoop c hx
  obtain ⟨g', hg'⟩ := surjective_map_footOn hE p₀ (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((FundamentalGroup.circleLoop c).cast hx hx)))
  rw [closedCurveClass_eq_loopClassHom hg, ← hg',
    loopClassHom_map_of_homotopic (ContinuousMap.Homotopic.refl _)]
  exact DFunLike.congr_fun h0 _

/-- The values on the iterates of a closed curve. -/
theorem apply_comp_circle {Y : Type} [TopologicalSpace Y] {A : Type*} [AddCommGroup A]
    (φ : singularHomology 1 Y →+ A) (f : C(Circle, Y)) (c : C(Circle, Circle)) :
    φ (closedCurveClass (f.comp c)) = Circle.degree c • φ (closedCurveClass f) := by
  let pw : ℤ → C(Circle, Circle) := fun n => ⟨fun z => z ^ n, continuous_zpow n⟩
  let g : C(Circle × Circle, Circle) := ⟨fun p => p.1 * p.2, continuous_mul⟩
  have hadd : ∀ a b, closedCurveClass (f.comp (pw (a + b))) =
      closedCurveClass (f.comp (pw a)) + closedCurveClass (f.comp (pw b)) := fun a b => by
    have h := closedCurveClass_comp_prodMk (f.comp g) (pw a) (pw b)
    rwa [show (f.comp g).comp ((pw a).prodMk (pw b)) = f.comp (pw (a + b)) from
        ContinuousMap.ext fun z => congrArg f (zpow_add z a b).symm,
      show (f.comp g).comp ((pw a).prodMk (ContinuousMap.const _ (pw b 1))) = f.comp (pw a) from
        ContinuousMap.ext fun z => congrArg f (by simp [g, pw]),
      show (f.comp g).comp ((ContinuousMap.const _ (pw a 1)).prodMk (pw b)) = f.comp (pw b) from
        ContinuousMap.ext fun z => congrArg f (by simp [g, pw])] at h
  have hN : ∀ n, φ (closedCurveClass (f.comp (pw n))) = n • φ (closedCurveClass f) := fun n => by
    let N : ℤ →+ A := AddMonoidHom.mk' (fun n => φ (closedCurveClass (f.comp (pw n))))
      fun a b => by rw [hadd, map_add]
    have h1 : N = zmultiplesHom A (φ (closedCurveClass f)) := AddMonoidHom.ext_int (by
      rw [zmultiplesHom_apply, one_zsmul]
      exact congrArg (fun k => φ (closedCurveClass k))
        (ContinuousMap.ext fun z => congrArg f (zpow_one z)))
    exact DFunLike.congr_fun h1 n
  rw [← hN, closedCurveClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp
    (Circle.homotopic_of_degree_eq (f := c) (g := pw (Circle.degree c))
      (Circle.degree_zpow _).symm))]

/-! ### A plane chart -/

variable {e : ℂ × ℂ → Z.carrier}

/-- The circle of direction and radius `a` round the plane at height `w`. -/
def planeCircle (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    C(Circle, ↥(S ∩ range e)) :=
  ⟨fun θ => ⟨e (a * θ, w), (hmem _).2 (mul_ne_zero ha (Circle.coe_ne_zero θ)), mem_range_self _⟩,
    (he.contMDiff.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- Every closed curve off the plane in the chart is homotopic to an iterate of a circle round
it. -/
theorem exists_homotopic_planeCircle (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    (hei : Injective e) (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) {a : ℂ} (ha : a ≠ 0) (w : ℂ)
    (c : C(Circle, ↥(S ∩ range e))) :
    ∃ d : C(Circle, Circle), c.Homotopic ((planeCircle he hmem ha w).comp d) := by
  let E := (he.isLocalHomeomorph.isOpenEmbedding_of_injective hei).isEmbedding.toHomeomorph
  let z : C(Circle, ℂ × ℂ) := ⟨fun θ => E.symm ⟨(c θ).1, (c θ).2.2⟩,
    E.symm.continuous.comp ((continuous_subtype_val.comp c.continuous).subtype_mk _)⟩
  have hz : ∀ θ, e (z θ) = (c θ).1 := fun θ => congrArg Subtype.val (E.apply_symm_apply _)
  have hz1 : ∀ θ, (z θ).1 ≠ 0 := fun θ => (hmem _).1 ((hz θ).symm ▸ (c θ).2.1)
  let q : Circle → ℂ := fun θ => (z θ).1 / a
  have hq : ∀ θ, q θ ≠ 0 := fun θ => div_ne_zero (hz1 θ) ha
  have hqc : Continuous q := (continuous_fst.comp z.continuous).div_const a
  have hdm : ∀ θ, q θ / ‖q θ‖ ∈ Submonoid.unitSphere ℂ := fun θ =>
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hq θ))])
  let d : C(Circle, Circle) := ⟨fun θ => ⟨q θ / ‖q θ‖, hdm θ⟩,
    (hqc.div (Complex.continuous_ofReal.comp hqc.norm)
      fun θ => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hq θ))).subtype_mk hdm⟩
  have hp : ∀ (s : unitInterval) θ, 0 < (1 - (s : ℝ)) + s / ‖q θ‖ := fun s θ => by
    have h0 : 0 < 1 / ‖q θ‖ := one_div_pos.2 (norm_pos_iff.2 (hq θ))
    rcases eq_or_lt_of_le s.2.2 with h | h
    · rw [show (s : ℝ) = 1 from h]; simpa using h0
    · have : 0 ≤ (s : ℝ) / ‖q θ‖ := div_nonneg s.2.1 (norm_nonneg _)
      linarith
  let H : unitInterval × Circle → ℂ × ℂ := fun x =>
    ((((1 - (x.1 : ℝ)) + x.1 / ‖q x.2‖ : ℝ) : ℂ) * (z x.2).1,
      (1 - (x.1 : ℝ)) • (z x.2).2 + (x.1 : ℝ) • w)
  have hH : Continuous H := by
    refine Continuous.prodMk (Continuous.mul (Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun x : unitInterval × Circle => 1 - (x.1 : ℝ)).add
        ((by fun_prop : Continuous fun x : unitInterval × Circle => (x.1 : ℝ)).div
          (hqc.norm.comp continuous_snd) fun x => norm_ne_zero_iff.2 (hq x.2)))) ?_) ?_ <;>
      fun_prop
  refine ⟨d, ⟨⟨⟨fun x => ⟨e (H x),
    (hmem _).2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (hp x.1 x.2).ne') (hz1 x.2)),
    mem_range_self _⟩, (he.contMDiff.continuous.comp hH).subtype_mk _⟩, fun θ => ?_, fun θ => ?_⟩⟩⟩
  · refine Subtype.ext (Eq.trans ?_ (hz θ))
    simp [H]
  · refine Subtype.ext (congrArg e (Prod.ext ?_ ?_))
    · show ((((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) / ‖q θ‖ : ℝ)) : ℂ) *
        (z θ).1 = a * (q θ / ‖q θ‖)
      rw [Set.Icc.coe_one, sub_self, zero_add, Complex.ofReal_div, Complex.ofReal_one,
        ← mul_div_assoc, mul_div_cancel₀ (z θ).1 ha, one_div_mul_eq_div]
    · simp [H]

variable {u : singularHomology 1 ↥(framesOn Z.orientation S) →+ ZMod 2}
  {v : singularHomology 1 ↥(framesOn Z.orientation (range e)) →+ ZMod 2}
  {δ : singularHomology 1 ↥(S ∩ range e) →+ ZMod 2}

/-- A value zero on one circle round the plane is zero on all closed curves off it. -/
theorem eq_zero_of_apply_planeCircle (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    (hei : Injective e) (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) {a : ℂ} (ha : a ≠ 0) {w : ℂ}
    (h : δ (closedCurveClass (planeCircle he hmem ha w)) = 0) : δ = 0 :=
  addMonoidHom_ext_closedCurveClass fun c => by
    obtain ⟨d, hd⟩ := exists_homotopic_planeCircle he hei hmem ha w c
    rw [closedCurveClass_eq_of_homotopic hd, apply_comp_circle δ, h, smul_zero]
    rfl

/-- **Spin near one point of the plane** kills the difference of the classes. -/
theorem apply_eq_zero_of_isSpinNear [SimplyConnectedSpace ↥S]
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hei : Injective e)
    (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) (hu : IsTurnOdd u) (hv : IsTurnOdd v)
    (hrel : ∀ γ : C(Circle, ↥(framesOn Z.orientation (S ∩ range e))),
      v (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_right)).comp γ)) =
        u (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp γ)) +
          δ (closedCurveClass ((footOn Z.orientation (S ∩ range e)).comp γ)))
    {w : ℂ} (h : IsSpinNear Z S (e (0, w))) : δ = 0 := by
  obtain ⟨B, hB, hyB, vB, hvB⟩ := h
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 (hB.preimage he.contMDiff.continuous)
    ((0 : ℂ), w) hyB
  set D := ball ((0 : ℂ), w) r with hDdef
  set B' := e '' D
  have := isSimplyConnected_image_convex he hei (convex_ball ((0 : ℂ), w) r)
    (nonempty_ball.2 hr)
  have hB'B : B' ⊆ S ∪ B := fun y ⟨z, hz, hzy⟩ => Or.inr (hzy ▸ hrB hz)
  have hB'R : B' ⊆ range e := image_subset_range _ _
  have hT : S ∩ B' ⊆ S ∩ range e := inter_subset_inter_right S hB'R
  have hu' : u = restrictHom (preimage_mono (subset_union_left (t := B))) vB :=
    eq_of_simplyConnected hu (hvB.restrictHom subset_union_left)
  have hv' : restrictHom (preimage_mono hB'R) v = restrictHom (preimage_mono hB'B) vB :=
    eq_of_simplyConnected (hv.restrictHom hB'R) (hvB.restrictHom hB'B)
  have hzero : δ.comp (singularHomologyMap 1 (ContinuousMap.inclusion hT)) = 0 :=
    eq_zero_of_apply_foot _ fun γ => by
      let γ' : C(Circle, ↥(framesOn Z.orientation (S ∩ range e))) :=
        (ContinuousMap.inclusion (preimage_mono hT)).comp γ
      let γB : C(Circle, ↥(framesOn Z.orientation B')) :=
        (ContinuousMap.inclusion (preimage_mono inter_subset_right)).comp γ
      have h1 := hrel γ'
      have h2 := congrArg (fun f => f (closedCurveClass γB)) hv'
      simp only [restrictHom_closedCurveClass] at h2
      rw [hu', restrictHom_closedCurveClass] at h1
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
      exact (left_eq_add.1 ((h1.symm.trans h2).symm))
  have ha : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine eq_zero_of_apply_planeCircle he hei hmem ha (w := w) ?_
  have hin : ∀ θ, (planeCircle he hmem ha w θ).1 ∈ S ∩ B' := fun θ =>
    ⟨(planeCircle he hmem ha w θ).2.1, mem_image_of_mem e (by
      rw [hDdef, mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by simpa using hr)
      rw [dist_zero_right, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith)⟩
  let c : C(Circle, ↥(S ∩ B')) := ⟨fun θ => ⟨(planeCircle he hmem ha w θ).1, hin θ⟩,
    (continuous_subtype_val.comp (planeCircle he hmem ha w).continuous).subtype_mk _⟩
  have := DFunLike.congr_fun hzero (closedCurveClass c)
  rwa [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at this

/-- Two classes on a plane chart and the set differ by one class of the overlap. -/
theorem exists_sub_overlap (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) (hu : IsTurnOdd u) (hv : IsTurnOdd v) :
    PathConnectedSpace ↥(S ∩ range e) ∧ Nonempty ↥(framesOn Z.orientation (S ∩ range e)) ∧
    ∃ δ : singularHomology 1 ↥(S ∩ range e) →+ ZMod 2,
      ∀ γ : C(Circle, ↥(framesOn Z.orientation (S ∩ range e))),
      v (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_right)).comp γ)) =
        u (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp γ)) +
          δ (closedCurveClass ((footOn Z.orientation (S ∩ range e)).comp γ)) := by
  have hset : S ∩ range e = e '' ({(0 : ℂ)}ᶜ ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨hy, z, rfl⟩
      exact ⟨z, ⟨(hmem z).1 hy, trivial⟩, rfl⟩
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      exact ⟨(hmem z).2 hz, mem_range_self z⟩
  have hpc : PathConnectedSpace ↥(S ∩ range e) := isPathConnected_iff_pathConnectedSpace.1
    (hset ▸ ((isPathConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0).prod isPathConnected_univ).image
        he.contMDiff.continuous)
  have hne := nonempty_framesOn (Z := Z)
    (show e (1, 0) ∈ S ∩ range e from ⟨(hmem _).2 one_ne_zero, mem_range_self _⟩)
  obtain ⟨p₀⟩ := hne
  obtain ⟨δ, hδ⟩ := (hu.restrictHom inter_subset_left).exists_sub hE p₀
    (hv.restrictHom inter_subset_right)
  refine ⟨hpc, ⟨p₀⟩, δ, fun γ => ?_⟩
  have := hδ γ
  rwa [restrictHom_closedCurveClass, restrictHom_closedCurveClass] at this

/-- **Spin near one point of the plane gives spin with the chart added.** -/
theorem isSpinOn_union_range (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hei : Injective e)
    (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) {w : ℂ} (h : IsSpinNear Z S (e (0, w))) :
    IsSpinOn Z.orientation (S ∪ range e) := by
  obtain ⟨v, hv⟩ := isSpinOn_range_planes he hei
  obtain ⟨B, hB, hyB, vB, hvB⟩ := h
  have hu := hvB.restrictHom (subset_union_left (s := S) (t := B))
  obtain ⟨hpc, ⟨p₀⟩, δ, hδ⟩ := exists_sub_overlap he hmem hu hv
  have hδ0 := apply_eq_zero_of_isSpinNear he hei hmem hu hv hδ ⟨B, hB, hyB, vB, hvB⟩
  obtain ⟨w', hw', -, -⟩ := exists_isTurnOdd_union hE hS he.isOpen_range p₀ hu hv fun γ => by
    rw [hδ γ, hδ0, AddMonoidHom.zero_apply, add_zero]
  exact ⟨w', hw'⟩

/-- **Constancy.**  Along a preconnected set covered by such charts spin near one point gives
spin near all. -/
theorem isSpinNear_congr (hS : IsOpen S) [SimplyConnectedSpace ↥S] {L : Set Z.carrier}
    (hL : IsPreconnected L)
    (hch : ∀ y ∈ L, ∃ e : ℂ × ℂ → Z.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e ∧
      Injective e ∧ (∀ z, e z ∈ S ↔ z.1 ≠ 0) ∧ y ∈ range e)
    (hLS : Disjoint L S) {a b : Z.carrier} (ha : a ∈ L) (hb : b ∈ L) (h : IsSpinNear Z S a) :
    IsSpinNear Z S b := by
  by_contra hn
  let G : Set Z.carrier := {y | IsSpinNear Z S y}
  have hG : IsOpen G := isOpen_iff_forall_mem_open.2 fun y ⟨B, hB, hy, hsp⟩ =>
    ⟨B, fun y' hy' => ⟨B, hB, hy', hsp⟩, hB, hy⟩
  choose e he hei hmem hy using hch
  let G' : Set Z.carrier := ⋃ y : {y : L // (y : Z.carrier) ∉ G}, range (e y.1.1 y.1.2)
  have hG' : IsOpen G' := isOpen_iUnion fun y => (he y.1.1 y.1.2).isOpen_range
  obtain ⟨x, hxL, hxG, hxG'⟩ := hL G G' hG hG' (fun y hyL => by
      by_cases hyG : y ∈ G
      · exact Or.inl hyG
      · exact Or.inr (mem_iUnion.2 ⟨⟨⟨y, hyL⟩, hyG⟩, hy y hyL⟩))
    ⟨a, ha, h⟩ ⟨b, hb, mem_iUnion.2 ⟨⟨⟨b, hb⟩, hn⟩, hy b hb⟩⟩
  obtain ⟨⟨⟨y, hyL⟩, hyG⟩, z, hz⟩ := mem_iUnion.1 hxG'
  have hz1 : z.1 = 0 := not_not.1 fun h' =>
    disjoint_left.1 hLS hxL (hz ▸ (hmem y hyL z).2 h')
  have hspin : IsSpinNear Z S (e y hyL (0, z.2)) := by
    rw [show ((0 : ℂ), z.2) = z from Prod.ext hz1.symm rfl, hz]
    exact hxG
  exact hyG ⟨_, (he y hyL).isOpen_range, hy y hyL,
    isSpinOn_union_range hS (he y hyL) (hei y hyL) (hmem y hyL) hspin⟩

end SimplyConnectedFour
