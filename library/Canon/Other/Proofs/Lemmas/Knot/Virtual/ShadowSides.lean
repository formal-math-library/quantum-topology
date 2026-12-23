import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension

/-!
# The two sides of the projection of a link

Near a point of a regular projection the shadow is the horizontal axis of a positive chart, or
both axes at a double point. So at each parameter that is no double point there is one region on
either side, it does not change between double points, and the four regions at a crossing are
each named twice, once from either strand.

## Main definitions

* `Canon.SurfaceLink.sideRegion`: the region beside the projection.

## Main results

* `Canon.SurfaceLink.exists_sideRegion_near`;
* `Canon.SurfaceLink.sideRegion_eq_of_noDoublePoint`;
* `Canon.SurfaceLink.exists_sideRegion_corner`.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold Topology ContDiff

namespace Canon.SurfaceLink

open SmoothDisc (cross isPositiveFrame_euclideanOrientation)

/-- Two Booleans as a sign: positive for `true`. -/
def sideSign (b : Bool) : ℝ := if b then 1 else -1

/-- A sign is not zero. -/
theorem sideSign_ne_zero (b : Bool) : sideSign b ≠ 0 := by cases b <;> simp [sideSign]

/-- A map turns the velocity of a plane curve into that of its image. -/
theorem curveVelocity_comp_plane {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {f : EuclideanSpace ℝ (Fin 2) → M}
    {l : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} {e q : EuclideanSpace ℝ (Fin 2)}
    (hl : HasDerivAt l e t) (hq : l t = q) (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f q) :
    (curveVelocity (𝓡 2) (f ∘ l) t : EuclideanSpace ℝ (Fin 2)) =
      differential (𝓡 2) (𝓡 2) f q e := by
  subst hq
  rw [curveVelocity, mfderiv_comp t hf hl.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    hl.hasFDerivAt.hasMFDerivAt.mfderiv]
  show mfderiv (𝓡 2) (𝓡 2) f (l t) ((1 : ℝ) • e) = _
  rw [one_smul]
  rfl

/-- Curves that agree near a parameter have one velocity there. -/
theorem curveVelocity_congr_of_eventuallyEq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {γ γ' : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    (curveVelocity (𝓡 2) γ t : EuclideanSpace ℝ (Fin 2)) = curveVelocity (𝓡 2) γ' t :=
  DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- A curve leaves the projection at a parameter towards one of its sides: it starts there, and its
velocity with that of the projection makes a positive frame, the projection first for the left. -/
def IsLeaving (i : Fin L.numComponents) (t : ℝ) (left : Bool) (c : ℝ → S.carrier) : Prop :=
  MDifferentiableAt 𝓘(ℝ) (𝓡 2) c 0 ∧ c 0 = L.shadow i t ∧
    IsPositiveFrame (S.orientation.orient (L.shadow i t))
      (if left then planeFrame (L.shadowVelocity i t) (curveVelocity (𝓡 2) c 0)
        else planeFrame (curveVelocity (𝓡 2) c 0) (L.shadowVelocity i t))

/-- The region on a side of the projection at a parameter: the points off the shadow whose
component some curve leaving to that side enters at once. -/
def sideRegion (i : Fin L.numComponents) (t : ℝ) (left : Bool) : Set S.carrier :=
  {y | y ∉ L.shadowImage ∧ ∃ c, L.IsLeaving i t left c ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ connectedComponentIn L.shadowImageᶜ y}

/-- A positive chart of the surface in which the projection near a parameter is the horizontal
axis, the vertical one being a given curve. -/
structure AxisChart (p : Fin L.numComponents × ℝ) (d : ℝ → S.carrier) where
  /-- The radius of the disc. -/
  radius : ℝ
  /-- The chart. -/
  toFun : EuclideanSpace ℝ (Fin 2) → S.carrier
  radius_pos : 0 < radius
  isLocalDiffeomorphAt : ∀ q ∈ ball 0 radius, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ toFun q
  injOn : InjOn toFun (ball 0 radius)
  positive : ∀ q ∈ ball 0 radius,
    PreservesOrientationAt (standardOrientation 2) S.orientation toFun q
  horizontal : ∀ x, |x| < radius → toFun (planePoint x 0) = L.shadow p.1 (p.2 + x)
  vertical : ∀ x, |x| < radius → toFun (planePoint 0 x) = d x

/-- The length of a point of an axis. -/
theorem norm_planePoint_axis (x : ℝ) : ‖planePoint x 0‖ = |x| ∧ ‖planePoint 0 x‖ = |x| := by
  constructor <;>
    rw [← pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero, norm_sq_plane, sq_abs] <;>
    simp [planePoint]

/-- Axis charts exist wherever the second curve crosses positively. -/
theorem nonempty_axisChart (p : Fin L.numComponents × ℝ) {d : ℝ → S.carrier} {V : Set ℝ}
    (hV : IsOpen V) (h0 : (0 : ℝ) ∈ V) (hd : ContMDiffOn 𝓘(ℝ) (𝓡 2) ∞ d V)
    (hd0 : d 0 = L.shadow p.1 p.2)
    (hpos : IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (L.shadowVelocity p.1 p.2) (curveVelocity (𝓡 2) d 0))) :
    Nonempty (L.AxisChart p d) := by
  set c : ℝ → S.carrier := fun x => L.shadow p.1 (x + p.2)
  have hc : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c :=
    (L.contMDiff_shadow p.1).comp (contDiff_id.add contDiff_const).contMDiff
  have hcv : (curveVelocity (𝓡 2) c 0 : EuclideanSpace ℝ (Fin 2)) = L.shadowVelocity p.1 p.2 :=
    curveVelocity_add_const (L.contMDiff_shadow p.1)
  have hpos' : IsPositiveFrame (S.orientation.orient (L.shadow p.1 p.2))
      (planeFrame (curveVelocity (𝓡 2) c 0) (curveVelocity (𝓡 2) d 0)) := by rw [hcv]; exact hpos
  obtain ⟨ψ, hψ, hψc, hψd⟩ := exists_crossChart hV h0 hc.contMDiffOn hd
    (show d 0 = c 0 by simpa [c] using hd0) (linearIndependent_of_isPositiveFrame hpos')
  have h00 : planePoint 0 0 = 0 := discSurface.planePoint_eq_zero.2 ⟨rfl, rfl⟩
  have hψ0 : ψ 0 = L.shadow p.1 p.2 := by rw [← h00, hψc.self_of_nhds]; simp [c]
  have hor : PreservesOrientationAt (standardOrientation 2) S.orientation ψ 0 := by
    have hline : ∀ {γ : ℝ → S.carrier} (e : EuclideanSpace ℝ (Fin 2)),
        (∀ᶠ x in 𝓝 (0 : ℝ), ψ (x • e) = γ x) →
        differential (𝓡 2) (𝓡 2) ψ 0 e = curveVelocity (𝓡 2) γ 0 := fun {γ} e he => by
      have he' : ψ ∘ (fun x : ℝ => x • e) =ᶠ[𝓝 0] γ := he
      exact (curveVelocity_comp_plane (f := ψ) (l := fun x : ℝ => x • e) (t := 0) (e := e) (q := 0)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e) (zero_smul ℝ e)
        (hψ.mdifferentiableAt (by simp))).symm.trans (curveVelocity_congr_of_eventuallyEq he')
    unfold PreservesOrientationAt
    rw [hψ0]
    refine preservesOrientation_of_planeFrame (v := planePoint 1 0) (w := planePoint 0 1) ?_ ?_
    · exact (isPositiveFrame_euclideanOrientation _ _).2 (by simp [cross, planePoint])
    · rw [hline (γ := c) (planePoint 1 0) ?_, hline (γ := d) (planePoint 0 1) ?_]
      · exact hpos'
      all_goals first
        | (filter_upwards [hψd] with x hx; rw [← hx]; congr 1
           exact plane_ext (by simp [planePoint]) (by simp [planePoint]))
        | (filter_upwards [hψc] with x hx; rw [← hx]; congr 1
           exact plane_ext (by simp [planePoint]) (by simp [planePoint]))
  obtain ⟨Φ, hΦ0, hΦ⟩ := hψ
  have hev : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), q ∈ Φ.source ∧
      PreservesOrientationAt (standardOrientation 2) S.orientation ψ q :=
    (Φ.open_source.eventually_mem hΦ0).and (hor.eventually
      (((Φ.contMDiffOn_toFun.congr hΦ).contMDiffAt (Φ.open_source.mem_nhds hΦ0)).of_le (by simp)))
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.eventually_nhds_iff.1 (hψc.and hψd)
  have hball : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (min r₁ r₂), q ∈ Φ.source ∧
      PreservesOrientationAt (standardOrientation 2) S.orientation ψ q :=
    fun q hq => hr₁' ((mem_ball.1 hq).trans_le (min_le_left _ _))
  exact ⟨⟨min r₁ r₂, ψ, lt_min hr₁ hr₂,
    fun q hq => ⟨Φ, (hball q hq).1, hΦ⟩,
    fun q hq q' hq' h => Φ.toPartialEquiv.injOn (hball q hq).1 (hball q' hq').1
      ((hΦ (hball q hq).1).symm.trans (h.trans (hΦ (hball q' hq').1))),
    fun q hq => (hball q hq).2,
    fun x hx => ((hr₂' (by simpa using hx.trans_le (min_le_right _ _))).1).trans
      (by simp [c, add_comm]),
    fun x hx => (hr₂' (by simpa using hx.trans_le (min_le_right _ _))).2⟩⟩

namespace AxisChart

variable {L} {p : Fin L.numComponents × ℝ} {d : ℝ → S.carrier} (A : L.AxisChart p d)

/-- An axis chart sends the origin to the point of the parameter. -/
theorem toFun_zero : A.toFun 0 = L.shadow p.1 p.2 := by
  rw [← discSurface.planePoint_eq_zero.2 (⟨rfl, rfl⟩ : (0 : ℝ) = 0 ∧ (0 : ℝ) = 0),
    A.horizontal 0 (by simpa using A.radius_pos), add_zero]

/-- Near the centre the shadow meets the chart only on the axes, when the two branches given by
the axes are all that pass there. -/
theorem eventually_mem_axes {T : Set (Fin L.numComponents × ℝ)}
    (hT : ∀ j u, L.shadow j u = L.shadow p.1 p.2 → ∃ τ ∈ T, τ.1 = j ∧ ∃ k : ℤ, u = τ.2 + k) :
    ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), A.toFun q ∈ L.shadowImage →
      ∃ τ ∈ T, ∃ x, |x| < A.radius ∧ A.toFun q = L.shadow τ.1 (τ.2 + x) := by
  have hW := eventually_exists_near (g := L.shadow) (A := univ) (S := T)
    (fun j => (L.contMDiff_shadow j).continuous)
    (fun j t => congrArg Prod.fst (L.isFamily.periodic j t))
    isClosed_univ (fun _ _ _ => mem_univ _) (y₀ := L.shadow p.1 p.2)
    (fun q _ hq => by
      obtain ⟨τ, hτ, h1, k, hk⟩ := hT q.1 q.2 hq
      exact ⟨τ, hτ, h1, k, hk⟩) A.radius_pos
  rw [← A.toFun_zero] at hW
  filter_upwards [(A.isLocalDiffeomorphAt 0 (mem_ball_self A.radius_pos)).contMDiffAt.continuousAt
    hW] with q hq hqs
  obtain ⟨j, u, hju⟩ := mem_iUnion.1 hqs
  obtain ⟨τ, hτ, hτj, k, hk⟩ := hq (j, u) (mem_univ _) hju
  refine ⟨τ, hτ, u + k - τ.2, hk, ?_⟩
  rw [hτj, add_sub_cancel, L.shadow_add_int]
  exact hju.symm

/-- A positive chart turns the sign of a cross product into that of the frames. -/
theorem isPositiveFrame_iff {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ ball 0 A.radius)
    (u w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame (S.orientation.orient (A.toFun q))
      (planeFrame (differential (𝓡 2) (𝓡 2) A.toFun q u) (differential (𝓡 2) (𝓡 2) A.toFun q w)) ↔
      0 < cross u w := by
  obtain ⟨h, hiff⟩ := A.positive q hq
  refine Iff.trans ?_ ((hiff (fun k => ![u, w] (Fin.cast finrank_euclideanSpace_fin k))).symm.trans
    (isPositiveFrame_euclideanOrientation u w))
  refine iff_of_eq (congrArg _ (funext fun k => ?_))
  simp only [frameMap, planeFrame, Fin.cast_eq_self]
  generalize Fin.cast finrank_euclideanSpace_fin k = m
  fin_cases m <;> rfl

/-- In a chart along one axis of which the projection runs, a curve that leaves to a side is
eventually on that side of the axis. -/
theorem exists_lift_of_isLeaving {q₀ u : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ ball 0 A.radius)
    {i : Fin L.numComponents} {t : ℝ} (hval : A.toFun q₀ = L.shadow i t)
    (hu : differential (𝓡 2) (𝓡 2) A.toFun q₀ u = L.shadowVelocity i t) {left : Bool}
    {c : ℝ → S.carrier} (hc : L.IsLeaving i t left c) :
    ∃ l : ℝ → EuclideanSpace ℝ (Fin 2), Tendsto l (𝓝[>] 0) (𝓝 q₀) ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), A.toFun (l h) = c h) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < sideSign left * cross u (l h - q₀) := by
  obtain ⟨hcd, hc0, hpos⟩ := hc
  have hA := A.isLocalDiffeomorphAt q₀ hq₀
  set l : ℝ → EuclideanSpace ℝ (Fin 2) := hA.localInverse ∘ c
  have hinv : hA.localInverse (A.toFun q₀) = q₀ :=
    hA.localInverse_left_inv hA.localInverse_mem_target
  have hl0 : l 0 = q₀ := by simp [l, hc0, ← hval, hinv]
  have hld : DifferentiableAt ℝ l 0 := by
    refine MDifferentiableAt.differentiableAt (MDifferentiableAt.comp (I' := 𝓡 2) (0 : ℝ) ?_ hcd)
    rw [hc0, ← hval]
    exact hA.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  have hlc : ∀ᶠ h in 𝓝 (0 : ℝ), A.toFun (l h) = c h := by
    have ht : Tendsto c (𝓝 0) (𝓝 (A.toFun q₀)) := by rw [hval, ← hc0]; exact hcd.continuousAt
    exact ht.eventually hA.localInverse_eventuallyEq_right
  set w := deriv l 0
  have hw : differential (𝓡 2) (𝓡 2) A.toFun q₀ w = curveVelocity (𝓡 2) c 0 := by
    have he : A.toFun ∘ l =ᶠ[𝓝 0] c := hlc
    exact (curveVelocity_comp_plane hld.hasDerivAt hl0 (hA.mdifferentiableAt (by simp))).symm.trans
      (curveVelocity_congr_of_eventuallyEq he)
  have hcross : 0 < sideSign left * cross u w := by
    rw [← hu, ← hw, ← hval] at hpos
    cases left
    · rw [if_neg (by simp), A.isPositiveFrame_iff hq₀] at hpos
      simpa [sideSign, cross, mul_comm] using hpos
    · rw [if_pos rfl, A.isPositiveFrame_iff hq₀] at hpos
      simpa [sideSign] using hpos
  refine ⟨l, (hl0 ▸ hld.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
    hlc.filter_mono nhdsWithin_le_nhds, ?_⟩
  have hs := hld.hasDerivAt.tendsto_slope_zero_right
  simp only [hl0, zero_add] at hs
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) => sideSign left * cross u v := by
    simp only [cross]; fun_prop
  filter_upwards [((hcont.tendsto w).comp hs).eventually (lt_mem_nhds hcross),
    self_mem_nhdsWithin] with h h₁ (h₂ : (0 : ℝ) < h)
  simp only [comp_apply, cross, PiLp.smul_apply, smul_eq_mul] at h₁
  simp only [cross]
  refine (mul_pos_iff_of_pos_left (inv_pos.2 h₂)).1 (lt_of_lt_of_eq h₁ ?_)
  ring

/-- If the points of a convex part of the chart just off one side of the axis miss the shadow, the
region on that side is their component. -/
theorem sideRegion_eq {q₀ u : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ ball 0 A.radius)
    {i : Fin L.numComponents} {t : ℝ} (hval : A.toFun q₀ = L.shadow i t)
    (hu : differential (𝓡 2) (𝓡 2) A.toFun q₀ u = L.shadowVelocity i t) (hu0 : u ≠ 0) (left : Bool)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C) (hCb : C ⊆ ball 0 A.radius)
    (hmiss : ∀ q ∈ C, A.toFun q ∉ L.shadowImage)
    (hside : ∀ᶠ q in 𝓝 q₀, 0 < sideSign left * cross u (q - q₀) → q ∈ C) {q₁}
    (hq₁ : q₁ ∈ C) :
    (∀ c, L.IsLeaving i t left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ A.toFun '' C) ∧
      L.sideRegion i t left = connectedComponentIn L.shadowImageᶜ (A.toFun q₁) := by
  have henter : ∀ c, L.IsLeaving i t left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ A.toFun '' C :=
    fun c hc => by
      obtain ⟨l, hl, hlc, hls⟩ := A.exists_lift_of_isLeaving hq₀ hval hu hc
      filter_upwards [hl.eventually hside, hlc, hls] with h h₁ h₂ h₃
      exact ⟨l h, h₁ h₃, h₂⟩
  have hcomp : A.toFun '' C ⊆ connectedComponentIn L.shadowImageᶜ (A.toFun q₁) :=
    (hC.isPreconnected.image _ fun q hq =>
      (A.isLocalDiffeomorphAt q (hCb hq)).contMDiffAt.continuousAt.continuousWithinAt
      ).subset_connectedComponentIn ⟨q₁, hq₁, rfl⟩ (image_subset_iff.2 hmiss)
  refine ⟨henter, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨hy, c, hc, hcy⟩
    obtain ⟨h, h₁, h₂⟩ := (hcy.and (henter c hc)).exists
    rw [connectedComponentIn_eq (hcomp h₂), ← connectedComponentIn_eq h₁]
    exact mem_connectedComponentIn hy
  · refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
    -- a straight curve in the chart leaves to the side
    set w : EuclideanSpace ℝ (Fin 2) := sideSign left • planePoint (-u 1) (u 0)
    have hw : 0 < sideSign left * cross u w := by
      have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 := by rw [← norm_sq_plane]; positivity
      have hs : sideSign left * sideSign left = 1 := by cases left <;> simp [sideSign]
      simp only [cross, w, PiLp.smul_apply, smul_eq_mul, planePoint, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith
    refine ⟨fun h => A.toFun (q₀ + h • w), ?_, ?_⟩
    · have hA := A.isLocalDiffeomorphAt q₀ hq₀
      have hl : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun h : ℝ => q₀ + h • w) 0
          ((ContinuousLinearMap.id ℝ ℝ).smulRight w) :=
        (((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add q₀).hasMFDerivAt
      have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun h : ℝ => A.toFun (q₀ + h • w)) 0 :=
        MDifferentiableAt.comp (I' := 𝓡 2) (f := fun h : ℝ => q₀ + h • w) (0 : ℝ)
          (by simpa using hA.mdifferentiableAt (by simp)) hl.mdifferentiableAt
      refine ⟨hd, by simp [hval], ?_⟩
      have hv : (curveVelocity (𝓡 2) (fun h : ℝ => A.toFun (q₀ + h • w)) 0 :
          EuclideanSpace ℝ (Fin 2)) = differential (𝓡 2) (𝓡 2) A.toFun q₀ w :=
        curveVelocity_comp_plane (l := fun h : ℝ => q₀ + h • w)
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q₀) (by simp)
          (hA.mdifferentiableAt (by simp))
      rw [hv, ← hu, ← hval]
      cases left
      · rw [if_neg (by simp), A.isPositiveFrame_iff hq₀]
        simpa [sideSign, cross, mul_comm] using hw
      · rw [if_pos rfl, A.isPositiveFrame_iff hq₀]
        simpa [sideSign] using hw
    · have ht : Tendsto (fun h : ℝ => q₀ + h • w) (𝓝[>] 0) (𝓝 q₀) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 q₀
          (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually hside, self_mem_nhdsWithin] with h h₁ (h₂ : (0 : ℝ) < h)
      rw [← connectedComponentIn_eq hy]
      refine hcomp ⟨_, h₁ ?_, rfl⟩
      rw [add_sub_cancel_left, show sideSign left * cross u (h • w) =
        h * (sideSign left * cross u w) by simp [cross]; ring]
      exact mul_pos h₂ hw

/-- The velocity of the projection along the horizontal axis. -/
theorem differential_horizontal {x : ℝ} (hx : |x| < A.radius) :
    differential (𝓡 2) (𝓡 2) A.toFun (planePoint x 0) (planePoint 1 0) =
      L.shadowVelocity p.1 (p.2 + x) := by
  have hq : planePoint x 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) A.radius := by
    simpa [(norm_planePoint_axis x).1] using hx
  set l : ℝ → EuclideanSpace ℝ (Fin 2) := fun h => planePoint x 0 + (h - (p.2 + x)) • planePoint 1 0
  have hl : HasDerivAt l (planePoint 1 0) (p.2 + x) :=
    ((((hasDerivAt_id (p.2 + x)).sub_const (p.2 + x)).smul_const
      (planePoint 1 0)).const_add (planePoint x 0)).congr_deriv
      (one_smul ℝ _)
  have he : A.toFun ∘ l =ᶠ[𝓝 (p.2 + x)] L.shadow p.1 := by
    filter_upwards [(continuous_abs.comp (continuous_id.sub continuous_const) :
      Continuous fun h : ℝ => |h - p.2|).continuousAt.eventually_lt continuousAt_const
        (by simpa using hx)] with h hh
    have : l h = planePoint (h - p.2) 0 :=
      plane_ext (by simp [l, planePoint]; ring) (by simp [l, planePoint])
    rw [comp_apply, this, A.horizontal _ hh, add_sub_cancel]
  exact (curveVelocity_comp_plane hl (by simp [l])
    ((A.isLocalDiffeomorphAt _ hq).mdifferentiableAt (by simp))).symm.trans
      (curveVelocity_congr_of_eventuallyEq he)

/-- The velocity of the projection along the vertical axis, when that is a branch of it. -/
theorem differential_vertical {τ : Fin L.numComponents × ℝ}
    (hd : ∀ x, |x| < A.radius → d x = L.shadow τ.1 (τ.2 + x)) {x : ℝ} (hx : |x| < A.radius) :
    differential (𝓡 2) (𝓡 2) A.toFun (planePoint 0 x) (planePoint 0 1) =
      L.shadowVelocity τ.1 (τ.2 + x) := by
  have hq : planePoint 0 x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) A.radius := by
    simpa [(norm_planePoint_axis x).2] using hx
  set l : ℝ → EuclideanSpace ℝ (Fin 2) := fun h => planePoint 0 x + (h - (τ.2 + x)) • planePoint 0 1
  have hl : HasDerivAt l (planePoint 0 1) (τ.2 + x) :=
    ((((hasDerivAt_id (τ.2 + x)).sub_const (τ.2 + x)).smul_const
      (planePoint 0 1)).const_add (planePoint 0 x)).congr_deriv
      (one_smul ℝ _)
  have he : A.toFun ∘ l =ᶠ[𝓝 (τ.2 + x)] L.shadow τ.1 := by
    filter_upwards [(continuous_abs.comp (continuous_id.sub continuous_const) :
      Continuous fun h : ℝ => |h - τ.2|).continuousAt.eventually_lt continuousAt_const
        (by simpa using hx)] with h hh
    have : l h = planePoint 0 (h - τ.2) :=
      plane_ext (by simp [l, planePoint]) (by simp [l, planePoint]; ring)
    rw [comp_apply, this, A.vertical _ hh, hd _ hh, add_sub_cancel]
  exact (curveVelocity_comp_plane hl (by simp [l])
    ((A.isLocalDiffeomorphAt _ hq).mdifferentiableAt (by simp))).symm.trans
      (curveVelocity_congr_of_eventuallyEq he)

end AxisChart

/-- The convex set of the points of a disc with given signs of some coordinates. -/
theorem convex_setOf_coord_pos (r : ℝ) (k : Fin 2) (σ : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q ∈ ball 0 r ∧ 0 < σ * q k} := by
  exact (convex_ball 0 r).inter (convex_halfSpace_gt
    (f := fun q : EuclideanSpace ℝ (Fin 2) => σ * q k)
    ⟨fun v w => by simp [mul_add], fun c v => by simp; ring⟩ 0)

variable {L} (hL : L.IsGeneric)

include hL

/-- At a parameter that is no double point the projection has one region on either side, the same
at nearby parameters, and every curve that leaves to a side enters its region. -/
theorem exists_sideRegion_near {i : Fin L.numComponents} {t : ℝ}
    (hnd : ¬L.IsDoublePoint (i, t)) (left : Bool) :
    ∃ δ > 0, ∃ y ∉ L.shadowImage,
      (∀ c, L.IsLeaving i t left c →
        ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ connectedComponentIn L.shadowImageᶜ y) ∧
      ∀ x, |x| < δ → L.sideRegion i (t + x) left = connectedComponentIn L.shadowImageᶜ y := by
  obtain ⟨m, hm⟩ := exists_isPositiveFrame_second (S.orientation.orient (L.shadow i t))
    (hL.immersed i t)
  obtain ⟨V, d, hV, hV0, hd, hd0, hdm⟩ := exists_curve_velocity (L.shadow i t) m
  obtain ⟨A⟩ := L.nonempty_axisChart (i, t) hV hV0 hd hd0 (by rw [hdm]; exact hm)
  have hT : ∀ j u, L.shadow j u = L.shadow i t →
      ∃ τ ∈ ({(i, t)} : Set (Fin L.numComponents × ℝ)), τ.1 = j ∧ ∃ k : ℤ, u = τ.2 + k := by
    intro j u h
    refine ⟨(i, t), rfl, ?_⟩
    by_contra hne
    refine hnd ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, fun ⟨h₁, k, hk⟩ => ?_,
      (L.shadow_eq_of_sameParam (L.sameParam_fract (j, u))).trans h⟩
    refine hne ⟨h₁.symm, ⌊u⌋ - k, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (A.eventually_mem_axes hT)
  set ρ := min r A.radius
  have hρ : 0 < ρ := lt_min hr A.radius_pos
  set C := {q : EuclideanSpace ℝ (Fin 2) | q ∈ ball 0 ρ ∧ 0 < sideSign left * q 1}
  have hCb : C ⊆ ball 0 A.radius := fun q hq => ball_subset_ball (min_le_right _ _) hq.1
  have hmiss : ∀ q ∈ C, A.toFun q ∉ L.shadowImage := fun q hq hs => by
    obtain ⟨τ, rfl, x, hx, he⟩ := hr' ((mem_ball.1 hq.1).trans_le (min_le_left _ _)) hs
    rw [← A.horizontal x hx] at he
    have hq' := A.injOn (hCb hq) (by simpa [(norm_planePoint_axis x).1] using hx) he
    have := hq.2
    simp [hq', planePoint] at this
  have hq₁ : (ρ / 2 * sideSign left) • planePoint 0 1 ∈ C := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, (norm_planePoint_axis 1).2]
      cases left <;> simp [sideSign, abs_of_pos hρ, hρ]
    · cases left <;> simp [sideSign, planePoint, hρ]
  have hax : ∀ x, |x| < ρ →
      (∀ c, L.IsLeaving i (t + x) left c → ∀ᶠ h in 𝓝[>] (0 : ℝ), c h ∈ A.toFun '' C) ∧
      L.sideRegion i (t + x) left = connectedComponentIn L.shadowImageᶜ
        (A.toFun ((ρ / 2 * sideSign left) • planePoint 0 1)) := fun x hx => by
    have hx' : |x| < A.radius := hx.trans_le (min_le_right _ _)
    have hball : planePoint x 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      simpa [(norm_planePoint_axis x).1] using hx
    refine A.sideRegion_eq (ball_subset_ball (min_le_right _ _) hball) (A.horizontal x hx')
      (A.differential_horizontal hx') ?_ left (convex_setOf_coord_pos ρ 1 _) hCb hmiss ?_ hq₁
    · simp [discSurface.planePoint_eq_zero]
    · filter_upwards [isOpen_ball.mem_nhds hball] with q hq hpos
      exact ⟨hq, by simpa [cross, planePoint] using hpos⟩
  have hcomp : A.toFun '' C ⊆ connectedComponentIn L.shadowImageᶜ
      (A.toFun ((ρ / 2 * sideSign left) • planePoint 0 1)) :=
    ((convex_setOf_coord_pos ρ 1 _).isPreconnected.image _ fun q hq =>
      (A.isLocalDiffeomorphAt q (hCb hq)).contMDiffAt.continuousAt.continuousWithinAt
      ).subset_connectedComponentIn ⟨_, hq₁, rfl⟩ (image_subset_iff.2 hmiss)
  refine ⟨ρ, hρ, _, hmiss _ hq₁, fun c hc => ?_, fun x hx => (hax x hx).2⟩
  have hc' : L.IsLeaving i (t + 0) left c := by rwa [add_zero]
  exact ((hax 0 (by simpa using hρ)).1 c hc').mono fun h hh => hcomp hh

/-- Between double points the regions on either side do not change. -/
theorem sideRegion_eq_of_noDoublePoint {i : Fin L.numComponents} {s : Set ℝ}
    (hs : IsPreconnected s) (hnd : ∀ t ∈ s, ¬L.IsDoublePoint (i, t)) {t t' : ℝ} (ht : t ∈ s)
    (ht' : t' ∈ s) (left : Bool) : L.sideRegion i t left = L.sideRegion i t' left := by
  refine hs.induction₂ (fun a b => L.sideRegion i a left = L.sideRegion i b left) (fun a ha => ?_)
    (fun a b c _ _ _ h h' => h.trans h') (fun a b _ _ h => h.symm) ht ht'
  obtain ⟨δ, hδ, y, -, -, hy⟩ := exists_sideRegion_near hL (hnd a ha) left
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)] with b hb
  have h₀ := hy 0 (by simpa using hδ)
  have h₁ := hy (b - a) (by simpa [Real.dist_eq] using hb)
  rw [add_zero] at h₀
  rw [add_sub_cancel] at h₁
  rw [h₀, h₁]

/-- The regions at a crossing, one in each quadrant: with the frame of the two velocities
positive, the left of the first strand after the crossing is the right of the second after it,
and so on round the crossing. -/
theorem exists_sideRegion_corner {a b : Fin L.numComponents × ℝ}
    (hab : L.shadow a.1 a.2 = L.shadow b.1 b.2)
    (hpos : IsPositiveFrame (S.orientation.orient (L.shadow a.1 a.2))
      (planeFrame (L.shadowVelocity a.1 a.2) (L.shadowVelocity b.1 b.2))) :
    ∃ δ > 0, ∀ s s' : Bool, ∀ x ∈ Ioo 0 δ, ∀ x' ∈ Ioo 0 δ,
      L.sideRegion a.1 (a.2 + sideSign s * x) s' =
        L.sideRegion b.1 (b.2 + sideSign s' * x') (!s) := by
  have hne : ¬SameParam a b := fun h => by
    rw [L.shadowVelocity_eq_of_sameParam h] at hpos
    exact (linearIndependent_of_isPositiveFrame hpos).injective.ne
      (show (0 : Fin 2) ≠ 1 by decide) rfl
  set d : ℝ → S.carrier := fun x => L.shadow b.1 (x + b.2)
  obtain ⟨A⟩ := L.nonempty_axisChart a (d := d) isOpen_univ (mem_univ 0)
    ((L.contMDiff_shadow b.1).comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn
    (by simpa [d] using hab.symm)
    (by rw [curveVelocity_add_const (L.contMDiff_shadow b.1)]; exact hpos)
  have hd : ∀ x, |x| < A.radius → d x = L.shadow b.1 (b.2 + x) := fun x _ => by simp [d, add_comm]
  have hT : ∀ j u, L.shadow j u = L.shadow a.1 a.2 →
      ∃ τ ∈ ({a, b} : Set (Fin L.numComponents × ℝ)), τ.1 = j ∧ ∃ k : ℤ, u = τ.2 + k := by
    intro j u h
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hf : ∀ q : Fin L.numComponents × ℝ, L.shadow q.1 (Int.fract q.2) = L.shadow q.1 q.2 :=
      fun q => L.shadow_eq_of_sameParam (L.sameParam_fract q)
    have hsame : ∀ {q q' : Fin L.numComponents × ℝ},
        (q.1, Int.fract q.2) = (q'.1, Int.fract q'.2) → SameParam q q' := fun {q q'} h =>
      (L.sameParam_fract q).symm.trans (h ▸ L.sameParam_fract q')
    rcases hL.double (a.1, Int.fract a.2) (b.1, Int.fract b.2) (j, Int.fract u) (hI _) (hI _) (hI _)
      ((hf a).trans (hab.trans (hf b).symm)) ((hf a).trans (h.symm.trans (hf (j, u)).symm))
      with e | e | e
    · exact absurd (hsame e) hne
    · exact ⟨a, .inl rfl, hsame (q' := (j, u)) e⟩
    · exact ⟨b, .inr rfl, hsame (q' := (j, u)) e⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (A.eventually_mem_axes hT)
  set ρ := min r A.radius
  have hρ : 0 < ρ := lt_min hr A.radius_pos
  refine ⟨ρ / 2, half_pos hρ, fun s s' x hx x' hx' => ?_⟩
  set C := {q : EuclideanSpace ℝ (Fin 2) | q ∈ ball 0 ρ ∧ 0 < sideSign s * q 0} ∩
    {q | q ∈ ball 0 ρ ∧ 0 < sideSign s' * q 1}
  have hCc : Convex ℝ C := (convex_setOf_coord_pos ρ 0 _).inter (convex_setOf_coord_pos ρ 1 _)
  have hCb : C ⊆ ball 0 A.radius := fun q hq => ball_subset_ball (min_le_right _ _) hq.1.1
  have hmiss : ∀ q ∈ C, A.toFun q ∉ L.shadowImage := fun q hq hs => by
    obtain ⟨τ, hτ, z, hz, he⟩ := hr' ((mem_ball.1 hq.1.1).trans_le (min_le_left _ _)) hs
    rcases hτ with rfl | rfl
    · rw [← A.horizontal z hz] at he
      have hq' := A.injOn (hCb hq) (by simpa [(norm_planePoint_axis z).1] using hz) he
      have := hq.2.2
      simp [hq', planePoint] at this
    · rw [← hd z hz, ← A.vertical z hz] at he
      have hq' := A.injOn (hCb hq) (by simpa [(norm_planePoint_axis z).2] using hz) he
      have := hq.1.2
      simp [hq', planePoint] at this
  have hz : ∀ (s : Bool) (x : ℝ), x ∈ Ioo 0 (ρ / 2) →
      |sideSign s * x| < ρ / 2 ∧ 0 < sideSign s * (sideSign s * x) := fun s x hx => by
    cases s <;> simp [sideSign, abs_of_pos hx.1, hx.1, hx.2]
  obtain ⟨hxρ, hxs⟩ := hz s x hx
  obtain ⟨hxρ', hxs'⟩ := hz s' x' hx'
  have hq₁ : planePoint (sideSign s * x) (sideSign s' * x') ∈ C := by
    have : planePoint (sideSign s * x) (sideSign s' * x') ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rw [mem_ball_zero_iff, show planePoint (sideSign s * x) (sideSign s' * x') =
        planePoint (sideSign s * x) 0 + planePoint 0 (sideSign s' * x') from
          plane_ext (by simp [planePoint]) (by simp [planePoint])]
      refine (norm_add_le _ _).trans_lt ?_
      rw [(norm_planePoint_axis _).1, (norm_planePoint_axis _).2]
      linarith
    exact ⟨⟨this, by simpa [planePoint] using hxs⟩, this, by simpa [planePoint] using hxs'⟩
  have hball₁ : planePoint (sideSign s * x) 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [mem_ball_zero_iff, (norm_planePoint_axis _).1]; linarith
  have hball₂ : planePoint 0 (sideSign s' * x') ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [mem_ball_zero_iff, (norm_planePoint_axis _).2]; linarith
  have hxA : |sideSign s * x| < A.radius := by linarith [min_le_right r A.radius]
  have hxA' : |sideSign s' * x'| < A.radius := by linarith [min_le_right r A.radius]
  have hnear : ∀ {k : Fin 2} {σ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 2)}, 0 < σ * q₀ k →
      ∀ᶠ q in 𝓝 q₀, 0 < σ * q k := fun {k σ q₀} h =>
    (continuous_const.mul (PiLp.continuous_apply 2 _ k)).continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨-, h₁⟩ := A.sideRegion_eq (ball_subset_ball (min_le_right _ _) hball₁)
    (A.horizontal _ hxA)
    (A.differential_horizontal hxA) (by simp [discSurface.planePoint_eq_zero]) s' hCc hCb hmiss
    (by
      filter_upwards [isOpen_ball.mem_nhds hball₁,
        hnear (k := 0) (σ := sideSign s) (by simpa [planePoint] using hxs)] with q hq h0 hpos
      exact ⟨⟨hq, h0⟩, hq, by simpa [cross, planePoint] using hpos⟩) hq₁
  obtain ⟨-, h₂⟩ := A.sideRegion_eq (ball_subset_ball (min_le_right _ _) hball₂)
    ((A.vertical _ hxA').trans (hd _ hxA')) (A.differential_vertical hd hxA')
    (by simp [discSurface.planePoint_eq_zero]) (!s) hCc hCb hmiss
    (by
      filter_upwards [isOpen_ball.mem_nhds hball₂,
        hnear (k := 1) (σ := sideSign s') (by simpa [planePoint] using hxs')] with q hq h1 hpos
      refine ⟨⟨hq, ?_⟩, hq, h1⟩
      cases s <;> simpa [sideSign, cross, planePoint] using hpos) hq₁
  rw [h₁, h₂]

end Canon.SurfaceLink

end
