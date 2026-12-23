/-
The open parts of the boundary through which lanes run, and the boxes at their walls.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Box
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneExtend
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Nodes
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Reaching
import Canon.Lemmas.Sutured.SideSurface

/-!
# Lanes between walls

Away from the surface the walls cut the boundary into the open parts of `R₊`, of `R₋` and the open
halves of the annuli; a connected set off the walls lies in one of them.  A box on a collar crosses
its wall at height zero, and a path that ends at the wall from below is bent onto the central line
of the box.

## Main definitions

* `Sutured.GoodSurface.closedHalf γ i σ`: a closed half of an annulus.
* `Sutured.GoodSurface.openHalf γ i σ`: an open half of an annulus.
* `Sutured.GoodSurface.reflect`: the half-space turned upside down.

## Main results

* `Sutured.GoodSurface.subset_of_closed_parts`: connected sets off the walls stay in a part.
* `Sutured.GoodSurface.exists_wallBox`: boxes across the walls of a collar.
* `Sutured.GoodSurface.eventually_joinedIn_box`: paths bent onto the central line.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

theorem contMDiff_reflectMap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
    fun x : EuclideanHalfSpace 3 => point (x.1 0) (x.1 1) (-(x.1 2)) := by
  have h : ∀ j, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hl : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) =>
      (!₂[y 0, y 1, -(y 2)] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_piLp' 2 fun i => by
      fin_cases i
      exacts [h 0, h 1, (h 2).neg]
  have e : (fun x : EuclideanHalfSpace 3 => point (x.1 0) (x.1 1) (-(x.1 2))) =
      (𝓡∂ 3).symm ∘ (fun y => !₂[y 0, y 1, -(y 2)]) ∘ Subtype.val := funext fun x => by
    simp [point, max_eq_left x.2]
  exact e ▸ Manifold.HalfSpace.contMDiff_symm_comp (hl.contMDiff.comp (𝓡∂ 3).contMDiff)
    (fun x => by simpa using x.2)

/-- The half-space turned upside down. -/
def reflect : EuclideanHalfSpace 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ EuclideanHalfSpace 3 where
  toFun x := point (x.1 0) (x.1 1) (-(x.1 2))
  invFun x := point (x.1 0) (x.1 1) (-(x.1 2))
  left_inv x := by simp [max_eq_left x.2, point_coords]
  right_inv x := by simp [max_eq_left x.2, point_coords]
  contMDiff_toFun := contMDiff_reflectMap
  contMDiff_invFun := contMDiff_reflectMap

theorem reflect_apply (x : EuclideanHalfSpace 3) :
    reflect x = point (x.1 0) (x.1 1) (-(x.1 2)) :=
  rfl

section Lane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {L B : EuclideanHalfSpace 3 → M} {A T : ℝ}

theorem tendsto_reflect (v : ℝ) :
    Tendsto reflect (𝓝 (point 0 0 v)) (𝓝 (point 0 0 (-v))) := by
  simpa [reflect_apply] using reflect.continuous.tendsto (point 0 0 v)

/-- A lane runs as well the other way. -/
theorem IsLaneOn.reverse (hL : IsLaneOn L A T) : IsLaneOn (L ∘ reflect) (-T) (-A) := by
  have hm : ∀ v ∈ Icc (-T) (-A), -v ∈ Icc A T := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv w hw h => ?_⟩
  · exact ((tendsto_reflect v).eventually (hL.smooth _ (hm v hv))).mono fun x hx =>
      hx.comp x reflect.contMDiff.contMDiffAt
  · exact ((tendsto_reflect v).eventually (hL.boundary _ (hm v hv))).mono fun x hx h0 =>
      hx (by simp [reflect_apply, h0])
  · have e : reflect (point 0 0 v) = point 0 0 (-v) := by simp [reflect_apply]
    rw [mfderiv_comp _ (e ▸ (hL.smooth _ (hm v hv)).self_of_nhds.mdifferentiableAt (by simp))
      (reflect.contMDiff.mdifferentiable (by simp) _)]
    exact (e ▸ hL.bijective _ (hm v hv)).comp
      ((reflect.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective
  · exact neg_injective (hL.injOn (hm v hv) (hm w hw) (by simpa [reflect_apply] using h))

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- Near each point of its segment the central line of a lane is injective. -/
theorem IsLaneOn.exists_injOn_axis (hL : IsLaneOn L A T) {v : ℝ} (hv : v ∈ Icc A T) :
    ∃ U ∈ 𝓝 v, InjOn (fun w => L (point 0 0 w)) U := by
  have hax : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun w : ℝ => point 0 0 w := by
    refine Manifold.HalfSpace.contMDiff_symm_comp (p := fun w : ℝ => !₂[max (0 : ℝ) 0, 0, w])
      (ContDiff.contMDiff ((PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_))) (by simp)
    fin_cases i
    exacts [contDiff_const, contDiff_const, contDiff_id]
  have hvec : (fun w : ℝ => !₂[max (0 : ℝ) 0, 0, w]) = axis := by
    funext w
    simp [axis]
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun w : ℝ => point 0 0 w) v
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
    refine hasMFDerivWithinAt_univ.1 (Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp
      (p := fun w : ℝ => !₂[max (0 : ℝ) 0, 0, w]) ?_ (by simp) (by simp))
    rw [hvec]
    exact ((hasDerivAt_axis v).hasFDerivAt).hasMFDerivAt.hasMFDerivWithinAt
  have hLv := (hL.smooth v hv).self_of_nhds
  set c := extChartAt (𝓡∂ 3) (L (point 0 0 v))
  have hc : L (point 0 0 v) ∈ c.source := mem_extChartAt_source _
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun w => c (L (point 0 0 w))
  have hg : ContDiffAt ℝ ∞ g v :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt (I := 𝓡∂ 3)).comp v (hLv.comp v hax.contMDiffAt))
  have hd : deriv g v ≠ 0 := by
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓡∂ 3)
      (mem_chart_source _ (L (point 0 0 v)))).hasMFDerivAt
    have h2 := h1.comp v ((hLv.mdifferentiableAt (by simp)).hasMFDerivAt.comp v hline)
    have h3 := h2.mfderiv
    rw [mfderiv_eq_fderiv] at h3
    rw [← fderiv_apply_one_eq_deriv]
    intro h0
    erw [h3] at h0
    have h4 : mfderiv (𝓡∂ 3) (𝓡∂ 3) L (point 0 0 v) (EuclideanSpace.single (2 : Fin 3) 1) = 0 :=
      (isInvertible_mfderiv_extChartAt hc).injective (by
        refine Eq.trans (Eq.trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) =>
          mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c (L (point 0 0 v))
            (mfderiv (𝓡∂ 3) (𝓡∂ 3) L (point 0 0 v) u))
          (one_smul ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).symm) h0) (map_zero _).symm)
    have h5 := (hL.bijective v hv).1 (h4.trans (map_zero _).symm)
    exact one_ne_zero ((PiLp.single_eq_zero_iff (p := 2) (β := fun _ : Fin 3 => ℝ) 2).1 h5)
  obtain ⟨i, hi⟩ : ∃ i, deriv g v i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hd (PiLp.ext fun i => by simpa using hall i)
  have hs : HasStrictDerivAt (fun w => g w i) (deriv g v i) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasStrictFDerivAt.comp_hasStrictDerivAt v
      (hg.hasStrictDerivAt' (hg.differentiableAt (by simp)).hasDerivAt (by simp))
  refine ⟨_, hs.eventually_left_inverse hi, fun a ha b hb h => ?_⟩
  exact ha.symm.trans ((congrArg _ (congrArg (fun q => c q i) h)).trans hb)

variable [T2Space M]

/-- A lane reaches a little beyond its first point. -/
theorem IsLaneOn.exists_extend_left (hL : IsLaneOn L A T) (hAT : A ≤ T) {K : Set M}
    (hK : ∀ᶠ v in 𝓝 A, L (point 0 0 v) ∈ K → v = A) :
    ∃ A' < A, IsLaneOn L A' T ∧ ∀ v ∈ Ico A' A, L (point 0 0 v) ∉ K := by
  have hA : A ∈ Icc A T := ⟨le_rfl, hAT⟩
  have hp : Tendsto (fun v : ℝ => point 0 0 v) (𝓝 A) (𝓝 (point 0 0 A)) :=
    continuous_axisPoint.tendsto A
  have hev : ∀ᶠ v in 𝓝 A, (∀ᶠ x in 𝓝 (point 0 0 v), ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ L x) ∧
      (∀ᶠ x in 𝓝 (point 0 0 v), x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) L (point 0 0 v)) ∧ (L (point 0 0 v) ∈ K → v = A) :=
    (hp.eventually (hL.smooth A hA).eventually_nhds).and
      ((hp.eventually (hL.boundary A hA).eventually_nhds).and
        ((hp.eventually (Manifold.eventually_bijective_mfderiv
          ((hL.smooth A hA).self_of_nhds.of_le (by simp)) (hL.bijective A hA))).and hK))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- injective on a little more
  have hfin : ∃ A' < A, A - r < A' ∧ InjOn (fun v => L (point 0 0 v)) (Icc A' T) := by
    have hc : ∀ v ∈ Icc A T, ContinuousAt (fun w => L (point 0 0 w)) v := fun v hv =>
      (hL.smooth v hv).self_of_nhds.continuousAt.comp
        (f := fun w : ℝ => point 0 0 w) continuous_axisPoint.continuousAt
    have hloc : ∀ v ∈ Icc A T, ∃ U ∈ 𝓝 v, InjOn (fun w => L (point 0 0 w)) U :=
      fun v hv => hL.exists_injOn_axis hv
    obtain ⟨V, hV, hVi⟩ := hL.injOn.exists_mem_nhdsSet isCompact_Icc hc hloc
    obtain ⟨m, hm, hmV⟩ := Metric.mem_nhds_iff.1 (mem_nhdsSet_iff_forall.1 hV A hA)
    refine ⟨A - min (m / 2) (r / 2), by linarith [lt_min (half_pos hm) (half_pos hr)],
      by linarith [min_le_right (m / 2) (r / 2)], hVi.mono fun v hv => ?_⟩
    rcases le_or_gt A v with h | h
    · exact subset_of_mem_nhdsSet hV ⟨h, hv.2⟩
    · refine hmV ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, min_le_left (m / 2) (r / 2)]
  obtain ⟨A', hA', hA'r, hinj⟩ := hfin
  have hd : ∀ v, A' ≤ v → v < A → dist v A < r := fun v h1 h2 => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨A', hA', ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, hinj⟩, fun v hv h => ?_⟩
  · rcases le_or_gt A v with h | h
    · exact hL.smooth v ⟨h, hv.2⟩
    · exact (hball (hd v hv.1 h)).1
  · rcases le_or_gt A v with h | h
    · exact hL.boundary v ⟨h, hv.2⟩
    · exact (hball (hd v hv.1 h)).2.1
  · rcases le_or_gt A v with h | h
    · exact hL.bijective v ⟨h, hv.2⟩
    · exact (hball (hd v hv.1 h)).2.2.1
  · exact hv.2.ne ((hball (hd v hv.1 hv.2)).2.2.2 h)

/-- A path that ends at height zero of a box from below is bent onto its central line. -/
theorem eventually_joinedIn_box (hB : IsBox B) {Ω : Set M} (hΩ : Ω ⊆ (𝓡∂ 3).boundary M)
    (hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 0, (B (point 0 q.1 q.2) ∈ Ω ↔ q.2 < 0)) {a : M}
    (h : JoinedIn (Ω ∪ {B (point 0 0 0)}) a (B (point 0 0 0))) (ha : a ∈ Ω) :
    ∀ᶠ b in 𝓝[<] (0 : ℝ), JoinedIn Ω a (B (point 0 0 b)) := by
  set Q := B (point 0 0 0) with hQ
  obtain ⟨pth, hγ⟩ := h
  obtain ⟨r, hr, hsq⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  have hsq' : ∀ q : ℝ × ℝ, |q.1| ≤ r → |q.2| ≤ r → (B (point 0 q.1 q.2) ∈ Ω ↔ q.2 < 0) :=
    fun q h1 h2 => hsq (by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
      exact max_le h1 h2)
  have hQΩ : Q ∉ Ω := fun h =>
    lt_irrefl (0 : ℝ) ((hsq' (0, 0) (by simp [hr.le]) (by simp [hr.le])).1 h)
  set T : Set unitInterval := pth ⁻¹' {Q} with hT
  obtain ⟨t₁, ht₁, hmin⟩ :=
    (isClosed_singleton.preimage pth.continuous).isCompact.exists_isLeast (s := T) ⟨1, pth.target⟩
  have h0 : (0 : unitInterval) < t₁ := lt_of_le_of_ne t₁.2.1 fun h => hQΩ (by
    have h' : pth t₁ = Q := ht₁
    rwa [← h', ← h, pth.source])
  set U : Set M := B '' {z | |z.1 1| < r ∧ |z.1 2| < r}
  have hc : ∀ i : Fin 3, Continuous fun z : EuclideanHalfSpace 3 => z.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  have hUo : IsOpen U := hB.isOpenEmbedding.isOpenMap _
    ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const))
  obtain ⟨s, hs, hsU⟩ : ∃ s, s < t₁ ∧ pth s ∈ U := by
    have hev : ∀ᶠ s in 𝓝[<] t₁, pth s ∈ U := nhdsWithin_le_nhds (pth.continuous.continuousAt
      (hUo.mem_nhds ⟨point 0 0 0, by simp [hr], ht₁.symm⟩))
    have : (𝓝[<] t₁).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    obtain ⟨s, hs, hs'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨s, hs', hs⟩
  have hΩs : ∀ t < t₁, pth t ∈ Ω := fun t ht => (hγ t).resolve_right fun he =>
    absurd (hmin he) (not_le.2 ht)
  have hjoin : JoinedIn Ω a (pth s) := by
    refine JoinedIn.ofLine (f := fun t => pth.extend (t * (s : ℝ)))
      (pth.continuous_extend.comp (continuous_id.mul continuous_const)).continuousOn
      (by simp) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle : t * (s : ℝ) ≤ s := mul_le_of_le_one_left s.2.1 ht.2
    have hmem : t * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 s.2.1, hle.trans s.2.2⟩
    simp only [Path.extend_apply _ hmem]
    exact hΩs ⟨_, hmem⟩ (lt_of_le_of_lt (show (⟨_, hmem⟩ : unitInterval) ≤ s from hle) hs)
  obtain ⟨z, ⟨hz1, hz2⟩, hze⟩ := hsU
  have hz0 : z.1 0 = 0 := by
    by_contra hne
    obtain ⟨Φ, hzΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
      hB.contMDiff (hB.bijective z) (Eventually.of_forall fun w hw =>
        hB.boundary w (Manifold.HalfSpace.mem_boundary_iff.1 hw))
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
        (⟨Φ, hzΦ, hΦ⟩ : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ B z)).1
          (Manifold.HalfSpace.mem_interior_iff.2 (lt_of_le_of_ne z.2 (Ne.symm hne))))
      (hze ▸ hΩ (hΩs s hs))
  have hzpt : z = point 0 (z.1 1) (z.1 2) := eq_point_of_depth hz0
  have hzneg : z.1 2 < 0 := (hsq' (z.1 1, z.1 2) hz1.le hz2.le).1 (by
    rw [← hzpt, hze]; exact hΩs s hs)
  filter_upwards [Ioo_mem_nhdsLT (show -r < 0 by linarith)] with b hb
  refine hjoin.trans (JoinedIn.ofLine
    (f := fun t => B (point 0 ((1 - t) * z.1 1) ((1 - t) * z.1 2 + t * b)))
    (hB.contMDiff.continuous.comp (continuous_point.comp (show Continuous fun t : ℝ =>
      ((0 : ℝ), (1 - t) * z.1 1, (1 - t) * z.1 2 + t * b) by fun_prop))).continuousOn
    (by simp only [sub_zero, one_mul, zero_mul, add_zero]; rw [← hzpt, hze]) (by simp) ?_)
  rintro _ ⟨t, ht, rfl⟩
  have hz1' := abs_lt.1 hz1
  have hz2' := abs_lt.1 hz2
  refine (hsq' ((1 - t) * z.1 1, (1 - t) * z.1 2 + t * b)
    (abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)
    (abs_le.2 ⟨by nlinarith [ht.1, ht.2, hb.1, hb.2], by nlinarith [ht.1, ht.2, hb.1, hb.2]⟩)).2 ?_
  show (1 - t) * z.1 2 + t * b < 0
  rcases eq_or_lt_of_le ht.2 with e | e
  · rw [e]; linarith [hb.2]
  · nlinarith [ht.1, hb.2, mul_pos (sub_pos.2 e) (neg_pos.2 hzneg)]

end Lane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The closed half of the annulus `i` on the side `σ`. -/
def closedHalf (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (σ : ℤˣ) : Set M :=
  γ.collar i '' {p | 0 ≤ ((σ : ℤ) : ℝ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 ≤ 1}

/-- The open half of the annulus `i` on the side `σ`. -/
def openHalf (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (σ : ℤˣ) : Set M :=
  γ.collar i '' {p | 0 < (σ : ℤ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 < 1}

theorem collar_mem_openHalf_iff {i : Fin γ.numAnnuli} {σ : ℤˣ} {p : Circle × ℝ} :
    γ.collar i p ∈ openHalf γ i σ ↔
      0 < ((σ : ℤ) : ℝ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 < 1 :=
  (γ.collar_isEmbedding i).injective.mem_set_image

theorem isClosed_closedHalf (i : Fin γ.numAnnuli) (σ : ℤˣ) : IsClosed (closedHalf γ i σ) := by
  refine (IsCompact.image ?_ (γ.collar i).contMDiff.continuous).isClosed
  refine (isCompact_univ.prod (isCompact_Icc (a := -1) (b := 1))).of_isClosed_subset
    ((isClosed_le (f := fun _ : Circle × ℝ => (0 : ℝ))
      (g := fun p => ((σ : ℤ) : ℝ) * p.2) continuous_const (by fun_prop)).inter
      (isClosed_le (f := fun p : Circle × ℝ => ((σ : ℤ) : ℝ) * p.2) (g := fun _ => (1 : ℝ))
        (by fun_prop) continuous_const)) fun p hp => ⟨trivial, ?_⟩
  obtain ⟨h1, h2⟩ := hp
  rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h1 h2 <;>
    constructor <;> linarith

/-- The part of the boundary made of everything but a half of an annulus. -/
def offHalf (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (σ : ℤˣ) : Set M :=
  γ.surfaceR ∪ closedHalf γ i (-σ) ∪
    ⋃ j : {j // j ≠ i}, γ.collar j.1 '' {p | p.2 ∈ Icc (-1 : ℝ) 1}

theorem isClosed_offHalf (i : Fin γ.numAnnuli) (σ : ℤˣ) : IsClosed (offHalf γ i σ) := by
  refine ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union (isClosed_closedHalf i _)).union
    (isClosed_iUnion_of_finite fun j => ((IsCompact.image ?_
      (γ.collar j.1).contMDiff.continuous)).isClosed)
  have : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext p; simp
  rw [this]
  exact isCompact_univ.prod isCompact_Icc

variable (S : DecomposingSurface γ)

/-- Off the walls, connected sets stay in one of two closed parts that overlap in walls only. -/
theorem subset_of_closed_parts {u v P : Set M} (hu : IsClosed u) (hv : IsClosed v)
    (hcover : (𝓡∂ 3).boundary M ⊆ u ∪ v) (huv : u ∩ v ⊆ walls S)
    (hP : IsPreconnected P) (hPb : P ⊆ (𝓡∂ 3).boundary M \ walls S) (hne : (P ∩ u).Nonempty) :
    P ⊆ u ∧ Disjoint P v := by
  have hd : P ∩ (u ∩ v) = ∅ := eq_empty_iff_forall_notMem.2 fun q hq =>
    (hPb hq.1).2 (huv hq.2)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hP u v hu hv
    (hPb.trans (sdiff_subset.trans hcover)) hd with h | h
  · exact ⟨h, disjoint_left.2 fun q hq hqv => (hPb hq).2 (huv ⟨h hq, hqv⟩)⟩
  · obtain ⟨q, hqP, hqu⟩ := hne
    exact absurd (huv ⟨hqu, h hqP⟩) (hPb hqP).2

theorem edge_mem_walls {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (ht : t ∈ ({-1, 0, 1} : Set ℝ)) : γ.collar i (z, t) ∈ walls S :=
  Or.inr (mem_iUnion.2 ⟨i, (z, t), ht, rfl⟩)

/-- In a collar and off the surface the walls are the three heights. -/
theorem mem_walls_collar_iff {i : Fin γ.numAnnuli} {p : Circle × ℝ}
    (h : γ.collar i p ∉ S.carrier) :
    γ.collar i p ∈ walls S ↔ p.2 ∈ ({-1, 0, 1} : Set ℝ) := by
  refine ⟨fun hw => ?_, fun ht => edge_mem_walls S ht⟩
  obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 (hw.resolve_left h)
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (γ.collar_disjoint hne) ⟨q, he⟩ (mem_range_self p)
  exact (γ.collar_isEmbedding j).injective he ▸ hq

/-- A box across the height `c` of a collar, the height changing at the speed `s = ±1`. -/
theorem exists_wallBox (i : Fin γ.numAnnuli) (z : Circle) (c : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (B : EuclideanHalfSpace 3 → M) (ζ : ℝ → Circle), IsBox B ∧ ζ 0 = z ∧
      ∀ x, x.1 0 = 0 → B x = γ.collar i (ζ (x.1 1), c + s * x.1 2) := by
  have hd : ∀ v, deriv (fun v : ℝ => c + s * v) v ≠ 0 := fun v => by
    rw [(show HasDerivAt (fun v : ℝ => c + s * v) (s * 1) v from
      ((hasDerivAt_id v).const_mul s).const_add c).deriv, mul_one]
    rcases hs with h | h <;> simp [h]
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  obtain ⟨b, hb, hbs, hbd, hb0, -⟩ := exists_box γ i
    (f := fun u => θ + Real.arctan u) (g := fun v => c + s * v)
    (contDiff_const.add Real.contDiff_arctan) (fun u => by
      rw [((Real.hasDerivAt_arctan u).const_add θ).deriv]; positivity)
    (fun u u' => by
      rw [abs_lt]
      constructor <;> linarith [Real.arctan_lt_pi_div_two u, Real.neg_pi_div_two_lt_arctan u,
        Real.arctan_lt_pi_div_two u', Real.neg_pi_div_two_lt_arctan u', Real.pi_pos])
    (contDiff_const.add (contDiff_const.mul contDiff_id)) hd
  exact ⟨b, fun u => Circle.exp (θ + Real.arctan u), ⟨hb, hbs, hbd, fun x hx => by
    rw [hb0 x hx]; exact γ.collar_subset i (mem_range_self _)⟩, by simpa using hθ, hb0⟩

/-- Near the wall of such a box the walls are its height zero. -/
theorem eventually_mem_walls_iff {i : Fin γ.numAnnuli} {c s : ℝ}
    (hc : c ∈ ({-1, 0, 1} : Set ℝ)) (hs : s = 1 ∨ s = -1) {B : EuclideanHalfSpace 3 → M}
    (hB : IsBox B) {ζ : ℝ → Circle}
    (hform : ∀ x, x.1 0 = 0 → B x = γ.collar i (ζ (x.1 1), c + s * x.1 2))
    (hoff : B (point 0 0 0) ∉ S.carrier) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, B (point 0 q.1 q.2) ∈ walls S ↔ q.2 = 0 := by
  have hcl : IsClosed S.carrier := by
    have : ({p | p.2 = 0} : Set (S.Surface × ℝ)) = univ ×ˢ {0} := by ext p; simp
    exact ((this ▸ isCompact_univ.prod isCompact_singleton).image
      S.isDecomposingTube.1.continuous).isClosed
  have hcont : Continuous fun q : ℝ × ℝ => B (point 0 q.1 q.2) :=
    hB.contMDiff.continuous.comp (continuous_point.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds
      (x := B (point 0 (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2)) hoff),
    (continuous_snd.abs.tendsto (0 : ℝ × ℝ)).eventually
      (gt_mem_nhds (show |(0 : ℝ × ℝ).2| < 1 by simp))] with q hq hq'
  have e : B (point 0 q.1 q.2) = γ.collar i (ζ q.1, c + s * q.2) := by
    simpa using hform (point 0 q.1 q.2) (by simp)
  rw [e, mem_walls_collar_iff S (e ▸ hq)]
  obtain ⟨h1, h2⟩ := abs_lt.1 hq'
  simp only [mem_insert_iff, mem_singleton_iff] at hc ⊢
  constructor
  · intro h
    rcases hs with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> rcases h with h | h | h <;>
      linarith
  · intro h
    simpa [h] using hc

end Sutured.GoodSurface
