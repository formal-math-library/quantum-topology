import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedLevel
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SphereSpin

/-!
# Crossing a minimum

About a critical point of index zero the level just above is a small sphere about the point
together with the level below carried along the flow. So a presentation of the lower level and
one of the spin structure of the three-sphere with residue zero present the upper level.

## Main results

* `Canon.IsMinimumBall.isFlowSlice_sphere`: the small sphere is a slice;
* `Canon.IsPresentedLevel.cross_minimum`.
-/

noncomputable section

open Module Set Filter Function Metric Bundle
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- At a point of the sphere a positive frame followed by the inward normal is positive in
four-space. -/
theorem isPositiveFrame_sphereThree_inward (x : UnitSphere 3)
    {v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsPositiveFrame (sphereTangentOrientation x) v) :
    IsPositiveFrame (euclideanOrientation 4) fun k =>
      (Fin.snoc (α := fun _ => E4)
        (fun i => differential (𝓡 3) (𝓡 4) (Subtype.val : UnitSphere 3 → E4) x
          (v (Fin.cast finrank_euclideanSpace_fin.symm i)))
        (-(x : E4))) (Fin.cast finrank_euclideanSpace_fin k) := by
  obtain ⟨h, hp⟩ := preservesOrientation_sphereNormalMap x
  have hone : IsPositiveFrame realOrientation (fun _ => (1 : ℝ)) := by
    unfold realOrientation
    rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
    simp [Basis.det_apply, Basis.toMatrix_apply]
  have h1 := (hp _).1 ((isPositiveFrame_prodOrientation_iff _ _ (fun _ => (1 : ℝ)) v).2
    (Or.inl ⟨hone, hv⟩))
  obtain ⟨F, hF, hFo, hpos⟩ := h1
  refine ⟨F, hF, hFo, ?_⟩
  have h4 : finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  let G := F.domDomCongr (finCongr h4)
  let u : Fin 3 → E4 := fun i => differential (𝓡 3) (𝓡 4) (Subtype.val : UnitSphere 3 → E4) x
    (v (Fin.cast finrank_euclideanSpace_fin.symm i))
  have e1 : F (frameMap (sphereNormalMap x).toLinearMap h
      (prodFrame (fun _ => (1 : ℝ)) v)) = G (Fin.cons (x : E4) u) := by
    rw [AlternatingMap.domDomCongr_apply]
    refine congrArg F (funext fun k => ?_)
    rw [frameMap, prodFrame, comp_apply]
    obtain ⟨k, rfl⟩ := (finCongr h4).symm.surjective k
    refine Fin.cases ?_ (fun i => ?_) k
    · have hl : Fin.cast h ((finCongr h4).symm 0) =
          prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 3))
            (Sum.inl (Fin.cast (finrank_self ℝ).symm 0)) :=
        Fin.ext (by simp [prodFrameEquiv])
      rw [hl, Equiv.symm_apply_apply]
      simp [sphereNormalMap]
    · have hr : Fin.cast h ((finCongr h4).symm i.succ) =
          prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 3))
            (Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm i)) :=
        Fin.ext (by simp [prodFrameEquiv, add_comm])
      rw [hr, Equiv.symm_apply_apply]
      simp [sphereNormalMap, u]
  have e2 : G (Fin.snoc (α := fun _ => E4) u (-(x : E4))) = G (Fin.cons (x : E4) u) := by
    have hrot : (Fin.snoc (α := fun _ => E4) u (-(x : E4))) =
        Fin.cons (-(x : E4)) u ∘ finRotate 4 := by
      funext k; fin_cases k <;> rfl
    have hneg : (Fin.cons (-(x : E4)) u : Fin 4 → E4) =
        update (Fin.cons (x : E4) u) 0 (-(x : E4)) :=
          (Fin.update_cons_zero (α := fun _ => E4) _ _ _).symm
    rw [hrot, G.map_perm, sign_finRotate, hneg, G.map_update_neg, Fin.update_cons_zero]
    norm_num [pow_succ, Units.smul_def]
  rw [e1, ← e2] at hpos
  exact hpos

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X]
  {oX : ManifoldOrientation (𝓡 4) X} {v : X → E4} {φ : ℝ → X → X} {f : X → ℝ}

/-- A closed ball in a chart at a minimum in which `f` and `v` are standard, with a band of heights
containing no other critical point. -/
structure IsMinimumBall (f : X → ℝ) (v : X → E4) (p : X)
    (χ : OpenPartialHomeomorph X E4) (ε δ : ℝ) : Prop where
  /-- The function is standard in the chart. -/
  morse : IsMorseChart f p 0 χ
  /-- The field is linear in the chart. -/
  linear : IsLinearChart v p 0 χ
  /-- The ball lies in the chart. -/
  subset_target : closedBall 0 ε ⊆ χ.target
  /-- The ball is not a point. -/
  ε_pos : 0 < ε
  /-- The sphere stays below the upper level. -/
  sq_le : ε ^ 2 ≤ δ
  /-- The band is compact. -/
  isCompact_band : IsCompact (f ⁻¹' Icc (f p - δ) (f p + δ))
  /-- The minimum is the only critical point of the band. -/
  eq_of_mem_band : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc (f p - δ) (f p + δ) → q = p

/-- The sphere of radius `ε` of the chart, read through an isometry. -/
def minimumSphere (χ : OpenPartialHomeomorph X E4) (ε : ℝ) (A : E4 ≃ₗᵢ[ℝ] E4)
    (u : SphereThree) : X :=
  χ.symm (ε • A u)

namespace IsMinimumBall

variable {p : X} {χ : OpenPartialHomeomorph X E4} {ε δ : ℝ}

omit [IsManifold (𝓡 4) ∞ X] in
/-- The band has positive width. -/
theorem δ_pos (hb : IsMinimumBall f v p χ ε δ) : 0 < δ :=
  (pow_pos hb.ε_pos 2).trans_le hb.sq_le

omit [IsManifold (𝓡 4) ∞ X] in
/-- The value in the chart. -/
theorem apply_eq (hb : IsMinimumBall f v p χ ε δ) {x : X} (hx : x ∈ χ.source) :
    f x = f p + ‖χ x‖ ^ 2 := by
  rw [hb.morse.2.2.2 x hx, EuclideanSpace.norm_sq_eq]
  simp [morseSign, Real.norm_eq_abs, sq_abs]

omit [IsManifold (𝓡 4) ∞ X] in
/-- The value at a point of the ball. -/
theorem apply_symm (hb : IsMinimumBall f v p χ ε δ) {z : E4} (hz : ‖z‖ ≤ ε) :
    f (χ.symm z) = f p + ‖z‖ ^ 2 := by
  have ht := hb.subset_target (mem_closedBall_zero_iff.2 hz)
  rw [hb.apply_eq (χ.map_target ht), χ.right_inv ht]

omit [IsManifold (𝓡 4) ∞ X] in
/-- The sphere lies at one height. -/
theorem apply_sphere (hb : IsMinimumBall f v p χ ε δ) (A : E4 ≃ₗᵢ[ℝ] E4) (u : SphereThree) :
    f (minimumSphere χ ε A u) = f p + ε ^ 2 := by
  have hn : ‖ε • A u‖ = ε := by
    rw [norm_smul, A.norm_map, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hb.ε_pos.le]
  rw [minimumSphere, hb.apply_symm hn.le, hn]

omit [IsManifold (𝓡 4) ∞ X] in
/-- Points of the sphere are not critical. -/
theorem not_isCriticalPoint_sphere (hb : IsMinimumBall f v p χ ε δ) (A : E4 ≃ₗᵢ[ℝ] E4)
    (u : SphereThree) : ¬ IsCriticalPoint (𝓡 4) f (minimumSphere χ ε A u) := fun hq => by
  have h := hb.eq_of_mem_band _ hq (by
    rw [hb.apply_sphere]
    exact ⟨by linarith [sq_nonneg ε, hb.δ_pos], by linarith [hb.sq_le]⟩)
  have := hb.apply_sphere A u
  rw [h] at this
  linarith [pow_pos hb.ε_pos 2]

/-- Some isometry makes the inverse chart preserve orientation on the ball. -/
theorem exists_isometry (hb : IsMinimumBall f v p χ ε δ) (oX : ManifoldOrientation (𝓡 4) X) :
    ∃ A : E4 ≃ₗᵢ[ℝ] E4, ∀ z ∈ closedBall (0 : E4) ε,
      MDifferentiableAt (𝓡 4) (𝓡 4) (χ.symm ∘ A) z ∧
        PreservesOrientationAt (standardOrientation 4) oX (χ.symm ∘ A) z := by
  have hs : ∀ z ∈ χ.target, ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ.symm z := fun z hz =>
    (contMDiffOn_symm_of_mem_maximalAtlas hb.morse.1).contMDiffAt (χ.open_target.mem_nhds hz)
  have hbij : ∀ z ∈ χ.target, Bijective (differential (𝓡 4) (𝓡 4) χ.symm z) := fun z hz =>
    (hb.linear.mdifferentiable.symm).mfderiv_bijective (by simpa using hz)
  have h0 : (0 : E4) ∈ closedBall (0 : E4) ε := mem_closedBall_self hb.ε_pos.le
  have key : ∀ o' : ManifoldOrientation (𝓡 4) X,
      PreservesOrientationAt (standardOrientation 4) o' χ.symm 0 →
      ∀ z ∈ closedBall (0 : E4) ε, PreservesOrientationAt (standardOrientation 4) o' χ.symm z :=
    fun o' h z hz => h.of_isPreconnected (convex_closedBall 0 ε).isPreconnected
      (fun y hy => (hs y (hb.subset_target hy)).of_le (by simp))
      (fun y hy => hbij y (hb.subset_target hy)) h0 hz
  rcases preservesOrientationAt_or_neg (o := standardOrientation 4) (o' := oX)
    (hbij 0 (hb.subset_target h0)) with h | h
  · exact ⟨.refl ℝ E4, fun z hz => ⟨(hs z (hb.subset_target hz)).mdifferentiableAt (by simp),
      key oX h z hz⟩⟩
  · refine ⟨PuncturedSum.reflect 3, fun z hz => ?_⟩
    have hz' : PuncturedSum.reflect 3 z ∈ closedBall (0 : E4) ε := by
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
    have hr : MDifferentiableAt (𝓡 4) (𝓡 4) (PuncturedSum.reflect 3) z :=
      (PuncturedSum.reflect 3).toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    have hsd := (hs _ (hb.subset_target hz')).mdifferentiableAt (by simp)
    refine ⟨hsd.comp z hr, ?_⟩
    have h1 : PreservesOrientationAt (-standardOrientation 4) oX χ.symm
        (PuncturedSum.reflect 3 z) := by
      have := key (-oX) h _ hz'
      rwa [← preservesOrientationAt_neg_neg_iff, neg_neg] at this
    exact h1.comp (isOrientationPreserving_reflect 3 z) hsd hr

/-- The sphere about the minimum is a slice. -/
theorem isFlowSlice_sphere (hb : IsMinimumBall f v p χ ε δ) {A : E4 ≃ₗᵢ[ℝ] E4}
    (hA : ∀ z ∈ closedBall (0 : E4) ε, MDifferentiableAt (𝓡 4) (𝓡 4) (χ.symm ∘ A) z ∧
      PreservesOrientationAt (standardOrientation 4) oX (χ.symm ∘ A) z) :
    IsFlowSlice oX v orientedSphereThree.orientation (minimumSphere χ ε A) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let ι : UnitSphere 3 → E4 := Subtype.val
  have hι : ContMDiff (𝓡 3) (𝓡 4) ∞ ι := contMDiff_coe_sphere
  let L : E4 →L[ℝ] E4 := ε • ContinuousLinearMap.id ℝ E4
  have hκ : minimumSphere χ ε A = (χ.symm ∘ A) ∘ (L ∘ ι) :=
    funext fun u => by simp [minimumSphere, L, ι, map_smul]
  have hball : ∀ u : UnitSphere 3, L (ι u) ∈ closedBall (0 : E4) ε := fun u => by
    simp [L, ι, norm_smul, Real.norm_of_nonneg hb.ε_pos.le, norm_eq_of_mem_sphere]
  have hsm : ContMDiff (𝓡 3) (𝓡 4) ∞ (minimumSphere χ ε A) := by
    rw [show minimumSphere χ ε A = χ.symm ∘ ((A.toContinuousLinearEquiv : E4 →L[ℝ] E4).comp L ∘ ι)
      from funext fun u => by simp [minimumSphere, L, ι]]
    refine (contMDiffOn_symm_of_mem_maximalAtlas hb.morse.1).comp_contMDiff
      (((A.toContinuousLinearEquiv : E4 →L[ℝ] E4).comp L).contDiff.contMDiff.comp hι) fun u => ?_
    exact hb.subset_target (by
      simp [L, ι, norm_smul, Real.norm_of_nonneg hb.ε_pos.le, norm_eq_of_mem_sphere])
  refine IsFlowSlice.mk_of_exists hsm fun u => ?_
  obtain ⟨e, hu, he⟩ := exists_isPositiveTangentFrame orientedSphereThree.orientation u
  refine ⟨e, hu, he, ?_⟩
  obtain ⟨x, h3, hx, hp⟩ := id he
  obtain rfl : u = x := (hu 0).symm.trans (hx 0)
  obtain ⟨hd, hpo⟩ := hA _ (hball u)
  set z := L (ι u)
  set D := differential (𝓡 4) (𝓡 4) (χ.symm ∘ A) z
  have hLd : ∀ y, differential (𝓡 4) (𝓡 4) L y = L := fun y => PuncturedSum.differential_linear L y
  have hL : PreservesOrientation L.toLinearMap (euclideanOrientation 4)
    (euclideanOrientation 4) := by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [show L.toLinearMap = ε • (LinearMap.id : E4 →ₗ[ℝ] E4) from rfl, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    exact pow_pos hb.ε_pos _
  obtain ⟨h4, hiff⟩ := hL.comp hpo
  have hw := (hiff _).1 (isPositiveFrame_sphereThree_inward u hp)
  refine ⟨minimumSphere χ ε A u, finrank_euclideanSpace_fin, fun k => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · exact (congrArg TotalSpace.proj (sliceTuple_last e)).trans
        (congrArg (minimumSphere χ ε A) (hu 0))
    · exact (congrArg TotalSpace.proj (sliceTuple_castSucc e j)).trans
        (congrArg (minimumSphere χ ε A) (hu j))
  rw [hκ]
  refine (congrArg _ (funext fun k => ?_)).mpr hw
  simp only [frameMap]
  have hz : z ∈ closedBall (0 : E4) ε := hball u
  obtain ⟨k, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (n := 4))).symm.surjective k
  simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.snoc_last]
    refine (sliceTuple_snd_last e).trans ?_
    rw [hu 0]
    show -v (χ.symm (A (L (ι u)))) = D (L (-(ι u)))
    rw [map_neg, map_neg, neg_inj]
    have ht : A z ∈ χ.target := hb.subset_target (by
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff])
    have hAd : MDifferentiableAt (𝓡 4) (𝓡 4) A z :=
      A.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    have hsd : MDifferentiableAt (𝓡 4) (𝓡 4) χ.symm (A z) :=
      hb.linear.mdifferentiable.mdifferentiableAt_symm ht
    have hD : D = (differential (𝓡 4) (𝓡 4) χ.symm (A z)).comp
        (A.toContinuousLinearEquiv : E4 →L[ℝ] E4) := by
      show mfderiv (𝓡 4) (𝓡 4) (χ.symm ∘ A) z = _
      rw [mfderiv_comp z hsd hAd]
      exact congrArg (fun T : E4 →L[ℝ] E4 => (mfderiv (𝓡 4) (𝓡 4) χ.symm (A z)).comp T)
        (PuncturedSum.differential_linear (A.toContinuousLinearEquiv : E4 →L[ℝ] E4) z)
    have hfield : differential (𝓡 4) (𝓡 4) χ (χ.symm (A z)) (v (χ.symm (A z))) = A z :=
      PiLp.ext fun l => by
        rw [hb.linear.differential_apply _ (χ.map_target ht) l, χ.right_inv ht]
        simp [morseSign]
    rw [hD, ContinuousLinearMap.comp_apply]
    show v (χ.symm (A z)) = differential (𝓡 4) (𝓡 4) χ.symm (A z) (A z)
    conv_rhs => arg 2; rw [← hfield]
    have hcomp := DFunLike.congr_fun
      (hb.linear.mdifferentiable.symm_comp_deriv (χ.map_target ht)) (v (χ.symm (A z)))
    rw [χ.right_inv ht] at hcomp
    exact hcomp.symm
  · rw [Fin.snoc_castSucc]
    refine (sliceTuple_snd_castSucc e j).trans ?_
    rw [hu j]
    have hLs : MDifferentiableAt (𝓡 4) (𝓡 4) L (ι u) := L.differentiableAt.mdifferentiableAt
    have hιd : MDifferentiableAt (𝓡 3) (𝓡 4) ι u := hι.mdifferentiable (by simp) u
    have e1 := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 4) (I'' := 𝓡 4) u hd (hLs.comp u hιd)
    have e2 := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 4) (I'' := 𝓡 4) u hLs hιd
    refine (DFunLike.congr_fun e1 (e j).2).trans (congrArg D ?_)
    refine (DFunLike.congr_fun e2 (e j).2).trans ?_
    exact DFunLike.congr_fun (hLd (ι u)) _

/-- Backwards from the sphere the orbit stays in the ball, so above the minimum. -/
theorem le_apply_flow_sphere [T2Space X] (hb : IsMinimumBall f v p χ ε δ) (hφ : IsFlowOf φ v)
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    {r : ℝ} (hr : coordBox r ⊆ χ.target) (hεr : ε ≤ r) (A : E4 ≃ₗᵢ[ℝ] E4) (u : SphereThree)
    {t : ℝ} (ht : t ≤ 0) : f p ≤ f (φ t (minimumSphere χ ε A u)) := by
  have hn : ‖ε • A u‖ = ε := by
    rw [norm_smul, A.norm_map, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hb.ε_pos.le]
  have hle : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
  have hlin : linFlow 0 t (ε • A u) = Real.exp t • (ε • A u) := by
    ext l; simp [morseSign]
  have hn' : ‖linFlow 0 t (ε • A u)‖ ≤ ε := by
    rw [hlin, norm_smul, hn, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact mul_le_of_le_one_left hb.ε_pos.le hle
  rw [minimumSphere, hb.linear.flow_symm hφ hv hr
    (fun l => (PiLp.norm_apply_le _ l).trans (hn.le.trans hεr))
    (fun l => (PiLp.norm_apply_le _ l).trans (hn'.trans hεr)), hb.apply_symm hn']
  linarith [sq_nonneg ‖linFlow 0 t (ε • A u)‖]

omit [IsManifold (𝓡 4) ∞ X] in
/-- The sphere is embedded. -/
theorem injective_sphere (hb : IsMinimumBall f v p χ ε δ) (A : E4 ≃ₗᵢ[ℝ] E4) :
    Injective (minimumSphere χ ε A) := fun a b hab => by
  have hm : ∀ u : SphereThree, ε • A u ∈ χ.target := fun u => hb.subset_target
    (mem_closedBall_zero_iff.2 (by rw [norm_smul, A.norm_map, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hb.ε_pos.le]))
  exact Subtype.ext (A.injective (smul_right_injective E4 hb.ε_pos.ne'
    (χ.symm.injOn (hm a) (hm b) hab)))

/-- An orbit tending to the minimum in the past, other than the minimum, meets the sphere. -/
theorem exists_flow_eq_sphere [T2Space X] (hb : IsMinimumBall f v p χ ε δ) (hφ : IsFlowOf φ v)
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    {r : ℝ} (hr : coordBox r ⊆ χ.target) (hεr : ε ≤ r) (A : E4 ≃ₗᵢ[ℝ] E4) {x : X} (hx : x ≠ p)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    ∃ u t, φ t (minimumSphere χ ε A u) = x := by
  have hp := hb.linear.mem_source
  have hev := (hlim.eventually (χ.open_source.mem_nhds hp)).and
    (((χ.continuousAt hp).tendsto.comp hlim).eventually
      (Metric.ball_mem_nhds (χ p) hb.ε_pos))
  obtain ⟨T, hT, hTb⟩ := hev.exists
  set z := χ (φ T x) with hz
  have hz0 : z ≠ 0 := fun e => by
    have hfix : φ T x = p := by
      rw [← χ.left_inv hT, ← hz, e, ← hb.linear.map_center, χ.left_inv hp]
    have h1 := congrArg (φ (-T)) hfix
    rw [hφ.neg_apply, hb.linear.flow_center hφ hv] at h1
    exact hx h1
  have hzn : ‖z‖ < ε := by
    simpa [hb.linear.map_center, dist_eq_norm] using hTb
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let u : SphereThree := ⟨A.symm (‖z‖⁻¹ • z), mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hpos.ne'])⟩
  set s := Real.log (ε / ‖z‖) with hs
  have hlin : linFlow 0 s z = ε • A u := by
    rw [show A (u : E4) = ‖z‖⁻¹ • z from A.apply_symm_apply _]
    ext l
    simp [morseSign, hs, Real.exp_log (div_pos hb.ε_pos hpos)]
    ring
  have hsn : ‖linFlow 0 s z‖ ≤ r := by
    rwa [hlin, norm_smul, A.norm_map, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hb.ε_pos.le]
  have h2 := hb.linear.flow_eq hφ hv (t := s) hr hT
    (fun l => (PiLp.norm_apply_le _ l).trans (hzn.le.trans hεr))
    (fun l => (PiLp.norm_apply_le _ l).trans hsn)
  rw [← hz, hlin, ← hφ.map_add] at h2
  refine ⟨u, -(s + T), ?_⟩
  rw [minimumSphere, ← h2, hφ.neg_apply]

end IsMinimumBall

namespace IsPresentedLevel

variable {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
  {τ : ManifoldSpinStructure oX 4} {fl : Prop} {m : ZMod 16}

/-- Across a minimum that is the only critical point of a compact band a presentation of the
lower level gives one of the upper level with the same residue. -/
theorem cross_minimum [T2Space X] (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hinj : InjOn f {q | IsCriticalPoint (𝓡 4) f q})
    {p : X} {δ : ℝ} {χ : OpenPartialHomeomorph X E4} (hm : IsMorseChart f p 0 χ)
    (hl : IsLinearChart v p 0 χ) (hδ : 0 < δ)
    (hK : IsCompact (f ⁻¹' Icc (f p - δ) (f p + δ)))
    (honly : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc (f p - δ) (f p + δ) → q = p)
    (hP : IsPresentedLevel hv τ f (f p - δ) m fl) : IsPresentedLevel hv τ f (f p + δ) m fl := by
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (χ.open_target.mem_nhds
    (hl.map_center ▸ χ.map_source hl.mem_source))
  set ε := min r (Real.sqrt δ) with hε
  have hεr : ε ≤ r := min_le_left _ _
  have hε0 : 0 < ε := lt_min hr0 (Real.sqrt_pos.2 hδ)
  have hb : IsMinimumBall f v p χ ε δ :=
    { morse := hm
      linear := hl
      subset_target := fun z hz => hr fun l =>
        (PiLp.norm_apply_le z l).trans ((mem_closedBall_zero_iff.1 hz).trans hεr)
      ε_pos := hε0
      sq_le := (pow_le_pow_left₀ hε0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hδ.le)
      isCompact_band := hK
      eq_of_mem_band := honly }
  have hc : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ≠ f p + δ := fun q hq e => by
    have := honly q hq (by rw [e]; exact ⟨by linarith, le_rfl⟩)
    rw [this] at e; linarith
  have hc' : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ≠ f p - δ := fun q hq e => by
    have := honly q hq (by rw [e]; exact ⟨le_rfl, by linarith⟩)
    rw [this] at e; linarith
  -- no other orbit tends to the minimum in the future
  have hnot : ∀ x, Tendsto (fun t => φ t x) atTop (𝓝 p) → x = p := fun x hx => by
    obtain ⟨t, hts, -, h0⟩ := (hl.tendsto_atTop_iff hφ hv hr0 hr).1 hx
    have e : φ t x = p := by
      rw [← χ.left_inv hts, show χ (φ t x) = 0 from PiLp.ext fun l => h0 l (by simp [morseSign]),
        ← hl.map_center, χ.left_inv hl.mem_source]
    have h1 := congrArg (φ (-t)) e
    rwa [hφ.neg_apply, hl.flow_center hφ hv] at h1
  have hup : ∀ x, f x ∈ Icc (f p - δ) (f p + δ) → x ≠ p → x ∈ levelReach f φ (f p + δ) := by
    intro x hx hxp
    rcases h.mem_levelReach_or_tendsto_atTop hφ hf hinj hx.2
      (hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc hx.1 le_rfl))) with h' | ⟨q, hq, hqI, hlim⟩
    · exact h'
    · rw [honly q hq ⟨hx.1.trans hqI.1, hqI.2⟩] at hlim
      exact absurd (hnot x hlim) hxp
  obtain ⟨A, hA⟩ := hb.exists_isometry oX
  have hκ := hb.isFlowSlice_sphere hA
  obtain ⟨G, C, hG, hGres, hGflat⟩ :=
    SpatialFramedLink.exists_presentsSpin_sphere (hκ.restrictSpin hv τ)
  let Q : PresentedSlice hv τ fl :=
    { space := orientedSphereThree
      map := minimumSphere χ ε A
      isFlowSlice := hκ
      connected := isConnected_iff_connectedSpace.1 (isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
        0 zero_le_one)
      link := G
      sublink := C
      residue := 0
      presents := hG
      hasResidue := hGres
      flat := fun _ => hGflat }
  obtain ⟨n, P, hPinj, hPrange, hPm⟩ := hP
  have hlow : ∀ i y, f ((P i).map y) = f p - δ := fun i y =>
    hPrange.subset (mem_iUnion_of_mem i (mem_range_self y))
  have hneP : ∀ i y, (P i).map y ≠ p := fun i y e => by
    have h1 := hlow i y
    rw [e] at h1; linarith
  have hneQ : ∀ u, minimumSphere χ ε A u ≠ p := fun u e => by
    have h1 := hb.apply_sphere A u
    rw [e] at h1; linarith [pow_pos hε0 2]
  -- an orbit from the lower level does not meet the sphere
  have hsep : ∀ i y u t, φ t (minimumSphere χ ε A u) ≠ (P i).map y := fun i y u t e => by
    have h1 := hlow i y
    rw [← e] at h1
    rcases le_total t 0 with ht | ht
    · linarith [hb.le_apply_flow_sphere hφ hv hr hεr A u ht]
    · have h2 := h.monotone_height hφ hf (minimumSphere χ ε A u) ht
      simp only [hφ.map_zero, hb.apply_sphere] at h2
      linarith [sq_nonneg ε]
  -- points of one height on one orbit coincide
  have htime : ∀ x, ¬ IsCriticalPoint (𝓡 4) f x → ∀ t, f (φ t x) = f x → t = 0 :=
    fun x hx t e => (h.strictMono_height hφ hf hx).injective (by simpa [hφ.map_zero] using e)
  refine of_orbits h hφ hf hc (fun o : Option (Fin n) => o.elim Q P) ?_ ?_ ?_ ?_
  · rintro (_ | i) y
    · exact hup _ (by
        show f (minimumSphere χ ε A y) ∈ _
        have e1 : f (minimumSphere χ ε A y) = f p + ε ^ 2 := hb.apply_sphere A y
        rw [e1]
        exact ⟨by linarith [sq_nonneg ε], by linarith [hb.sq_le]⟩) (hneQ y)
    · exact hup _ (by
        show f ((P i).map y) ∈ _
        rw [hlow i y]; exact ⟨le_rfl, by linarith⟩) (hneP i y)
  · rintro ⟨_ | i, y⟩ ⟨_ | j, z⟩ t e
    · have e' : φ t (minimumSphere χ ε A y) = minimumSphere χ ε A z := e
      obtain rfl := htime _ (hb.not_isCriticalPoint_sphere A y) t
        ((congrArg f e').trans ((hb.apply_sphere A z).trans (hb.apply_sphere A y).symm))
      rw [hφ.map_zero] at e'
      rw [hb.injective_sphere A e']
    · exact absurd e (hsep j z y t)
    · have e' : φ t ((P i).map y) = minimumSphere χ ε A z := e
      refine absurd ?_ (hsep i y z (-t))
      rw [← e', hφ.neg_apply]
    · have e' : φ t ((P i).map y) = (P j).map z := e
      obtain rfl := htime _ (fun hq => hc' _ hq (hlow i y)) t
        ((congrArg f e').trans ((hlow j z).trans (hlow i y).symm))
      rw [hφ.map_zero] at e'
      have e2 := hPinj (a₁ := ⟨i, y⟩) (a₂ := ⟨j, z⟩) e'
      cases e2
      rfl
  · intro x hx
    rcases h.mem_levelReach_or_tendsto_atBot hφ hf hinj (c := f p - δ) (by linarith)
      (hx.symm ▸ hK) with ⟨t, ht⟩ | ⟨q, hq, hqI, hlim⟩
    · obtain ⟨i, y, hy⟩ := mem_iUnion.1 (hPrange.superset ht)
      exact ⟨some i, y, -t, by
        show φ (-t) ((P i).map y) = x
        rw [hy, hφ.neg_apply]⟩
    · rw [honly q hq (hx ▸ hqI)] at hlim
      obtain ⟨u, t, hu⟩ := hb.exists_flow_eq_sphere hφ hv hr hεr A
        (fun e => by rw [e] at hx; linarith) hlim
      exact ⟨none, u, t, hu⟩
  · rw [Fintype.sum_option]
    simp [Q, hPm]

end IsPresentedLevel

end Canon

end
