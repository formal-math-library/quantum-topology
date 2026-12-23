/-
Inserting an interior twist in a framed generic immersion of a surface.
-/
import Canon.Lemmas.TopologicalFour.Immersion.TwistModel
import Canon.Lemmas.TopologicalFour.Tower.PlumbingLocalInjective
import Canon.TopologicalFour.Immersion.GenericImmersion
import Canon.TopologicalFour.Immersion.NormalFraming
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Interior twists of immersed surfaces

Let `F` frame a generic immersion `f` of a surface and let `e` parametrise a disc of the surface
which is free of double points.  In the coordinates `(z, w) ↦ F (e z, c w)`, for small `c > 0`,
replace the disc by the twisted plane.  The result is a generic immersion, equal to `f` outside
the disc, whose double points are those of `f` and one more.

## Main results

* `TopologicalFour.exists_isTwistRoom`: small `c` leaves room for the model.
* `TopologicalFour.IsTwistRoom.isGenericImmersion`: the twisted immersion is generic.
* `TopologicalFour.IsTwistRoom.eq_iff`: it has exactly one new double point.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

open Immersion

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The pairs of numbers as the Euclidean plane. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- A smooth parametrisation of a disc of interior points of the surface around the square of
radius four. -/
structure IsDiscParam (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
    (e : OpenPartialHomeomorph (ℝ × ℝ) A) : Prop where
  /-- The square is inside. -/
  closedBall_subset : closedBall 0 4 ⊆ e.source
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ e e.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ e.symm e.target
  /-- It avoids the boundary. -/
  interior : ∀ x ∈ e.target, ¬ I.IsBoundaryPoint x

/-- The coordinates `(z, w) ↦ F (e z, c w)` near a framed disc. -/
def frameCoord (F : A × EuclideanSpace ℝ (Fin 2) → M) (e : ℝ × ℝ → A) (c : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : M :=
  F (e p.1, c • planeEquiv p.2)

open scoped Classical in
/-- The immersion with the twisted plane inserted in the parametrised disc. -/
def twistInsert (f : A → M) (F : A × EuclideanSpace ℝ (Fin 2) → M)
    (e : OpenPartialHomeomorph (ℝ × ℝ) A) (c ε : ℝ) (x : A) : M :=
  if x ∈ e '' ball 0 2 then frameCoord F e c (twistMap ε (e.symm x)) else f x

/-- The number `c` leaves room for inserting the model: the coordinates are injective where the
model lies and the rest of the surface does not enter there. -/
def IsTwistRoom (f : A → M) (F : A × EuclideanSpace ℝ (Fin 2) → M)
    (e : OpenPartialHomeomorph (ℝ × ℝ) A) (c : ℝ) : Prop :=
  0 < c ∧ InjOn (frameCoord F e c) (closedBall 0 3 ×ˢ closedBall 0 1) ∧
    ∀ p ∈ closedBall (0 : ℝ × ℝ) 2 ×ˢ closedBall (0 : ℝ × ℝ) 1, ∀ y ∉ e '' ball 0 3,
      frameCoord F e c p ≠ f y

variable {f : A → M} {F : A × EuclideanSpace ℝ (Fin 2) → M}
  {e : OpenPartialHomeomorph (ℝ × ℝ) A} {c ε : ℝ}

omit [ChartedSpace (EuclideanHalfSpace 4) M] [TopologicalSpace M] [ChartedSpace H A] in
/-- Squares of radius at most four lie in the parametrised set. -/
theorem IsDiscParam.ball_subset [ChartedSpace H A] (he : IsDiscParam I e) {r : ℝ} (hr : r ≤ 4) :
    ball (0 : ℝ × ℝ) r ⊆ e.source :=
  (ball_subset_closedBall.trans (closedBall_subset_closedBall hr)).trans he.closedBall_subset

/-- Outside the square of radius one the model is the plane. -/
theorem twistMap_of_notMem_closedBall {z : ℝ × ℝ} (hz : z ∉ closedBall (0 : ℝ × ℝ) 1) :
    twistMap ε z = (z, 0) := by
  refine twistMap_of_one_le ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le,
    Real.norm_eq_abs, Real.norm_eq_abs] at hz
  rcases hz with h | h <;> nlinarith [sq_abs z.1, sq_abs z.2, sq_nonneg z.1, sq_nonneg z.2]

/-- The model moves points of a square inside that square and not far from the plane. -/
theorem twistMap_mem (hε : ε ^ 2 = 1) {z : ℝ × ℝ} {r : ℝ} (hz : z ∈ closedBall (0 : ℝ × ℝ) r) :
    twistMap ε z ∈ closedBall (0 : ℝ × ℝ) r ×ˢ closedBall (0 : ℝ × ℝ) 1 := by
  obtain ⟨x, y⟩ := z
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz
  have hε1 : |ε| = 1 := by rwa [← sq_eq_one_iff.trans (abs_eq zero_le_one).symm]
  have h0 := profile_nonneg (x, y)
  have h1 := profile_le_one (x, y)
  refine ⟨?_, ?_⟩ <;>
    simp only [twistMap, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  · refine ⟨le_trans ?_ hz.1, hz.2⟩
    rw [show x - 2 * x * profile (x, y) = x * (1 - 2 * profile (x, y)) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 ⟨by linarith, by linarith⟩)
  · refine ⟨abs_le.2 ⟨by linarith, h1⟩, ?_⟩
    rw [abs_mul, hε1, one_mul]
    by_cases h : profile (x, y) = 0
    · simp [h]
    · have hxy : x ^ 2 + y ^ 2 < 1 := lt_one_of_profile_ne_zero h
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (x * y)), abs_mul x y,
          abs_le.1 (le_refl |x * y|), sq_nonneg (x + y), sq_nonneg (x - y)]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace H A] in
/-- On the plane the coordinates give the immersion. -/
theorem frameCoord_zero (hF0 : ∀ x, F (x, 0) = f x) (z : ℝ × ℝ) :
    frameCoord F e c (z, 0) = f (e z) := by
  simp [frameCoord, hF0]

/-- The coordinates are smooth with bijective differential over the parametrised set. -/
theorem frameCoord_mfderiv [IsManifold I 1 A] (hF : IsNormalFraming I (𝓡∂ 4) f F)
    (he : IsDiscParam I e) (hc : c ≠ 0) {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p.1 ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) ∞ (frameCoord F e c) p ∧
      Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) (frameCoord F e c) p) := by
  have hes : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ e p.1 :=
    he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)
  let d : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) I e p.1
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := c • planeEquiv.toContinuousLinearMap
  have hd : Bijective d := by
    have hti : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ e.symm (e p.1) :=
      he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))
    have hl : e.symm ∘ e =ᶠ[𝓝 p.1] id := e.eventually_left_inverse hp
    have hr : e ∘ e.symm =ᶠ[𝓝 (e p.1)] id := e.eventually_right_inverse (e.map_source hp)
    have h1 := hl.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    rw [mfderiv_comp p.1 (hti.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp)),
      mfderiv_id] at h1
    have h2 := hr.mfderiv_eq (I := I) (I' := I)
    rw [mfderiv_comp (e p.1) (by rw [e.left_inv hp]; exact hes.mdifferentiableAt (by simp))
      (hti.mdifferentiableAt (by simp)), mfderiv_id, e.left_inv hp] at h2
    exact bijective_iff_has_inverse.2 ⟨mfderiv I 𝓘(ℝ, ℝ × ℝ) e.symm (e p.1),
      fun v => DFunLike.congr_fun h1 v, fun v => DFunLike.congr_fun h2 v⟩
  have hj1 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I (fun q : (ℝ × ℝ) × (ℝ × ℝ) => e q.1) p
      (d.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) :=
    (hes.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hasFDerivAt_fst.hasMFDerivAt
  have hj2 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 2)
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) => c • planeEquiv q.2) p
      (L.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) :=
    ((L.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt (x := p)).hasMFDerivAt
  have hj := hj1.prodMk hj2
  have hsm : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) ∞
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (e q.1, c • planeEquiv q.2)) p :=
    (hes.comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
      (L.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).contDiff.contMDiff.contMDiffAt
  have hF1 := hF.1 (e p.1, c • planeEquiv p.2)
  refine ⟨hF1.comp p hsm, ?_⟩
  have hcomp := (hF1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hj
  change Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4)
    (F ∘ fun q : (ℝ × ℝ) × (ℝ × ℝ) => (e q.1, c • planeEquiv q.2)) p)
  rw [hcomp.mfderiv]
  have hL : Bijective L :=
    ((LinearEquiv.smulOfUnit (Units.mk0 c hc)).bijective).comp planeEquiv.bijective
  exact (hF.2.1 _).comp (hd.prodMap hL)

/-- **Room for the model.** -/
theorem exists_isTwistRoom [IsManifold I 1 A] [T2Space M] (hf : IsGenericImmersion I f)
    (hF : IsNormalFraming I (𝓡∂ 4) f F) (he : IsDiscParam I e)
    (hfree : ∀ z ∈ closedBall (0 : ℝ × ℝ) 3, ∀ y, f y = f (e z) → y = e z) :
    ∃ c, IsTwistRoom f F e c := by
  have h3 : closedBall (0 : ℝ × ℝ) 3 ⊆ e.source :=
    (closedBall_subset_closedBall (by norm_num)).trans he.closedBall_subset
  set Q := frameCoord F e 1
  have hc0 : ∀ p ∈ closedBall (0 : ℝ × ℝ) 3 ×ˢ ({0} : Set (ℝ × ℝ)),
      ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) ∞ Q p ∧
        Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) Q p) :=
    fun p hp => frameCoord_mfderiv hF he one_ne_zero (h3 hp.1)
  have hinj : InjOn Q (closedBall (0 : ℝ × ℝ) 3 ×ˢ ({0} : Set (ℝ × ℝ))) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ ⟨z', w'⟩ ⟨hz', hw'⟩ h
    obtain rfl : w = 0 := hw
    obtain rfl : w' = 0 := hw'
    simp only [Q, frameCoord_zero hF.2.2.1] at h
    have hzz : z = z' := e.injOn (h3 hz) (h3 hz') (hfree z' hz' _ h)
    rw [hzz]
  obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet ((isCompact_closedBall _ _).prod isCompact_singleton)
    (fun p hp => (hc0 p hp).1.continuousAt) fun p hp =>
      exists_nhds_injOn_of_injective_mfderiv ((hc0 p hp).1.of_le (by simp)) (hc0 p hp).2.injective
  obtain ⟨O, hO, hsO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton hO hsO
  let G : Set M := f '' (e '' ball 0 3)ᶜ
  have hG : IsClosed G := hf.isProperMap.isClosedMap _
    (e.isOpen_image_of_subset_source isOpen_ball (he.ball_subset (by norm_num))).isClosed_compl
  have hcont : ContinuousOn Q (e.source ×ˢ univ) := fun p hp =>
    (frameCoord_mfderiv hF he one_ne_zero hp.1).1.continuousAt.continuousWithinAt
  have hopen : IsOpen ((e.source ×ˢ univ) ∩ Q ⁻¹' Gᶜ) :=
    hcont.isOpen_inter_preimage (e.open_source.prod isOpen_univ) hG.isOpen_compl
  have h23 : closedBall (0 : ℝ × ℝ) 2 ⊆ closedBall (0 : ℝ × ℝ) 3 :=
    closedBall_subset_closedBall (by norm_num)
  have hsub : closedBall (0 : ℝ × ℝ) 2 ×ˢ ({0} : Set (ℝ × ℝ)) ⊆
      (e.source ×ˢ univ) ∩ Q ⁻¹' Gᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    obtain rfl : w = 0 := hw
    refine ⟨⟨h3 (h23 hz), trivial⟩, ?_⟩
    rintro ⟨y, hy, hye⟩
    simp only [Q, frameCoord_zero hF.2.2.1] at hye
    exact hy ⟨z, closedBall_subset_ball (by norm_num) hz, (hfree z (h23 hz) y hye).symm⟩
  obtain ⟨u', v', hu', hv', hsu', hsv', huv'⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton hopen hsub
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 (hv.inter hv') 0 ⟨hsv rfl, hsv' rfl⟩
  have hQ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), frameCoord F e (δ / 2) p = Q (p.1, (δ / 2) • p.2) := by
    intro p
    simp [Q, frameCoord]
  have hsm : ∀ w ∈ closedBall (0 : ℝ × ℝ) 1, (δ / 2) • w ∈ v ∩ v' := fun w hw => hδv <| by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc δ / 2 * ‖w‖ ≤ δ / 2 * 1 := by gcongr; exact mem_closedBall_zero_iff.1 hw
      _ < δ := by linarith
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · rintro ⟨z, w⟩ ⟨hz, hw⟩ ⟨z', w'⟩ ⟨hz', hw'⟩ h
    rw [hQ, hQ] at h
    have := hti (hOt (huv (mk_mem_prod (hsu hz) (hsm w hw).1)))
      (hOt (huv (mk_mem_prod (hsu hz') (hsm w' hw').1))) h
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact Prod.ext h1 (smul_right_injective (ℝ × ℝ) (half_pos hδ).ne' h2)
  · rintro ⟨z, w⟩ ⟨hz, hw⟩ y hy h
    rw [hQ] at h
    exact (huv' (mk_mem_prod (hsu' hz) (hsm w hw).2)).2 ⟨y, hy, h.symm⟩

omit [ChartedSpace (EuclideanHalfSpace 4) M] [TopologicalSpace M] in
/-- Outside the square of radius one nothing changes. -/
theorem twistInsert_of_notMem (hF0 : ∀ x, F (x, 0) = f x) (he : IsDiscParam I e) {x : A}
    (hx : x ∉ e '' closedBall 0 1) : twistInsert f F e c ε x = f x := by
  rw [twistInsert]
  split_ifs with h
  · obtain ⟨z, hz, rfl⟩ := h
    rw [e.left_inv (he.ball_subset (by norm_num) hz),
      twistMap_of_notMem_closedBall fun h' => hx ⟨z, h', rfl⟩, frameCoord_zero hF0]
  · rfl

omit [ChartedSpace (EuclideanHalfSpace 4) M] [TopologicalSpace M] in
/-- On the square of radius three the twisted map is the model in the coordinates. -/
theorem twistInsert_param (hF0 : ∀ x, F (x, 0) = f x) {z : ℝ × ℝ}
    (hz : z ∈ e.source) : twistInsert f F e c ε (e z) = frameCoord F e c (twistMap ε z) := by
  rw [twistInsert]
  split_ifs with h
  · rw [e.left_inv hz]
  · have hz1 : z ∉ closedBall (0 : ℝ × ℝ) 1 := fun h' =>
      h ⟨z, closedBall_subset_ball (by norm_num) h', rfl⟩
    rw [twistMap_of_notMem_closedBall hz1, frameCoord_zero hF0]

namespace IsTwistRoom

variable [IsManifold I 1 A] [T2Space A]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold I 1 A] in
/-- Near each point the twisted map is the model or the old immersion. -/
theorem eventuallyEq (hF0 : ∀ x, F (x, 0) = f x) (he : IsDiscParam I e) (x : A) :
    (x ∈ e '' ball 0 2 ∧ twistInsert f F e c ε =ᶠ[𝓝 x]
        frameCoord F e c ∘ twistMap ε ∘ e.symm) ∨
      (x ∉ e '' ball 0 2 ∧ twistInsert f F e c ε =ᶠ[𝓝 x] f) := by
  by_cases h : x ∈ e '' ball 0 2
  · refine Or.inl ⟨h, ?_⟩
    filter_upwards [(e.isOpen_image_of_subset_source isOpen_ball
      (he.ball_subset (by norm_num))).mem_nhds h] with y hy
    simp [twistInsert, hy]
  · refine Or.inr ⟨h, ?_⟩
    have hcl : IsClosed (e '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono
        ((closedBall_subset_closedBall (by norm_num)).trans he.closedBall_subset))).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h1 => h
      (image_mono (closedBall_subset_ball (by norm_num)) h1)] with y hy
    exact twistInsert_of_notMem hF0 he hy

omit [T2Space A] in
/-- The differential of the model in the coordinates, read on the surface, is injective. -/
theorem mfderiv_model (hF : IsNormalFraming I (𝓡∂ 4) f F) (he : IsDiscParam I e) (hc : c ≠ 0)
    (hε : ε ^ 2 = 1) {z : ℝ × ℝ} (hz : z ∈ closedBall (0 : ℝ × ℝ) 4) :
    ContMDiffAt I (𝓡∂ 4) ∞ (frameCoord F e c ∘ twistMap ε ∘ e.symm) (e z) ∧
      ∃ (Q : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)),
        Q = mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) (frameCoord F e c) (twistMap ε z) ∧
        Bijective Q ∧ Bijective d ∧
        mfderiv I (𝓡∂ 4) (frameCoord F e c ∘ twistMap ε ∘ e.symm) (e z) =
          Q.comp ((fderiv ℝ (twistMap ε) z).comp d) := by
  have hzs : z ∈ e.source := he.closedBall_subset hz
  have hti : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ e.symm (e z) :=
    he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hzs))
  have hes : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ e z :=
    he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hzs)
  obtain ⟨hq, hqb⟩ := frameCoord_mfderiv hF he hc
    (he.closedBall_subset (twistMap_mem hε hz).1)
  have ht : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ (twistMap ε) z :=
    contDiff_twistMap.contMDiff.contMDiffAt
  have hdb : Bijective (mfderiv I 𝓘(ℝ, ℝ × ℝ) e.symm (e z)) := by
    have hl : e.symm ∘ e =ᶠ[𝓝 z] id := e.eventually_left_inverse hzs
    have hr : e ∘ e.symm =ᶠ[𝓝 (e z)] id := e.eventually_right_inverse (e.map_source hzs)
    have h1 := hl.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    rw [mfderiv_comp z (hti.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp)),
      mfderiv_id] at h1
    have h2 := hr.mfderiv_eq (I := I) (I' := I)
    rw [mfderiv_comp (e z) (by rw [e.left_inv hzs]; exact hes.mdifferentiableAt (by simp))
      (hti.mdifferentiableAt (by simp)), mfderiv_id, e.left_inv hzs] at h2
    exact bijective_iff_has_inverse.2 ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) I e z,
      fun v => DFunLike.congr_fun h2 v, fun v => DFunLike.congr_fun h1 v⟩
  have htq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) ∞ (frameCoord F e c ∘ twistMap ε) z := hq.comp z ht
  have hz' : e.symm (e z) = z := e.left_inv hzs
  refine ⟨ContMDiffAt.comp (e z) (g := frameCoord F e c ∘ twistMap ε) (hz'.symm ▸ htq) hti,
    _, mfderiv I 𝓘(ℝ, ℝ × ℝ) e.symm (e z), rfl, hqb, hdb, ?_⟩
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (frameCoord F e c ∘ twistMap ε) z
      ((mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) (frameCoord F e c) (twistMap ε z)).comp
        (fderiv ℝ (twistMap ε) z)) :=
    (hq.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((contDiff_twistMap.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt)
  rw [← hz'] at h3
  exact (h3.comp (e z) (hti.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv.trans (by rw [hz']; rfl)

variable (hr : IsTwistRoom f F e c) (hf : IsGenericImmersion I f)
  (hF : IsNormalFraming I (𝓡∂ 4) f F) (he : IsDiscParam I e) (hε : ε ^ 2 = 1)
  (hfree : ∀ z ∈ closedBall (0 : ℝ × ℝ) 3, ∀ y, f y = f (e z) → y = e z)

omit [IsManifold I 1 A] [T2Space A] in
include hr hF he hε hfree in
/-- **The double points** of the twisted map are those of the immersion and one new one. -/
theorem eq_iff {x y : A} :
    (x ≠ y ∧ twistInsert f F e c ε x = twistInsert f F e c ε y) ↔
      (x ≠ y ∧ f x = f y) ∨ (x = e (halfPoint, 0) ∧ y = e (-halfPoint, 0)) ∨
        (x = e (-halfPoint, 0) ∧ y = e (halfPoint, 0)) := by
  have hF0 := hF.2.2.1
  have h3 : closedBall (0 : ℝ × ℝ) 3 ⊆ e.source :=
    (closedBall_subset_closedBall (by norm_num)).trans he.closedBall_subset
  have h23 : closedBall (0 : ℝ × ℝ) 2 ⊆ closedBall (0 : ℝ × ℝ) 3 :=
    closedBall_subset_closedBall (by norm_num)
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hout : ∀ x, x ∉ e '' ball 0 2 → twistInsert f F e c ε x = f x := fun x hx =>
    twistInsert_of_notMem hF0 he fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hmixed : ∀ x y, x ∈ e '' ball 0 2 → y ∉ e '' ball 0 3 →
      twistInsert f F e c ε x ≠ twistInsert f F e c ε y := by
    rintro _ y ⟨z, hz, rfl⟩ hy h
    rw [twistInsert_param hF0 (he.ball_subset (by norm_num) hz),
      hout y fun h' => hy (image_mono (ball_subset_ball (by norm_num)) h')] at h
    exact hr.2.2 _ (twistMap_mem hε (ball_subset_closedBall hz)) y hy h
  constructor
  · rintro ⟨hne, h⟩
    by_cases hx : x ∈ e '' ball 0 2
    · by_cases hy : y ∈ e '' ball 0 3
      · obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨z', hz', rfl⟩ := hy
        have hz3 := h23 (ball_subset_closedBall hz)
        have hz3' := ball_subset_closedBall hz'
        rw [twistInsert_param hF0 (h3 hz3), twistInsert_param hF0 (h3 hz3')] at h
        have h' := hr.2.1 (twistMap_mem hε hz3) (twistMap_mem hε hz3') h
        rcases (twistMap_eq_iff hε0).1 ⟨fun e' => hne (by rw [e']), h'⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd h (hmixed x y hx hy)
    · by_cases hy : y ∈ e '' ball 0 2
      · by_cases hx3 : x ∈ e '' ball 0 3
        · obtain ⟨z', hz', rfl⟩ := hy
          obtain ⟨z, hz, rfl⟩ := hx3
          have hz3' := h23 (ball_subset_closedBall hz')
          have hz3 := ball_subset_closedBall hz
          rw [twistInsert_param hF0 (h3 hz3), twistInsert_param hF0 (h3 hz3')] at h
          have h' := hr.2.1 (twistMap_mem hε hz3) (twistMap_mem hε hz3') h
          rcases (twistMap_eq_iff hε0).1 ⟨fun e' => hne (by rw [e']), h'⟩ with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd h.symm (hmixed y x hy hx3)
      · rw [hout x hx, hout y hy] at h
        exact Or.inl ⟨hne, h⟩
  · have hh : (halfPoint, (0 : ℝ)) ∈ closedBall (0 : ℝ × ℝ) 3 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      simp [abs_of_pos halfPoint_pos]
      nlinarith [halfPoint_sq_lt_one, halfPoint_pos]
    have hh' : (-halfPoint, (0 : ℝ)) ∈ closedBall (0 : ℝ × ℝ) 3 := by
      simpa [Prod.norm_def] using hh
    have hnew : e (halfPoint, 0) ≠ e (-halfPoint, 0) ∧
        twistInsert f F e c ε (e (halfPoint, 0)) = twistInsert f F e c ε (e (-halfPoint, 0)) := by
      obtain ⟨hne, heq⟩ := (twistMap_eq_iff hε0).2 (Or.inl ⟨rfl, rfl⟩)
      rw [twistInsert_param hF0 (h3 hh), twistInsert_param hF0 (h3 hh'), heq]
      exact ⟨fun h => hne (e.injOn (h3 hh) (h3 hh') h), rfl⟩
    rintro (⟨hne, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hx : x ∉ e '' ball 0 2 := by
        rintro ⟨z, hz, rfl⟩
        exact hne (hfree z (h23 (ball_subset_closedBall hz)) y h.symm).symm
      have hy : y ∉ e '' ball 0 2 := by
        rintro ⟨z, hz, rfl⟩
        exact hne (hfree z (h23 (ball_subset_closedBall hz)) x h)
      exact ⟨hne, by rw [hout x hx, hout y hy, h]⟩
    · exact hnew
    · exact ⟨hnew.1.symm, hnew.2.symm⟩

omit [IsManifold I 1 A] [T2Space A] in
include hF he in
/-- The twisted map is proper. -/
theorem isProperMap (hfp : IsProperMap f) (hfc : Continuous (twistInsert f F e c ε)) [T2Space M] :
    IsProperMap (twistInsert f F e c ε) := by
  have hK : IsCompact (e '' closedBall 0 2) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono
      ((closedBall_subset_closedBall (by norm_num)).trans he.closedBall_subset))
  have hS : IsClosed (e '' ball 0 2)ᶜ :=
    (e.isOpen_image_of_subset_source isOpen_ball (he.ball_subset (by norm_num))).isClosed_compl
  have heq : ∀ x ∈ (e '' ball 0 2)ᶜ, twistInsert f F e c ε x = f x := fun x hx =>
    twistInsert_of_notMem hF.2.2.1 he fun h =>
      hx (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hcover : ∀ s : Set A, s = (s ∩ e '' closedBall 0 2) ∪ (s ∩ (e '' ball 0 2)ᶜ) := fun s => by
    rw [← inter_union_distrib_left, inter_eq_left.2]
    exact fun x _ => (em (x ∈ e '' ball 0 2)).imp (fun h => image_mono ball_subset_closedBall h) id
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hfc, fun C hC => ?_, fun y => ?_⟩
  · rw [hcover C, image_union, image_congr fun x (hx : x ∈ C ∩ (e '' ball 0 2)ᶜ) => heq x hx.2]
    exact ((hK.inter_left hC).image hfc).isClosed.union (hfp.isClosedMap _ (hC.inter hS))
  · rw [hcover (_ ⁻¹' _)]
    refine (hK.inter_left (isClosed_singleton.preimage hfc)).union ?_
    have : twistInsert f F e c ε ⁻¹' {y} ∩ (e '' ball 0 2)ᶜ = f ⁻¹' {y} ∩ (e '' ball 0 2)ᶜ := by
      ext x
      exact and_congr_left fun hx => by rw [mem_preimage, mem_preimage, heq x hx]
    rw [this]
    exact (hfp.isCompact_preimage isCompact_singleton).inter_right hS

include hr hf hF he hε hfree in
/-- **The twisted map is a generic immersion.** -/
theorem isGenericImmersion [T2Space M] : IsGenericImmersion I (twistInsert f F e c ε) := by
  have hF0 := hF.2.2.1
  have hmem : ∀ x ∈ e '' ball 0 2, ∃ z ∈ closedBall (0 : ℝ × ℝ) 4, e z = x :=
    fun x ⟨z, hz, hzx⟩ =>
      ⟨z, ball_subset_closedBall (ball_subset_ball (by norm_num) hz), hzx⟩
  have hint : ∀ x ∈ e '' ball 0 2, ¬ I.IsBoundaryPoint x := by
    rintro _ ⟨z, hz, rfl⟩
    exact he.interior _ (e.map_source (he.ball_subset (by norm_num) hz))
  have hsm : ContMDiff I (𝓡∂ 4) ∞ (twistInsert f F e c ε) := fun x => by
    rcases eventuallyEq (c := c) (ε := ε) hF0 he x with ⟨h, h'⟩ | ⟨-, h'⟩
    · obtain ⟨z, hz, rfl⟩ := hmem x h
      exact (mfderiv_model hF he hr.1.ne' hε hz).1.congr_of_eventuallyEq h'
    · exact (hf.contMDiff x).congr_of_eventuallyEq h'
  have hbd : ∀ x, x ∈ e '' ball 0 2 → ¬ (𝓡∂ 4).IsBoundaryPoint (twistInsert f F e c ε x) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [twistInsert_param hF0 (he.ball_subset (by norm_num) hz), frameCoord, hF.2.2.2]
    exact he.interior _ (e.map_source (he.closedBall_subset
      (twistMap_mem hε (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))).1))
  refine ⟨isProperMap hF he hf.isProperMap hsm.continuous, hsm, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x y hx h => ?_, fun x y hne h => ?_, fun x y w h1 h2 => ?_⟩
  · rcases eventuallyEq (c := c) (ε := ε) hF0 he x with ⟨h, h'⟩ | ⟨-, h'⟩
    · obtain ⟨z, hz, rfl⟩ := hmem x h
      obtain ⟨-, Q, d, -, hQ, hd, hcomp⟩ := mfderiv_model (c := c) hF he hr.1.ne' hε hz
      rw [h'.mfderiv_eq, hcomp]
      exact hQ.injective.comp ((injective_fderiv_twistMap (by intro h; simp [h] at hε) z).comp
        hd.injective)
    · rw [h'.mfderiv_eq]
      exact hf.injective_mfderiv x
  · rcases eventuallyEq (c := c) (ε := ε) hF0 he x with ⟨h, -⟩ | ⟨-, h'⟩
    · exact iff_of_false (hbd x h) (hint x h)
    · rw [h'.self_of_nhds]
      exact hf.isBoundaryPoint_iff x
  · rcases eventuallyEq (c := c) (ε := ε) hF0 he x with ⟨h, -⟩ | ⟨-, h'⟩
    · exact absurd hx (hint x h)
    · rw [h'.mfderiv_eq]
      exact hf.transverse_boundary x hx
  · by_contra hne
    rcases (hr.eq_iff hF he hε hfree).1 ⟨hne, h⟩ with ⟨-, h'⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hne (hf.boundary_injective x y hx h')
    all_goals
      refine hint _ ⟨_, ?_, rfl⟩ hx
      rw [mem_ball_zero_iff, Prod.norm_def]
      simp [abs_of_pos halfPoint_pos]
      nlinarith [halfPoint_sq_lt_one, halfPoint_pos]
  · have hh : (halfPoint, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) 2 := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      simp [abs_of_pos halfPoint_pos]
      nlinarith [halfPoint_sq_lt_one, halfPoint_pos]
    have hh' : (-halfPoint, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) 2 := by simpa [Prod.norm_def] using hh
    have hnew : ∀ p q : ℝ × ℝ, p ∈ ball (0 : ℝ × ℝ) 2 → q ∈ ball (0 : ℝ × ℝ) 2 →
        twistMap ε p = twistMap ε q →
        Surjective ((fderiv ℝ (twistMap ε) p).coprod (fderiv ℝ (twistMap ε) q)) →
        Surjective (Manifold.sumDeriv I I (𝓡∂ 4) (twistInsert f F e c ε)
          (twistInsert f F e c ε) (e p) (e q)) := by
      intro p q hp hq hpq hs
      have key : ∀ z, z ∈ ball (0 : ℝ × ℝ) 2 →
          ∃ (Q : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin 4))
            (d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)),
            Q = mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡∂ 4) (frameCoord F e c) (twistMap ε z) ∧
            Bijective Q ∧ Bijective d ∧
            mfderiv I (𝓡∂ 4) (twistInsert f F e c ε) (e z) =
              Q.comp ((fderiv ℝ (twistMap ε) z).comp d) := by
        intro z hz
        rcases eventuallyEq (c := c) (ε := ε) hF0 he (e z) with ⟨-, h'⟩ | ⟨h, -⟩
        · rw [h'.mfderiv_eq]
          exact (mfderiv_model hF he hr.1.ne' hε
            (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))).2
        · exact absurd ⟨z, hz, rfl⟩ h
      obtain ⟨Q, d, hQe, hQ, hd, h1⟩ := key p hp
      obtain ⟨Q', d', hQ'e, -, hd', h2⟩ := key q hq
      have hQQ : Q' = Q := by rw [hQe, hQ'e, hpq]
      rw [hQQ] at h2
      intro v
      obtain ⟨⟨a, b⟩, hab⟩ := hs ((bijective_iff_has_inverse.1 hQ).choose v)
      obtain ⟨u, rfl⟩ := hd.surjective a
      obtain ⟨u', rfl⟩ := hd'.surjective b
      refine ⟨(u, u'), ?_⟩
      rw [Manifold.sumDeriv_apply, h1, h2]
      refine ((map_add Q _ _).symm.trans (congrArg Q hab)).trans ?_
      exact (bijective_iff_has_inverse.1 hQ).choose_spec.2 v
    have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
    rcases (hr.eq_iff hF he hε hfree).1 ⟨hne, h⟩ with ⟨-, h'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hfix : ∀ u v, u ≠ v → f u = f v → twistInsert f F e c ε =ᶠ[𝓝 u] f := by
        intro u v huv he'
        rcases eventuallyEq (c := c) (ε := ε) hF0 he u with ⟨⟨z, hz, hzu⟩, -⟩ | ⟨-, h''⟩
        · subst hzu
          exact absurd (hfree z (ball_subset_closedBall (ball_subset_ball (by norm_num) hz)) v
            he'.symm).symm huv
        · exact h''
      have e1 := (hfix x y hne h').mfderiv_eq (I := I) (I' := 𝓡∂ 4)
      have e2 := (hfix y x hne.symm h'.symm).mfderiv_eq (I := I) (I' := 𝓡∂ 4)
      intro v
      obtain ⟨w, hw⟩ := hf.transverse_of_eq x y hne h' v
      refine ⟨w, ?_⟩
      rw [Manifold.sumDeriv_apply, e1, e2]
      rwa [Manifold.sumDeriv_apply] at hw
    · exact hnew _ _ hh hh' ((twistMap_eq_iff hε0).2 (Or.inl ⟨rfl, rfl⟩)).2
        (bijective_fderiv_twistMap_halfPoint hε0).surjective
    · refine hnew _ _ hh' hh ((twistMap_eq_iff hε0).2 (Or.inl ⟨rfl, rfl⟩)).2.symm fun v => ?_
      obtain ⟨⟨a, b⟩, hab⟩ := (bijective_fderiv_twistMap_halfPoint hε0).surjective v
      exact ⟨(b, a), by simpa [add_comm] using hab⟩
  · by_contra! h
    obtain ⟨hxy, hxw, hyw⟩ := h
    rcases (hr.eq_iff hF he hε hfree).1 ⟨hxy, h1⟩ with ⟨-, a⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases (hr.eq_iff hF he hε hfree).1 ⟨hxw, h2⟩ with ⟨-, a'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
    case inl.inl => rcases hf.no_triple x y w a a' with h | h | h <;> contradiction
    all_goals first
      | exact hyw (b.trans b'.symm)
      | exact hxy (a'.trans b.symm)
      | exact hxw (a.trans b'.symm)
      | (subst a'
         refine hxy (hfree _ ?_ y (Eq.symm (by assumption))).symm
         rw [mem_closedBall_zero_iff, Prod.norm_def]
         simp [abs_of_pos halfPoint_pos]
         nlinarith [halfPoint_sq_lt_one, halfPoint_pos])
      | (subst a
         refine hxw (hfree _ ?_ w (Eq.symm (by assumption))).symm
         rw [mem_closedBall_zero_iff, Prod.norm_def]
         simp [abs_of_pos halfPoint_pos]
         nlinarith [halfPoint_sq_lt_one, halfPoint_pos])

end IsTwistRoom

end TopologicalFour
