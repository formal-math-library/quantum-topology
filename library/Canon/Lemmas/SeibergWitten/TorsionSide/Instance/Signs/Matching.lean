/-
The fields of closings matched along the ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Parity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Fields

/-!
# Closings of matched pieces

A matching of the ends carries outward fields to outward fields.  When two closings of matched
pieces are identified by a diffeomorphism which carries each core to the corresponding core, as
oriented, the fields of the closings are joined by a segment of fields without zeros.  So their
parities agree as soon as parities are natural and constant along segments.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.OutwardField.map`: the field carried along a matching.

## Main results

* `SeibergWitten.TorsionSide.EndMatching.closedParity_capField_eq`: the parities agree.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

namespace TorusManifold

variable {E M : TorusManifold}

/-- A field pushed along a diffeomorphism, at an image point. -/
theorem pushField_apply (F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (u : E.Field) (x : E.carrier) :
    pushField F u (F x) = mfderiv (𝓡 3) (𝓡 3) F x (u x) := by
  show mfderiv (𝓡 3) (𝓡 3) F (F.symm (F x)) (u (F.symm (F x))) = _
  exact congrArg (fun z => (mfderiv (𝓡 3) (𝓡 3) F z (u z) : EuclideanSpace ℝ (Fin 3)))
    (F.symm_apply_apply x)

/-- A smooth field pushed along a diffeomorphism is smooth. -/
theorem contMDiff_pushField (F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) {u : E.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) E.carrier)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, pushField F u y⟩ : TangentBundle (𝓡 3) M.carrier) := by
  refine ((F.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    (hu.comp F.symm.contMDiff)).congr fun y => ?_
  exact Bundle.TotalSpace.ext (F.apply_symm_apply y).symm (HEq.refl _)

/-- A field without zeros pushed along a diffeomorphism has none. -/
theorem pushField_ne_zero (F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) {u : E.Field}
    (hu : ∀ x, u x ≠ 0) (y : M.carrier) : pushField F u y ≠ 0 := fun h =>
  hu _ (((F.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
    (h.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) F (F.symm y))).symm))

/-- The derivative along the line of an end. -/
private theorem mfderiv_line (f : C(Torus × ℝ, M.carrier)) (hf : IsLocalDiffeomorph endModel
    (𝓡 3) ∞ f) (p : Torus × ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 3) (fun s => f (p.1, s)) p.2 (1 : ℝ) =
      mfderiv endModel (𝓡 3) f p (endDirection p) := by
  have hl : HasMFDerivAt 𝓘(ℝ) endModel (fun s => (p.1, s)) p.2
      ((0 : TangentSpace 𝓘(ℝ) p.2 →L[ℝ] TangentSpace ((𝓡 1).prod (𝓡 1)) p.1).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
  exact DFunLike.congr_fun (((hf p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.2 hl).mfderiv
    (1 : ℝ)

/-- **An outward field carried along a matching of the ends.** -/
def OutwardField.map (Q : E.OutwardField) (F : EndMatching E M) : M.OutwardField where
  toFun := pushField F.diffeo Q.toFun
  contMDiff := contMDiff_pushField F.diffeo Q.contMDiff
  ne_zero := pushField_ne_zero F.diffeo Q.ne_zero
  bound := max Q.bound 1
  apply_torusEnd i p hp := by
    set x := E.torusEnd (F.ends i) (F.torusMap i p.1, p.2)
    have hp1 : (1 : ℝ) ≤ p.2 := le_trans (le_max_right _ _) hp
    have hx : F.diffeo x = M.torusEnd i p := F.diffeo_torusEnd i p.1 p.2 (le_trans zero_le_one hp1)
    rw [← hx, pushField_apply,
      show Q.toFun x = _ from
        Q.apply_torusEnd (F.ends i) (F.torusMap i p.1, p.2) (le_trans (le_max_left _ _) hp),
      ← mfderiv_line _ (E.isLocalDiffeomorph_torusEnd _), hx,
      ← mfderiv_line _ (M.isLocalDiffeomorph_torusEnd i)]
    have hd : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun s => E.torusEnd (F.ends i) (F.torusMap i p.1, s)) p.2
        (mfderiv 𝓘(ℝ) (𝓡 3) (fun s => E.torusEnd (F.ends i) (F.torusMap i p.1, s)) p.2) :=
      (((E.isLocalDiffeomorph_torusEnd _).mdifferentiable (by simp) _).comp p.2
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).hasMFDerivAt
    have hev : (fun s => F.diffeo (E.torusEnd (F.ends i) (F.torusMap i p.1, s))) =ᶠ[𝓝 p.2]
        fun s => M.torusEnd i (p.1, s) := by
      filter_upwards [eventually_gt_nhds (lt_of_lt_of_le zero_lt_one hp1)] with s hs
      exact F.diffeo_torusEnd i p.1 s hs.le
    exact (DFunLike.congr_fun
      ((((F.diffeo.mdifferentiable (by simp)) x).hasMFDerivAt.comp p.2 hd).mfderiv.symm.trans
        hev.mfderiv_eq) (1 : ℝ))

end TorusManifold

namespace EndMatching

open TorusManifold

variable {E M : TorusManifold} (F : EndMatching E M) {κ : E.Closing} {κ' : M.Closing}
  {Φ : κ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ κ'.space.carrier}
  (hincl : ∀ x, Φ (κ.incl x) = κ'.incl (F.diffeo x))
include hincl

/-- Far out the solid tori correspond, with the distance to the cores. -/
private theorem exists_tube_right (i : Fin M.numEnds) (q' : Circle × ℂ) (h0 : q'.2 ≠ 0)
    (h1 : ‖q'.2‖ < 1) :
    ∃ q, ‖q.2‖ = ‖q'.2‖ ∧ Φ (κ.tubes.tube (F.ends i) q) = κ'.tubes.tube i q' := by
  obtain ⟨⟨b, t⟩, rfl⟩ := range_coreCoordinates.ge h0
  obtain ⟨a, rfl⟩ := (κ'.coord i).surjective b
  rw [norm_snd_coreCoordinates, Real.exp_lt_one_iff, neg_lt_zero] at h1
  refine ⟨coreCoordinates (κ.coord (F.ends i) (F.torusMap i a), t),
    by rw [norm_snd_coreCoordinates, norm_snd_coreCoordinates], ?_⟩
  exact ((congrArg Φ (κ.incl_torusEnd (F.ends i) (F.torusMap i a, t)).symm).trans (hincl _)).trans
    ((congrArg κ'.incl (F.diffeo_torusEnd i a t h1.le)).trans (κ'.incl_torusEnd i (a, t)))

/-- Far out the solid tori correspond, with the distance to the cores. -/
private theorem exists_tube_left (i : Fin M.numEnds) (q : Circle × ℂ) (h0 : q.2 ≠ 0)
    (h1 : ‖q.2‖ < 1) :
    ∃ q', ‖q'.2‖ = ‖q.2‖ ∧ Φ (κ.tubes.tube (F.ends i) q) = κ'.tubes.tube i q' := by
  obtain ⟨⟨b, t⟩, rfl⟩ := range_coreCoordinates.ge h0
  obtain ⟨c, rfl⟩ := (κ.coord (F.ends i)).surjective b
  obtain ⟨a, rfl⟩ := (F.torusMap i).surjective c
  rw [norm_snd_coreCoordinates, Real.exp_lt_one_iff, neg_lt_zero] at h1
  refine ⟨coreCoordinates (κ'.coord i a, t),
    by rw [norm_snd_coreCoordinates, norm_snd_coreCoordinates], ?_⟩
  exact ((congrArg Φ (κ.incl_torusEnd (F.ends i) (F.torusMap i a, t)).symm).trans (hincl _)).trans
    ((congrArg κ'.incl (F.diffeo_torusEnd i a t h1.le)).trans (κ'.incl_torusEnd i (a, t)))

/-- The outward fields correspond on the closings. -/
private theorem mfderiv_pushFieldZero (Q : E.OutwardField) (x : κ.space.carrier) :
    mfderiv (𝓡 3) (𝓡 3) Φ x (pushFieldZero κ.incl Q.toFun x) =
      pushFieldZero κ'.incl (Q.map F).toFun (Φ x) := by
  by_cases hx : x ∈ range κ.incl
  · obtain ⟨e, rfl⟩ := hx
    rw [pushFieldZero_apply κ.isOpenEmbedding_incl.injective, hincl e,
      pushFieldZero_apply κ'.isOpenEmbedding_incl.injective,
      show (Q.map F).toFun (F.diffeo e) = mfderiv (𝓡 3) (𝓡 3) F.diffeo e (Q.toFun e) from
        pushField_apply F.diffeo Q.toFun e]
    have hl := ((Φ.mdifferentiable (by simp)) (κ.incl e)).hasMFDerivAt.comp e
      ((κ.isLocalDiffeomorph_incl e).mdifferentiableAt (by simp)).hasMFDerivAt
    have hr := ((κ'.isLocalDiffeomorph_incl (F.diffeo e)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp e ((F.diffeo.mdifferentiable (by simp)) e).hasMFDerivAt
    rw [show Φ ∘ κ.incl = κ'.incl ∘ F.diffeo from funext hincl] at hl
    exact DFunLike.congr_fun (hasMFDerivAt_unique hl hr) (Q.toFun e)
  · have hΦx : Φ x ∉ range κ'.incl := by
      rintro ⟨e', he'⟩
      obtain ⟨e, rfl⟩ := F.diffeo.surjective e'
      exact hx ⟨e, Φ.injective ((hincl e).trans he')⟩
    rw [pushFieldZero_of_notMem_range _ hx, pushFieldZero_of_notMem_range _ hΦx]
    exact map_zero _

variable (hcore : ∀ i a, Φ (κ.tubes.tube (F.ends i) (a, 0)) = κ'.tubes.tube i (a, 0))
include hcore

omit hincl in
/-- On a core the two fields along it correspond. -/
private theorem mfderiv_core (i : Fin M.numEnds) (a : Circle) :
    mfderiv (𝓡 3) (𝓡 3) Φ (κ.tubes.tube (F.ends i) (a, 0))
        (mfderiv tubeModel (𝓡 3) (κ.tubes.tube (F.ends i)) (a, 0) (circleDirection a, (0 : ℂ))) =
      mfderiv tubeModel (𝓡 3) (κ'.tubes.tube i) (a, 0) (circleDirection a, (0 : ℂ)) := by
  have hγ : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun t : ℝ => a * Circle.exp t) (0 : ℝ)
      (mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => a * Circle.exp t) (0 : ℝ)) :=
    ((contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hc : HasMFDerivAt 𝓘(ℝ) tubeModel (fun t : ℝ => (a * Circle.exp t, (0 : ℂ))) (0 : ℝ)
      ((mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => a * Circle.exp t) (0 : ℝ)).prod 0) :=
    hγ.prodMk (hasMFDerivAt_const (0 : ℂ) (0 : ℝ))
  have h0 : a * Circle.exp 0 = a := by simp
  have hT := ((κ.tubes.isLocalDiffeomorph_tube (F.ends i) _).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hc
  have hl := ((Φ.mdifferentiable (by simp)) _).hasMFDerivAt.comp (0 : ℝ) hT
  have hr := ((κ'.tubes.isLocalDiffeomorph_tube i _).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hc
  have hfun : (Φ ∘ κ.tubes.tube (F.ends i) ∘ fun t : ℝ => (a * Circle.exp t, (0 : ℂ))) =
      κ'.tubes.tube i ∘ fun t : ℝ => (a * Circle.exp t, (0 : ℂ)) :=
    funext fun t => hcore i _
  rw [hfun] at hl
  let v : EuclideanSpace ℝ (Fin 1) × ℂ := (circleDirection a, 0)
  have key : ∀ b : Circle, b = a * Circle.exp 0 →
      mfderiv (𝓡 3) (𝓡 3) Φ (κ.tubes.tube (F.ends i) (b, 0))
          (mfderiv tubeModel (𝓡 3) (κ.tubes.tube (F.ends i)) (b, 0) v) =
        mfderiv tubeModel (𝓡 3) (κ'.tubes.tube i) (b, 0) v := by
    rintro b rfl
    exact DFunLike.congr_fun (hasMFDerivAt_unique hl hr) (1 : ℝ)
  exact key a h0.symm

omit hincl hcore in
/-- A linear map without kernel detects combinations. -/
private theorem eq_zero_of_combination {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (f : V →L[ℝ] W)
    (hf : Injective f) {u v w : V} {b c : ℝ} (h : f u + (b • f v + c • f w) = 0) :
    u + (b • v + c • w) = 0 :=
  hf (by rw [map_add, map_add, map_smul, map_smul, h, map_zero])

omit hincl hcore in
/-- A functional on a combination. -/
private theorem apply_combination {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (ℓ : V →L[ℝ] ℝ) (u v w : V) (b c : ℝ) :
    ℓ (u + (b • v + c • w)) = ℓ u + (b * ℓ v + c * ℓ w) := by
  simp [map_add, smul_eq_mul]

/-- The segment between the fields of the two closings has no zeros. -/
private theorem segment_ne_zero (Q : E.OutwardField) {s : ℝ} (x : κ.space.carrier) :
    (1 - s) • mfderiv (𝓡 3) (𝓡 3) Φ x (κ.capField Q x) +
      s • κ'.capField (Q.map F) (Φ x) ≠ 0 := by
  set D := mfderiv (𝓡 3) (𝓡 3) Φ x
  set C := ∑ j, pushFieldZero (I := 𝓡 3) (κ.tubes.tube j) (coreField (Closing.capBump Q)) x with hC
  set C' := ∑ j, pushFieldZero (I := 𝓡 3) (κ'.tubes.tube j)
    (coreField (Closing.capBump (Q.map F))) (Φ x) with hC'
  set P := pushFieldZero (I := 𝓡 3) κ.incl Q.toFun x with hP
  have hsplit : (1 - s) • D (κ.capField Q x) + s • κ'.capField (Q.map F) (Φ x) =
      D P + ((1 - s) • D C + s • C') := by
    rw [show κ.capField Q x = P + C from rfl,
      show κ'.capField (Q.map F) (Φ x) = pushFieldZero κ'.incl (Q.map F).toFun (Φ x) + C' from rfl,
      ← F.mfderiv_pushFieldZero hincl Q x, map_add]
    module
  rw [hsplit]
  have hDinj : Injective D :=
    ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hbound : Real.exp (-(Q.map F).bound) ≤ Real.exp (-Q.bound) :=
    Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))
  have hone : Real.exp (-(Q.map F).bound) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  by_cases hx : ∃ j q, ‖q.2‖ < Real.exp (-Q.bound) ∧ κ.tubes.tube j q = x
  · obtain ⟨j, q, hq, rfl⟩ := hx
    obtain ⟨i, rfl⟩ := F.ends.surjective j
    rw [hP, κ.pushFieldZero_tube Q _ hq, hC, κ.sum_coreField_eq_single Q]
    have hTinj : Injective (mfderiv tubeModel (𝓡 3) (κ.tubes.tube (F.ends i)) q) :=
      ((κ.tubes.isLocalDiffeomorph_tube _ q).mfderivToContinuousLinearEquiv (by simp)).injective
    by_cases hw : q.2 = 0
    · obtain ⟨a, w⟩ := q
      obtain rfl : w = 0 := hw
      rw [hC', hcore i a, κ'.sum_coreField_eq_single]
      have hχ : ∀ {N : TorusManifold} (R : N.OutwardField), Closing.capBump R (0 : ℂ) = 1 :=
        fun R => (Closing.capBump R).one_of_mem_closedBall
          (Metric.mem_closedBall_self (Closing.capBump R).rIn_pos.le)
      have hv : ∀ {N : TorusManifold} (R : N.OutwardField),
          coreField (Closing.capBump R) (a, (0 : ℂ)) = (circleDirection a, (0 : ℂ)) :=
        fun R => by
          show Closing.capBump R (0 : ℂ) •
            ((circleDirection a, 0) : EuclideanSpace ℝ (Fin 1) × ℂ) = _
          rw [hχ]
          exact one_smul ℝ _
      rw [hv, hv]
      erw [← F.mfderiv_core hcore i a]
      intro h
      let v : EuclideanSpace ℝ (Fin 1) × ℂ := (circleDirection a, 0)
      have h1 := eq_zero_of_combination
        (D.comp (mfderiv tubeModel (𝓡 3) (κ.tubes.tube (F.ends i)) (a, 0)))
        (hDinj.comp hTinj) (v := v) (w := v) h
      have h2 : (0 : EuclideanSpace ℝ (Fin 1)) + ((1 - s) • v.1 + s • v.1) = 0 :=
        congrArg Prod.fst h1
      rw [zero_add, ← add_smul, sub_add_cancel, one_smul] at h2
      exact circleDirection_ne_zero a h2
    · have hd2 : HasMFDerivAt tubeModel 𝓘(ℝ) (fun z : Circle × ℂ => ‖z.2‖ ^ 2) q
          ((2 • innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)) :=
        (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_id q.2).norm_sq).comp q
          (hasMFDerivAt_snd q)
      rcases eq_or_ne C' 0 with hC0 | hC0
      · intro h
        rw [hC0, smul_zero] at h
        have h1 := congrArg Prod.snd (eq_zero_of_combination
          (D.comp (mfderiv tubeModel (𝓡 3) (κ.tubes.tube (F.ends i)) q))
          (hDinj.comp hTinj) (c := 0) ((congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl
            (zero_smul ℝ _))).trans h) (w := 0))
        refine hw ?_
        have h2 : -q.2 + ((1 - s) • (Closing.capBump Q q.2 • (0 : ℂ)) + (0 : ℝ) • (0 : ℂ)) = 0 :=
          h1
        simpa using h2
      obtain ⟨i', hi'⟩ : ∃ i', pushFieldZero (I := 𝓡 3) (κ'.tubes.tube i')
          (coreField (Closing.capBump (Q.map F))) (Φ (κ.tubes.tube (F.ends i) q)) ≠ 0 :=
        not_forall.1 fun h => hC0 (Finset.sum_eq_zero fun k _ => h k)
      obtain ⟨q', hq'⟩ : Φ (κ.tubes.tube (F.ends i) q) ∈ range (κ'.tubes.tube i') :=
        not_not.1 fun h => hi' (pushFieldZero_of_notMem_range _ h)
      have hq'1 : ‖q'.2‖ < 1 := by
        refine lt_of_not_ge fun h1 => hi' ?_
        rw [← hq', pushFieldZero_apply (κ'.tubes.isOpenEmbedding_tube i').injective]
        have : (Closing.capBump (Q.map F)).rOut ≤ dist q'.2 0 := by
          simp only [dist_zero_right, Closing.capBump]
          linarith [Real.exp_pos (-(Q.map F).bound)]
        simp [coreField, (Closing.capBump (Q.map F)).zero_of_le_dist this]
        exact map_zero _
      have hw' : q'.2 ≠ 0 := fun h0 => hw <| by
        obtain ⟨a, w⟩ := q'
        obtain rfl : w = 0 := h0
        rw [← hcore i' a] at hq'
        have := Φ.injective hq'
        obtain rfl : i = i' := F.ends.injective (not_not.1 fun hne => disjoint_left.1
          (κ.tubes.disjoint_tube hne) ⟨q, this.symm⟩ (mem_range_self (a, (0 : ℂ))))
        exact (congrArg Prod.snd ((κ.tubes.isOpenEmbedding_tube _).injective this)).symm
      obtain ⟨q₁, hn, hΦq⟩ := F.exists_tube_right hincl i' q' hw' hq'1
      have hxq := Φ.injective (hΦq.trans hq')
      obtain rfl : i = i' := F.ends.injective (not_not.1 fun hne => disjoint_left.1
        (κ.tubes.disjoint_tube hne) ⟨q, hxq.symm⟩ (mem_range_self q₁))
      obtain rfl := (κ.tubes.isOpenEmbedding_tube _).injective hxq
      -- the map of the solid tori near the point, and the square of the distance to the core
      have hT' := (κ'.tubes.isLocalDiffeomorph_tube i q')
      let G : Circle × ℂ → Circle × ℂ :=
        hT'.localInverse ∘ Φ ∘ κ.tubes.tube (F.ends i)
      have hev : ∀ᶠ z in 𝓝 q₁, κ'.tubes.tube i (G z) = Φ (κ.tubes.tube (F.ends i) z) := by
        have hm :=
          (Φ.continuous.comp (κ.tubes.tube (F.ends i)).continuous).continuousAt.preimage_mem_nhds
          (hT'.localInverse.open_source.mem_nhds (show (Φ ∘ κ.tubes.tube (F.ends i)) q₁ ∈ _ by
            rw [comp_apply, hΦq]
            exact hT'.localInverse_mem_source))
        filter_upwards [hm] with z hz
        exact hT'.localInverse_right_inv hz
      have hG0 : G q₁ = q' :=
        (κ'.tubes.isOpenEmbedding_tube i).injective (hev.self_of_nhds.trans hΦq)
      have hGd : MDifferentiableAt tubeModel tubeModel G q₁ := by
        refine (((hT'.localInverse_contMDiffAt).mdifferentiableAt (by simp) : _)).comp_of_eq q₁
          (((Φ.mdifferentiable (by simp)) _).comp q₁
            ((κ.tubes.isLocalDiffeomorph_tube _ q₁).mdifferentiableAt (by simp))) ?_
        exact hΦq
      have hnorm : (fun z : Circle × ℂ => ‖(G z).2‖ ^ 2) =ᶠ[𝓝 q₁] fun z => ‖z.2‖ ^ 2 := by
        have ho : ∀ᶠ z : Circle × ℂ in 𝓝 q₁, z.2 ≠ 0 ∧ ‖z.2‖ < 1 :=
          ((continuous_snd.continuousAt.eventually_ne hw).and
            (continuous_snd.norm.continuousAt.eventually_lt_const (show ‖q₁.2‖ < 1 by rwa [hn])))
        filter_upwards [ho, hev] with z hz hzG
        obtain ⟨z', hz', he⟩ := F.exists_tube_left hincl i z hz.1 hz.2
        rw [(κ'.tubes.isOpenEmbedding_tube i).injective (hzG.trans he), hz']
      have hd2' : HasMFDerivAt tubeModel 𝓘(ℝ) (fun z : Circle × ℂ => ‖z.2‖ ^ 2) (G q₁)
          ((2 • innerSL ℝ (G q₁).2).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)) :=
        (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_id (G q₁).2).norm_sq).comp (G q₁)
          (hasMFDerivAt_snd (G q₁))
      have hdd := hasMFDerivAt_unique ((hd2'.comp q₁ hGd.hasMFDerivAt).congr_of_eventuallyEq
        hnorm.symm) hd2
      have hch : HasMFDerivAt tubeModel (𝓡 3) (Φ ∘ κ.tubes.tube (F.ends i)) q₁
          ((mfderiv tubeModel (𝓡 3) (κ'.tubes.tube i) (G q₁)).comp
            (mfderiv tubeModel tubeModel G q₁)) :=
        (((κ'.tubes.isLocalDiffeomorph_tube i _).mdifferentiableAt (by simp)).hasMFDerivAt.comp q₁
          hGd.hasMFDerivAt).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm)
      have hchain : ∀ v, (D (mfderiv tubeModel (𝓡 3) (κ.tubes.tube (F.ends i)) q₁ v) :
          EuclideanSpace ℝ (Fin 3)) =
          mfderiv tubeModel (𝓡 3) (κ'.tubes.tube i) (G q₁) (mfderiv tubeModel tubeModel G q₁ v) :=
        fun v => DFunLike.congr_fun (hasMFDerivAt_unique
          (((Φ.mdifferentiable (by simp)) _).hasMFDerivAt.comp q₁
            ((κ.tubes.isLocalDiffeomorph_tube _ q₁).mdifferentiableAt (by simp)).hasMFDerivAt)
          hch) v
      rw [hC', ← hq', κ'.sum_coreField_eq_single, ← hG0]
      intro h
      have h1 := eq_zero_of_combination (mfderiv tubeModel (𝓡 3) (κ'.tubes.tube i) (G q₁))
        ((κ'.tubes.isLocalDiffeomorph_tube i (G q₁)).mfderivToContinuousLinearEquiv
          (by simp)).injective
          ((congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => x + y) (hchain _).symm
            (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => x + y)
              (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (1 - s) • x) (hchain _).symm)
              rfl)).trans h)
      have h2 := (apply_combination ((2 • innerSL ℝ (G q₁).2).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)) _ _ _ _ _).symm.trans
          ((congrArg _ h1).trans (map_zero _))
      have h3 : ∀ v, ((2 • innerSL ℝ (G q₁).2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ))
            (mfderiv tubeModel tubeModel G q₁ v) =
          ((2 • innerSL ℝ q₁.2).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)) v := fun v =>
        DFunLike.congr_fun hdd v
      rw [h3] at h2
      erw [h3] at h2
      simp [coreField, inner_neg_right] at h2
      exact hw h2
  · have hxr : x ∈ range κ.incl := by
      rw [κ.range_incl]
      intro hc
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hc
      exact hx ⟨j, q, by simp [show q.2 = 0 from hq, Real.exp_pos], rfl⟩
    have hC0 : C = 0 := Finset.sum_eq_zero fun j _ => by
      by_cases hj : x ∈ range (κ.tubes.tube j)
      · obtain ⟨q, rfl⟩ := hj
        rw [pushFieldZero_apply (κ.tubes.isOpenEmbedding_tube j).injective]
        have hq : (Closing.capBump Q).rOut ≤ dist q.2 0 := by
          have : Real.exp (-Q.bound) ≤ ‖q.2‖ := le_of_not_gt fun h => hx ⟨j, q, h, rfl⟩
          simp only [dist_zero_right, Closing.capBump]
          linarith [Real.exp_pos (-Q.bound)]
        simp [coreField, (Closing.capBump Q).zero_of_le_dist hq]
        exact map_zero _
      · exact pushFieldZero_of_notMem_range _ hj
    have hC'0 : C' = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : Φ x ∈ range (κ'.tubes.tube i)
      · obtain ⟨q', hq'⟩ := hi
        rw [← hq', pushFieldZero_apply (κ'.tubes.isOpenEmbedding_tube i).injective]
        have hlarge : Real.exp (-(Q.map F).bound) ≤ ‖q'.2‖ := by
          refine le_of_not_gt fun h => ?_
          by_cases h0 : q'.2 = 0
          · obtain ⟨a, w⟩ := q'
            obtain rfl : w = 0 := h0
            rw [← hcore i a] at hq'
            exact hx ⟨_, _, by simp [Real.exp_pos], Φ.injective hq'⟩
          · obtain ⟨q, hn, hΦq⟩ := F.exists_tube_right hincl i q' h0 (h.trans hone)
            exact hx ⟨_, q, hn ▸ h.trans_le hbound, Φ.injective (hΦq.trans hq')⟩
        have hq'' : (Closing.capBump (Q.map F)).rOut ≤ dist q'.2 0 := by
          simp only [dist_zero_right, Closing.capBump]
          linarith [Real.exp_pos (-(Q.map F).bound)]
        simp [coreField, (Closing.capBump (Q.map F)).zero_of_le_dist hq'']
        exact map_zero _
      · exact pushFieldZero_of_notMem_range _ hi
    rw [hC0, hC'0, map_zero, smul_zero, smul_zero, add_zero, add_zero]
    obtain ⟨e, rfl⟩ := hxr
    rw [hP, pushFieldZero_apply κ.isOpenEmbedding_incl.injective]
    exact fun h => Q.ne_zero e
      (((κ.isLocalDiffeomorph_incl e).mfderivToContinuousLinearEquiv (by simp)).injective
        ((hDinj (h.trans (map_zero D).symm)).trans (map_zero _).symm))

/-- **Matched closings have one parity.**  When parities are natural along orientation preserving
diffeomorphisms and constant along segments of fields without zeros, the parity of the field of a
closing is that of the matched closing, at the field carried along. -/
theorem closedParity_capField_eq
    (hnat : ∀ {Y Y' : TorusManifold} (Ψ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier),
      Y.orientation.Preserves Y'.orientation Ψ → ∀ X : Y.Field,
        Y'.closedParity (pushField Ψ X) = Y.closedParity X)
    (hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X')
    (hΦ : κ.space.orientation.Preserves κ'.space.orientation Φ) (Q : E.OutwardField) :
    κ'.space.closedParity (κ'.capField (Q.map F)) = κ.space.closedParity (κ.capField Q) := by
  rw [← hnat Φ hΦ (κ.capField Q)]
  refine (hseg _ _ (contMDiff_pushField Φ (κ.contMDiff_capField Q))
    (κ'.contMDiff_capField _) fun s y => ?_).symm
  obtain ⟨x, rfl⟩ := Φ.surjective y
  erw [pushField_apply]
  exact F.segment_ne_zero hincl hcore Q x

end EndMatching

end SeibergWitten.TorsionSide

end
