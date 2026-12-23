/-
Fields without zeros on closings.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Closing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardField
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The field of a closing

An outward field goes to minus the radial field of each solid torus near its core, so it extends
by zero over the cores.  A field along the cores, cut off near them, removes these zeros.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.Closing.capField`: the field.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Closing.contMDiff_capField`: it is smooth.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.capField_ne_zero`: it has no zeros.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- The model of the open solid torus. -/
abbrev tubeModel :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- The unit field which turns the circle. -/
def circleDirection (a : Circle) : TangentSpace (𝓡 1) a :=
  mfderiv 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp t) 0 (1 : ℝ)

theorem contMDiff_circleDirection :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      fun a => (⟨a, circleDirection a⟩ : TangentBundle (𝓡 1) Circle) := by
  let P : Circle × ℝ → Circle := fun p => p.1 * Circle.exp p.2
  have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 1) ∞ P :=
    contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd)
  have hs : ContMDiff (𝓡 1) ((𝓡 1).tangent.prod (𝓘(ℝ)).tangent) ∞
      fun a : Circle => ((⟨a, 0⟩ : TangentBundle (𝓡 1) Circle),
        (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).prodMk contMDiff_const
  refine ((hP.contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp hs)).congr fun a => ?_
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ)) (fun t => (a, t)) (0 : ℝ)
      ((0 : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace (𝓡 1) a).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const a (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have h := ((hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ).mfderiv
  refine TotalSpace.ext (by simp [P, tangentMap]) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ) (𝓡 1) (P ∘ fun t => (a, t)) 0 (1 : ℝ) = _
  rw [h]
  rfl

theorem circleDirection_ne_zero (a : Circle) : circleDirection a ≠ 0 := by
  intro h
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp t) 0 :=
    (contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hc := (((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ.hasMFDerivAt).mfderiv
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => ((a * Circle.exp t : Circle) : ℂ)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((a : ℂ) * Complex.I)) := by
    have h' : HasDerivAt (fun t : ℝ => ((a * Circle.exp t : Circle) : ℂ))
        ((a : ℂ) * Complex.I) 0 := by
      simpa [Circle.coe_exp] using
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul (a : ℂ)
    exact hasMFDerivAt_iff_hasFDerivAt.2 h'.hasFDerivAt
  have h1 := DFunLike.congr_fun (hc.symm.trans hd.mfderiv) (1 : ℝ)
  refine mul_ne_zero a.coe_ne_zero Complex.I_ne_zero ?_
  refine (show (a : ℂ) * Complex.I = (1 : ℝ) • ((a : ℂ) * Complex.I) by simp).trans ?_
  exact h1.symm.trans ((congrArg
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => (x : ℂ)) (a * Circle.exp 0)) h).trans (map_zero _))

/-- The field along the core, cut off by `χ`. -/
def coreField (χ : ℂ → ℝ) (q : Circle × ℂ) : TangentSpace tubeModel q :=
  χ q.2 • ((circleDirection q.1, 0) : EuclideanSpace ℝ (Fin 1) × ℂ)

/-- Minus the radial field of the solid torus, cut off by `χ`. -/
def radialField (χ : ℂ → ℝ) (q : Circle × ℂ) : TangentSpace tubeModel q :=
  ((0, -(χ q.2 • q.2)) : EuclideanSpace ℝ (Fin 1) × ℂ)

theorem contMDiff_coreField {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff tubeModel tubeModel.tangent ∞
      fun q => (⟨q, coreField χ q⟩ : TangentBundle tubeModel (Circle × ℂ)) := by
  exact ContMDiff.smul_section (hχ.contMDiff.comp contMDiff_snd)
    (contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_circleDirection.comp contMDiff_fst).prodMk
        ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_snd)))

theorem contMDiff_radialField {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff tubeModel tubeModel.tangent ∞
      fun q => (⟨q, radialField χ q⟩ : TangentBundle tubeModel (Circle × ℂ)) := by
  have h2 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ)).tangent ∞
      fun w : ℂ => (⟨w, -(χ w • w)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    contMDiff_vectorSpace_iff_contDiff.2 (hχ.smul contDiff_id).neg
  exact contMDiff_equivTangentBundleProd_symm.comp
    (((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).comp contMDiff_fst).prodMk
      (h2.comp contMDiff_snd))

namespace TorusManifold.Closing

variable {E : TorusManifold} (κ : E.Closing) (Q : E.OutwardField)

/-- The cut-off, supported where the outward field is radial. -/
def capBump : ContDiffBump (0 : ℂ) where
  rIn := Real.exp (-Q.bound) / 4
  rOut := Real.exp (-Q.bound) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith [Real.exp_pos (-Q.bound)]

/-- **The field of a closing**: the outward field, completed along the cores. -/
def capField : κ.space.Field := fun x =>
  pushFieldZero κ.incl Q.toFun x +
    ∑ i, pushFieldZero (κ.tubes.tube i) (coreField (capBump Q)) x

/-- Near a core the outward field is minus the radial field. -/
theorem pushFieldZero_tube (i : Fin E.numEnds) {q : Circle × ℂ}
    (hq : ‖q.2‖ < Real.exp (-Q.bound)) :
    pushFieldZero κ.incl Q.toFun (κ.tubes.tube i q) =
      mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q ((0, -q.2) : EuclideanSpace ℝ (Fin 1) × ℂ) := by
  by_cases h0 : q.2 = 0
  · rw [pushFieldZero_of_notMem_range _ (by
      rw [κ.range_incl, notMem_compl_iff]
      exact (κ.tubes.tube_mem_coreSet_iff i q).2 h0)]
    simp only [h0, neg_zero]
    exact (map_zero _).symm
  obtain ⟨⟨b, t⟩, rfl⟩ := range_coreCoordinates.ge h0
  obtain ⟨a, ha⟩ : ∃ a, κ.coord i a = b := (κ.coord i).surjective b
  subst ha
  rw [norm_snd_coreCoordinates, Real.exp_lt_exp, neg_lt_neg_iff] at hq
  rw [← κ.incl_torusEnd i (a, t), pushFieldZero_apply κ.isOpenEmbedding_incl.injective,
    Q.apply_torusEnd i (a, t) hq.le]
  set b := κ.coord i a
  have hline : HasMFDerivAt 𝓘(ℝ) endModel (fun s => (a, s)) t
      ((0 : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace ((𝓡 1).prod (𝓡 1)) a).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const a t).prodMk (hasMFDerivAt_id t)
  have hE := ((κ.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (((E.isLocalDiffeomorph_torusEnd i (a, t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hline)
  have hr : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => Real.exp (-s) • (b.2 : ℂ)) t
      (ContinuousLinearMap.toSpanSingleton ℝ (-(Real.exp (-t) • (b.2 : ℂ)))) := by
    have h' : HasDerivAt (fun s : ℝ => Real.exp (-s) • (b.2 : ℂ))
        (-(Real.exp (-t) • (b.2 : ℂ))) t := by
      simpa using ((hasDerivAt_id t).neg.exp).smul_const (b.2 : ℂ)
    exact hasMFDerivAt_iff_hasFDerivAt.2 h'.hasFDerivAt
  have hT := ((κ.tubes.isLocalDiffeomorph_tube i (coreCoordinates (b, t))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp t ((hasMFDerivAt_const b.1 t).prodMk hr)
  have hfun : κ.incl ∘ E.torusEnd i ∘ (fun s => (a, s)) =
      κ.tubes.tube i ∘ fun s : ℝ => (b.1, Real.exp (-s) • (b.2 : ℂ)) :=
    funext fun s => κ.incl_torusEnd i (a, s)
  rw [hfun] at hE
  have h := DFunLike.congr_fun (hasMFDerivAt_unique hE hT) (1 : ℝ)
  refine Eq.trans h ?_
  exact congrArg (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) _)
    (Prod.ext rfl (one_smul ℝ (-(Real.exp (-t) • (b.2 : ℂ)))))

theorem sum_coreField_eq_single (i : Fin E.numEnds) (q : Circle × ℂ) :
    ∑ j, pushFieldZero (I := 𝓡 3) (κ.tubes.tube j) (coreField (capBump Q)) (κ.tubes.tube i q) =
      mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q (coreField (capBump Q) q) := by
  rw [Finset.sum_eq_single i (fun j _ hj => pushFieldZero_of_notMem_range _ fun h =>
    disjoint_left.1 (κ.tubes.disjoint_tube hj) h (mem_range_self q))
    fun h => absurd (Finset.mem_univ i) h]
  exact pushFieldZero_apply (κ.tubes.isOpenEmbedding_tube i).injective _ q

theorem contMDiff_outward :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
      (⟨x, pushFieldZero κ.incl Q.toFun x⟩ : TangentBundle (𝓡 3) κ.space.carrier) := by
  intro x
  by_cases hx : x ∈ range κ.incl
  · obtain ⟨y, rfl⟩ := hx
    have hd := κ.isLocalDiffeomorph_incl y
    have h : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (tangentMap (𝓡 3) (𝓡 3) κ.incl ∘
          fun p => (⟨p, Q.toFun p⟩ : TangentBundle (𝓡 3) E.carrier)) :=
      (κ.isLocalDiffeomorph_incl.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp Q.contMDiff
    refine (h.contMDiffAt.comp (κ.incl y) hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with z hz
    conv_lhs => rw [← hd.localInverse_right_inv hz]
    show (⟨κ.incl _, pushFieldZero κ.incl Q.toFun (κ.incl _)⟩ :
      TangentBundle (𝓡 3) κ.space.carrier) = _
    rw [pushFieldZero_apply κ.isOpenEmbedding_incl.injective]
    rfl
  rw [κ.range_incl, notMem_compl_iff] at hx
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
  have hV : ∀ p ∉ (univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) (capBump Q).rOut,
      radialField (capBump Q) p = 0 := fun p hp => by
    have hp' : (capBump Q).rOut ≤ dist p.2 0 := le_of_not_ge fun h => hp ⟨trivial, h⟩
    simp [radialField, (capBump Q).zero_of_le_dist hp']
    rfl
  have hW := contMDiff_pushFieldZero (κ.tubes.isLocalDiffeomorph_tube i)
    (κ.tubes.isOpenEmbedding_tube i).injective (contMDiff_radialField (capBump Q).contDiff)
    (isCompact_univ.prod (isCompact_closedBall _ _)) hV
  refine (hW _).congr_of_eventuallyEq ?_
  have hnhds : κ.tubes.tube i '' ((univ : Set Circle) ×ˢ Metric.ball (0 : ℂ) (capBump Q).rIn) ∈
      𝓝 (κ.tubes.tube i q) :=
    ((κ.tubes.isOpenEmbedding_tube i).isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
      ⟨q, ⟨trivial, by simpa [show q.2 = 0 from hq] using (capBump Q).rIn_pos⟩, rfl⟩
  filter_upwards [hnhds]
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
  rw [Metric.mem_ball] at hp
  congr 1
  rw [pushFieldZero_apply (κ.tubes.isOpenEmbedding_tube i).injective,
    κ.pushFieldZero_tube Q i (by
      have := Real.exp_pos (-Q.bound)
      simp only [dist_zero_right, capBump] at hp
      linarith)]
  rw [radialField, (capBump Q).one_of_mem_closedBall (Metric.mem_closedBall.2 hp.le), one_smul]

/-- **The field of a closing is smooth.** -/
theorem contMDiff_capField :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
      (⟨x, κ.capField Q x⟩ : TangentBundle (𝓡 3) κ.space.carrier) :=
  (κ.contMDiff_outward Q).add_section (ContMDiff.sum_section fun i _ =>
    contMDiff_pushFieldZero (κ.tubes.isLocalDiffeomorph_tube i)
      (κ.tubes.isOpenEmbedding_tube i).injective (contMDiff_coreField (capBump Q).contDiff)
      (K := (univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) (capBump Q).rOut)
      (isCompact_univ.prod (isCompact_closedBall _ _)) fun p hp => by
        have hp' : (capBump Q).rOut ≤ dist p.2 0 := le_of_not_ge fun h => hp ⟨trivial, h⟩
        simp [coreField, (capBump Q).zero_of_le_dist hp']
        rfl)

/-- **The field of a closing has no zeros.** -/
theorem capField_ne_zero (x : κ.space.carrier) : κ.capField Q x ≠ 0 := by
  have hsum : ∀ i q, κ.capField Q (κ.tubes.tube i q) = pushFieldZero κ.incl Q.toFun
      (κ.tubes.tube i q) + mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q (coreField (capBump Q) q) :=
    fun i q => congrArg _ (κ.sum_coreField_eq_single Q i q)
  by_cases h : ∃ i q, ‖q.2‖ < Real.exp (-Q.bound) ∧ κ.tubes.tube i q = x
  · obtain ⟨i, q, hq, rfl⟩ := h
    rw [hsum, κ.pushFieldZero_tube Q i hq]
    intro h0
    have hinj : Injective (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q) :=
      ((κ.tubes.isLocalDiffeomorph_tube i q).mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 := hinj ((map_add (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q) _ _).trans
      (h0.trans (map_zero (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q)).symm))
    have hw : -q.2 + capBump Q q.2 • (0 : ℂ) = 0 := congrArg Prod.snd h1
    have ha : (0 : EuclideanSpace ℝ (Fin 1)) +
        capBump Q q.2 • @id (EuclideanSpace ℝ (Fin 1)) (circleDirection q.1) = 0 :=
      congrArg Prod.fst h1
    rw [smul_zero, add_zero, neg_eq_zero] at hw
    rw [zero_add, hw, (capBump Q).one_of_mem_closedBall
      (Metric.mem_closedBall_self (capBump Q).rIn_pos.le), one_smul] at ha
    exact circleDirection_ne_zero q.1 ha
  · have hx : x ∈ range κ.incl := by
      rw [κ.range_incl]
      intro hc
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
      exact h ⟨i, q, by simp [show q.2 = 0 from hq, Real.exp_pos], rfl⟩
    have h0 : ∑ i, pushFieldZero (I := 𝓡 3) (κ.tubes.tube i) (coreField (capBump Q)) x = 0 :=
      Finset.sum_eq_zero fun i _ => by
        by_cases hi : x ∈ range (κ.tubes.tube i)
        · obtain ⟨q, rfl⟩ := hi
          rw [pushFieldZero_apply (κ.tubes.isOpenEmbedding_tube i).injective]
          have hq : (capBump Q).rOut ≤ dist q.2 0 := by
            have : Real.exp (-Q.bound) ≤ ‖q.2‖ := le_of_not_gt fun hq => h ⟨i, q, hq, rfl⟩
            have := Real.exp_pos (-Q.bound)
            simp only [dist_zero_right, capBump]
            linarith
          simp [coreField, (capBump Q).zero_of_le_dist hq]
          exact map_zero _
        · exact pushFieldZero_of_notMem_range _ hi
    obtain ⟨y, rfl⟩ := hx
    rw [capField, h0, add_zero, pushFieldZero_apply κ.isOpenEmbedding_incl.injective]
    exact fun h1 => Q.ne_zero y
      (((κ.isLocalDiffeomorph_incl y).mfderivToContinuousLinearEquiv (by simp)).injective
        (h1.trans (map_zero _).symm))

end TorusManifold.Closing

end SeibergWitten.TorsionSide

end
