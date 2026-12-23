import Canon.Models.Published5.SuturedDecomposition.Discs
import Canon.Sutured.Models.BallTwoHalves
import Canon.Sutured.Models.BallProductDisc
import Canon.Sutured.Models.SurfaceDiscs
import Canon.Sutured.Models.TwoSuturesNotTaut

/-!
# Balls with one suture are taut

The two parts of the unit sphere above and below a parallel are discs, by stereographic projection.
So a ball with one suture is taut, and so are two such balls together.

## Main results

* `Published5.SuturedDecomposition.Test.isTaut_bandBall`
* `Published5.SuturedDecomposition.Test.isTaut_bandPair`
-/

open Function Set Topology Manifold Sutured Sutured.Test
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SuturedDecomposition.Test

/-- The square of the stereographic distance from the north pole. -/
theorem sq_norm_spherePlaneInv {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (h : -1 < v 2) :
    ‖spherePlaneInv v‖ ^ 2 = (1 - v 2) / (1 + v 2) := by
  have hs := sum_sq_of_norm_eq_one hv
  have h0 : (0 : ℝ) < 1 + v 2 := by linarith
  simp only [spherePlaneInv, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  nlinarith

/-- The part of the sphere above a parallel is a disc bounded by the parallel. -/
theorem exists_homeomorph_upper {c : ℝ} (h1 : -1 < c) (h2 : c < 1) :
    ∃ e : {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ c ≤ x.val 2} ≃ₜ Metric.closedBall (0 : ℂ) 1,
      ∀ x, ‖(e x : ℂ)‖ = 1 ↔ x.1.val 2 = c := by
  set r := Real.sqrt ((1 - c) / (1 + c))
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have hr2 : r ^ 2 = (1 - c) / (1 + c) := Real.sq_sqrt (div_pos (by linarith) (by linarith)).le
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → -1 < v 2 →
      (c ≤ v 2 ↔ ‖spherePlaneInv v‖ ≤ r) := fun v hv h => by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, sq_norm_spherePlaneInv hv h, hr2,
      div_le_div_iff₀ (by linarith) (by linarith)]
    constructor <;> intro <;> nlinarith
  have hlow : ∀ z : ℂ, -1 < spherePlaneVec z 2 := fun z => by
    have := one_add_spherePlaneVec_two z
    have : (0 : ℝ) < 2 / (1 + ‖z‖ ^ 2) := by positivity
    linarith
  refine ⟨{
    toFun := fun x => ⟨r⁻¹ • spherePlaneInv x.1.val, ?_⟩
    invFun := fun w => ⟨ClosedBall.mk (spherePlaneVec (r • w.1)) (norm_spherePlaneVec _).le,
      norm_spherePlaneVec _, ?_⟩
    left_inv := fun x => ?_
    right_inv := fun w => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun x => ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr, mul_one]
    exact (key _ x.2.1 (h1.trans_le x.2.2)).1 x.2.2
  · refine (key _ (norm_spherePlaneVec _) (hlow _)).2 ?_
    rw [spherePlaneInv_spherePlaneVec, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.2)
  · refine Subtype.ext (ClosedBall.ext ?_)
    show spherePlaneVec (r • r⁻¹ • spherePlaneInv x.1.val) = x.1.val
    rw [smul_inv_smul₀ hr.ne', spherePlaneVec_spherePlaneInv x.2.1 (h1.trans_le x.2.2)]
  · refine Subtype.ext ?_
    show r⁻¹ • spherePlaneInv (spherePlaneVec (r • w.1)) = w.1
    rw [spherePlaneInv_spherePlaneVec, inv_smul_smul₀ hr.ne']
  · have hv : Continuous fun x : {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ c ≤ x.val 2} => x.1.val :=
      ClosedBall.continuous_val.comp continuous_subtype_val
    have hs : Continuous fun x : {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ c ≤ x.val 2} =>
        spherePlaneInv x.1.val := continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := spherePlaneInv) (contDiffAt_spherePlaneInv
        (by linarith [x.2.2] : (0 : ℝ) < 1 + x.1.val 2).ne').continuousAt hv.continuousAt
    exact (hs.const_smul r⁻¹).subtype_mk _
  · have hc : Continuous fun w : Metric.closedBall (0 : ℂ) 1 => spherePlaneVec (r • w.1) :=
      contDiff_spherePlaneVec.continuous.comp (continuous_subtype_val.const_smul r)
    exact (hc.subtype_mk _).subtype_mk _
  · have hx := h1.trans_le x.2.2
    show ‖r⁻¹ • spherePlaneInv x.1.val‖ = 1 ↔ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_one₀ hr.ne', eq_comm,
      ← pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero, sq_norm_spherePlaneInv x.2.1 hx, hr2,
      div_eq_div_iff (by linarith) (by linarith)]
    constructor <;> intro <;> linarith

/-- The part of the sphere below a parallel is a disc. -/
theorem nonempty_homeomorph_lower {c : ℝ} (h1 : -1 < c) (h2 : c < 1) :
    Nonempty ({x : ClosedBall 3 | ‖x.val‖ = 1 ∧ x.val 2 ≤ c} ≃ₜ
      Metric.closedBall (0 : ℂ) 1) := by
  have h : ∀ x : ClosedBall 3, x ∈ {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ x.val 2 ≤ c} ↔
      turnBall x ∈ {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ -c ≤ x.val 2} := fun x => by simp
  let t : ClosedBall 3 ≃ₜ ClosedBall 3 :=
    { toFun := turnBall
      invFun := turnBall
      left_inv := turnBall_turnBall
      right_inv := turnBall_turnBall
      continuous_toFun := continuous_turnBall
      continuous_invFun := continuous_turnBall }
  exact ⟨(t.subtype h).trans (exists_homeomorph_upper (neg_lt_neg h2) (by linarith)).choose⟩

variable {a e a' e' : ℝ} (h : a < e) (h' : a' < e')

/-- The two sides of the annulus of a ball. -/
def sides : Bool → Set (ClosedBall 3)
  | true => (bandBall h).rPlus
  | false => (bandBall h).rMinus

theorem isClosed_sides (b : Bool) : IsClosed (sides h b) := by
  cases b
  exacts [(bandBall h).isClosed_rMinus, (bandBall h).isClosed_rPlus]

theorem disjoint_sides : Pairwise (Disjoint on sides h) := by
  rintro (_ | _) (_ | _) hij
  exacts [absurd rfl hij, (bandBall h).disjoint_rPlus_rMinus.symm,
    (bandBall h).disjoint_rPlus_rMinus, absurd rfl hij]

theorem nonempty_homeomorph_sides (b : Bool) :
    Nonempty (sides h b ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  cases b
  · exact nonempty_homeomorph_lower (abs_lt.1 (abs_bandHeight_lt_one a)).1
      (abs_lt.1 (abs_bandHeight_lt_one a)).2
  · exact ⟨(exists_homeomorph_upper (abs_lt.1 (abs_bandHeight_lt_one e)).1
      (abs_lt.1 (abs_bandHeight_lt_one e)).2).choose⟩

/-- The ball is irreducible. -/
theorem isIrreducible_ball : Manifold3.IsIrreducible (ClosedBall 3) :=
  isIrreducible_closedBall_and_not_isTaut_twoSutures.1

/-- A ball with one suture is taut. -/
theorem isTaut_bandBall : (bandBall h).IsTaut := by
  refine isTaut_of_discs isIrreducible_ball (D := sides h) ?_ (isClosed_sides h)
    (disjoint_sides h) (nonempty_homeomorph_sides h)
  rw [SuturedManifold.surfaceR, union_eq_iUnion]
  exact iUnion_congr fun b => by cases b <;> rfl

/-- The sides of the annuli of two balls. -/
def pairSides : Bool ⊕ Bool → Set (ClosedBall 3 ⊕ ClosedBall 3) :=
  Sum.elim (fun b => Sum.inl '' sides h b) fun b => Sum.inr '' sides h' b

/-- Two balls with one suture each are taut. -/
theorem isTaut_bandPair : (bandPair h h').IsTaut := by
  refine isTaut_of_discs (isIrreducible_sum isIrreducible_ball isIrreducible_ball)
    (D := pairSides h h') ?_ ?_ ?_ ?_
  · ext (x | x) <;> simp [SuturedManifold.surfaceR, bandPair, pairSides, sides, or_comm]
  · rintro (b | b)
    exacts [IsClosedEmbedding.inl.isClosedMap _ (isClosed_sides h b),
      IsClosedEmbedding.inr.isClosedMap _ (isClosed_sides h' b)]
  · rintro (b | b) (c | c) hbc
    · exact (disjoint_image_iff Sum.inl_injective).2
        (disjoint_sides h fun e => hbc (congrArg _ e))
    · exact disjoint_image_inl_image_inr
    · exact disjoint_image_inl_image_inr.symm
    · exact (disjoint_image_iff Sum.inr_injective).2
        (disjoint_sides h' fun e => hbc (congrArg _ e))
  · rintro (b | b)
    · obtain ⟨f⟩ := nonempty_homeomorph_sides h b
      exact ⟨(IsEmbedding.inl.homeomorphImage _).symm.trans f⟩
    · obtain ⟨f⟩ := nonempty_homeomorph_sides h' b
      exact ⟨(IsEmbedding.inr.homeomorphImage _).symm.trans f⟩

end Published5.SuturedDecomposition.Test
