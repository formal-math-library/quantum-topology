/-
Loops of injective endomorphisms of `ℂ × ℂ` and turns of the two factors.
-/
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.SaddleFlow
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Turns of the two factors of `ℂ × ℂ`

Two maps of the circle to itself turn the two factors of `ℂ × ℂ`, which gives a loop of injective
endomorphisms.  If the first factor turns an odd number of times and the second one does not turn,
then the loop is not null-homotopic, but with one turn of the second factor it is.

## Main definitions

* `Published5.Cerf.PlaneTurn.injEndo`: the injective endomorphisms.
* `Published5.Cerf.PlaneTurn.loop`: the loop given by two maps of the circle.

## Main results

* `Published5.Cerf.PlaneTurn.not_nullhomotopic_loop_one`: the second factor does not turn.
* `Published5.Cerf.PlaneTurn.nullhomotopic_loop_id`: the second factor turns once.
-/

open Function Manifold.ClosedBall
open Manifold.SaddleFlow (coord)
open scoped unitInterval

noncomputable section

namespace Published5.Cerf.PlaneTurn

/-- The injective endomorphisms of `ℂ × ℂ`. -/
def injEndo : Submonoid (ℂ × ℂ →L[ℝ] ℂ × ℂ) where
  carrier := {A | Injective A}
  one_mem' := injective_id
  mul_mem' hA hB := hA.comp hB

/-! ### Homotopies of loops -/

/-- Loops that are joined by segments of injective endomorphisms are homotopic. -/
theorem homotopic_of_injective {A B : C(Circle, injEndo)} (h : ∀ (s : I) (z : Circle),
    Injective ((1 - (s : ℝ)) • (A z : ℂ × ℂ →L[ℝ] ℂ × ℂ) + (s : ℝ) • (B z : ℂ × ℂ →L[ℝ] ℂ × ℂ))) :
    A.Homotopic B :=
  ⟨{toFun := fun p => ⟨_, h p.1 p.2⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun z => Subtype.ext (ContinuousLinearMap.ext fun p => by simp)
    map_one_left := fun z => Subtype.ext (ContinuousLinearMap.ext fun p => by simp) }⟩

/-- Products of homotopic loops are homotopic. -/
theorem homotopic_mul {A A' B B' : C(Circle, injEndo)} (hA : A.Homotopic A')
    (hB : B.Homotopic B') : (A * B).Homotopic (A' * B') := by
  obtain ⟨H⟩ := hA
  obtain ⟨K⟩ := hB
  exact ⟨{
    toFun := fun p => H p * K p
    continuous_toFun := H.continuous.mul K.continuous
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp }⟩

/-- The product of null-homotopic loops is null-homotopic. -/
theorem nullhomotopic_mul {A B : C(Circle, injEndo)} (hA : A.Nullhomotopic)
    (hB : B.Nullhomotopic) : (A * B).Nullhomotopic :=
  let ⟨a, ha⟩ := hA
  let ⟨b, hb⟩ := hB
  ⟨a * b, homotopic_mul ha hb⟩

/-- Loops that are homotopic to null-homotopic ones are null-homotopic. -/
theorem nullhomotopic_of_homotopic {A B : C(Circle, injEndo)} (h : A.Homotopic B)
    (hB : B.Nullhomotopic) : A.Nullhomotopic :=
  let ⟨b, hb⟩ := hB
  ⟨b, h.trans hb⟩

/-- Constant loops are null-homotopic. -/
theorem nullhomotopic_const (A : injEndo) : (ContinuousMap.const Circle A).Nullhomotopic :=
  ⟨A, .refl _⟩

/-! ### Turns -/

/-- The turn of the two factors of `ℂ × ℂ` by two points of the circle. -/
def turnEndo : C(Circle × Circle, injEndo) where
  toFun p := ⟨(ContinuousLinearMap.mul ℝ ℂ p.1).prodMap (ContinuousLinearMap.mul ℝ ℂ p.2),
    fun a b h => Prod.ext (mul_left_cancel₀ p.1.coe_ne_zero (congrArg Prod.fst h))
      (mul_left_cancel₀ p.2.coe_ne_zero (congrArg Prod.snd h))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mapL ℝ ?_ ?_) _ <;>
      exact (ContinuousLinearMap.mul ℝ ℂ).continuous.comp (by fun_prop)

/-- The loop of turns given by two maps of the circle. -/
def loop (u v : C(Circle, Circle)) : C(Circle, injEndo) := turnEndo.comp (u.prodMk v)

/-- A turn in coordinates. -/
theorem loop_apply (u v : C(Circle, Circle)) (z : Circle) (p : ℂ × ℂ) :
    (loop u v z : ℂ × ℂ →L[ℝ] ℂ × ℂ) p = (u z * p.1, v z * p.2) := rfl

/-- Turns multiply. -/
theorem loop_mul (u v u' v' : C(Circle, Circle)) :
    loop (u * u') (v * v') = loop u v * loop u' v' :=
  ContinuousMap.ext fun _ => Subtype.ext (ContinuousLinearMap.ext fun _ =>
    Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))

/-- Homotopic maps of the circle give homotopic turns of the first factor. -/
theorem loop_homotopic {u u' : C(Circle, Circle)} (h : u.Homotopic u') (v : C(Circle, Circle)) :
    (loop u v).Homotopic (loop u' v) :=
  (ContinuousMap.Homotopic.refl turnEndo).comp (h.prodMk (.refl v))

/-- The only solution of two linear equations with a positive determinant. -/
theorem eq_zero_of_mul_eq {s : I} {u a b : ℂ} (hu : ‖u‖ = 1) (h1 : (1 - (s : ℝ)) * (u * a) = s * b)
    (h2 : (1 - (s : ℝ)) * ((starRingEnd ℂ) u * b) = -(s * a)) : a = 0 := by
  have h3 : (((1 - s) ^ 2 + s ^ 2 : ℝ) : ℂ) * a = 0 := by
    have h4 : (starRingEnd ℂ) u * u = 1 := by simp [Complex.conj_mul', hu]
    push_cast
    linear_combination (1 - (s : ℂ)) * (starRingEnd ℂ) u * h1 + s * h2 - (1 - (s : ℂ)) ^ 2 * a * h4
  refine (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 ?_)
  nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]

/-- Turning both factors in the same way is null-homotopic. -/
theorem nullhomotopic_loop_self (u : C(Circle, Circle)) : (loop u u).Nullhomotopic := by
  let J : ℂ × ℂ →L[ℝ] ℂ × ℂ := (-(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.snd ℝ ℂ ℂ)).prod
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.fst ℝ ℂ ℂ))
  have hJ : Injective J := fun p q h => Prod.ext (Complex.conjCLE.injective (congrArg Prod.snd h))
    (Complex.conjCLE.injective (neg_injective (congrArg Prod.fst h)))
  refine ⟨⟨J, hJ⟩, homotopic_of_injective fun s z =>
    (injective_iff_map_eq_zero (F := ℂ × ℂ →L[ℝ] ℂ × ℂ) _).2 fun p hp => ?_⟩
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hp
  simp [J, loop_apply] at h1 h2
  have h3 := congrArg (starRingEnd ℂ) h1
  have h4 := congrArg (starRingEnd ℂ) h2
  simp at h3 h4
  refine Prod.ext (eq_zero_of_mul_eq (u z).norm_coe (s := s) (b := (starRingEnd ℂ) p.2) ?_ ?_)
    (eq_zero_of_mul_eq (u z).norm_coe (s := s) (b := -(starRingEnd ℂ) p.1) ?_ ?_)
  · linear_combination h1
  · linear_combination h4
  · linear_combination h2
  · linear_combination -h3

/-- The complex conjugation of the first factor. -/
def conjFst : injEndo :=
  ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (.id ℝ ℂ), Complex.conjCLE.injective.prodMap injective_id⟩

/-- Turning the two factors in opposite ways is null-homotopic. -/
theorem nullhomotopic_loop_inv (u : C(Circle, Circle)) : (loop u⁻¹ u).Nullhomotopic := by
  convert nullhomotopic_mul (nullhomotopic_mul (nullhomotopic_const conjFst)
    (nullhomotopic_loop_self u)) (nullhomotopic_const conjFst) using 1
  refine ContinuousMap.ext fun z => Subtype.ext (ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl)
  show ((u z)⁻¹ : Circle) * p.1 = (starRingEnd ℂ) (u z * (starRingEnd ℂ) p.1)
  rw [map_mul, Complex.conj_conj, Circle.coe_inv_eq_conj]

/-- Turning the first factor twice is null-homotopic. -/
theorem nullhomotopic_loop_sq (u : C(Circle, Circle)) : (loop (u * u) 1).Nullhomotopic := by
  have h := nullhomotopic_mul (nullhomotopic_loop_self u) (nullhomotopic_loop_inv u⁻¹)
  rwa [← loop_mul, inv_inv, mul_inv_cancel] at h

/-- A map of the circle of odd degree is a square times the identity, up to homotopy. -/
theorem exists_homotopic_mul_self_mul_id {u : C(Circle, Circle)} (hu : Odd (Circle.degree u)) :
    ∃ v : C(Circle, Circle), u.Homotopic (v * v * .id Circle) := by
  obtain ⟨j, hj⟩ := hu
  refine ⟨⟨fun z => z ^ j, continuous_zpow j⟩, Circle.homotopic_of_degree_eq ?_⟩
  rw [hj, ← Circle.degree_zpow (2 * j + 1)]
  refine congrArg Circle.degree (ContinuousMap.ext fun z => ?_)
  simp [zpow_add, two_mul]

/-- If the first factor turns an odd number of times and the second factor once, then the loop is
null-homotopic. -/
theorem nullhomotopic_loop_id {u : C(Circle, Circle)} (hu : Odd (Circle.degree u)) :
    (loop u (.id Circle)).Nullhomotopic := by
  obtain ⟨v, hv⟩ := exists_homotopic_mul_self_mul_id hu
  have h := nullhomotopic_mul (nullhomotopic_loop_sq v) (nullhomotopic_loop_self (.id Circle))
  rw [← loop_mul, one_mul] at h
  exact nullhomotopic_of_homotopic (loop_homotopic hv _) h

/-! ### The loop that is not null-homotopic -/

/-- The images of the standard basis under an endomorphism of `ℂ × ℂ`, as vectors of `ℝ⁴`. -/
def frame (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  coord (A (coord.symm (EuclideanSpace.basisFun (Fin 4) ℝ k)))

/-- The determinant of the images of the standard basis. -/
theorem det_frame (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (frame A) = A.det := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp (coord.toLinearEquiv ∘ₗ
    A.toLinearMap ∘ₗ coord.symm.toLinearEquiv) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [Module.Basis.det_self, mul_one] at h
  refine Eq.trans ?_ (h.trans (LinearMap.det_conj _ coord.toLinearEquiv))
  refine congrArg _ (funext fun k => ?_)
  simp [frame]

/-- The images of the standard basis depend continuously on the endomorphism. -/
theorem continuous_frame : Continuous frame :=
  continuous_pi fun _ => coord.continuous.comp (continuous_eval_const _)

/-- Turning the first factor once is not null-homotopic. -/
theorem not_nullhomotopic_loop_id_one : ¬ (loop (.id Circle) 1).Nullhomotopic := by
  rintro ⟨A, ⟨H⟩⟩
  have hH : Continuous fun p => ((H p : injEndo) : ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
    continuous_subtype_val.comp H.continuous
  have h0 (z : Circle) : frame (H (0, z) : injEndo) =
      PositiveFrames.rotate (EuclideanSpace.basisFun (Fin 4) ℝ) 0 1 z := by
    rw [H.apply_zero]
    ext k j
    fin_cases k <;> fin_cases j <;> simp [frame, loop_apply, PositiveFrames.rotate, coord]
  have h1 : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (EuclideanSpace.basisFun (Fin 4) ℝ) = 1 := by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.det_self]
  have hpos (p : I × Circle) : 0 < ((H p : injEndo) : ℂ × ℂ →L[ℝ] ℂ × ℂ).det := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    by_contra hp
    have h2 : (H (0, 1) : ℂ × ℂ →L[ℝ] ℂ × ℂ).det = 1 := by
      rw [← det_frame, h0, PositiveFrames.rotate_one, h1]
    obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge
      (ContinuousLinearMap.continuous_det.comp hH) ⟨p, not_lt.1 hp⟩
      ⟨(0, 1), zero_le_one.trans_eq h2.symm⟩
    exact (LinearMap.bot_lt_ker_of_det_eq_zero hq).ne' (LinearMap.ker_eq_bot.2 (H q).2)
  have hF (p : I × Circle) : frame (H p : injEndo) ∈ PositiveFrames 4 :=
    (hpos p).trans_eq (det_frame _).symm
  let w : PositiveFrames 4 := ⟨EuclideanSpace.basisFun (Fin 4) ℝ, zero_lt_one.trans_eq h1.symm⟩
  have hw : (PositiveFrames.rotationLoop w 0 1 (by decide)).Nullhomotopic :=
    ⟨⟨frame A, by simpa using hF (1, 1)⟩, ⟨{
      toFun := fun p => ⟨frame (H p : injEndo), hF p⟩
      continuous_toFun := (continuous_frame.comp hH).subtype_mk _
      map_zero_left := fun z => Subtype.ext (h0 z)
      map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
  obtain ⟨ξ, hξ⟩ := PositiveFrames.exists_monoidHom_four
    (PositiveFrames.rotationLoop w 0 1 (by decide) 1)
  have h2 := FundamentalGroup.representsLoop_circleClass
    (PositiveFrames.rotationLoop w 0 1 (by decide))
  have h3 := hξ _ _ _ _ _ h2
  rw [h2.eq_one_iff_nullhomotopic.2 hw, map_one] at h3
  exact absurd h3 (by decide)

/-- If the first factor turns an odd number of times and the second one does not turn, then the loop
is not null-homotopic. -/
theorem not_nullhomotopic_loop_one {u : C(Circle, Circle)} (hu : Odd (Circle.degree u)) :
    ¬ (loop u 1).Nullhomotopic := fun h => by
  obtain ⟨v, hv⟩ := exists_homotopic_mul_self_mul_id hu
  have h1 := nullhomotopic_mul (nullhomotopic_loop_sq v⁻¹)
    (nullhomotopic_of_homotopic (loop_homotopic hv.symm 1) h)
  rw [← loop_mul, one_mul, ← mul_assoc, ← mul_inv, inv_mul_cancel, one_mul] at h1
  exact not_nullhomotopic_loop_id_one h1

end Published5.Cerf.PlaneTurn
