/-
The solid torus of a filling covered like the model solid torus.
-/
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold.WindingHomGenerator
import Canon.Lemmas.SeibergWitten.SolidTorus.End.RadialCover
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The cover of the piece of a solid torus

Let `A` be linear coordinates of the end of the solid torus of a filling which keep the
coordinate across, in which the second coordinate does not turn about the core, and whose
periods along it are dense.  Let `a` be the turn about the core in a unit of the first.  With `2 π |β| = κ` for the coefficient
`β` of the second coordinate in the angle of the disc there is a cover of the piece by
three-space of core length `κ / |a|` which carries the flat coordinates of the model, scaled by
`κ` and moved to the height `log 2`, to `A`.

## Main definitions

* `SeibergWitten.TorsionSide.IsCapCoordinates`: the coordinates.
* `SeibergWitten.TorsionSide.capScale`, `SeibergWitten.TorsionSide.capTwist`,
  `SeibergWitten.TorsionSide.capLength`: the scale, the twist and the core length.
* `SeibergWitten.TorsionSide.TorusFilling.capCover`: the cover.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.isSolidTorusCover_capCover`: it is a cover.
* `SeibergWitten.TorsionSide.TorusFilling.capCover_endMap`: it carries the coordinates to `A`.
* `SeibergWitten.TorsionSide.IsCapCoordinates.irrational_capTwist`: the twist is irrational.
* `SeibergWitten.TorsionSide.TorusFilling.exists_capCircleMap`: the map to the circle.
-/

open scoped Manifold ContDiff Topology
open Set Function Module AlgebraicTopology SingularHomology CircleLattice Manifold.FrameHodge
  SeibergWitten.SolidTorus

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

variable (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))

/-- Coordinates of the end of a solid torus, whose meridian is the second circle. -/
structure IsCapCoordinates : Prop where
  /-- They keep the coordinate across. -/
  apply_two : ∀ y, A y 2 = y 2
  /-- The second coordinate does not turn about the core. -/
  apply_single_one : A (Pi.single 1 1) 0 = 0
  /-- The periods along the second coordinate are dense. -/
  dense_periods : Dense (range fun k : ℤ × ℤ => A.symm ![(k.1 : ℝ), k.2, 0] 1)

/-- The scale: the turn of the disc in a unit of the second coordinate. -/
def capScale : ℝ := 2 * Real.pi * |A (Pi.single 1 1) 1|

/-- The twist of the model. -/
def capTwist : ℝ := A (Pi.single 0 1) 1 / A (Pi.single 1 1) 1

/-- The length of the core of the model. -/
def capLength : ℝ := capScale A / |A (Pi.single 0 1) 0|

/-- The exponent of the stretch of the disc. -/
def capExponent : ℂ :=
  ⟨(capScale A)⁻¹ - 1, -(2 * Real.pi * A (Pi.single 2 1) 1 / capScale A)⟩

/-- The drift along the core in a unit of the coordinate across. -/
def capDrift : ℝ := A (Pi.single 2 1) 0 / A (Pi.single 0 1) 0

/-- The plane with its orientation that of the second circle. -/
def capTurn : ℂ ≃L[ℝ] ℂ :=
  if 0 < A (Pi.single 1 1) 1 then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

/-- A coordinate in terms of the three units. -/
theorem coord_apply_eq (y : Fin 3 → ℝ) (i : Fin 3) :
    A y i = A (Pi.single 0 1) i * y 0 + A (Pi.single 1 1) i * y 1 + A (Pi.single 2 1) i * y 2 := by
  have h : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
    funext j
    fin_cases j <;> simp
  conv_lhs => rw [h]
  simp [mul_comm]

namespace IsCapCoordinates

variable {A} (hA : IsCapCoordinates A)
include hA

/-- The turn about the core. -/
theorem apply_zero (y : Fin 3 → ℝ) :
    A y 0 = A (Pi.single 0 1) 0 * y 0 + A (Pi.single 2 1) 0 * y 2 := by
  rw [coord_apply_eq A y 0, hA.apply_single_one, zero_mul, add_zero]

theorem coreTurn_ne_zero : A (Pi.single 0 1) 0 ≠ 0 := fun h => by
  have h1 := hA.apply_zero (A.symm (Pi.single 0 1))
  have h2 := hA.apply_two (A.symm (Pi.single 0 1))
  rw [A.apply_symm_apply] at h1 h2
  simp [h, ← h2] at h1

theorem meridianTurn_ne_zero : A (Pi.single 1 1) 1 ≠ 0 := fun h => by
  have h1 : A (Pi.single 1 1) = 0 := by
    funext i
    fin_cases i
    · simpa using hA.apply_single_one
    · simpa using h
    · simpa using hA.apply_two (Pi.single 1 1)
  simpa using congrFun (A.map_eq_zero_iff.1 h1) 1

theorem capScale_pos : 0 < capScale A :=
  mul_pos Real.two_pi_pos (abs_pos.2 hA.meridianTurn_ne_zero)

theorem neg_one_lt_re_capExponent : -1 < (capExponent A).re := by
  simp [capExponent, hA.capScale_pos]

/-- **The twist is irrational.** -/
theorem irrational_capTwist : Irrational (capTwist A * capLength A / (2 * Real.pi)) := by
  set a := A (Pi.single 0 1) 0
  set α := A (Pi.single 0 1) 1
  set β := A (Pi.single 1 1) 1
  have ha := hA.coreTurn_ne_zero
  have hβ := hA.meridianTurn_ne_zero
  have hsub : range (fun k : ℤ × ℤ => A.symm ![(k.1 : ℝ), k.2, 0] 1) ⊆
      AddSubgroup.closure ({-(α / (a * β)), β⁻¹} : Set ℝ) := by
    rintro _ ⟨k, rfl⟩
    set y := A.symm ![(k.1 : ℝ), k.2, 0]
    have h2 : y 2 = 0 := by rw [← hA.apply_two y, A.apply_symm_apply]; rfl
    have h0 : (k.1 : ℝ) = a * y 0 := by
      have := hA.apply_zero y
      rw [h2, A.apply_symm_apply] at this
      simpa [a] using this
    have h1 : (k.2 : ℝ) = α * y 0 + β * y 1 := by
      have := coord_apply_eq A y 1
      rw [h2, A.apply_symm_apply] at this
      simpa [α, β] using this
    refine AddSubgroup.mem_closure_pair.2 ⟨k.1, k.2, ?_⟩
    show k.1 • -(α / (a * β)) + k.2 • β⁻¹ = y 1
    simp only [zsmul_eq_mul, h0, h1]
    field_simp [show a ≠ 0 from ha, show β ≠ 0 from hβ]
    ring
  have hirr := dense_addSubgroupClosure_pair_iff.1 (hA.dense_periods.mono hsub)
  have key : capTwist A * capLength A / (2 * Real.pi) = α / a ∨
      capTwist A * capLength A / (2 * Real.pi) = -(α / a) := by
    rcases lt_or_gt_of_ne hβ with hb | hb <;> rcases lt_or_gt_of_ne ha with h | h <;>
      simp only [capTwist, capLength, capScale, α, a, abs_of_neg, abs_of_pos, hb, h]
    all_goals first
      | left; field_simp; done
      | right; field_simp
  have hr : -(α / (a * β)) / β⁻¹ = -(α / a) := by field_simp [show β ≠ 0 from hβ]
  rw [hr] at hirr
  rcases key with h | h <;> rw [h]
  · exact irrational_neg_iff.1 hirr
  · exact hirr

end IsCapCoordinates

namespace TorusFilling

variable {E N : TorusManifold} (f : TorusFilling E N)

theorem isLocalDiffeomorph_solidPieceMap :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f.solidPieceMap :=
  f.tubes.isLocalDiffeomorph_solidLift 0

theorem bijective_solidPieceMap : Bijective f.solidPieceMap :=
  ⟨(f.tubes.isOpenEmbedding_solidLift 0).injective, f.tubes.surjective_solidLift 0⟩

theorem preconnectedSpace_solidPiece : PreconnectedSpace f.solidPiece.carrier :=
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  f.bijective_solidPieceMap.2.denseRange.preconnectedSpace f.solidPieceMap.continuous

/-- **The cover of the piece.** -/
def capCover (w : Fin 3 → ℝ) : f.solidPiece.carrier :=
  f.solidPieceMap (radialCover (2 * Real.pi * A (Pi.single 0 1) 0 / capScale A) (capExponent A)
    (capTurn A) (coreShear (fun S => capDrift A * radialLog S) w))

variable {A}

/-- **It is a cover.** -/
theorem isSolidTorusCover_capCover (hA : IsCapCoordinates A) :
    IsSolidTorusCover (𝓡 3) (capLength A) (f.capCover A) := by
  have hκ := hA.capScale_pos
  have h := (isSolidTorusCover_radialCover (c := 2 * Real.pi * A (Pi.single 0 1) 0 / capScale A)
    (div_ne_zero (mul_ne_zero Real.two_pi_pos.ne' hA.coreTurn_ne_zero) hκ.ne')
    hA.neg_one_lt_re_capExponent (capTurn A)).comp f.isLocalDiffeomorph_solidPieceMap
      f.bijective_solidPieceMap |>.comp_coreShear (g := fun S => capDrift A * radialLog S)
        (contDiff_const.mul contDiff_radialLog)
  rwa [show 2 * Real.pi / |2 * Real.pi * A (Pi.single 0 1) 0 / capScale A| = capLength A by
    rw [capLength, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hκ]
    field_simp] at h

/-- **It carries the coordinates of the model to `A`.** -/
theorem capCover_endMap (hA : IsCapCoordinates A) (i : Fin f.solidPiece.numEnds)
    {y : Fin 3 → ℝ} (hy : 0 ≤ y 2) :
    f.capCover A (endMap (capTwist A) (capScale A • y + Pi.single 2 (Real.log 2))) =
      f.solidPiece.endMap i A y := by
  set β := A (Pi.single 1 1) 1
  have hκ := hA.capScale_pos
  have hβ := hA.meridianTurn_ne_zero
  have hτ : ∀ ρ θ : ℝ, capTurn A (ρ * Complex.exp (θ * Complex.I)) =
      ρ * Complex.exp (((if 0 < β then 1 else -1) * θ : ℝ) * Complex.I) := fun ρ θ => by
    unfold capTurn
    split_ifs
    · simp
    · simp [← Complex.exp_conj]
  show f.solidPieceMap _ = f.solidPieceMap (awayCoordinates (torusCover (A y)))
  set u := capScale A • y + Pi.single 2 (Real.log 2) with hu
  have hu2 : Real.log 2 ≤ u 2 := by simp [hu]; positivity
  set v : Fin 3 → ℝ := ![u 0 + capDrift A * (u 2 - Real.log 2),
    u 1 - capTwist A * (capDrift A * (u 2 - Real.log 2)), u 2] with hv
  have hsh : coreShear (fun S => capDrift A * radialLog S) (endMap (capTwist A) u) =
      endMap (capTwist A) v := by
    have hθ : endAngle (capTwist A) v = endAngle (capTwist A) u := by
      simp [endAngle, hv]
      ring
    rw [coreShear, coreDistSq_endMap, radialLog_exp hu2]
    funext j
    fin_cases j <;> simp [endMap, hθ]
    all_goals simp [hv]
  have hv2 : v 2 = capScale A * y 2 + Real.log 2 := by simp [hv, hu]
  rw [hsh]
  refine congrArg _ ((radialCover_endMap hτ ?_).trans ?_)
  · rw [hv2]; nlinarith
  refine Prod.ext ?_ ?_
  · show Circle.exp _ = Circle.exp (2 * Real.pi * A y 0)
    rw [hA.apply_zero y]
    congr 1
    simp [hv, hu, capDrift]
    field_simp [hA.coreTurn_ne_zero]
  · show Complex.exp _ = Real.exp (- -(A y 2)) •
      (((Circle.exp (2 * Real.pi * A y 1))⁻¹ : Circle) : ℂ)
    rw [hA.apply_two, neg_neg, ← Circle.exp_neg, Circle.coe_exp, Complex.real_smul,
      Complex.ofReal_exp, ← Complex.exp_add, coord_apply_eq A y 1]
    have hs : (if 0 < β then (1 : ℝ) else -1) * capScale A = 2 * Real.pi * β := by
      split_ifs with h
      · rw [capScale, abs_of_pos h, one_mul]
      · rw [capScale, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hβ)]; ring
    generalize (if 0 < β then (1 : ℝ) else -1) = ε at hs ⊢
    congr 1
    apply Complex.ext
    · simp [capExponent, hv, hu]
      field_simp
    · simp [capExponent, endAngle, capTwist, hv, hu]
      field_simp
      linear_combination (-(β * y 1) - A (Pi.single 0 1) 1 * y 0) * hs

/-- **The map to the circle**: it turns with the first coordinate of the cover, and its class
is the coordinate of the core. -/
theorem exists_capCircleMap (hA : IsCapCoordinates A) (b : Basis (Fin 1) ℤ f.solidPiece.H)
    (hb : b 0 = f.solidPieceCore) :
    ∃ F : f.solidPiece.carrier → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F ∧
      IsWindingHom F ((b.coord 0).toAddMonoidHom.comp f.solidPiece.classMap) ∧
      ∀ w, F (f.capCover A w) = turn (A (Pi.single 0 1) 0 / capScale A * w 0) := by
  have hΦ := f.isSolidTorusCover_capCover hA
  set a := A (Pi.single 0 1) 0
  set k := a / capScale A with hk
  have hper : Periodic (fun w : Fin 3 → ℝ => turn (k * w 0)) (Pi.single 0 (capLength A)) :=
    fun w => turn_eq_turn_iff.2 (by
      have hκ := hA.capScale_pos
      rcases lt_or_gt_of_ne hA.coreTurn_ne_zero with h | h
      · exact ⟨-1, by simp [hk, capLength, a, abs_of_neg h]; field_simp [h.ne]; ring⟩
      · exact ⟨1, by simp [hk, capLength, a, abs_of_pos h]; field_simp [h.ne']; ring⟩)
  have hFs := hΦ.contMDiff_coverMap hper
    (contDiff_turn.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0)))
  have hperD : Periodic (fun w : Fin 3 → ℝ => k * capDrift A * radialLog (coreDistSq w))
      (Pi.single 0 (capLength A)) := fun w => by simp [coreDistSq]
  have hD := (hΦ.contMDiff_coverMap hperD
    (contDiff_const.mul (contDiff_radialLog.comp contDiff_coreDistSq))).continuous
  obtain ⟨α, hα⟩ := exists_addEquiv_isWindingHom_circle
  let e : (Circle × ℂ) ≃ₜ f.solidPiece.carrier :=
    (f.tubes.isOpenEmbedding_solidLift 0).isEmbedding.toHomeomorphOfSurjective
      (f.tubes.surjective_solidLift 0)
  let g : C(f.solidPiece.carrier, Circle × ℂ) := ⟨e.symm, e.symm.continuous⟩
  have hge : ∀ z, g (f.solidPieceMap z) = z := e.symm_apply_apply
  refine ⟨_, hFs, ?_, hΦ.coverMap_apply hper⟩
  have hw := hα.comp_continuousMap (ContinuousMap.fst.comp g)
  have hclass : ((b.coord 0).toAddMonoidHom.comp f.solidPiece.classMap) =
      α.toAddMonoidHom.comp (integralH1.map (ContinuousMap.fst.comp g)).toAddMonoidHom := by
    refine AddMonoidHom.ext fun c => ?_
    show b.coord 0 (f.solidPiece.classMap c) = α (integralH1.map (ContinuousMap.fst.comp g) c)
    obtain ⟨m, hm⟩ := integralH1.exists_zsmul_circleGenerator
      (integralH1.map (ContinuousMap.fst.comp g) c)
    have hid : f.solidPieceMap.comp g = ContinuousMap.id f.solidPiece.carrier :=
      ContinuousMap.ext e.apply_symm_apply
    have hc : f.solidPiece.classMap c = m • f.solidPieceCore := by
      conv_lhs => rw [show c = integralH1.map (f.solidPieceMap.comp g) c by
        rw [hid, integralH1.map_id]
        rfl]
      rw [integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl f.solidPieceMap).comp
        (homotopic_zeroSection g)), ← ContinuousMap.comp_assoc,
        integralH1.map_comp_apply, hm, map_zsmul, map_zsmul]
      rfl
    have hgen : α integralH1.circleGenerator = 1 := hα.apply_circleGenerator
    rw [hc, map_zsmul, ← hb, hm, map_zsmul, hgen]
    simp
  have hmul := isWindingHom_mul hw (isWindingHom_turn hD.neg)
  rw [add_zero] at hmul
  rw [hclass]
  refine (congrArg (IsWindingHom · _) (funext fun x => ?_)).mp hmul
  obtain ⟨w, rfl⟩ := hΦ.surjective x
  rw [hΦ.coverMap_apply hper, Pi.neg_apply, hΦ.coverMap_apply hperD]
  show ((g (f.solidPieceMap _)).1 : ℂ) * turn _ = turn (k * w 0)
  rw [hge]
  show ((Circle.exp _ : Circle) : ℂ) * turn _ = turn (k * w 0)
  rw [Circle.coe_exp, turn, turn, ← Complex.exp_add]
  congr 1
  simp [coreShear, k]
  ring

end TorusFilling

end SeibergWitten.TorsionSide

end
