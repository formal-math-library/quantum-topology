/-
The value of a returning arc next to a stated tangle.
-/
import Canon.Lemmas.Skein.HalfDiscInsertion
import Canon.Lemmas.Skein.ReflectedArc
import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.TurnBackArc

/-!
# The value of a returning arc next to a stated tangle

A finger of a stated tangle pushed through a wall ends, beyond the wall, in the returning arc
`Skein.turnBackArc ε` of the half-plane (`Canon/Lemmas/Skein/Cut/CapPictures.lean`), of sign
`ε = ± 1`.  This file computes the class of a stated tangle of an arbitrary oriented surface to
which such an arc has been added at the boundary, its two ends being consecutive
(`Skein.StatedTangle.IsTurnArcUnion`): it is a scalar multiple of the class of the tangle without
the arc, and the scalar is the value of the arc in the half-plane
(`Skein.StatedSkein.mk_turnArc`), by the insertion of the half-plane through the chart of the
arc, next to the given tangle (`Skein.StatedSkein.mk_union_image_eq_smul`).

In the thickened half-plane a vertical arc which returns to the boundary line, with its higher
end first, is determined up to isotopy by the order of its two end points along the boundary
line.  If they are in positive order, as those of the standard trivial arc, its value is that of
a trivial arc, `Skein.arcCoeff r μ ν`.  If they are in negative order the arc is isotopic to the
mirror image of the standard trivial arc, and its value is that of the reflected trivial arc,
which is `-r⁶` times the value of a trivial arc.  The returning arc of the normal form is in
positive order for `ε = -1` and in negative order for `ε = 1`.

## Main statements

* `Skein.StatedSkein.mk_returnTangle`: the value of the standard trivial arc of the half-plane,
  for all states.
* `Skein.returnValue_inv_eq_mul_arcCoeff`: the value of the reflected trivial arc is `-r⁶` times
  the value of the trivial arc.
* `Skein.StatedSkein.mk_eq_arcCoeff_smul_of_isVerticalArc`,
  `Skein.StatedSkein.mk_eq_neg_mul_arcCoeff_smul_of_isVerticalArc`: the value of a returning
  vertical arc of the half-plane with its ends in positive order, and in negative order.
* `Skein.StatedSkein.mk_turnBackTangle_neg_one`, `Skein.StatedSkein.mk_turnBackTangle_one`: the
  values of the returning arc of the normal form in the half-plane.
* `Skein.StatedSkein.mk_turnArc`: the arc next to a stated tangle of a surface has the value
  that it has in the half-plane.
* `Skein.StatedSkein.mk_turnArc_neg_one`, `Skein.StatedSkein.mk_turnArc_one`: the values of the
  arc next to a stated tangle of a surface.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The value of the reflected trivial arc, `-r⁵` for the states `(+, -)`, `r` for `(-, +)` and
`0` for equal states, is `-r⁶` times the value of the trivial arc. -/
theorem returnValue_inv_eq_mul_arcCoeff {R : Type*} [CommRing R] (r : Rˣ) (μ ν : ℤˣ) :
    IsQuantumTrace.returnValue r⁻¹ μ ν = -(((r ^ 6 : Rˣ) : R)) * arcCoeff r μ ν := by
  have e : ((r ^ 6 : Rˣ) : R) * ((r⁻¹ ^ 5 : Rˣ) : R) = ((r : Rˣ) : R) := by
    rw [← Units.val_mul]
    congr 1
    group
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · rw [IsQuantumTrace.returnValue, arcCoeff, if_pos rfl, if_pos rfl, mul_zero]
  · rw [IsQuantumTrace.returnValue, arcCoeff, if_neg (by decide), if_pos rfl, if_neg (by decide),
      if_pos rfl, inv_inv, neg_mul, ← Units.val_mul]
    congr 2
    group
  · rw [IsQuantumTrace.returnValue, arcCoeff, if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), inv_inv, neg_mul_neg, e]
  · rw [IsQuantumTrace.returnValue, arcCoeff, if_pos rfl, if_pos rfl, mul_zero]

namespace StatedSkein

/-! ### Returning arcs of the half-plane -/

section HalfPlane

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The value of the standard trivial arc of the half-plane, for all states of its ends. -/
theorem mk_returnTangle (μ ν : ℤˣ) :
    mk halfPlaneOrientation R r (returnTangle μ ν) =
      arcCoeff r μ ν • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · rw [mk_returnTangle_eq_zero, arcCoeff, if_pos rfl, zero_smul]
  · rw [mk_returnTangle_pos_neg, arcCoeff, if_neg (by decide), if_pos rfl]
  · rw [mk_returnTangle_neg_pos, arcCoeff, if_neg (by decide), if_neg (by decide), inv_pow,
      neg_smul]
  · rw [mk_returnTangle_eq_zero, arcCoeff, if_pos rfl, zero_smul]

variable {K : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
  {p₁ p₂ : EuclideanHalfSpace 2 × ℝ} {μ ν : ℤˣ}

/-- **The value of a returning arc of the half-plane whose ends are in positive order.**  A
vertical arc of the thickened half-plane from an end with the state `μ` to a lower end with the
state `ν`, the second coordinate of the first end point being smaller than that of the second,
has the value of a trivial arc. -/
theorem mk_eq_arcCoeff_smul_of_isVerticalArc (hK : K.IsVerticalArc p₁ p₂ μ ν)
    (hlt : p₂.2 < p₁.2) (hside : p₁.1.val 1 < p₂.1.val 1) :
    mk halfPlaneOrientation R r K =
      arcCoeff r μ ν • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  have h := StatedTangle.class_eq_of_returnArc_halfPlane μ ν K _ p₁ p₂ _ _ hK
    (isVerticalArc_returnTangle μ ν) hlt (by norm_num)
    (Or.inl ⟨hside, by rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_one]; norm_num⟩)
  rw [← mk_returnTangle]
  unfold mk
  rw [h]

/-- **The value of a returning arc of the half-plane whose ends are in negative order.**  A
vertical arc of the thickened half-plane from an end with the state `μ` to a lower end with the
state `ν`, the second coordinate of the first end point being greater than that of the second,
has `-r⁶` times the value of a trivial arc. -/
theorem mk_eq_neg_mul_arcCoeff_smul_of_isVerticalArc (hK : K.IsVerticalArc p₁ p₂ μ ν)
    (hlt : p₂.2 < p₁.2) (hside : p₂.1.val 1 < p₁.1.val 1) :
    mk halfPlaneOrientation R r K =
      (-(((r ^ 6 : Rˣ) : R)) * arcCoeff r μ ν) •
        mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  have h := StatedTangle.class_eq_of_returnArc_halfPlane μ ν K _ p₁ p₂ _ _ hK
    (isVerticalArc_mirrorTangle μ ν) hlt (by norm_num)
    (Or.inr ⟨hside, by rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_one]; norm_num⟩)
  rw [← returnValue_inv_eq_mul_arcCoeff, ← mk_mirrorTangle]
  unfold mk
  rw [h]

variable (μ ν)

/-- In the half-plane the returning arc of the normal form of sign `-1`, whose ends are in
positive order, has the value of a trivial arc. -/
theorem mk_turnBackTangle_neg_one :
    mk halfPlaneOrientation R r (turnBackTangle (ε := -1) (Or.inr rfl) μ ν) =
      arcCoeff r μ ν • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) :=
  mk_eq_arcCoeff_smul_of_isVerticalArc R r
    (isVerticalArc_turnBackTangle (ε := -1) (Or.inr rfl) μ ν) (by norm_num)
    (by rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_one]; norm_num)

/-- In the half-plane the returning arc of the normal form of sign `1`, whose ends are in
negative order, has `-r⁶` times the value of a trivial arc. -/
theorem mk_turnBackTangle_one :
    mk halfPlaneOrientation R r (turnBackTangle (ε := 1) (Or.inl rfl) μ ν) =
      (-(((r ^ 6 : Rˣ) : R)) * arcCoeff r μ ν) •
        mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) :=
  mk_eq_neg_mul_arcCoeff_smul_of_isVerticalArc R r
    (isVerticalArc_turnBackTangle (ε := 1) (Or.inl rfl) μ ν) (by norm_num)
    (by rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_one]; norm_num)

end HalfPlane

/-! ### The arc next to a stated tangle -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

/-- A stated tangle with a returning arc of the normal form added at the boundary has the value
of the arc in the half-plane times the class of the tangle without the arc. -/
theorem mk_turnArc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTurnArcUnion o ε μ ν T T') {v : R}
    (hv : mk halfPlaneOrientation R r (turnBackTangle hε μ ν) =
      v • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) :
    mk o R r T' = v • mk o R r T := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB, he⟩ := h
  have hlow : Prod.map ψ f (HalfPlaneBoundary.bpt (-ε), (-1 / 4 : ℝ)) ∈
      Prod.map ψ f '' turnEndLower ε :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-ε), HalfPlaneBoundary.bpt_val_one (-ε),
      by norm_num [abs_le]⟩
  have hupp : Prod.map ψ f (HalfPlaneBoundary.bpt ε, (5 / 4 : ℝ)) ∈
      Prod.map ψ f '' turnEndUpper ε :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero ε, HalfPlaneBoundary.bpt_val_one ε,
      by norm_num [abs_le]⟩
  refine mk_union_image_eq_smul R r hψ hf hdisj
    (fun q hq hqb hqc => hno q hq hqb hqc _ hlow _ hupp)
    (fun p hp => abs_le_of_mem_turnBackTangle hε μ ν hp) ?_ (fun l => ?_) hv
  · rw [hB, turnBackTangle_bands]
  · rw [he]
    ext p
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_image, mem_turnBackTangle_ends]
    constructor
    · rintro ((hp | ⟨⟨q, hq, rfl⟩, rfl⟩) | ⟨⟨q, hq, rfl⟩, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨q, Or.inl ⟨hq, rfl⟩, rfl⟩
      · exact Or.inr ⟨q, Or.inr ⟨hq, rfl⟩, rfl⟩
    · rintro (hp | ⟨q, ⟨hq, rfl⟩ | ⟨hq, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr ⟨⟨q, hq, rfl⟩, rfl⟩)
      · exact Or.inr ⟨⟨q, hq, rfl⟩, rfl⟩

/-- **The value of a returning arc whose ends are in positive order.**  A stated tangle with a
returning arc of the normal form of sign `-1` added at the boundary, the two ends of the arc
being consecutive, is the value of a trivial arc times the tangle without the arc: `r⁻¹` for the
states `(+, -)` on the higher and the lower end, `-r⁻⁵` for `(-, +)`, and `0` for equal
states. -/
theorem mk_turnArc_neg_one {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTurnArcUnion o (-1) μ ν T T') :
    mk o R r T' = arcCoeff r μ ν • mk o R r T :=
  mk_turnArc (Or.inr rfl) h (mk_turnBackTangle_neg_one R r μ ν)

/-- **The value of a returning arc whose ends are in negative order**, the reflected trivial
arc.  A stated tangle with a returning arc of the normal form of sign `1` added at the boundary,
the two ends of the arc being consecutive, is `-r⁶` times the value of a trivial arc times the
tangle without the arc: `-r⁵` for the states `(+, -)` on the higher and the lower end, `r` for
`(-, +)`, and `0` for equal states. -/
theorem mk_turnArc_one {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTurnArcUnion o 1 μ ν T T') :
    mk o R r T' = (-(((r ^ 6 : Rˣ) : R)) * arcCoeff r μ ν) • mk o R r T :=
  mk_turnArc (Or.inl rfl) h (mk_turnBackTangle_one R r μ ν)

end StatedSkein

end Skein
