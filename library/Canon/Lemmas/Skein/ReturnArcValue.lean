/-
The values of the trivial arc of the half-plane in the stated skein module.
-/
import Canon.Lemmas.Skein.ExchangeIsotopy
import Canon.Lemmas.Skein.ExchangeLoopIsotopy
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# The values of the trivial arc of the half-plane

In the stated skein module of the half-plane the trivial arc `Skein.returnTangle μ ν`, whose higher
end has the state `μ` and whose lower end has the state `ν`, is a multiple of the empty tangle.
For the states `(+, -)`, `(+, +)` and `(-, -)` the multiple is given by the trivial arc relations.
For the states `(-, +)` it is `-q^(-5/2) = -r⁻⁵`: the arc is isotopic to the exchange arc, whose
two strands leave the boundary side by side, so the state exchange relation applies to it; of the
two tangles which this relation produces, one is the trivial arc with the states `(+, -)` and the
other is a trivial loop.

## Main statements

* `Skein.isOrientedHalfDisc_id`: the identity is a chart of the half-plane at a boundary point.
* `Skein.isTrivialArcUnion_returnTangle`: the trivial arc is the picture of the trivial arc
  relations.
* `Skein.isStateExchange_exchangeArc`: the exchange arc, the exchange arc with its states
  exchanged and the exchange loop are the picture of the state exchange relation.
* `Skein.isTrivialLoopUnion_flatLoop`: the flat loop is the picture of the trivial loop relation.
* `Skein.StatedSkein.mk_returnTangle_pos_neg`, `Skein.StatedSkein.mk_returnTangle_eq_zero`,
  `Skein.StatedSkein.mk_exchangeLoop`, `Skein.StatedSkein.mk_returnTangle_neg_pos`: the values.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The identity is an orientation-preserving chart of the half-plane at a boundary point. -/
theorem isOrientedHalfDisc_id : IsOrientedHalfDisc halfPlaneOrientation id :=
  ⟨contMDiff_id, fun x => Manifold.Orientation.preservesAt_id _ x, injOn_id _,
    fun x => Manifold.mem_boundary_euclideanHalfSpace_iff x⟩

/-- In the thickened half-plane the trivial arc with the label `μ` on its higher end and the
label `ν` on its lower end is the union of the empty tangle with a trivial arc: the chart is the
identity and the heights are not changed. -/
theorem isTrivialArcUnion_returnTangle (μ ν : ℤˣ) :
    StatedTangle.IsTrivialArcUnion halfPlaneOrientation μ ν (emptyHalfPlaneTangle ℤˣ)
      (returnTangle μ ν) := by
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, disjoint_empty _,
    fun p hp => absurd hp (notMem_empty p), ?_, ?_⟩
  · rw [returnTangle_bands, Prod.map_id, image_id]
    exact (empty_union _).symm
  · funext l
    ext p
    rw [mem_returnTangle_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, emptyHalfPlaneTangle]

/-- The exchange loop has no point over the boundary of the half-plane. -/
theorem exchangeLoop_fst_ne_zero (p : EuclideanHalfSpace 2 × ℝ)
    (hp : p ∈ (exchangeLoop ℤˣ).1.1) : p.1.1 0 ≠ 0 := by
  intro h0
  have h := ((mem_exchangeLoop_bands p).1 hp).1
  rw [h0, capProfile_of_le_neg (by norm_num), capProfile_of_le (by norm_num)] at h
  nlinarith [sq_nonneg (p.1.1 1)]

/-- In the thickened half-plane, the exchange arc with the label `μ` on its higher end and the
label `ν` on its lower end, the same arc with the two labels exchanged, and the exchange loop are
related by an exchange of states: the chart is the identity and the heights are not changed. -/
theorem isStateExchange_exchangeArc (μ ν : ℤˣ) :
    StatedTangle.IsStateExchange halfPlaneOrientation μ ν (exchangeArc μ ν) (exchangeArc ν μ)
      (exchangeLoop ℤˣ) := by
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, ?_, ?_, ?_, rfl, ?_,
    ?_, ?_⟩
  · rw [Prod.map_id, image_id, image_id]
    exact exchangeArc_bands_inter μ ν
  · rw [Prod.map_id, image_id, image_id]
    exact exchangeLoop_bands_inter
  · rw [Prod.map_id, image_id]
    exact exchangeArc_bands_diff μ ν
  · intro p hp hb
    exact absurd ((Manifold.mem_boundary_euclideanHalfSpace_iff p.1).1 hb)
      (exchangeLoop_fst_ne_zero p hp)
  · funext l
    ext p
    rw [mem_exchangeArc_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, exchangeLoop_ends]
  · funext l
    ext p
    rw [mem_exchangeArc_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, exchangeLoop_ends]

/-- The flat loop of the thickened half-plane is the union of the empty tangle with a trivial
loop: the ball is the coordinate ball `(u, v, w) ↦ ((exp u, v), w)`. -/
theorem isTrivialLoopUnion_flatLoop :
    StatedTangle.IsTrivialLoopUnion halfPlaneOrientation (emptyHalfPlaneTangle ℤˣ)
      (flatLoop ℤˣ) := by
  refine ⟨HalfPlaneBand.halfPlaneBall, HalfPlaneBand.isOrientedBall_halfPlaneBall,
    disjoint_empty _, ?_, rfl⟩
  rw [flatLoop_bands]
  exact (empty_union _).symm

namespace StatedSkein

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of the trivial arc of the half-plane whose higher end has the state `+` and whose
lower end has the state `-` is `q^(-1/2) = r⁻¹` times the class of the empty tangle. -/
theorem mk_returnTangle_pos_neg :
    mk halfPlaneOrientation R r (returnTangle 1 (-1)) =
      ((r⁻¹ : Rˣ) : R) • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) :=
  mk_trivialArc (isTrivialArcUnion_returnTangle 1 (-1))

/-- The class of a trivial arc of the half-plane whose two ends have the same state is zero. -/
theorem mk_returnTangle_eq_zero (μ : ℤˣ) : mk halfPlaneOrientation R r (returnTangle μ μ) = 0 := by
  rcases Int.units_eq_one_or μ with rfl | rfl
  · exact mk_trivialArc_eq_zero (Or.inl (isTrivialArcUnion_returnTangle 1 1))
  · exact mk_trivialArc_eq_zero (Or.inr (isTrivialArcUnion_returnTangle (-1) (-1)))

/-- The exchange loop is isotopic to a trivial loop, so its class is `-(q² + q⁻²)` times the
class of the empty tangle, with `q = r²`. -/
theorem mk_exchangeLoop :
    mk halfPlaneOrientation R r (exchangeLoop ℤˣ) =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) •
          mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) := by
  have h : mk halfPlaneOrientation R r (exchangeLoop ℤˣ) =
      mk halfPlaneOrientation R r (flatLoop ℤˣ) := by
    unfold mk
    rw [class_exchangeLoop]
  rw [h]
  exact mk_loop isTrivialLoopUnion_flatLoop

/-- **The value of the trivial arc with the states `-` and `+`.**  The class of the trivial arc
of the half-plane whose higher end has the state `-` and whose lower end has the state `+` is
`-q^(-5/2) = -r⁻⁵` times the class of the empty tangle: the state exchange relation, the value
`q^(-1/2)` of the trivial arc with the states `+` and `-` and the value `-(q² + q⁻²)` of the
trivial loop give `q² q^(-1/2) - q^(-1/2) (q² + q⁻²) = -q^(-5/2)`. -/
theorem mk_returnTangle_neg_pos :
    mk halfPlaneOrientation R r (returnTangle (-1) 1) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) := by
  rw [← mk_eq_of_isotopic (isotopic_exchangeArc_returnTangle (-1) 1),
    mk_stateExchange (isStateExchange_exchangeArc (-1) 1),
    mk_eq_of_isotopic (isotopic_exchangeArc_returnTangle 1 (-1)), mk_returnTangle_pos_neg,
    mk_exchangeLoop]
  have e1 : (((r ^ 5)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 5 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e2 : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e1, e2, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, smul_smul, smul_neg, smul_smul,
    ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  ring

end StatedSkein

end Skein
