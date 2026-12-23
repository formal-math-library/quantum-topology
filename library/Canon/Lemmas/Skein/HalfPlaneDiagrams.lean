/-
Diagrams of the half-plane and the values of their classes under the end weight.
-/
import Canon.Lemmas.Skein.EmptyDiagram
import Canon.Lemmas.Skein.HalfPlaneDiagramArcs
import Canon.Lemmas.Skein.HalfPlaneDiagramLoops
import Canon.Lemmas.Skein.StatedEndWeight
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Four diagrams of the half-plane

The standard trivial arc, the exchange arc, the exchange loop and the round loop of the thickened
half-plane are positively ordered stated diagrams.  Over a ring with `3 = 0`, for a unit `r` with
`r² = -1`, the end weight is a linear form on the stated skein module of the half-plane; its
values on these diagrams tell their classes apart from zero.

## Main definitions and statements

* `Skein.returnDiagram μ ν`, `Skein.exchangeDiagram μ ν`, `Skein.exchangeLoopDiagram`,
  `Skein.roundLoopDiagram`: the four diagrams.
* `Skein.returnDiagram_ends_nonempty_iff`, `Skein.exchangeDiagram_ends_nonempty_iff`: the states
  on the ends of the two arcs.
* `Skein.roundLoopDiagram_bands`: the points of the round loop.
* `Skein.exchangeArc_bands_ne_returnTangle_bands`: the exchange arc is not the standard trivial
  arc.
* `Skein.StatedTangle.endWeight_returnTangle`, `Skein.StatedTangle.endWeight_exchangeArc`: the
  end weights of the two arcs.
* `Skein.StatedSkein.endWeightFunctional_mk_of_ends_eq_empty`,
  `Skein.StatedSkein.mk_ne_zero_of_ends_eq_empty`, `Skein.StatedSkein.eq_of_smul_mk_eq_smul_mk`:
  a stated tangle of the half-plane without ends has the end weight `1` and a non-zero class,
  whose multiples are told apart by their coefficients.
* `Skein.StatedSkein.eq_of_mk_exchangeArc_eq`: the relation that the end weight imposes on the
  coefficients of an expansion of the exchange arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The standard trivial arc of the half-plane, with the state `μ` on its higher and the state
`ν` on its lower end, as a positively ordered stated diagram. -/
def returnDiagram (μ ν : ℤˣ) : PositiveDiagram halfPlaneOrientation :=
  ⟨returnTangle μ ν, isInDiagramPosition_returnTangle μ ν, isPositivelyOrdered_returnTangle μ ν⟩

/-- The exchange arc of the half-plane, with the state `μ` on its higher and the state `ν` on
its lower end, as a positively ordered stated diagram. -/
def exchangeDiagram (μ ν : ℤˣ) : PositiveDiagram halfPlaneOrientation :=
  ⟨exchangeArc μ ν, isInDiagramPosition_exchangeArc μ ν, isPositivelyOrdered_exchangeArc μ ν⟩

/-- The exchange loop of the half-plane as a positively ordered stated diagram. -/
def exchangeLoopDiagram : PositiveDiagram halfPlaneOrientation :=
  ⟨exchangeLoop ℤˣ, isInDiagramPosition_exchangeLoop,
    isPositivelyOrdered_of_forall_fst_ne_zero exchangeLoop_fst_ne_zero⟩

/-- The round loop of the half-plane as a positively ordered stated diagram. -/
def roundLoopDiagram : PositiveDiagram halfPlaneOrientation :=
  ⟨roundLoop ℤˣ, isInDiagramPosition_roundLoop,
    isPositivelyOrdered_of_forall_fst_ne_zero roundLoop_fst_ne_zero⟩

/-- The states on the ends of the standard trivial arc are the two states it was given. -/
theorem returnDiagram_ends_nonempty_iff (μ ν l : ℤˣ) :
    ((returnDiagram μ ν).1.1.2 l).Nonempty ↔ μ = l ∨ ν = l := by
  constructor
  · rintro ⟨p, hp⟩
    rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · refine ⟨(HalfPlaneBand.pt 0 (-1), 1),
        (mem_returnTangle_ends μ ν l _).2 (Or.inl ⟨⟨?_, ?_, ?_⟩, h⟩)⟩
      · rw [HalfPlaneBand.pt_val_zero, max_self]
      · rw [HalfPlaneBand.pt_val_one]
      · norm_num
    · refine ⟨(HalfPlaneBand.pt 0 1, 0),
        (mem_returnTangle_ends μ ν l _).2 (Or.inr ⟨⟨?_, ?_, ?_⟩, h⟩)⟩
      · rw [HalfPlaneBand.pt_val_zero, max_self]
      · rw [HalfPlaneBand.pt_val_one]
      · norm_num

/-- The states on the ends of the exchange arc are the two states it was given. -/
theorem exchangeDiagram_ends_nonempty_iff (μ ν l : ℤˣ) :
    ((exchangeDiagram μ ν).1.1.2 l).Nonempty ↔ μ = l ∨ ν = l := by
  constructor
  · rintro ⟨p, hp⟩
    rcases (mem_exchangeArc_ends μ ν l p).1 hp with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · refine ⟨(HalfPlaneBand.pt 0 (-1), 1),
        (mem_exchangeArc_ends μ ν l _).2 (Or.inl ⟨⟨?_, ?_, ?_⟩, h⟩)⟩
      · rw [HalfPlaneBand.pt_val_zero, max_self]
      · rw [HalfPlaneBand.pt_val_one]
      · norm_num
    · refine ⟨(HalfPlaneBand.pt 0 1, 0),
        (mem_exchangeArc_ends μ ν l _).2 (Or.inr ⟨⟨?_, ?_, ?_⟩, h⟩)⟩
      · rw [HalfPlaneBand.pt_val_zero, max_self]
      · rw [HalfPlaneBand.pt_val_one]
      · norm_num

/-- The round loop is the vertical ribbon of the points at heights `|h| ≤ 1/2` over the closed
curve of the points `(exp u, v)` with `u² + v² = 9/4`. -/
theorem roundLoopDiagram_bands :
    roundLoopDiagram.1.1.1 = {q | ∃ u v : ℝ, u * u + v * v = 9 / 4 ∧ q.1.1 0 = Real.exp u ∧
      q.1.1 1 = v ∧ |q.2| ≤ 1 / 2} := by
  change (roundLoop ℤˣ).1.1 = _
  rw [roundLoop_bands]
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨p 0, p 1, h1, ?_, ?_, h2⟩
    · change (HalfPlaneBand.pt (Real.exp (p 0)) (p 1)).val 0 = _
      rw [HalfPlaneBand.pt_val_zero, max_eq_left (Real.exp_pos _).le]
    · change (HalfPlaneBand.pt (Real.exp (p 0)) (p 1)).val 1 = _
      rw [HalfPlaneBand.pt_val_one]
  · rintro ⟨u, v, h, h0, h1, h2⟩
    refine ⟨!₂[u, v, q.2], ⟨h, h2⟩, Prod.ext (Subtype.ext ?_) rfl⟩
    change (HalfPlaneBand.pt (Real.exp u) v).val = q.1.val
    ext k
    fin_cases k
    · change (HalfPlaneBand.pt (Real.exp u) v).val 0 = q.1.val 0
      rw [HalfPlaneBand.pt_val_zero, max_eq_left (Real.exp_pos _).le, h0]
    · change (HalfPlaneBand.pt (Real.exp u) v).val 1 = q.1.val 1
      rw [HalfPlaneBand.pt_val_one, h1]

/-- The exchange arc is not the standard trivial arc: it has the point at the height `0` over
the point `(4, 0)` of the half-plane, over which the standard trivial arc has no point. -/
theorem exchangeArc_bands_ne_returnTangle_bands {L : Type*} (μ ν μ' ν' : L) :
    (exchangeArc μ ν).1.1 ≠ (returnTangle μ' ν').1.1 := by
  intro h
  have hq : ((⟨!₂[4, 0], by simp⟩ : EuclideanHalfSpace 2), (0 : ℝ)) ∈ (exchangeArc μ ν).1.1 := by
    rw [mem_exchangeArc_bands]
    refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · have e := capCoord_sq 0
      rw [capCoord_zero] at e
      simpa using e
    · simp
    · simp
  rw [h, returnTangle_bands] at hq
  have h1 := hq.1
  norm_num at h1

variable {R : Type*} [CommRing R]

attribute [local instance] HalfPlaneBand.t2Space_euclideanHalfSpace

/-- The end weight of the standard trivial arc of the half-plane with the state `μ` on the
higher and the state `ν` on the lower end is `c₀ (ν - μ)`. -/
theorem StatedTangle.endWeight_returnTangle (c₀ : R) (μ ν : ℤˣ) :
    (returnTangle μ ν).endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) := by
  rw [(isTrivialArcUnion_returnTangle μ ν).endWeight_eq c₀ isPreconnected_boundary_halfPlane,
    StatedTangle.endWeight_eq_one c₀ isPreconnected_boundary_halfPlane _ fun _ => rfl, mul_one]

/-- The end weight of the exchange arc of the half-plane with the state `μ` on the higher and
the state `ν` on the lower end is `c₀ (ν - μ)`. -/
theorem StatedTangle.endWeight_exchangeArc (c₀ : R) (μ ν : ℤˣ) :
    (exchangeArc μ ν).endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) := by
  exact ((isotopic_exchangeArc_returnTangle μ ν).endWeight_eq c₀
    isPreconnected_boundary_halfPlane).trans (StatedTangle.endWeight_returnTangle c₀ μ ν)

namespace StatedSkein

variable {r : Rˣ}

/-- The end weight, as a linear form on the stated skein module of the half-plane, has the
value `1` on the class of a stated tangle without ends. -/
theorem endWeightFunctional_mk_of_ends_eq_empty (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) (h : ∀ l, T.1.2 l = ∅) :
    endWeightFunctional halfPlaneOrientation isPreconnected_boundary_halfPlane r h3 hr
      (mk halfPlaneOrientation R r T) = 1 := by
  rw [endWeightFunctional_mk,
    StatedTangle.endWeight_eq_one _ isPreconnected_boundary_halfPlane T h]

/-- **A stated tangle of the half-plane without ends has a non-zero class**, when `3 = 0` and
`r² = -1` in a non-trivial ring of coefficients. -/
theorem mk_ne_zero_of_ends_eq_empty [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) (h : ∀ l, T.1.2 l = ∅) :
    mk halfPlaneOrientation R r T ≠ 0 := by
  intro h0
  have h1 := congrArg (endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h0
  rw [endWeightFunctional_mk_of_ends_eq_empty h3 hr T h, map_zero] at h1
  exact one_ne_zero h1

/-- Over a ring with `3 = 0`, for a unit `r` with `r² = -1`, two multiples of the class of a
stated tangle of the half-plane without ends are equal only if the coefficients are equal. -/
theorem eq_of_smul_mk_eq_smul_mk (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) (h : ∀ l, T.1.2 l = ∅) {c c' : R}
    (e : c • mk halfPlaneOrientation R r T = c' • mk halfPlaneOrientation R r T) : c = c' := by
  have h1 := congrArg (endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) e
  rw [map_smul, map_smul, endWeightFunctional_mk_of_ends_eq_empty h3 hr T h, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at h1
  exact h1

/-- Over a ring with `3 = 0`, for a unit `r` with `r² = -1`: if the class of the exchange arc
with the state `μ` on the higher and the state `ν` on the lower end is `a` times the class of
the arc with the two states exchanged plus `b` times the class of a stated tangle without ends,
then `b = r⁻¹ (ν - μ) (1 + a)`. -/
theorem eq_of_mk_exchangeArc_eq (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (μ ν : ℤˣ)
    (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) (h : ∀ l, T.1.2 l = ∅) {a b : R}
    (e : mk halfPlaneOrientation R r (exchangeArc μ ν) =
      a • mk halfPlaneOrientation R r (exchangeArc ν μ) + b • mk halfPlaneOrientation R r T) :
    b = ((r⁻¹ : Rˣ) : R) * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * (1 + a) := by
  have h1 := congrArg (endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) e
  rw [map_add, map_smul, map_smul, endWeightFunctional_mk_of_ends_eq_empty h3 hr T h,
    endWeightFunctional_mk, endWeightFunctional_mk, StatedTangle.endWeight_exchangeArc,
    StatedTangle.endWeight_exchangeArc, smul_eq_mul, smul_eq_mul, mul_one] at h1
  linear_combination -h1

end StatedSkein

end Skein
