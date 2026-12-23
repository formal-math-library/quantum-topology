/-
The census of a cell and of its part beside a normal curve.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Count

/-!
# The census of a cell and its change at a side

A cell is given by the set of its darts.  Its census consists of its weight (darts and three times
bridge darts: three times corners plus twice bridges), its bridge darts, its cap darts, the darts
of glued regions along other regions, and its lakes.  When a side of a normal curve is cut off its
darts go and each crossed edge puts a new corner on the rim of the disc, a new lake; neither the
weight rises nor, without bridges on the side, the number of glued rim darts.

## Main results

* `PatternedComplex.IsCurveSide.three_mul_legs_le`.
* `PatternedComplex.IsCurveSide.card_glued_legs_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

open scoped Classical

/-- The bridge darts among given darts. -/
noncomputable def bridgeDarts (K : Finset (Fin C.size)) : Finset (Fin C.size) :=
  {d ∈ K | C.IsBridge d}

/-- The darts of caps among given darts. -/
def capDarts (K : Finset (Fin C.size)) : Finset (Fin C.size) :=
  {d ∈ K | C.kind d = .cap}

/-- The darts of glued regions along other regions among given darts. -/
def rimDarts (K : Finset (Fin C.size)) : Finset (Fin C.size) :=
  {d ∈ K | C.kind d = .glued ∧ C.kind (C.flip d) ≠ .glued}

/-- The names of the lakes that have darts among the given ones. -/
noncomputable def lakes (K : Finset (Fin C.size)) : Finset (Fin C.size) :=
  {d ∈ K | C.kind d = .lake}.image regionKey

variable (K X T : Finset (Fin C.size))

/-- The darts of the edges on the side that are not crossed. -/
def innerDarts : Finset (Fin C.size) :=
  {d ∈ T | d ∉ X}

/-- The darts of the side whose edges are crossed. -/
def legDarts : Finset (Fin C.size) :=
  {d ∈ T | d ∈ X}

/-- The number of darts and thrice the bridge darts: three times corners plus twice bridges. -/
noncomputable def weight : ℕ :=
  K.card + 3 * (bridgeDarts K).card

variable {K X T}

/-- The darts before crossed glued darts on a side stay on it. -/
theorem IsCurveSide.flip_rot_rot_mem_inner (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X)
    (hT : C.IsCurveSide X T) {x : Fin C.size} (hx : x ∈ T) (hxX : x ∈ X)
    (hk : C.kind x = .glued) : C.flip (C.rot (C.rot x)) ∈ innerDarts X T := by
  have hr : C.rot (C.rot x) ∉ X := by
    intro hr
    have hc₁ : C.Crosses X (C.rot x) :=
      (crosses_of_mem (hX.flip_mem x hxX)).congr (sameRegion_flip_rot x)
    obtain ⟨e₁, e₂⟩ :=
      hX.kinds_of_crosses hV hc₁ (crosses_of_mem hr) (fun h => absurd hxX h) (fun h => absurd hr h)
        hk
    refine hX.not_parallelRun (C.flip (C.rot (C.rot x))) 0
      ⟨(kind_flip_rot_rot x).trans hk, hX.flip_mem _ hr, ?_, fun i hi => ?_,
        fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => ?_⟩
    · rwa [Function.iterate_one, next_flip_rot_rot]
    · match i, hi with
      | 0, _ => rwa [Function.iterate_zero_apply, C.flip_flip]
      | 1, _ => rwa [Function.iterate_one, next_flip_rot_rot]
    · match i, hi with
      | 0, _ =>
        rw [Function.iterate_zero_apply, C.flip_flip]
        exact crosses_of_mem hr
      | 1, _ =>
        rw [Function.iterate_one, next_flip_rot_rot]
        exact crosses_of_mem (hX.flip_mem x hxX)
  exact Finset.mem_filter.2 ⟨(hT.flip_mem_iff _ (hT.rot_mem _ (hT.rot_mem x hx))).2 hr,
    fun h => hr ((hX.flip_mem_iff _).1 h)⟩

/-- Cutting off a side never raises the weight: thrice its crossed darts are no more than its
darts and thrice its uncrossed bridge darts. -/
theorem IsCurveSide.three_mul_legs_le (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hX : C.IsNormalCrossing X) (hT : C.IsCurveSide X T) :
    3 * (legDarts X T).card ≤ T.card + 3 * (bridgeDarts (innerDarts X T)).card := by
  have h := hT.two_mul_card_le hV hB hX
  have h₁ : (bridgeDarts (innerDarts X T)) = {d ∈ T | d ∉ X ∧ C.IsBridge d} := by
    simp [bridgeDarts, innerDarts, Finset.filter_filter]
  have h₃ := Finset.card_filter_add_card_filter_not (s := T) (fun d => d ∈ X)
  rw [← h₁] at h
  simp only [legDarts]
  omega

/-- Without uncrossed bridges on the side, its arcs in glued regions are no more than its darts of
glued regions along others, the arcs following such darts. -/
theorem IsCurveSide.card_glued_legs_le (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X)
    (hT : C.IsCurveSide X T) (hb : bridgeDarts (innerDarts X T) = ∅) :
    {d ∈ legDarts X T | C.kind d = .glued}.card ≤ (rimDarts (innerDarts X T)).card := by
  refine Finset.card_le_card_of_injOn (fun d => C.flip (C.rot (C.rot d))) (fun d hd => ?_)
    fun a _ b _ h => C.rot.injective (C.rot.injective (C.flip.injective h))
  obtain ⟨hdl, hk⟩ := Finset.mem_filter.1 hd
  obtain ⟨hdT, hdX⟩ := Finset.mem_filter.1 hdl
  have hp := hT.flip_rot_rot_mem_inner hV hX hdT hdX hk
  refine Finset.mem_filter.2 ⟨hp, (kind_flip_rot_rot d).trans hk, fun h => ?_⟩
  have hbd : C.flip (C.rot (C.rot d)) ∈ bridgeDarts (innerDarts X T) :=
    Finset.mem_filter.2 ⟨hp, (kind_flip_rot_rot d).trans hk, h⟩
  rw [hb] at hbd
  exact absurd hbd (Finset.notMem_empty _)

end NormalSurfaces.Knottedness.PatternedComplex
