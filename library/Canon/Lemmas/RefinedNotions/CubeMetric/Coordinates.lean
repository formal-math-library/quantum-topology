/-
The points of a median graph by their coordinates.
-/
import Canon.Lemmas.CubeComplex.Filling.Convex
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Coordinates in a median graph

A point of the cube complex of a median graph has a coordinate in `[0, 1]` for each hyperplane.  It
lies in the smallest cube whose corners agree with it in the coordinates `0` and `1`.

## Main definitions

* `RefinedNotions.CubeMetric.IsPoint S T ξ`: the coordinates `ξ` belong to a point of a cube with
  corners in `T`.
* `RefinedNotions.CubeMetric.gateCoord S T ξ`: the coordinates of the projection to a convex set.

## Main results

* `RefinedNotions.CubeMetric.isPoint_gateCoord`: the projection to a convex set.
-/

open Set Function CubeComplex HalfspaceSystem

namespace RefinedNotions.CubeMetric

variable {V P : Type*} {S : HalfspaceSystem V P} {T T' : Set V} {ξ η : P → ℝ}

open Classical in
/-- The numbers are the coordinates of a point of a cube with corners in `T`: only finitely many are
strictly between `0` and `1`, and after any rounding of these they are the sides of a vertex
in `T`. -/
structure IsPoint (S : HalfspaceSystem V P) (T : Set V) (ξ : P → ℝ) : Prop where
  mem_Icc : ∀ p, ξ p ∈ Icc (0 : ℝ) 1
  finite : {p | ξ p ∈ Ioo (0 : ℝ) 1}.Finite
  exists_corner : ∀ c : P → Bool, ∃ v ∈ T, ∀ p,
    S.side p v = if ξ p = 0 then false else if ξ p = 1 then true else c p

theorem midpoint_apply (ξ η : P → ℝ) (p : P) : midpoint ℝ ξ η p = (ξ p + η p) / 2 := by
  rw [midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, invOf_eq_inv, smul_eq_mul, inv_mul_eq_div]

theorem IsPoint.mono (h : IsPoint S T ξ) (hT : T ⊆ T') : IsPoint S T' ξ :=
  ⟨h.mem_Icc, h.finite, fun c => (h.exists_corner c).imp fun _ hv => ⟨hT hv.1, hv.2⟩⟩

/-- The corners of a point in a cube are corners of the cube. -/
theorem IsPoint.of_midpoint (h : IsPoint S T (midpoint ℝ ξ η)) (hξ : ∀ p, ξ p ∈ Icc (0 : ℝ) 1)
    (hη : ∀ p, η p ∈ Icc (0 : ℝ) 1) : IsPoint S T ξ := by
  classical
  have h0 : ∀ p, midpoint ℝ ξ η p = 0 → ξ p = 0 := fun p hp => by
    rw [midpoint_apply] at hp
    linarith [(hξ p).1, (hη p).1]
  have h1 : ∀ p, midpoint ℝ ξ η p = 1 → ξ p = 1 := fun p hp => by
    rw [midpoint_apply] at hp
    linarith [(hξ p).2, (hη p).2]
  refine ⟨hξ, h.finite.subset fun p hp => ⟨?_, ?_⟩, fun c => ?_⟩
  · exact lt_of_le_of_ne (h.mem_Icc p).1 fun e => hp.1.ne' (h0 p e.symm)
  · exact lt_of_le_of_ne (h.mem_Icc p).2 fun e => hp.2.ne (h1 p e)
  · obtain ⟨v, hv, hvc⟩ := h.exists_corner
      fun p => if ξ p = 0 then false else if ξ p = 1 then true else c p
    refine ⟨v, hv, fun p => ?_⟩
    rw [hvc]
    by_cases a : midpoint ℝ ξ η p = 0
    · simp [a, h0 p a]
    by_cases b : midpoint ℝ ξ η p = 1
    · simp [b, h1 p b]
    · simp [a, b]

open Classical in
/-- The coordinates of the projection to a convex set: they are kept at the hyperplanes that
separate the set. -/
noncomputable def gateCoord (S : HalfspaceSystem V P) (T : Set V) (ξ : P → ℝ) (p : P) : ℝ :=
  if ∃ t ∈ T, ∃ t' ∈ T, S.side p t ≠ S.side p t' then ξ p
    else if ∃ t ∈ T, S.side p t = true then 1 else 0

/-- **The projection to a convex set.** -/
theorem isPoint_gateCoord (hT : S.IsConvex T) (hne : T.Nonempty) (h : IsPoint S univ ξ) :
    IsPoint S T (gateCoord S T ξ) := by
  refine ⟨fun p => ?_, h.finite.subset fun p hp => ?_, fun c => ?_⟩
  · rw [gateCoord]
    split_ifs
    exacts [h.mem_Icc p, right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one]
  · simp only [gateCoord, mem_ofPred_eq] at hp
    split_ifs at hp
    exacts [hp, (lt_irrefl _ hp.2).elim, (lt_irrefl _ hp.1).elim]
  · obtain ⟨v, -, hv⟩ := h.exists_corner c
    obtain ⟨g, hg, hgv⟩ := hT.exists_isGate hne v
    refine ⟨g, hg, fun p => ?_⟩
    by_cases hsep : ∃ t ∈ T, ∃ t' ∈ T, S.side p t ≠ S.side p t'
    · rw [gateCoord, if_pos hsep, ← hv]
      obtain ⟨t, ht, t', ht', hne⟩ := hsep
      exact by_contra fun e => hne ((hgv p (Ne.symm e) t ht).trans (hgv p (Ne.symm e) t' ht').symm)
    rw [gateCoord, if_neg hsep]
    push Not at hsep
    by_cases h1 : ∃ t ∈ T, S.side p t = true
    · rw [if_pos h1, if_neg one_ne_zero, if_pos rfl]
      obtain ⟨t, ht, e⟩ := h1
      rw [hsep g hg t ht, e]
    · rw [if_neg h1, if_pos rfl]
      exact Bool.eq_false_of_not_eq_true fun e => h1 ⟨g, hg, e⟩

/-- The projection to a convex set keeps its points. -/
theorem IsPoint.gateCoord_eq (h : IsPoint S T ξ) : gateCoord S T ξ = ξ := by
  funext p
  by_cases hsep : ∃ t ∈ T, ∃ t' ∈ T, S.side p t ≠ S.side p t'
  · rw [gateCoord, if_pos hsep]
  rw [gateCoord, if_neg hsep]
  push Not at hsep
  have hb : ∀ b : Bool, ∃ v ∈ T, S.side p v = if ξ p = 0 then false else if ξ p = 1 then true
      else b := fun b => (h.exists_corner fun _ => b).imp fun v hv => ⟨hv.1, hv.2 p⟩
  by_cases a : ξ p = 0
  · obtain ⟨v, hv, e⟩ := hb true
    rw [if_pos a] at e
    rw [a, if_neg]
    push Not
    exact fun t ht => by rw [hsep t ht v hv, e]; simp
  by_cases b : ξ p = 1
  · obtain ⟨v, hv, e⟩ := hb true
    rw [if_neg a, if_pos b] at e
    rw [b, if_pos ⟨v, hv, e⟩]
  · obtain ⟨v, hv, e⟩ := hb true
    obtain ⟨v', hv', e'⟩ := hb false
    rw [if_neg a, if_neg b] at e e'
    exact absurd (hsep v hv v' hv') (by rw [e, e']; simp)

/-- The projection of the middle is the middle of the projections. -/
theorem gateCoord_midpoint (ξ η : P → ℝ) :
    gateCoord S T (midpoint ℝ ξ η) = midpoint ℝ (gateCoord S T ξ) (gateCoord S T η) := by
  funext p
  simp only [gateCoord, midpoint_apply]
  split_ifs <;> norm_num

end RefinedNotions.CubeMetric
