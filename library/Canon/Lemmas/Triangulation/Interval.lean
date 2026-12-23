/-
Differentials of maps from the standard one-simplex to the unit interval.
-/
import Canon.Triangulation.Basic
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Maps from the standard one-simplex to the unit interval

The unit interval `[0, 1]`, a manifold with boundary, is the image of the standard one-simplex
under the map sending the point with barycentric coordinates `(1 - t, t)` to `t`, and also under
the map sending it to `t ^ 2`.  Both are triangulations of the interval by one edge.  The first
map has an injective differential on the edge; the differential of the second vanishes at the
vertex `t = 0`.  This file holds the facts on differentials behind these two statements.

## Main definitions

* `unitInterval.sqHomeomorph`: the homeomorphism `t ↦ t ^ 2` of the unit interval.

## Main results

* `AbstractSimplicialComplex.realization_top`: the realisation of the full complex is the
  standard simplex.
* `unitInterval.mfderiv_val_eq_zero_iff`: the differential of the inclusion of the unit interval
  in the real line is injective.
* `unitInterval.eq_of_mfderiv_val_eq`: tangent vectors of the unit interval with the same image
  in the real line are equal.
* `unitInterval.mfderiv_val_comp_apply_sub`: the derivative within a set of a map to the unit
  interval, in the direction of a segment of the set, is computed in the real line.
* `unitInterval.contMDiffOn_projIcc_comp`: a real function of class `C^n` with values in `[0, 1]`
  gives a map of class `C^n` to the unit interval.
* `TriangulationB.eq_zero_of_hasMFDerivWithinAt_coord`: a derivative of `(1 - t, t) ↦ t` within a
  closed face is injective on the directions of the face.
* `TriangulationB.mfderiv_val_apply_of_sum_eq_zero`: the value of a derivative of
  `(1 - t, t) ↦ t` within the edge on a vector tangent to the edge.
* `TriangulationB.hasMFDerivWithinAt_sq_apply_eq_zero`: a derivative of `(1 - t, t) ↦ t ^ 2`
  within the edge, at the vertex `t = 0`, vanishes on the direction of the edge.
-/

open scoped Manifold
open Set AbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- The realisation of the full complex on `ι`, whose faces are all the nonempty sets of vertices,
is the standard simplex. -/
theorem realization_top {ι : Type*} [Fintype ι] :
    (⊤ : AbstractSimplicialComplex ι).stdRealization = stdSimplex ℝ ι := by
  apply Subset.antisymm
  · intro x hx
    simp only [stdRealization, mem_iUnion] at hx
    obtain ⟨s, -, hx⟩ := hx
    exact hx.1
  · intro x hx
    simp only [stdRealization, mem_iUnion]
    refine ⟨Finset.univ, ?_, hx, fun i hi => absurd (Finset.mem_univ i) hi⟩
    show Finset.univ ∈ {s : Finset ι | s.Nonempty}
    by_contra h
    have hι : IsEmpty ι := by
      rw [← not_nonempty_iff]
      intro hne
      exact h Finset.univ_nonempty
    have := hx.2
    simp at this

end AbstractSimplicialComplex

namespace unitInterval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homeomorphism `t ↦ t ^ 2` of the unit interval. -/
noncomputable def sqHomeomorph : unitInterval ≃ₜ unitInterval where
  toFun t := ⟨(t : ℝ) ^ 2, pow_nonneg t.2.1 2, pow_le_one₀ t.2.1 t.2.2⟩
  invFun t := ⟨Real.sqrt t, Real.sqrt_nonneg _, Real.sqrt_le_one.2 t.2.2⟩
  left_inv t := Subtype.ext (Real.sqrt_sq t.2.1)
  right_inv t := Subtype.ext (Real.sq_sqrt t.2.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of the homeomorphism `t ↦ t ^ 2`. -/
theorem coe_sqHomeomorph (t : unitInterval) : (sqHomeomorph t : ℝ) = (t : ℝ) ^ 2 :=
  rfl

/-- The differential of the inclusion of the unit interval in the real line is injective. -/
theorem mfderiv_val_eq_zero_iff (t : unitInterval) (w : TangentSpace (𝓡∂ 1) t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t 1 = 1 :=
    mfderiv_subtypeVal_Icc_one t
  have hne : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one (α := ℝ) h1
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 1) t) = 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hfin w
  rw [map_smul, h1] at h
  have hc : c = 0 := by
    have h' : c * (1 : ℝ) = 0 := h
    simpa using h'
  rw [hc, zero_smul]

/-- Two tangent vectors of the unit interval at the same point with the same image in the real
line are equal. -/
theorem eq_of_mfderiv_val_eq {p q : unitInterval} (hpq : p = q) (a : TangentSpace (𝓡∂ 1) p)
    (b : TangentSpace (𝓡∂ 1) q) {c : ℝ}
    (ha : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) p a = c)
    (hb : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q b = c) :
    (a : EuclideanSpace ℝ (Fin 1)) = b := by
  subst hpq
  have h0 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) p (a - b) = 0 := by
    rw [map_sub, ha, hb]
    exact sub_self c
  exact sub_eq_zero.1 ((mfderiv_val_eq_zero_iff p (a - b)).1 h0)

/-- Let `g` be a map to the unit interval with a derivative `L` within the set `S` at `y`, whose
values on `S`, read in the real line, are those of a function `f` with derivative `f'` within `S`
at `y`.  Then, on the direction of a segment of `S` issued from `y`, the differential of the
inclusion of the unit interval composed with `L` is `f'`. -/
theorem mfderiv_val_comp_apply_sub {S : Set F} {g : F → unitInterval} {f : F → ℝ}
    {f' : F →L[ℝ] ℝ} {y z : F}
    {L : TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace (𝓡∂ 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, F) (𝓡∂ 1) g S y L) (hgf : ∀ w ∈ S, (g w : ℝ) = f w)
    (hf : HasFDerivWithinAt f f' S y) (hy : y ∈ S) (hz : segment ℝ y z ⊆ S) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y) (L (z - y)) = f' (z - y) := by
  have hval : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y)) :=
    ((contMDiff_subtypeVal_Icc (n := 1) (x := (0 : ℝ)) (y := 1)) (g y)).mdifferentiableAt
      one_ne_zero |>.hasMFDerivAt
  let L' : F →L[ℝ] ℝ := (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y)).comp L
  have h1 : HasFDerivWithinAt (fun w => ((g w : unitInterval) : ℝ)) L' S y :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivAt.comp_hasMFDerivWithinAt y hval hL)
  have h2 : HasFDerivWithinAt (fun w => ((g w : unitInterval) : ℝ)) f' S y :=
    hf.congr (fun w hw => hgf w hw) (hgf y hy)
  have h3 : z - y ∈ tangentConeAt ℝ S y := mem_tangentConeAt_of_segment_subset hz
  exact h1.unique_on h2 h3

/-- A real function of class `C^n` with values in `[0, 1]` on the set `S`, projected to the unit
interval, is of class `C^n` on `S` as a map to the manifold with boundary `[0, 1]`. -/
theorem contMDiffOn_projIcc_comp {S : Set F} {f : F → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hS : ∀ w ∈ S, f w ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, F) (𝓡∂ 1) n (fun w => projIcc (0 : ℝ) 1 zero_le_one (f w)) S :=
  (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := n)).comp hf.contMDiff.contMDiffOn hS

end unitInterval

namespace TriangulationB

/-- Let `g` be a map to the unit interval whose value on the closed face spanned by `s` of the
standard one-simplex is the second coordinate.  A derivative `L` of `g` within this face, at any
of its points, is injective on the directions of the face: a vector vanishing outside `s`, with
coordinates of sum zero, which `L` sends to zero, is zero. -/
theorem eq_zero_of_hasMFDerivWithinAt_coord {s : Finset (Fin 2)}
    {g : (Fin 2 → ℝ) → unitInterval} (hg : ∀ w ∈ closedFace s, (g w : ℝ) = w 1)
    {y : Fin 2 → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y →L[ℝ] TangentSpace (𝓡∂ 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g (closedFace s) y L)
    {v : Fin 2 → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) (hLv : L v = 0) :
    v = 0 := by
  rw [Fin.sum_univ_two] at hsum
  by_cases h0 : (0 : Fin 2) ∈ s
  swap
  · have hv0 := hv 0 h0
    funext i
    fin_cases i
    · exact hv0
    · show v 1 = 0
      linarith
  by_cases h1 : (1 : Fin 2) ∈ s
  swap
  · have hv1 := hv 1 h1
    funext i
    fin_cases i
    · show v 0 = 0
      linarith
    · exact hv1
  -- the edge: choose a vertex `z` of the edge different from `y`
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ closedFace s, z 1 - y 1 ≠ 0 := by
    by_cases hy1 : y 1 = 0
    · exact ⟨Pi.single 1 1, single_mem_closedFace h1, by simp [hy1]⟩
    · exact ⟨Pi.single 0 1, single_mem_closedFace h0, by simpa using hy1⟩
  have hseg : segment ℝ y z ⊆ closedFace s := (convex_closedFace s).segment_subset hy hz
  have hcore := unitInterval.mfderiv_val_comp_apply_sub hL hg
    (hasFDerivWithinAt_apply (𝕜 := ℝ) (1 : Fin 2) y (closedFace s)) hy hseg
  have hy2 : y 0 + y 1 = 1 := by
    have := hy.1.2
    rwa [Fin.sum_univ_two] at this
  have hz2 : z 0 + z 1 = 1 := by
    have := hz.1.2
    rwa [Fin.sum_univ_two] at this
  have hvec : (z 1 - y 1) • v = v 1 • (z - y) := by
    funext i
    fin_cases i
    · show (z 1 - y 1) * v 0 = v 1 * (z 0 - y 0)
      have e1 : v 0 = -v 1 := by linarith
      have e2 : z 0 - y 0 = -(z 1 - y 1) := by linarith
      rw [e1, e2]
      ring
    · show (z 1 - y 1) * v 1 = v 1 * (z 1 - y 1)
      ring
  have hL2 : v 1 • L (z - y) = 0 :=
    calc v 1 • L (z - y) = L (v 1 • (z - y)) := (map_smul L _ _).symm
      _ = L ((z 1 - y 1) • v) := congrArg L hvec.symm
      _ = (z 1 - y 1) • L v := map_smul L _ _
      _ = 0 := by rw [hLv, smul_zero]
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y) (v 1 • L (z - y)) = 0 := by
    rw [hL2, map_zero]
  rw [map_smul, hcore] at h4
  have h3 : v 1 * (z 1 - y 1) = 0 := h4
  have hv1 : v 1 = 0 := (mul_eq_zero.1 h3).resolve_right hzy
  funext i
  fin_cases i
  · show v 0 = 0
    linarith
  · exact hv1

/-- Let `g` be a map to the unit interval whose value on the standard one-simplex is the second
coordinate, with a derivative `L` within the simplex at the point `y`.  On a vector `v` tangent to
the simplex, that is with coordinates of sum zero, the differential of the inclusion of the unit
interval composed with `L` takes the value `v 1`. -/
theorem mfderiv_val_apply_of_sum_eq_zero {g : (Fin 2 → ℝ) → unitInterval}
    (hg : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g w : ℝ) = w 1)
    {y : Fin 2 → ℝ} (hy : y ∈ closedFace (Finset.univ : Finset (Fin 2)))
    {L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y →L[ℝ] TangentSpace (𝓡∂ 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g (closedFace Finset.univ) y L)
    {v : Fin 2 → ℝ} (hsum : v 0 + v 1 = 0) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y) (L v) = v 1 := by
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ closedFace (Finset.univ : Finset (Fin 2)), z 1 - y 1 ≠ 0 := by
    by_cases hy1 : y 1 = 0
    · exact ⟨Pi.single 1 1, single_mem_closedFace (Finset.mem_univ _), by simp [hy1]⟩
    · exact ⟨Pi.single 0 1, single_mem_closedFace (Finset.mem_univ _), by simpa using hy1⟩
  have hseg : segment ℝ y z ⊆ closedFace (Finset.univ : Finset (Fin 2)) :=
    (convex_closedFace _).segment_subset hy hz
  have hcore := unitInterval.mfderiv_val_comp_apply_sub hL hg
    (hasFDerivWithinAt_apply (𝕜 := ℝ) (1 : Fin 2) y (closedFace Finset.univ)) hy hseg
  have hy2 : y 0 + y 1 = 1 := by
    have := hy.1.2
    rwa [Fin.sum_univ_two] at this
  have hz2 : z 0 + z 1 = 1 := by
    have := hz.1.2
    rwa [Fin.sum_univ_two] at this
  have hvec : (z 1 - y 1) • v = v 1 • (z - y) := by
    funext i
    fin_cases i
    · show (z 1 - y 1) * v 0 = v 1 * (z 0 - y 0)
      have e1 : v 0 = -v 1 := by linarith
      have e2 : z 0 - y 0 = -(z 1 - y 1) := by linarith
      rw [e1, e2]
      ring
    · show (z 1 - y 1) * v 1 = v 1 * (z 1 - y 1)
      ring
  have h1 : (z 1 - y 1) • L v = v 1 • L (z - y) :=
    calc (z 1 - y 1) • L v = L ((z 1 - y 1) • v) := (map_smul L _ _).symm
      _ = L (v 1 • (z - y)) := congrArg L hvec
      _ = v 1 • L (z - y) := map_smul L _ _
  have h2 := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y)) h1
  rw [map_smul, map_smul, hcore] at h2
  let a : ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y) (L v)
  have h3 : (z 1 - y 1) * a = v 1 * (z 1 - y 1) := h2
  have h4 : (z 1 - y 1) * (a - v 1) = 0 := by
    rw [mul_sub, h3]
    ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hzy)

/-- Let `g` be a map to the unit interval whose value on the standard one-simplex is the square
of the second coordinate.  A derivative of `g` within the simplex at the vertex `(1, 0)` vanishes
on the direction of the edge. -/
theorem hasMFDerivWithinAt_sq_apply_eq_zero {g : (Fin 2 → ℝ) → unitInterval}
    (hg : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g w : ℝ) = w 1 ^ 2)
    {L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (Pi.single 0 1 : Fin 2 → ℝ) →L[ℝ]
      TangentSpace (𝓡∂ 1) (g (Pi.single 0 1))}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g (closedFace Finset.univ)
      (Pi.single 0 1) L) :
    L ((Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℝ)) = 0 := by
  have hy : (Pi.single 0 1 : Fin 2 → ℝ) ∈ closedFace (Finset.univ : Finset (Fin 2)) :=
    single_mem_closedFace (Finset.mem_univ _)
  have hz : (Pi.single 1 1 : Fin 2 → ℝ) ∈ closedFace (Finset.univ : Finset (Fin 2)) :=
    single_mem_closedFace (Finset.mem_univ _)
  have hseg := (convex_closedFace (Finset.univ : Finset (Fin 2))).segment_subset hy hz
  have hf := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (Pi.single 0 1 : Fin 2 → ℝ)).pow
    2).hasFDerivWithinAt (s := closedFace (Finset.univ : Finset (Fin 2)))
  have hcore := unitInterval.mfderiv_val_comp_apply_sub hL hg hf hy hseg
  exact (unitInterval.mfderiv_val_eq_zero_iff _ _).1 (hcore.trans (show _ = (0 : ℝ) by simp))

end TriangulationB
