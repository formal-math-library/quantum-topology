/-
The curvature of a path of connections and the commutators of its covariant derivatives.
-/
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian

/-!
# The curvature of a path of connections

A path of forms `a t` on a three-manifold is a connection over `ℝ × Y`.  Its curvature has the
components `∂ a / ∂ t` and the curvatures of the forms.  The commutators of the covariant
derivatives of spinors are given by the curvature, up to operators of first order that do not depend
on the path.

## Main definition

* `SeibergWitten.LargeField.pathCurvature he u a i j`: the curvature.

## Main result

* `SeibergWitten.LargeField.exists_covariantPath_comm`: the commutators.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- Two different indices follow a third one in one of the two orders. -/
theorem eq_or_exists_eq_add (i j : Fin 3) :
    i = j ∨ (∃ k : Fin 3, i = k + 1 ∧ j = k + 2) ∨ ∃ k : Fin 3, j = k + 1 ∧ i = k + 2 := by
  decide +revert

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The curvature of a path of connections in two directions among the time and the frame, divided
by `i`. -/
def pathCurvature (a : ℝ → Y → Fin 3 → ℝ) : Option (Fin 3) → Option (Fin 3) → ℝ → Y → ℝ
  | none, none => fun _ _ => 0
  | none, some k => fun t y => deriv (fun s => a s y k) t
  | some k, none => fun t y => -deriv (fun s => a s y k) t
  | some i, some j => fun t y =>
    curvature he u y (a t y) (fun i j => frameDeriv e i (fun y => a t y j) y) i j

variable {he u} {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}

theorem pathCurvature_swap (i j : Option (Fin 3)) (t : ℝ) (y : Y) :
    pathCurvature he u a i j t y = -pathCurvature he u a j i t y := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [pathCurvature]
  · simp [pathCurvature]
  · simp [pathCurvature]
  · have h1 (k : Fin 3) := structureFunction_swap he i j k y
    simp only [pathCurvature, SeibergWitten.curvature, h1,
      ← cross_anticomm (frameDeriv e j (direction he u) y), dotProduct_neg, neg_mul,
      Finset.sum_neg_distrib]
    ring

theorem pathCurvature_self (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    pathCurvature he u a i i t y = 0 := self_eq_neg.1 (pathCurvature_swap i i t y)

theorem isSmoothFunctionFamily_pathCurvature
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (ha : IsSmoothFunctionFamily a)
    (i j : Option (Fin 3)) : IsSmoothFunctionFamily (pathCurvature he u a i j) := by
  have h (k : Fin 3) : IsSmoothFunctionFamily fun t y => a t y k :=
    ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  rcases i with _ | i <;> rcases j with _ | j
  · exact contMDiff_const
  · exact (h j).deriv
  · exact (h i).deriv.clm_comp (-.id ℝ ℝ)
  · exact ((((h j).frameDeriv he i).sub ((h i).frameDeriv he j)).sub (.sum fun k =>
      (isSmoothFunctionFamily_const (contMDiff_structureFunction he i j k)).smul (h k))).sub
        (isSmoothFunctionFamily_const (contMDiff_areaComponent he hdir i j))

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  [CompactSpace Y]

include hE hdir hM in
theorem isLowerOrderOn_zero (k : ℕ) : IsLowerOrderOn M he u k fun _ _ _ _ _ => 0 := by
  simpa using IsLowerOrderOn.sum (k := k) (T := fun (_ : Fin 0) _ _ f => f) hdir hE hM ∅ (by simp)

include hE hdir hn hM in
/-- **The commutators of the covariant derivatives.** -/
theorem exists_covariantPath_comm (i j : Option (Fin 3)) :
    ∃ R, IsLowerOrderOn M he u 1 R ∧ ∀ w a f, IsSmoothFunctionFamily a → IsSmoothFunctionFamily f →
      ∀ t y, covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a j f) t y =
        covariantPath (he w) (u w) a j (covariantPath (he w) (u w) a i f) t y + R w a f t y -
          (pathCurvature (he w) (u w) a i j t y / 2) •
            (f t y * imQ (direction (he w) (u w) y)) := by
  let P (i j : Option (Fin 3)) : Prop := ∃ R, IsLowerOrderOn M he u 1 R ∧
    ∀ w a f, IsSmoothFunctionFamily a → IsSmoothFunctionFamily f →
      ∀ t y, covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a j f) t y =
        covariantPath (he w) (u w) a j (covariantPath (he w) (u w) a i f) t y + R w a f t y -
          (pathCurvature (he w) (u w) a i j t y / 2) • (f t y * imQ (direction (he w) (u w) y))
  have hswap {i j : Option (Fin 3)} (h : P i j) : P j i := by
    obtain ⟨R, hR, h⟩ := h
    refine ⟨_, hR.const_smul hdir hE hM (-1), fun w a f ha hf t y => ?_⟩
    rw [h w a f ha hf, pathCurvature_swap j i]
    module
  have htime (k : Fin 3) : P none (some k) :=
    ⟨_, isLowerOrderOn_zero hE hdir hM 1, fun w a f ha hf t y => by
      rw [covariantPath_sub_comm_time ha k hf, add_zero]
      rfl⟩
  have hspace (k : Fin 3) : P (some (k + 1)) (some (k + 2)) :=
    ⟨_, isLowerOrderOn_frameCurvature hE hdir hM k, fun w a f ha hf t y => by
      rw [covariantPath_sub_comm (hdir w) (hn w) ha k hf, ← add_assoc]
      rfl⟩
  have hself (i : Option (Fin 3)) : P i i :=
    ⟨_, isLowerOrderOn_zero hE hdir hM 1, fun w a f _ _ t y => by simp [pathCurvature_self]⟩
  rcases i with _ | i <;> rcases j with _ | j
  · exact hself none
  · exact htime j
  · exact hswap (htime i)
  · rcases eq_or_exists_eq_add i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · exact hself _
    · exact hspace k
    · exact hswap (hspace k)

end Family

end SeibergWitten.LargeField
