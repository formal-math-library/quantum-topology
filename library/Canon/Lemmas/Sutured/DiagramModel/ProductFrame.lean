/-
Positive frames of a product of a surface and the line.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Manifold.Orientation.Prod

/-!
# Frames of a product

Where a map of the product of a surface and the line preserves the orientation, the direction of the
line followed by a positive basis of the surface goes to a positive frame.

## Main results

* `Sutured.isPositiveFrame_of_preservesAt`
-/

open Function Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Sutured

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A positive frame stays positive when its vectors are moved up cyclically. -/
theorem IsPositiveFrame.rotate {o : Manifold.Orientation (𝓡∂ 3) M} {p : M}
    {u x y : TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p ![x, y, u]) :
    IsPositiveFrame o p ![u, x, y] := by
  rw [isPositiveFrame_iff_det] at h ⊢
  have key : ∀ u x y : EuclideanSpace ℝ (Fin 3), spaceDet ![u, x, y] = spaceDet ![x, y, u] :=
    fun u x y => by
      simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
      ring
  exact h.trans_eq (congrArg _ (key u x y).symm)

/-- **Positive frames of a product.** -/
theorem isPositiveFrame_of_preservesAt {oF : Manifold.Orientation (𝓡∂ 2) F}
    {o : Manifold.Orientation (𝓡∂ 3) M} {f : F × ℝ → M} {x : F} {t : ℝ}
    (h : (oF.prod Manifold.lineOrientation).PreservesAt o f (x, t))
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x)}
    (hb : b.orientation = oF.toFun x) {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (h0 : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f (x, t) : _ → EuclideanSpace ℝ (Fin 3)) (0, 1) =
      v 0)
    (h1 : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f (x, t) : _ → EuclideanSpace ℝ (Fin 3))
      (b (Fin.cast finrank_euclideanSpace_fin.symm 0), 0) = v 1)
    (h2 : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f (x, t) : _ → EuclideanSpace ℝ (Fin 3))
      (b (Fin.cast finrank_euclideanSpace_fin.symm 1), 0) = v 2) :
    IsPositiveFrame o (f (x, t)) v := by
  obtain ⟨A, hA, hAo⟩ := h
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let s : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let P := (b₀.prod s).reindex (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let A₀ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (P.map A₀).reindex (finCongr A₀.finrank_eq)
  have hP : P.orientation = Orientation.prod b₀.orientation s.orientation :=
    (_root_.Orientation.prod_basis_orientation b₀ s).symm
  have hC : C.orientation = o.toFun (f (x, t)) := by
    refine Eq.trans ((Basis.orientation_reindex _ _).trans (congrArg
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)) ?_)) hAo
    exact (Basis.orientation_map _ _).trans (congrArg (_root_.Orientation.map _ A₀)
      (hP.trans (congrArg₂ (Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ)) hb
        rfl)))
  have hframe : IsPositiveFrame o (f (x, t)) ![v 1, v 2, v 0] := by
    have hi : ∀ (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ⊕ Fin (finrank ℝ ℝ))
        (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
        (i : ℕ) = Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ k →
          C i = A₀ (b₀.prod s k) := fun k i he => by
      rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply]
      congr
      rw [Equiv.symm_apply_eq]
      exact Fin.ext he
    have key : ∀ j : Fin 3,
        C (Fin.cast finrank_euclideanSpace_fin.symm j) = ![v 1, v 2, v 0] j := by
      intro j
      fin_cases j
      · refine ((hi (.inl (Fin.cast finrank_euclideanSpace_fin.symm 0)) _ ?_).trans ?_).trans
          ((hA _).trans h1)
        · simp [Orientation.finSumFinrankEquiv]
        · rw [Basis.prod_apply]
          rfl
      · refine ((hi (.inl (Fin.cast finrank_euclideanSpace_fin.symm 1)) _ ?_).trans ?_).trans
          ((hA _).trans h2)
        · simp [Orientation.finSumFinrankEquiv]
        · rw [Basis.prod_apply]
          rfl
      · refine ((hi (.inr (Fin.cast (finrank_self ℝ).symm 0)) _ ?_).trans ?_).trans
          ((hA _).trans h0)
        · simp [Orientation.finSumFinrankEquiv]
        · exact congrArg A₀ (Prod.ext (by simp) (by simp [s]))
    exact ⟨C, fun i => key (Fin.cast finrank_euclideanSpace_fin i), hC⟩
  have hv : ![v 0, v 1, v 2] = v := by
    ext i
    fin_cases i <;> rfl
  exact hv ▸ hframe.rotate

end Sutured
