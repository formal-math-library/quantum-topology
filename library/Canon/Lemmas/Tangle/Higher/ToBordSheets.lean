import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Tangle.Higher.ToBord

/-!
# Parallel sheets under the transport of the framing

The sheets over a finite configuration of points of `(-1, 1)^m` are parallel to the last `k`
directions and their planes do not move, so their transport keeps the last `k` coordinates.

## Main results

* `HigherTangle.TangSimplex.tangentFrame_sheets`.
* `HigherTangle.TangSimplex.mem_verticalSpace_sheets`.
-/

namespace HigherTangle

open CategoryTheory HigherBord HigherCat

variable {m k l : ℕ} {K : Fin (m + k) → SimplexCategory}
  {A : Set ((Fin 0 → ℝ) × (Fin m → ℝ))} (hA : A.Finite) (hA1 : ∀ p ∈ A, ∀ i, |p.2 i| < 1)

/-- The transport at a point of parallel sheets reads off the last coordinates. -/
theorem TangSimplex.tangentFrame_sheets
    (x : (TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).M)
    (v : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) (j : Fin k) :
    (TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).tangentFrame x v j =
      v.2 (Fin.natAdd m j) := by
  have hP : (TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).complPath x =
      fun _ => 1 - (basePoint 0 m k).1 :=
    rfl
  change (ProjectionPath.transport
    ((TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).complPath x) (euclid 0 (m + k) v))
      (Sum.inr (Fin.natAdd m j)) = _
  rw [hP, ProjectionPath.transport_const (basePoint 0 m k).2.1.isIdempotentElem.one_sub]
  have h0 : ((basePoint 0 m k).1 (euclid 0 (m + k) v)) (Sum.inr (Fin.natAdd m j)) = 0 := by
    have h : (basePoint 0 m k).1 (euclid 0 (m + k) v) ∈ basePlane 0 m k :=
      Submodule.starProjection_apply_mem _ _
    exact h j
  simp [h0]
  rfl

/-- The vertical tangent vectors of parallel sheets are those with vanishing first coordinates. -/
theorem TangSimplex.mem_verticalSpace_sheets {x : Total 0 (m + k) l}
    (hx : x ∈ (TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).M)
    (u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) :
    u ∈ verticalSpace (TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).M x ↔
      ∀ i : Fin m, u.2 (Fin.castAdd k i) = 0 := by
  have h : tangentSpace (fibre (TangSimplex.sheets A hA hA1 k (fun i => (K i).len) l).M x.2.2)
      (euclid 0 (m + k) (x.1, x.2.1)) = fibrePointKer 0 m k :=
    tangentSpace_fibre_sheetSet hA _ _ _ (euclid_mem_fibre hx)
  rw [TangSimplex.tangentSpace_fibre_eq _ hx] at h
  have h' := (SetLike.ext_iff.1 h (euclid 0 (m + k) u)).trans (mem_fibrePointKer _)
  rw [mem_verticalPlane_iff, ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [h', fibrePointMap_apply]
  refine ⟨fun e i => congrFun (congrArg Prod.snd e) i, fun e => Prod.ext ?_ (funext e)⟩
  exact Subsingleton.elim _ _

end HigherTangle
