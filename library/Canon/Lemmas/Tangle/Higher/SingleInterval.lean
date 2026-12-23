import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Framed tangles with a single interval in the first direction

A family of framed tangles at a level with a single interval in the first box direction is empty
or lies over every point of its family of boxes, so that it is empty exactly when one of its
pullbacks along the maps of `Δ` is.  Being empty is therefore constant on the connected
components of such a level.  Without delooping directions the level contains the empty tangle
and the framed point, so that it is not weakly contractible.

## Main results

* `HigherTangle.Tang.map_M_eq_empty_iff`: a family of framed tangles with a single interval in
  the first direction is empty exactly when its pullback along a map of `Δ` is.
* `HigherTangle.Tang.not_isWeakEquivalence_toUnit_of_len_eq_zero`: without delooping directions
  a level with a single interval in the first direction is not weakly contractible.
-/

open CategoryTheory Opposite Simplicial CartesianMonoidalCategory

namespace HigherTangle

open HigherBord

variable {r e n : ℕ}

/-- A family of framed tangles at a level with a single interval in the first box direction is
empty exactly when its pullback along a map of `Δ` is. -/
theorem Tang.map_M_eq_empty_iff (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (i : Fin (e + n))
    (hi : (i : ℕ) = 0) (hK : (K.unop i).len = 0) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : ((Tang r e n).obj K).obj L) :
    (((Tang r e n).obj K).map f σ).M = ∅ ↔ σ.M = ∅ := by
  have hk : (K.unop ⟨0, i.pos⟩).len = 0 := by
    rw [show (⟨0, i.pos⟩ : Fin (e + n)) = i from Fin.ext hi.symm]
    exact hK
  exact PBordSimplex.spatial_M_eq_empty_iff σ.toPBordSimplex i.pos hk f.unop.toOrderHom

/-- Without delooping directions a level of the space of framed tangles with a single interval
in the first direction is not weakly contractible: being empty is constant along its edges, and
the empty tangle and the framed point are vertices of it. -/
theorem Tang.not_isWeakEquivalence_toUnit_of_len_eq_zero (r : ℕ)
    (K : (Fin (0 + n) → SimplexCategory)ᵒᵖ) (i : Fin (0 + n)) (hi : (i : ℕ) = 0)
    (hK : (K.unop i).len = 0) :
    ¬ HigherCat.IsWeakEquivalence (toUnit ((Tang r 0 n).obj K)) := by
  intro hW
  have hinj := (HigherCat.IsWeakEquivalence.bijective_mapπ₀ hW).1
  let φ : SSet.π₀ ((Tang r 0 n).obj K) → Prop :=
    SSet.π₀.lift (fun σ => σ.M = ∅) fun σ τ ed =>
      (congrArg (fun ρ : TangSimplex r 0 n (fun j => (K.unop j).len) 0 => ρ.M = ∅)
        ed.src_eq.symm).trans
        ((propext ((Tang.map_M_eq_empty_iff K i hi hK (SimplexCategory.δ 1).op ed.edge).trans
          (Tang.map_M_eq_empty_iff K i hi hK (SimplexCategory.δ 0).op ed.edge).symm)).trans
        (congrArg (fun ρ : TangSimplex r 0 n (fun j => (K.unop j).len) 0 => ρ.M = ∅)
          ed.tgt_eq))
  have h01 : SSet.π₀.mk (X := (Tang r 0 n).obj K)
      (TangSimplex.empty r fun _ => standardIntervals _ 0) =
        SSet.π₀.mk (TangSimplex.point r 0 n _ 0) :=
    hinj (congrArg SSet.π₀.mk
      (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _))
  have hφ : ((TangSimplex.empty r fun j : Fin (0 + n) =>
      standardIntervals (K.unop j).len 0).M = ∅) =
        ((TangSimplex.point r 0 n (fun j => (K.unop j).len) 0).M = ∅) := congrArg φ h01
  obtain ⟨x, hx⟩ := TangSimplex.point_M_nonempty (e := 0) (n := n)
    (k := fun j => (K.unop j).len) r 0 fun j hj => absurd hj (Nat.not_lt_zero _)
  rw [hφ.mp rfl] at hx
  exact hx

end HigherTangle
