import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow

/-!
# Charts of the model claspers in space

Affine charts of positive determinant, and the two charts at the ends of an edge along the first
axis: the translation by `-10` and the half turn `(a, b, c) ↦ (10 - a, c, b)`.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon.ClasperCharts

/-- Space as a type. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- An affine map of positive determinant is a smooth open embedding of an open set with positive
frames. -/
lemma affine_positive {U : Set Space3} (hU : IsOpen U) (c : Space3) (L : Space3 ≃L[ℝ] Space3)
    (hL : 0 < Matrix.det (Matrix.of fun i j => L (EuclideanSpace.single j 1) i)) :
    IsOpenEmbedding (U.domRestrict fun p => c + L p) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun p => c + L p) U ∧
      ∃ h : finrank ℝ Space3 = 3, ∀ p ∈ U, IsPositiveFrame
          ((standardOrientation 3).orient (c + L p))
        fun i => differential (𝓡 3) (𝓡 3) (fun q => c + L q) p
          (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) :=
  ⟨((L.toHomeomorph.trans (Homeomorph.addLeft c)).isOpenEmbedding).comp
      hU.isOpenEmbedding_subtypeVal,
    ((contDiff_const.add L.contDiff).contMDiff).contMDiffOn, finrank_euclideanSpace_fin,
    fun p _ => Skein.Closure.isPositiveFrame_affine c L hL _ p⟩

/-- The turn `(a, b, c) ↦ (-a, c, b)`. -/
def flipLinear : Space3 ≃L[ℝ] Space3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[-p 0, p 2, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun p => !₂[-p 0, p 2, p 1]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

/-- The turn in coordinates. -/
lemma flipLinear_apply (p : Space3) : flipLinear p = !₂[-p 0, p 2, p 1] := rfl

/-- The charts of the two ends of the edge. -/
def endChart : Fin 2 → Space3 → Space3
  | 0, p => !₂[-10, 0, 0] + ContinuousLinearEquiv.refl ℝ Space3 p
  | 1, p => !₂[10, 0, 0] + flipLinear p

/-- The left chart in coordinates. -/
lemma endChart_zero (p : Space3) : endChart 0 p = !₂[p 0 - 10, p 1, p 2] := by
  ext i; fin_cases i <;> simp [endChart] <;> ring

/-- The right chart in coordinates. -/
lemma endChart_one (p : Space3) : endChart 1 p = !₂[10 - p 0, p 2, p 1] := by
  ext i; fin_cases i <;> simp [endChart, flipLinear_apply] <;> ring

/-- Both charts at the ends are positive embeddings of every open set. -/
lemma endChart_positive {U : Set Space3} (hU : IsOpen U) (v : Fin 2) :
    IsOpenEmbedding (U.domRestrict (endChart v)) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ (endChart v) U ∧
      ∃ h : finrank ℝ Space3 = 3, ∀ p ∈ U, IsPositiveFrame
          ((standardOrientation 3).orient (endChart v p))
        fun i => differential (𝓡 3) (𝓡 3) (endChart v) p
          (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
  fin_cases v
  · exact affine_positive hU _ (.refl ℝ _) (by simp [Matrix.det_fin_three])
  · exact affine_positive hU _ flipLinear (by simp [Matrix.det_fin_three, flipLinear_apply])

end Canon.ClasperCharts

end
