/-
A fibre chart centred at a point of the base in which a given direction is not vertical.
-/
import Canon.Lemmas.Skein.Fibred.AffineChart
import Canon.Lemmas.Skein.Fibred.Fragmentation
import Canon.Lemmas.Skein.OrientedBall
import Canon.Diagram.Plane

/-!
# Fibre charts turned by a quarter

* `Skein.Fibred.quarterRot`: the rotation `(x, y) ↦ (y, -x)` of the plane, as a linear isometry.
* `Skein.Fibred.IsFibreChart.exists_turned`: given a fibre chart over a chart `e` of the base, a
  point `x₀` of the plane and a nonzero vector `v`, there is a fibre chart over a chart `e'`
  with the same domain which is `e` followed by a direct isometry of the plane taking `x₀` to
  the origin and `v` to a vector whose first coordinate does not vanish.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open Diagram

/-- The rotation `(x, y) ↦ (y, -x)` of the plane by a quarter turn, as a linear isometry. -/
def quarterRot : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z 1, -z 0]
  map_add' a b := by
    ext k
    fin_cases k
    · simp
    · simp [add_comm]
  map_smul' r a := by
    ext k
    fin_cases k <;> simp
  invFun z := !₂[-z 1, z 0]
  left_inv z := by
    ext k
    fin_cases k <;> simp
  right_inv z := by
    ext k
    fin_cases k <;> simp
  norm_map' z := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

/-- The quarter rotation sends `(x, y)` to `(y, -x)`. -/
theorem quarterRot_apply (z : EuclideanSpace ℝ (Fin 2)) : quarterRot z = !₂[z 1, -z 0] :=
  rfl

/-- The inverse of the quarter rotation sends `(x, y)` to `(-y, x)`. -/
theorem quarterRot_symm_apply (z : EuclideanSpace ℝ (Fin 2)) :
    quarterRot.symm z = !₂[-z 1, z 0] :=
  rfl

/-- The quarter rotation preserves the determinant of two vectors. -/
theorem planeDet_quarterRot (a b : EuclideanSpace ℝ (Fin 2)) :
    planeDet (quarterRot a) (quarterRot b) = planeDet a b := by
  simp only [planeDet, quarterRot_apply]
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A fibre chart in which a given direction is not vertical.**  Given a fibre chart over the
chart `e` of the base, a point `x₀` of the plane and a nonzero vector `v`, there are a fibre
chart over a chart `e'` with the same domain and a linear isometry `L` of the plane which
preserves determinants such that `e' = L (e - x₀)` and the first coordinate of `L v` does not
vanish. -/
theorem IsFibreChart.exists_turned {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) (x₀ : EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) :
    ∃ (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ' : EuclideanSpace ℝ (Fin 3) → M)
      (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsFibreChart o p e' ψ' ∧ e'.source = e.source ∧ (∀ y ∈ e.source, e' y = L (e y - x₀)) ∧
        (∀ a b, planeDet (L a) (L b) = planeDet a b) ∧ L v 0 ≠ 0 := by
  have h₁ := h.translate x₀
  have hsrc₁ : (e.transHomeomorph (Homeomorph.addRight (-x₀))).source = e.source := rfl
  have he₁ : ∀ y, e.transHomeomorph (Homeomorph.addRight (-x₀)) y = e y - x₀ := fun y => by
    rw [sub_eq_add_neg]
    rfl
  by_cases hv0 : v 0 = 0
  · -- the tangent is vertical: turn the chart by a quarter
    have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext k
      fin_cases k
      · exact hv0
      · exact hv1
    have hB : Reidemeister.shadowL (quarterTurn (EuclideanSpace.single 2 1)) = 0 := by
      rw [quarterTurn_apply]
      ext k
      fin_cases k <;> simp [Reidemeister.shadowL]
    have hdet :
        0 < (quarterTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
      have h1 : ((quarterTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = quarterTurnLin := by
        ext q : 1
        rfl
      change 0 < LinearMap.det ((quarterTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      rw [h1, det_quarterTurnLin]
      exact one_pos
    obtain ⟨e', he'⟩ := h₁.exists_comp_affine quarterTurn hB hdet 0 one_pos
    -- the inverse of the new chart is the inverse of the old one after a quarter turn
    have hsymm : ∀ z : EuclideanSpace ℝ (Fin 2), e'.symm z =
        (e.transHomeomorph (Homeomorph.addRight (-x₀))).symm (quarterRot.symm z) := by
      intro z
      have h2 := he'.proj !₂[z 0, z 1, 0]
      have h3 := h₁.proj ((0 : EuclideanSpace ℝ (Fin 3)) + (1 : ℝ) • quarterTurn !₂[z 0, z 1, 0])
      have h4 : (!₂[(!₂[z 0, z 1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 0,
          (!₂[z 0, z 1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) =
            z := by
        ext k
        fin_cases k <;> simp
      rw [h4] at h2
      rw [← h2, h3]
      congr 1
      rw [zero_add, one_smul, quarterTurn_apply, quarterRot_symm_apply]
      ext k
      fin_cases k <;> simp
    have htgt : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ e'.target := fun z => by
      rw [he'.target_eq]
      exact mem_univ z
    have htgt₁ : ∀ z : EuclideanSpace ℝ (Fin 2),
        z ∈ (e.transHomeomorph (Homeomorph.addRight (-x₀))).target := fun z => by
      rw [h₁.target_eq]
      exact mem_univ z
    have hmem : ∀ y ∈ e.source, y ∈ e'.source ∧ e' y = quarterRot (e y - x₀) := by
      intro y hy
      have h2 := hsymm (quarterRot (e y - x₀))
      rw [LinearIsometryEquiv.symm_apply_apply, ← he₁,
        (e.transHomeomorph (Homeomorph.addRight (-x₀))).left_inv (hsrc₁ ▸ hy)] at h2
      constructor
      · rw [← h2]
        exact e'.map_target (htgt _)
      · rw [← he₁]
        conv_lhs => rw [← h2]
        exact e'.right_inv (htgt _)
    refine ⟨e', _, quarterRot, he', ?_, fun y hy => (hmem y hy).2, planeDet_quarterRot, ?_⟩
    · ext y
      constructor
      · intro hy
        have h2 := hsymm (e' y)
        rw [e'.left_inv hy] at h2
        rw [h2, ← hsrc₁]
        exact (e.transHomeomorph (Homeomorph.addRight (-x₀))).map_target (htgt₁ _)
      · exact fun hy => (hmem y hy).1
    · rw [quarterRot_apply]
      simpa using hv1
  · exact ⟨_, _, LinearIsometryEquiv.refl ℝ _, h₁, hsrc₁, fun y _ => he₁ y, fun a b => rfl, hv0⟩

end Skein.Fibred
