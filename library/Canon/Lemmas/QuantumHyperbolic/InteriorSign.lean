/-
The sign of a tetrahedron read at any of its interior points.
-/
import Canon.Lemmas.QuantumHyperbolic.SignPattern

/-!
# The sign of a tetrahedron at an interior point

Whether a tetrahedron is positive is defined at its barycentre; when signs of the tetrahedra
cancel across the faces it can be read at any other interior point.

## Main results

* `QuantumHyperbolic.ofSimplex_interior_eq_iff`: the class at an interior point is that of the
  orientation exactly for a positive tetrahedron.
-/

noncomputable section

open AlgebraicTopology Set TuraevViro

namespace QuantumHyperbolic

open SignPattern

variable {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) {ε : T.tri.Tet → Bool}

/-- **The sign at an interior point**: the class of a tetrahedron there is the orientation
exactly when the tetrahedron is positive. -/
theorem ofSimplex_interior_eq_iff [T2Space W] [PreconnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (μ : TopManifold.ROrientation ℤ 3 W)
    (hε : Cancels T ε) (t : T.tri.Tet) {x : stdSimplex ℝ (Fin 4)} (hx : ∀ a, 0 < x.1 a) :
    relativeHomology.ofSimplex ℤ univ ({T.simplex t x}ᶜ : Set W) (subset_univ _) 3 (T.simplex t) =
      (μ.toFun (T.simplex t x)).val ↔ IsPositive T μ t := by
  have hchart : ∀ y : W, ∃ e : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)),
      y ∈ e.source := fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  have hμ : IsLocallyConsistent ℤ 3 fun y => (μ.toFun y).val := μ.isLocallyConsistent
  have hne : ∀ y, -(μ.toFun y).val ≠ (μ.toFun y).val := fun y => by
    obtain ⟨e, he⟩ := hchart y
    exact TopManifold.LocalOrientation.neg_val_ne e he (μ.toFun y)
  have hfam := family_simplex T hε t hx
  have hc := family_centre T hε t
  have hp : IsPositive T μ t ↔ centreClass T t = (μ.toFun (centre T t)).val := Iff.rfl
  rw [hp]
  rcases ofSimplex_eq_or_neg T μ t with h | h
  · refine iff_of_true ?_ h
    cases he : ε t <;> simp [sgnInt, he, h] at hfam hc
    · have e := IsLocallyConsistent.eq_of_eq hchart (isLocallyConsistent_family T ε) hμ.neg hc
        (T.simplex t x)
      rw [hfam] at e
      exact neg_injective e
    · exact hfam.symm.trans (IsLocallyConsistent.eq_of_eq hchart
        (isLocallyConsistent_family T ε) hμ hc (T.simplex t x))
  · refine iff_of_false ?_ (by rw [h]; exact hne _)
    cases he : ε t <;> simp [sgnInt, he, h] at hfam hc
    · have e := IsLocallyConsistent.eq_of_eq hchart (isLocallyConsistent_family T ε) hμ hc
        (T.simplex t x)
      rw [hfam] at e
      exact fun e' => hne _ (by rw [e'] at e; exact e)
    · have e := hfam.symm.trans (IsLocallyConsistent.eq_of_eq hchart
        (isLocallyConsistent_family T ε) hμ.neg hc (T.simplex t x))
      rw [e]
      exact hne _

end QuantumHyperbolic

end
