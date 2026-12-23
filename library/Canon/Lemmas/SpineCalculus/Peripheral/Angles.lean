/-
Displacements of peripheral cycles in terms of angles on the truncation triangles.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Displacement

/-!
# Displacements of peripheral cycles

A map of the boundary to the circle has angles on every truncation triangle.  The displacement of
a peripheral cycle is the sum of its fluxes, weighted by the angles at the midpoints of the sides.

## Main results

* `SpineCalculus.exists_lift_of_starConvex`: angles on a starlike set.
* `SpineCalculus.displacementOn_peripheralChain`: the displacement in terms of fluxes and angles.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology Simplicial Opposite CategoryTheory
open Finset

universe u

namespace SpineCalculus

/-- Angles of a map of a starlike set to the circle. -/
theorem exists_lift_of_starConvex {n : ℕ} {A : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    (hA : StarConvex ℝ c A) (hc : c ∈ A) (g : C(A, Circle)) :
    ∃ θ : C(A, ℝ), ∀ x, Circle.exp (θ x) = g x := by
  have := hA.contractibleSpace ⟨c, hc⟩
  have h : g.Nullhomotopic := by simpa using (id_nullhomotopic A).comp_right g
  exact Circle.exists_lift_of_nullhomotopic g h

/-- Angles of a map of a truncation triangle to the circle. -/
theorem exists_lift_trianglePoints (a : Fin 4) (g : C(trianglePoints a, Circle)) :
    ∃ θ : C(trianglePoints a, ℝ), ∀ x, Circle.exp (θ x) = g x :=
  exists_lift_of_starConvex ((convex_trianglePoints a).starConvex (centreDot a).2)
    (centreDot a).2 g

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {S : Set M}

/-- The displacement of the chain of a cycle of fluxes, from angles on the truncation triangles. -/
theorem displacementOn_peripheralChain (hI : ∀ t a, T.ideal t a) (hS : ∀ p, surfaceMap T p ∈ S)
    (hTS : T.truncationSurface = S)
    (ℓ : C(S, Circle)) (θ : ∀ (_ : T.Tet) (a : Fin 4), C(trianglePoints a, ℝ))
    (hθ : ∀ t a x, Circle.exp (θ t a x) = ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hS _⟩)
    (φ : T.peripheralCycles) :
    displacementOn ℓ (chainClass S (T.peripheralChain (ContinuousMap.id M) φ.1)) =
      ∑ t, ∑ a, ∑ b, φ.1 t a b * (θ t a (midDot a b) / (2 * Real.pi)) := by
  subst hTS
  have hspoke (t a b) : displacementOn ℓ (spoke T t a b) =
      (θ t a (midDot a b) - θ t a (centreDot a)) / (2 * Real.pi) := by
    refine (displacementOn_single ℓ _ (toMap_triangleSimplex_mem hI t a _)
      ((θ t a).comp (affineIn ![centreDot a, midDot a b])) fun s => ?_).trans ?_
    · exact (hθ t a _).trans (congrArg ℓ (Subtype.ext
        (congrArg (fun g : C(_, M) => g s) (SingularSimplex.toMap_ofMap
          ((triangleMap T t a).comp (affineIn ![centreDot a, midDot a b])))).symm))
    · have h1 : affineIn ![centreDot a, midDot a b] (stdSimplex.vertex 1) = midDot a b := by
        refine Subtype.ext (funext fun d => ?_)
        show SingularSimplex.affine (fun i => (![centreDot a, midDot a b] i).1) _ d = _
        simp [SingularSimplex.affine_apply, Fin.sum_univ_two]
      have h0 : affineIn ![centreDot a, midDot a b] (stdSimplex.vertex 0) = centreDot a := by
        refine Subtype.ext (funext fun d => ?_)
        show SingularSimplex.affine (fun i => (![centreDot a, midDot a b] i).1) _ d = _
        simp [SingularSimplex.affine_apply, Fin.sum_univ_two]
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h1, h0]
  rw [chainClass_peripheralChain hI, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum]
  have h0 : ∑ b, (φ.1 t a b : ℝ) * (θ t a (centreDot a) / (2 * Real.pi)) = 0 := by
    rw [← sum_mul, ← Int.cast_sum, φ.2.2.1, Int.cast_zero, zero_mul]
  rw [← sub_zero (∑ b, _ * (θ t a (midDot a b) / _)), ← h0, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, hspoke, zsmul_eq_mul]
  ring

end SpineCalculus

end
