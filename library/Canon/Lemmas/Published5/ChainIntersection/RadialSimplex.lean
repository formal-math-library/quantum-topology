/-
Radial simplices of the 3-sphere.
-/
import Canon.Lemmas.Knot.Blanchfield.GeneralPosition

/-!
# Radial simplices of the 3-sphere

The radial projection of an affine simplex of `ℝ⁴` that misses the origin is a smooth singular
simplex of the 3-sphere.  Its faces are of the same kind.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Metric RadialStraightening
open scoped Manifold

noncomputable section

namespace Published5.ChainIntersection

/-- The radial projection of the affine simplex with vertices `u`. -/
def radialSimplex {n : ℕ} (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ x : stdSimplex ℝ (Fin (n + 1)), ∑ i, x.1 i • u i ≠ 0) :
    (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋n⦌ :=
  SingularSimplex.ofMap ⟨fun x => ⟨radial (∑ i, x.1 i • u i), by
      have hx : ‖∑ i, x.1 i • u i‖ ≠ 0 := norm_ne_zero_iff.2 (h x)
      simp [radial, norm_smul, inv_mul_cancel₀ hx]⟩,
    Continuous.subtype_mk (by
      have hc : Continuous fun x : stdSimplex ℝ (Fin (n + 1)) => ∑ i, x.1 i • u i :=
        continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
      exact (hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hc) _⟩

/-- The points of a radial simplex. -/
theorem radialSimplex_apply {n : ℕ} (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ x : stdSimplex ℝ (Fin (n + 1)), ∑ i, x.1 i • u i ≠ 0)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋n⦌)
      (radialSimplex u h) x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radial (∑ i, x.1 i • u i) :=
  rfl

/-- A radial simplex is smooth. -/
theorem isSmoothOnSimplex_radialSimplex {n : ℕ} (u : Fin (n + 1) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ x : stdSimplex ℝ (Fin (n + 1)), ∑ i, x.1 i • u i ≠ 0) :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) n
      fun x => (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (op ⦋n⦌) (radialSimplex u h) x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 :=
  isSmoothOnSimplex_radial u _ h (radialSimplex_apply u h)

/-- The faces of a radial simplex. -/
theorem δ_radialSimplex {n : ℕ} (u : Fin (n + 2) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ x : stdSimplex ℝ (Fin (n + 2)), ∑ i, x.1 i • u i ≠ 0) (i : Fin (n + 2))
    (h' : ∀ x : stdSimplex ℝ (Fin (n + 1)), ∑ j, x.1 j • (u ∘ i.succAbove) j ≠ 0) :
    (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).δ i
      (radialSimplex u h) = radialSimplex (u ∘ i.succAbove) h' := by
  rw [radialSimplex, SingularSimplex.δ_ofMap]
  congr 1
  exact ContinuousMap.ext fun x => Subtype.ext
    (congrArg radial (SingularSimplex.affine_map u i.succAbove x))

/-- A simplex of the sphere is determined by the directions of its points. -/
theorem eq_of_sameRay {n : ℕ}
    {σ τ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋n⦌}
    {v : stdSimplex ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin 4)} (hv : ∀ x, v x ≠ 0)
    (hσ : ∀ x, SameRay ℝ (TopCat.toSSetObjEquiv
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋n⦌) σ x :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 (v x))
    (hτ : ∀ x, SameRay ℝ (TopCat.toSSetObjEquiv
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (op ⦋n⦌) τ x :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 (v x)) : σ = τ := by
  refine SingularSimplex.ext_toMap fun x => Subtype.ext ?_
  have key : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, SameRay ℝ u.1 (v x) →
      u.1 = radial (v x) := fun u hu => by
    have hu1 : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
    have h := (sameRay_iff_inv_norm_smul_eq_of_ne (norm_ne_zero_iff.1 (by rw [hu1]; simp))
      (hv x)).1 hu
    rwa [hu1, inv_one, one_smul] at h
  exact (key _ (hσ x)).trans (key _ (hτ x)).symm

end Published5.ChainIntersection
