/-
Flat surfaces of numbers of discs are polyhedra.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.CommonTriangulation
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex

/-!
# Flat surfaces as polyhedra

The space of a list of tetrahedra is a compact polyhedron, and so are the points of given levels
about the flat discs in it.

## Main results

* `Manifold3.Hyperbolisation.isCompactPolyhedron_levels`.
-/

open Set Geometry NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

namespace Manifold3.Hyperbolisation

variable {d : ℕ × List (List ℕ)}

/-- The space of a list is a compact polyhedron. -/
theorem isCompactPolyhedron_tetrahedraSpace :
    SimplicialComplex.IsCompactPolyhedron (tetrahedraSpace d : Set (Fin (d.1 + 1) → ℝ)) :=
  ⟨_, finite_faces_spanComplex, space_spanComplex_members⟩

/-- The points of the tetrahedra whose level at one of their discs lies in given closed intervals
form a compact polyhedron. -/
theorem isCompactPolyhedron_levels {N : ℕ} {τ : Type} [Finite τ] (V : τ → Fin 4 → Fin N)
    (x : τ × Fin 10 → ℕ) (lo hi : τ → Fin 7 → ℕ → ℝ) :
    SimplicialComplex.IsCompactPolyhedron (⋃ t, placeMap V t '' {y | y ∈ stdSimplex ℝ (Fin 4) ∧
      ∃ k j, j < x (t, k.castLE (by norm_num)) ∧
        discLevel x t k y ∈ Icc (lo t k j) (hi t k j)}) := by
  classical
  refine Canon.GluingSpines.isCompactPolyhedron_iUnion fun t => ?_
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
  let u : (Fin 4 → ℝ) →ᴬ[ℝ] ℝ := (∑ b, p b).toContinuousAffineMap
  let lev : Fin 7 → (Fin 4 → ℝ) →ᴬ[ℝ] ℝ := fun k =>
    (∑ b, discWeight x t k b • p b).toContinuousAffineMap
  let cst : ℝ → (Fin 4 → ℝ) →ᴬ[ℝ] ℝ := fun r => ContinuousAffineMap.const ℝ (Fin 4 → ℝ) r
  have hu : ∀ y : Fin 4 → ℝ, u y = ∑ b, y b := fun y => by simp [u, p]
  have hlev : ∀ k (y : Fin 4 → ℝ), lev k y = discLevel x t k y := fun k y => by
    rw [discLevel_eq_sum]
    simp [lev, p, mul_comm]
  let L : (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) → Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ) :=
    fun q => Finset.univ.image (fun b => (p b).toContinuousAffineMap) ∪ {u - cst 1, cst 1 - u,
      lev q.1 - cst (lo t q.1 q.2), cst (hi t q.1 q.2) - lev q.1}
  have hmem : ∀ q y, y ∈ Canon.halfSpaceInter (L q) ↔ y ∈ stdSimplex ℝ (Fin 4) ∧
      discLevel x t q.1 y ∈ Icc (lo t q.1 q.2) (hi t q.1 q.2) := by
    intro q y
    simp only [Canon.halfSpaceInter, L, mem_ofPred_eq, Finset.forall_mem_union,
      Finset.forall_mem_image, Finset.mem_univ, forall_true_left, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, stdSimplex, mem_Icc]
    simp only [cst, ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, hu, hlev, ContinuousLinearMap.coe_toContinuousAffineMap]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨⟨fun b => @h0 b, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      exact ⟨fun b => h0 b, by linarith, by linarith, by linarith, by linarith⟩
  have he : {y | y ∈ stdSimplex ℝ (Fin 4) ∧ ∃ k j, j < x (t, k.castLE (by norm_num)) ∧
      discLevel x t k y ∈ Icc (lo t k j) (hi t k j)} = ⋃ q, Canon.halfSpaceInter (L q) := by
    ext y
    simp only [mem_iUnion, hmem, mem_ofPred_eq]
    exact ⟨fun ⟨hy, k, j, hj, h⟩ => ⟨⟨k, j, hj⟩, hy, h⟩,
      fun ⟨⟨k, j⟩, hy, h⟩ => ⟨hy, k, j, j.2, h⟩⟩
  rw [he, image_iUnion]
  refine Canon.GluingSpines.isCompactPolyhedron_iUnion fun q =>
    Canon.GluingSpines.isCompactPolyhedron_image
      (Canon.GluingSpines.isCompactPolyhedron_halfSpaceInter _ ?_) ?_
  · exact (isCompact_stdSimplex ℝ (Fin 4)).isBounded.subset fun y hy => ((hmem q y).1 hy).1
  · exact Canon.isPiecewiseAffineOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap (placeMap V t)).toContinuousAffineMap _

end Manifold3.Hyperbolisation
