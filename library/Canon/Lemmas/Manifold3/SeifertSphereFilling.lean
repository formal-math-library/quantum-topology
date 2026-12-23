/-
The Seifert manifolds over a sphere with holes are Dehn fillings of the product with the circle.
-/
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.HoledAnnulus

/-!
# Seifert manifolds over a sphere with holes

Over a sphere with holes the orientable circle bundle is the product with the circle, and the
Seifert manifold `M(0, b; α₁/β₁, …, α_k/β_k)` is the Dehn filling of this product along `k` of its
boundary tori with the slopes `α_i/β_i`.

## Main results

* `Manifold3.isSeifertManifold_zero_iff`
-/

open Set Topology

namespace Manifold3

/-- The tori over the boundary circles lie in the boundary. -/
theorem boundaryTorus_subset_boundary (n : ℕ) (i : Fin (n + 2)) :
    boundaryTorus n i ⊆ TopManifold.boundary 3 (holedAnnulus n × Circle) := by
  rw [HoledAnnulus.boundary_prod_circle]
  refine Fin.cases (fun x hx => Or.inl ?_)
    (Fin.cases (fun x hx => Or.inr (Or.inl ?_)) fun j => ?_) i
  · exact (HoledAnnulus.boundaryTorus_outer n).le hx
  · exact (HoledAnnulus.boundaryTorus_inner n).le hx
  · rintro x ⟨u, hu⟩
    refine Or.inr (Or.inr ⟨j, ?_⟩)
    rw [← hu]
    show ‖holeCentre n j + ((1 / (4 * n) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) - holeCentre n j‖ = _
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact Real.norm_of_nonneg (HoledAnnulus.radius_pos j).le

/-- **Seifert manifolds over a sphere with holes.**  The space `X` is `M(0, b; r)` exactly when it
is obtained from the product of a sphere with holes and the circle by Dehn filling, along the first
boundary tori, with the slopes `r`.  Less than two slopes are filled up by slopes `0`, each of which
closes a hole of the sphere. -/
theorem isSeifertManifold_zero_iff (b : ℕ) (r : List ℚ) (X : Type) [TopologicalSpace X] :
    IsSeifertManifold 0 b r X ↔
      IsDehnFilling (holedAnnulus (b + (r.length - 2)) × Circle)
        (fun i : Fin (r.length - 2 + 2) =>
          boundaryTorus (b + (r.length - 2)) (i.castLE (by omega)))
        (fun i => slopeCurve (boundaryCircle (b + (r.length - 2)) (i.castLE (by omega)))
          (r.getD i 0)) X := by
  have hglue : ∀ x x' : holedAnnulus (b + (r.length - 2)) × Circle,
      ¬ genusGluing 0 (r.length - 2 + 2 + b) x x' := by
    rintro x x' ⟨i, i', u, t, -, h⟩
    rw [if_pos le_rfl] at h
    obtain ⟨⟨j, h | h⟩, -⟩ := h <;> omega
  constructor
  · rintro ⟨Y, _, j, f, ⟨g, hg⟩, hf, hker⟩
    have hinj : Function.Injective f := fun y y' h => ((hker y y').1 h).resolve_right
      fun ⟨x, x', h, _⟩ => hglue x x' h
    exact (IsDehnFillingVia.isDehnFilling_of_subset_boundary ⟨g, hg⟩
      (HoledAnnulus.isTopologicalManifold_prod_circle _)
      fun i => boundaryTorus_subset_boundary _ _).of_homeomorph_right
        ((isHomeomorph_iff_isQuotientMap_injective.2 ⟨hf, hinj⟩).homeomorph f)
  · rintro ⟨-, -, j, hj⟩
    exact ⟨X, _, j, id, hj, IsQuotientMap.id, fun y y' => ⟨Or.inl, fun h => h.resolve_right
      fun ⟨x, x', h, _⟩ => hglue x x' h⟩⟩

end Manifold3
