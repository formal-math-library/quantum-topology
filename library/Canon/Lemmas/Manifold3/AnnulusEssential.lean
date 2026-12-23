/-
Annuli with a product neighbourhood that are essential surfaces.
-/
import Canon.Lemmas.Manifold3.AnnulusBoundaryIncompressible
import Canon.Lemmas.Manifold3.AnnulusCollar
import Canon.Lemmas.Manifold3.AnnulusIncompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressiblePath

/-!
# Essential annuli with a product neighbourhood

Let `c` be an open embedding of `(S¹ × [0, 1]) × ℝ` into a space `M`, and let `S` be the image of
the zero level `S¹ × [0, 1] × {0}`, an annulus with a product neighbourhood.  The annulus is an
essential surface of `M` as soon as

* it is closed in `M`: then it is a properly embedded surface
  (`Manifold3.isProperSubmanifold_range_annulus`), and it is two-sided
  (`Manifold3.isTwoSided_range_of_isOpenEmbedding_real`);
* a map of `M` to the circle restricts on each circle `S¹ × {u} × {0}` to a map of non-zero
  degree `n`, in the form `z ↦ zⁿ g(u)`: then its fundamental group injects into that of `M`
  (`Manifold3.isPi1Injective_range_of_circle_map`), so that the annulus is incompressible: a
  simple closed curve of it that bounds a disc of `M` bounds a disc of the annulus;
* one arc `{z₀} × [0, 1] × {0}` across the annulus is not homotopic, with fixed end points, to
  a path in the boundary of `M`: then it is boundary-incompressible
  (`Manifold3.exists_homotopic_boundary_path_range_annulus`).

## Main results

* `Manifold3.isEssentialSurface_range_annulus`: the criterion.
-/

open Set Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **An essential annulus.**  The zero level of an open embedding `c` of `(S¹ × [0, 1]) × ℝ` into
a 3-manifold `M` is an essential surface of `M` if it is closed in `M`, if some map `ρ` of `M` to
the circle is `z ↦ zⁿ g(u)` on the circle at the position `u` across the annulus, with `n ≠ 0`,
and if the arc across the annulus at one point `z₀` of the circle is not homotopic, with fixed end
points, to a path in the boundary of `M`. -/
theorem isEssentialSurface_range_annulus (hM : TopManifold.IsTopologicalManifold 3 M)
    {c : (Circle × I) × ℝ → M} (hc : IsOpenEmbedding c)
    (hcl : IsClosed (range fun y : Circle × I => c (y, 0)))
    (ρ : C(M, Circle)) {n : ℤ} (hn : n ≠ 0) (g : C(I, Circle))
    (hρ : ∀ (z : Circle) (u : I), ρ (c ((z, u), 0)) = z ^ n * g u) (z₀ : Circle)
    (H : ∀ β : Path (c ((z₀, 0), 0)) (c ((z₀, 1), 0)),
      range β ⊆ TopManifold.boundary 3 M → ¬ (annulusArc hc.continuous z₀).Homotopic β) :
    IsEssentialSurface (range fun y : Circle × I => c (y, 0)) := by
  have hj : IsEmbedding fun y : Circle × I => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hinc : IsLoopIncompressible (range fun y : Circle × I => c (y, 0)) :=
    (isPi1Injective_range_of_circle_map hj ρ hn g hρ).isLoopContractible
      |>.isLoopIncompressible_of_circle_prod (J := Set.Icc (0 : ℝ) 1) ordConnected_Icc
        ⟨hj.toHomeomorph.symm⟩
  have hS := isProperSubmanifold_range_annulus hc hcl
  exact ⟨hS, ⟨_, ((1 : Circle), (0 : I)), rfl⟩,
    fun _ => ⟨hinc, ((isBoundaryIncompressibleRel_boundary_iff hS).2
      (exists_homotopic_boundary_path_range_annulus hc z₀ H)
        ).isBoundaryIncompressible_of_isProperSubmanifold hS rfl⟩,
    fun h => absurd (isTwoSided_range_of_isOpenEmbedding_real hc) h, hM⟩

end Manifold3
