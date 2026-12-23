/-
Annuli with a product neighbourhood are properly embedded, two-sided surfaces.
-/
import Canon.Lemmas.Manifold3.CompressibleAnnulus
import Canon.Manifold3.EssentialSurface

/-!
# Annuli with a product neighbourhood

Let `c` be an open embedding of `(S¹ × [0, 1]) × ℝ` into a space `M`, and let `S` be the image of
the zero level `S¹ × [0, 1] × {0}`: an annulus in `M` with a product neighbourhood.  If `S` is
closed in `M`, it is a properly embedded surface: the charts of the product, carried along `c`,
are submanifold charts of `S`, of half-space type along the two boundary circles.  It is always
two-sided (`Manifold3.isTwoSided_range_of_isOpenEmbedding_real`).

## Main results

* `Manifold3.preimage_range_annulus`: the preimage of the annulus under `c` is the zero level.
* `Manifold3.isProperSubmanifold_range_annulus`: a closed annulus with a product neighbourhood is
  a proper `2`-dimensional submanifold.
-/

open Set Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

omit [TopologicalSpace M] in
/-- The preimage of the zero level of an injective map `c` of `X × ℝ` is the zero level. -/
theorem preimage_range_annulus {X : Type*} {c : X × ℝ → M} (hc : Function.Injective c) :
    c ⁻¹' (range fun y : X => c (y, 0)) = univ ×ˢ {(0 : ℝ)} := by
  ext ⟨y, v⟩
  constructor
  · rintro ⟨y', hy'⟩
    have h := congrArg Prod.snd (hc hy')
    simpa using h.symm
  · rintro ⟨-, hv⟩
    obtain rfl : v = 0 := hv
    exact ⟨y, rfl⟩

/-- **A closed annulus with a product neighbourhood is a properly embedded surface.**  If `c` is
an open embedding of `(S¹ × [0, 1]) × ℝ` into `M` whose zero level is closed in `M`, then the zero
level is a proper `2`-dimensional submanifold of `M`, with submanifold charts of half-space type
along its two boundary circles. -/
theorem isProperSubmanifold_range_annulus {c : (Circle × I) × ℝ → M} (hc : IsOpenEmbedding c)
    (hcl : IsClosed (range fun y : Circle × I => c (y, 0))) :
    TopManifold.IsProperSubmanifold 3 2 (range fun y : Circle × I => c (y, 0)) := by
  have h0 : TopManifold.IsProperSubmanifold 3 2
      (univ ×ˢ {(0 : ℝ)} : Set ((Circle × I) × ℝ)) :=
    TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      CompressibleAnnulus.exists_chart_circle_prod_unitInterval
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
  refine ⟨by norm_num, hcl, ?_⟩
  rintro _ ⟨y, rfl⟩
  rcases h0.2.2 (y, 0) (by simp) with h | h
  · refine Or.inl (TopManifold.HasFlatChartAt.of_isOpenEmbedding hc ?_)
    rw [preimage_range_annulus hc.injective]
    exact h
  · refine Or.inr (TopManifold.HasBoundaryChartAt.of_isOpenEmbedding hc ?_)
    rw [preimage_range_annulus hc.injective]
    exact h

end Manifold3
