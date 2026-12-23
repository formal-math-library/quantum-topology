/-
The boundary of the tubular neighbourhood of the Möbius band is an incompressible annulus.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.MoebiusRetract

/-!
# The boundary of the tubular neighbourhood of the Möbius band is an incompressible annulus

The surface `Manifold3.moebiusDouble` of the open solid torus `ℂ × Circle` is the image of
`ℝ × Circle` under `(r, u) ↦ ((r + i) u, u²)`.  This map is an embedding: the functions
`(ζ, w) ↦ (ζ - conj ζ * w) / (2 i)` and `(ζ, w) ↦ re (ζ * conj ((ζ - conj ζ * w) / (2 i)))` of
the solid torus take the values `u` and `r` at the point `((r + i) u, u²)`.  So the surface is an
open annulus, on which a null-homotopic simple closed curve bounds a disc; as the surface is
injective on fundamental groups, the boundary circle of every compressing disc of it bounds a
disc in it.

## Main statements

* `Manifold3.isEmbedding_moebiusDoubleParam`: the parametrisation is an embedding.
* `Manifold3.isLoopIncompressible_moebiusDouble`: the surface satisfies the loop condition of
  incompressibility.
-/

open Set Topology

namespace Manifold3

/-- The parametrisation `(r, u) ↦ ((r + i) u, u²)` of the boundary of the tubular neighbourhood
of the Möbius band is an embedding of the open annulus `ℝ × Circle` into the open solid torus. -/
theorem isEmbedding_moebiusDoubleParam :
    IsEmbedding fun p : ℝ × Circle => ((((p.1 : ℂ) + Complex.I) * (p.2 : ℂ)), p.2 ^ 2) := by
  refine IsEmbedding.of_comp (g := fun q : ℂ × Circle =>
    ((q.1 * (starRingEnd ℂ) ((q.1 - (starRingEnd ℂ) q.1 * (q.2 : ℂ)) / (2 * Complex.I))).re,
      (q.1 - (starRingEnd ℂ) q.1 * (q.2 : ℂ)) / (2 * Complex.I))) (by fun_prop) (by fun_prop) ?_
  have hcomp : ((fun q : ℂ × Circle =>
      ((q.1 * (starRingEnd ℂ) ((q.1 - (starRingEnd ℂ) q.1 * (q.2 : ℂ)) / (2 * Complex.I))).re,
        (q.1 - (starRingEnd ℂ) q.1 * (q.2 : ℂ)) / (2 * Complex.I))) ∘
      fun p : ℝ × Circle => ((((p.1 : ℂ) + Complex.I) * (p.2 : ℂ)), p.2 ^ 2)) =
      Prod.map id (Subtype.val : Circle → ℂ) := by
    funext ⟨r, u⟩
    have hu : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    have h : (((r : ℂ) + Complex.I) * (u : ℂ) -
        (starRingEnd ℂ) (((r : ℂ) + Complex.I) * (u : ℂ)) * ((u ^ 2 : Circle) : ℂ)) /
          (2 * Complex.I) = (u : ℂ) := by
      rw [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Circle.coe_pow, pow_two,
        mul_assoc, ← mul_assoc ((starRingEnd ℂ) (u : ℂ)), hu, one_mul]
      field_simp
      ring
    have h' : (((r : ℂ) + Complex.I) * (u : ℂ) * (starRingEnd ℂ) (u : ℂ)).re = r := by
      rw [mul_assoc, mul_comm (u : ℂ), hu, mul_one]
      simp
    refine Prod.ext ?_ ?_
    · change (((r : ℂ) + Complex.I) * (u : ℂ) * (starRingEnd ℂ) ((((r : ℂ) + Complex.I) * (u : ℂ) -
        (starRingEnd ℂ) (((r : ℂ) + Complex.I) * (u : ℂ)) * ((u ^ 2 : Circle) : ℂ)) /
          (2 * Complex.I))).re = r
      rw [h, h']
    · exact h
  rw [hcomp]
  exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal

/-- The boundary `moebiusDouble` of the tubular neighbourhood of the Möbius band in the open
solid torus satisfies the loop condition of incompressibility: it is an open annulus which is
injective on fundamental groups, so that the boundary circle of every embedded disc of the solid
torus that meets the surface exactly in this circle bounds a disc in the surface. -/
theorem isLoopIncompressible_moebiusDouble : IsLoopIncompressible moebiusDouble :=
  isPi1Injective_moebiusDouble.isLoopContractible.isLoopIncompressible_of_circle_prod
    (J := univ) ordConnected_univ
    ⟨(isEmbedding_moebiusDoubleParam.toHomeomorph.symm.trans (Homeomorph.prodComm ℝ Circle)).trans
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.Set.univ ℝ).symm)⟩

end Manifold3
