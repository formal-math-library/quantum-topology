/-
The Kauffman bracket skein algebra of a closed surface of genus at least two has no zero
divisors: the contract of the pants model, discharged.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeBox
import Canon.Lemmas.Skein.ClosedDomain.ConeMinimal
import Canon.Lemmas.Skein.ClosedDomain.ConeTwist
import Canon.Lemmas.Skein.ClosedDomain.Growth
import Canon.Lemmas.Surface.IdealRealization.PantsModel

/-!
# A closed surface of each genus `g ≥ 2` whose skein algebra has no zero divisors

For every `g ≥ 2` the pants model `Surface.PantsPattern.exists_pantsModel` is a closed connected
oriented surface of genus `g`, cut by a smooth triangulation whose sides are those of a pants
pattern.  The contract `Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern` derives leading
terms of lifts, hence the absence of zero divisors, of its skein algebra from five facts on the
normal curves of the triangulation, and all five are theorems:

* a normal curve with coordinates in the triangular cone is a multicurve
  (`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`);
* its coordinates are least in its isotopy class
  (`Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone`) and its
  key is an invariant of the class
  (`Surface.IdealTriangulation.IsNormalCurve.coneKey_eq_of_triangularCone`);
* the key determines the class of the curve (`Skein.curveClass_image_val_eq_of_coneKey`);
* finitely many curves are moved into the cone by one automorphism of the skein algebra, a
  product of Dehn twists about the curves of the pattern
  (`Skein.SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors`).

## Main results

* `Skein.SkeinAlgebra.exists_leadingLift_of_two_le`: over a commutative domain and at `A = w⁻²`,
  some closed oriented surface of genus `g ≥ 2` has a skein algebra with leading terms of lifts.
* `Skein.SkeinAlgebra.exists_noZeroDivisors_of_two_le`: over a commutative domain `R` and at
  `A = w⁻²`, some closed oriented surface of genus `g ≥ 2` has a skein algebra without zero
  divisors.
* `Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`: the same over `ℂ` at every
  nonzero parameter.
-/

open scoped Manifold ContDiff
open Surface Surface.IdealRealization

namespace Skein.SkeinAlgebra

/-- **A closed surface of genus `g ≥ 2` whose skein algebra has leading terms of lifts.**  Let `R`
be a commutative domain and `w` a unit of `R`.  For every `g ≥ 2` there is a closed oriented surface
of genus `g`, charted over the half-plane, whose Kauffman bracket skein algebra over `R` at
`A = w⁻²` has leading terms of lifts and is of polynomial growth: the pants model of genus
`g`. -/
theorem exists_leadingLift_of_two_le {R : Type*} [CommRing R] [IsDomain R] (w : Rˣ) (g : ℕ)
    (hg : 2 ≤ g) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K) (oK : Manifold.Orientation (𝓡∂ 2) K),
      Surface.IsOfType K g 0 0 ∧
        Nonempty (GradedDomain.LeadingLift R (SkeinAlgebra oK R (w⁻¹ ^ 2))) ∧
        Algebra.HasWeightedGrowth R (SkeinAlgebra oK R (w⁻¹ ^ 2)) := by
  obtain ⟨P, Γ, _, _, Q, S, _, _, _, o, V, T, U, lam, -, ht2, hconn, hbd, htype, hQ, hST, hω⟩ :=
    Surface.PantsPattern.exists_pantsModel g hg
  classical
  have hbl : BoundarylessManifold (𝓡∂ 2) S :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hbd
  exact ⟨S, inferInstance, inferInstance, inferInstance, ht2, o, htype,
    nonempty_leadingLift_of_pantsPattern w o hST hQ
      (fun _ _ hC hk => hC.isSmoothMulticurve_image_val_of_triangularCone hST hQ hk)
      (fun _ _ _ _ hC hk hC' hiso =>
        hC.apply_inl_le_and_sum_le_of_triangularCone hST hQ hω hk hC' hiso)
      (fun _ _ _ _ hC hk hC' hk' hiso =>
        hC.coneKey_eq_of_triangularCone hST hQ hω hk hC' hk' hiso)
      (fun _ _ _ _ hC hk hC' hk' h =>
        curveClass_image_val_eq_of_coneKey o R (w⁻¹ ^ 2) hST hQ hC hk hC' hk' h)
      (exists_algEquiv_forall_mem_coneVectors R (w⁻¹ ^ 2) hST hQ),
    hasPolynomialGrowth_of_isNormalCurve w o
      (by rw [hST.coe_eq, compl_compl]; exact T.finite_punctures) lam hST.isSmooth⟩

/-- **A closed surface of genus `g ≥ 2` with a skein algebra without zero divisors.**  Over a
commutative domain, at `A = w⁻²`, the pants model of genus `g` is one, by
`Skein.GradedDomain.LeadingLift.noZeroDivisors`. -/
theorem exists_noZeroDivisors_of_two_le {R : Type*} [CommRing R] [IsDomain R] (w : Rˣ) (g : ℕ)
    (hg : 2 ≤ g) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K) (oK : Manifold.Orientation (𝓡∂ 2) K),
      Surface.IsOfType K g 0 0 ∧
        NoZeroDivisors (SkeinModule (thickenedOrientation oK) R (w⁻¹ ^ 2)) := by
  obtain ⟨K, _, _, _, _, oK, hK, ⟨X⟩, -⟩ := exists_leadingLift_of_two_le w g hg
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, oK, hK, X.noZeroDivisors⟩

/-- **The complex case.**  Let `ζ` be a nonzero complex number.  For every `g ≥ 2` there is a
closed oriented surface of genus `g`, charted over the half-plane, whose Kauffman bracket skein
algebra over `ℂ` at `ζ` has no zero divisors: `ζ` is the inverse square of a complex unit. -/
theorem exists_noZeroDivisors_complex_of_two_le (ζ : ℂˣ) (g : ℕ) (hg : 2 ≤ g) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K) (oK : Manifold.Orientation (𝓡∂ 2) K),
      Surface.IsOfType K g 0 0 ∧ NoZeroDivisors (SkeinModule (thickenedOrientation oK) ℂ ζ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ⁻¹ : ℂˣ) : ℂ) two_pos
  have hz0 : z ≠ 0 := fun h0 => (ζ⁻¹).ne_zero (by rw [← hz, h0, zero_pow two_ne_zero])
  have hζ : ζ = (Units.mk0 z hz0)⁻¹ ^ 2 := by
    rw [inv_pow, eq_inv_iff_mul_eq_one]
    exact Units.ext (by simp [hz])
  subst hζ
  exact exists_noZeroDivisors_of_two_le _ g hg

end Skein.SkeinAlgebra
