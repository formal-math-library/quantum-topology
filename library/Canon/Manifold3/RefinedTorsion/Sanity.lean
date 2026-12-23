/-
Tests for Turaev's refined torsion of a closed oriented 3-manifold.
-/
import Canon.Manifold3.RefinedTorsion
import Canon.EulerStructure.Canonical.Sanity
import Canon.Lemmas.Algebra.SixthRootUnits
import Canon.Lemmas.EulerStructure.ProjectiveSpaceTorsion
import Canon.Lemmas.EulerStructure.TorsionContractible
import Canon.Lemmas.EulerStructure.TorsionSubdivision
import Canon.Lemmas.EulerStructure.TorusKuhnCorrespondence
import Canon.Lemmas.EulerStructure.TorusKuhnTorsion
import Canon.Lemmas.EulerStructure.TorusKuhnTwisted
import Canon.Lemmas.FundamentalGroup.FlatTorusCharacter
import Canon.EulerStructure.Torsion.Sanity
import Canon.Manifold.CanonicalHomologyOrientation.Sanity

/-!
# Tests for the refined torsion `τ^φ(M, σ)`

* At most one complex number is the refined torsion of `(M, σ)` twisted by `φ`.
* A manifold with a refined torsion is compact: `ℝ³`, which is a connected 3-manifold without
  boundary, has none.
* The refined torsion is the torsion of every triangulation: for the canonical homology
  orientation `ω_M`, every `C¹` triangulation and every combinatorial Euler structure `e` that
  corresponds to `σ`, it is Turaev's torsion `τ^φ(X, e, ω_M)`; and `τ^φ(X, e, -ω_M)` is its
  negative, so the canonical homology orientation fixes the sign.
* Dependence on the complex spin structure: if in one triangulation the combinatorial Euler
  structures `e` and `g +ᵥ e`, for a class `g` of `H₁(M)`, correspond to `σ` and `σ'`, the
  torsion of `σ'` is `φ(g)` times the torsion of `σ`.
* The trivial homomorphism: the torsion can only be `0`, the twisted complex not being acyclic,
  and `0` is the torsion as soon as `M` has a canonical homology orientation and a triangulation
  with an Euler structure that corresponds to `σ`.
* Subdivisions: in place of the triangulations one may take all their cellular subdivisions, with
  the images of the Euler structures.  For the torus below all of them compute the same number.
* Reversal of the orientation multiplies the torsion by `(-1) ^ (b₀ + b₁)`.
* The 3-sphere of unit vectors of `ℝ⁴`, with either orientation: for every homomorphism `φ` and
  every complex spin structure the refined torsion is `0`, and `1` is not the torsion.
* The 3-torus, with the complex spin structure of a parallel field: for the trivial homomorphism
  the torsion is `0`; for every non-trivial homomorphism, of which there are many, the torsion is
  exactly `1`: the Kuhn triangulation computes `1` with the canonical homology orientation, so
  every refined torsion is `1`, for either orientation, and `-1` is none.  In general it is not
  `0`, and it is of absolute value one if the values of `φ` are the powers of a primitive sixth
  root of unity.
* The 3-torus with a second complex spin structure: for a class `h` of `H₁`, which homomorphisms
  send to every number, the triangulation computes `φ(h)`, so that the refined torsion takes the
  value `2`, told from its inverse and from the torsion twisted by `φ⁻¹`, which would be `1 / 2`.
* Real projective three-space, the lens space `L(2, 1)`, with a non-trivial homomorphism `φ`:
  in every finite CW structure, and there is one, every value of the torsion is `1 / 4` or
  `-1 / 4`, as `1 / ((a - 1) (a - 1))` is for `a = -1`; so is every refined torsion, for every
  orientation and complex spin structure, and neither the inverse `4` nor `0` is one.  Here the
  torsion is told from its inverse.

All cellular subdivisions of the Kuhn triangulation compute this `1`.  That all triangulations of
the torus do is Turaev's invariance theorem, `Checks.RefinedTorsion.existsUnique`; it is not used
here, so for a non-trivial `φ` the tests determine the refined torsion and do not assert its
existence.
-/

namespace Manifold3

universe u

open scoped Manifold
open Topology Topology.CWComplex AlgebraicTopology

section General

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The canonical homology orientation of a 3-manifold is unique, for manifolds of every
universe: all graded bases with Poincaré dual halves determine it, and there is one. -/
theorem canonicalHomologyOrientation_unique {ωM ωM' : HomologyOrientation M}
    (hω : Manifold.IsCanonicalHomologyOrientation o ωM)
    (hω' : Manifold.IsCanonicalHomologyOrientation o ωM') : ωM = ωM' := by
  obtain ⟨k, h, hh⟩ := hω.2.2.2.1
  exact (hω.2.2.2.2 k h hh).unique (hω'.2.2.2.2 k h hh)

variable [T2Space M] [BoundarylessManifold (𝓡 3) M] [ConnectedSpace M]
  {φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →* ℂˣ}
  {σ : SmoothEulerStructure (𝓡 3) M}

/-- **The refined torsion is well defined**: at most one complex number is the refined torsion
`τ^φ(M, σ)`.  A number that is the torsion is the torsion of every triangulation, the canonical
homology orientation is unique, and the torsion of an Euler structure of a connected finite CW
complex has one value. -/
theorem IsRefinedTorsion.unique {t t' : ℂ} (h : IsRefinedTorsion o φ σ t)
    (h' : IsRefinedTorsion o φ σ t') : t = t' := by
  obtain ⟨ωM, hω, ⟨T, cw, fin, e, hcan, htor⟩, -⟩ := h
  obtain ⟨ωM', hω', -, hall⟩ := h'
  obtain rfl := canonicalHomologyOrientation_unique hω hω'
  exact Topology.CWComplex.IsEulerTorsion.unique htor (hall T cw fin e hcan)

/-- A 3-manifold that has a refined torsion is compact. -/
theorem IsRefinedTorsion.compactSpace {t : ℂ} (h : IsRefinedTorsion o φ σ t) :
    CompactSpace M := by
  obtain ⟨ωM, hω, -⟩ := h
  exact hω.2.1

/-- Non-example.  On a 3-manifold that is not compact, no complex number is a refined
torsion. -/
theorem not_isRefinedTorsion_of_noncompactSpace [NoncompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →* ℂˣ)
    (σ : SmoothEulerStructure (𝓡 3) M) (t : ℂ) : ¬ IsRefinedTorsion o φ σ t :=
  fun h => not_compactSpace_iff.2 ‹NoncompactSpace M› h.compactSpace

/-- **The refined torsion is the torsion of every triangulation.**  Let `t` be the refined
torsion `τ^φ(M, σ)` and `ω_M` the canonical homology orientation of `M`.  For every `C¹`
triangulation of `M`, with a CW structure whose closed cells are its closed simplices, and every
combinatorial Euler structure `e` that corresponds to `σ`, the number `t` is Turaev's torsion
`τ^φ(X, e, ω_M)` of the Euler structure `e` and the homology orientation `ω_M`. -/
theorem IsRefinedTorsion.isEulerTorsion {t : ℂ} (h : IsRefinedTorsion o φ σ t)
    {ωM : HomologyOrientation M} (hω : Manifold.IsCanonicalHomologyOrientation o ωM)
    (T : TriangulationB M) [cw : CWComplex (Set.univ : Set M)]
    [fin : CWComplex.Finite (Set.univ : Set M)] (e : EulerStructure M)
    (hcan : SmoothEulerStructure.IsCanonical (𝓡 3) T e σ) :
    Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM t := by
  obtain ⟨ωM', hω', -, hall⟩ := h
  obtain rfl := canonicalHomologyOrientation_unique hω hω'
  exact hall T cw fin e hcan

/-- **The canonical homology orientation fixes the sign.**  With the opposite `-ω_M` of the
canonical homology orientation, the triangulations compute the negative of the refined torsion:
`τ^φ(X, e, -ω_M) = -τ^φ(M, σ)`. -/
theorem IsRefinedTorsion.isEulerTorsion_neg {t : ℂ} (h : IsRefinedTorsion o φ σ t)
    {ωM : HomologyOrientation M} (hω : Manifold.IsCanonicalHomologyOrientation o ωM)
    (T : TriangulationB M) [cw : CWComplex (Set.univ : Set M)]
    [fin : CWComplex.Finite (Set.univ : Set M)] (e : EulerStructure M)
    (hcan : SmoothEulerStructure.IsCanonical (𝓡 3) T e σ) :
    Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e (-ωM) (-t) :=
  Topology.CWComplex.IsEulerTorsion.neg (h.isEulerTorsion hω T e hcan)

/-- **Dependence on the complex spin structure**: `τ^φ(M, g σ) = φ(g) τ^φ(M, σ)`.  Let the
combinatorial Euler structures `e` and `g +ᵥ e` of one triangulation, for a class `g` of
`H₁(M)`, correspond to the smooth Euler structures `σ` and `σ'`.  If `t` and `t'` are the
refined torsions of `σ` and `σ'`, then `t' = φ(g) t`. -/
theorem IsRefinedTorsion.eq_mul_of_isCanonical_vadd {σ' : SmoothEulerStructure (𝓡 3) M}
    {t t' : ℂ} (h : IsRefinedTorsion o φ σ t) (h' : IsRefinedTorsion o φ σ' t')
    (T : TriangulationB M) [cw : CWComplex (Set.univ : Set M)]
    [fin : CWComplex.Finite (Set.univ : Set M)] (e : EulerStructure M)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hcan : SmoothEulerStructure.IsCanonical (𝓡 3) T e σ)
    (hcan' : SmoothEulerStructure.IsCanonical (𝓡 3) T (g +ᵥ e) σ') :
    t' = (φ (Multiplicative.ofAdd g) : ℂ) * t := by
  obtain ⟨ωM, hω, -⟩ := id h
  have h1 := Topology.CWComplex.IsEulerTorsion.vadd (h.isEulerTorsion hω T e hcan) g
  have h2 := h'.isEulerTorsion hω T (g +ᵥ e) hcan'
  refine (Topology.CWComplex.IsEulerTorsion.unique h2 h1).trans ?_
  congr 1
  show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ _) = _
  rw [MonoidAlgebra.lift_of]
  rfl

/-- **The trivial homomorphism gives the torsion `0`.**  If `φ` sends every class of `H₁(M)` to
`1`, a refined torsion `τ^φ(M, σ)` can only be `0`: the twisted chain complex is the complex
chain complex of a triangulation of `M`, which is not acyclic. -/
theorem IsRefinedTorsion.eq_zero_of_forall_eq_one {t : ℂ} (hφ : ∀ g, φ g = 1)
    (h : IsRefinedTorsion o φ σ t) : t = 0 := by
  obtain ⟨ωM, hω, ⟨T, cw, fin, e, hcan, htor⟩, -⟩ := h
  refine (Topology.CWComplex.IsEulerTorsion.Sanity.iff_eq_zero_of_forall_map_of_eq_one _
    (fun g => ?_) e ωM t).1 htor
  show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ _) = 1
  rw [MonoidAlgebra.lift_of]
  show ((φ (Multiplicative.ofAdd g) : ℂˣ) : ℂ) = 1
  rw [hφ, Units.val_one]

/-- **Existence for the trivial homomorphism.**  If `φ` sends every class of `H₁(M)` to `1`,
then `0` is the refined torsion `τ^φ(M, σ)` exactly when `M` has a canonical homology
orientation and a `C¹` triangulation with a combinatorial Euler structure that corresponds to
`σ`: all triangulations then compute the torsion `0`. -/
theorem isRefinedTorsion_zero_iff_of_forall_eq_one (hφ : ∀ g, φ g = 1) :
    IsRefinedTorsion o φ σ 0 ↔
      (∃ ωM : HomologyOrientation M, Manifold.IsCanonicalHomologyOrientation o ωM) ∧
        ∃ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
          (_ : CWComplex.Finite (Set.univ : Set M)) (e : EulerStructure M),
          SmoothEulerStructure.IsCanonical (𝓡 3) T e σ := by
  have key : ∀ (ωM : HomologyOrientation M) [cw : CWComplex (Set.univ : Set M)]
      [fin : CWComplex.Finite (Set.univ : Set M)] (e : EulerStructure M),
      Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM 0 := by
    intro ωM cw fin e
    refine (Topology.CWComplex.IsEulerTorsion.Sanity.iff_eq_zero_of_forall_map_of_eq_one _
      (fun g => ?_) e ωM 0).2 rfl
    show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ _) = 1
    rw [MonoidAlgebra.lift_of]
    show ((φ (Multiplicative.ofAdd g) : ℂˣ) : ℂ) = 1
    rw [hφ, Units.val_one]
  constructor
  · rintro ⟨ωM, hω, ⟨T, cw, fin, e, hcan, -⟩, -⟩
    exact ⟨⟨ωM, hω⟩, T, cw, fin, e, hcan⟩
  · rintro ⟨⟨ωM, hω⟩, T, cw, fin, e, hcan⟩
    exact ⟨ωM, hω, ⟨T, cw, fin, e, hcan, key ωM e⟩, fun T cw fin e _ => key ωM e⟩

/-- **Subdivisions compute the refined torsion.**  In place of the `C¹` triangulations `X` of `M`
and the combinatorial Euler structures `e` that correspond to `σ`, one may take all cellular
subdivisions `X'` of these and the images `e'` of `e`: cells that are no simplices give the same
torsion. -/
theorem isRefinedTorsion_iff_subdivision {t : ℂ} :
    IsRefinedTorsion o φ σ t ↔
      ∃ ωM : HomologyOrientation M, Manifold.IsCanonicalHomologyOrientation o ωM ∧
        (∃ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
          (_ : CWComplex.Finite (Set.univ : Set M)) (e : EulerStructure M),
          SmoothEulerStructure.IsCanonical (𝓡 3) T e σ) ∧
        ∀ (T : TriangulationB M) {cw cw' : CWComplex (Set.univ : Set M)}
          {fin : letI := cw; CWComplex.Finite (Set.univ : Set M)}
          {fin' : letI := cw'; CWComplex.Finite (Set.univ : Set M)}
          {e : EulerStructure M (cw := cw) (fin := fin)}
          {e' : EulerStructure M (cw := cw') (fin := fin')},
          SmoothEulerStructure.IsCanonical (𝓡 3) T (cw := cw) (fin := fin) e σ →
          EulerStructure.IsSubdivisionImage e e' →
            Topology.CWComplex.IsEulerTorsion (cw := cw') (fin := fin')
              (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e' ωM t := by
  constructor
  · rintro ⟨ωM, hω, ⟨T, cw, fin, e, hcan, -⟩, hall⟩
    exact ⟨ωM, hω, ⟨T, cw, fin, e, hcan⟩, fun T cw _ fin _ e _ hcan he =>
      Topology.CWComplex.IsEulerTorsion.of_isSubdivisionImage he (hall T cw fin e hcan)⟩
  · rintro ⟨ωM, hω, ⟨T, cw, fin, e, hcan⟩, hall⟩
    exact ⟨ωM, hω, ⟨T, cw, fin, e, hcan, hall T hcan ((e.isSubdivisionImage_self_iff e).2 rfl)⟩,
      fun T cw fin e hcan => hall T hcan ((e.isSubdivisionImage_self_iff e).2 rfl)⟩

end General

section Reversal

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [BoundarylessManifold (𝓡 3) M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}
  {φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →* ℂˣ}
  {σ : SmoothEulerStructure (𝓡 3) M}

/-- **Reversal of the orientation**: `τ^φ(-M, σ) = (-1) ^ (b₀ + b₁) τ^φ(M, σ)`, the canonical
homology orientation of `-M` being `(-1) ^ (b₀ + b₁) ω_M` and the torsion being odd in the
homology orientation. -/
theorem IsRefinedTorsion.neg_orientation {t : ℂ}
    (h : IsRefinedTorsion o φ σ t) :
    IsRefinedTorsion (-o) φ σ
      ((-1) ^ (Module.finrank ℝ ((singularChainComplexB ℝ M).homology 0) +
        Module.finrank ℝ ((singularChainComplexB ℝ M).homology 1)) * t) := by
  obtain ⟨ωM, hω, ⟨T, cw, fin, e, hcan, htor⟩, hall⟩ := h
  have hω' := hω.neg_orientation
  rcases Nat.even_or_odd (Module.finrank ℝ ((singularChainComplexB ℝ M).homology 0) +
      Module.finrank ℝ ((singularChainComplexB ℝ M).homology 1)) with he | he
  · rw [he.neg_one_pow, one_mul]
    rw [he.neg_one_pow, one_smul] at hω'
    exact ⟨ωM, hω', ⟨T, cw, fin, e, hcan, htor⟩, hall⟩
  · rw [he.neg_one_pow, neg_one_mul]
    rw [he.neg_one_pow, Module.Ray.units_smul_of_neg _ (by simp)] at hω'
    exact ⟨-ωM, hω', ⟨T, cw, fin, e, hcan, Topology.CWComplex.IsEulerTorsion.neg htor⟩,
      fun T cw fin e hcan => Topology.CWComplex.IsEulerTorsion.neg (hall T cw fin e hcan)⟩

end Reversal

section Euclidean

/-- Non-example.  **The space `ℝ³`**, a connected 3-manifold without boundary, has no refined
torsion, for any orientation, homomorphism and smooth Euler structure: it is not compact, so it
has no finite triangulation and no canonical homology orientation. -/
theorem not_isRefinedTorsion_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) →* ℂˣ)
    (σ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (t : ℂ) :
    ¬ IsRefinedTorsion o φ σ t :=
  not_isRefinedTorsion_of_noncompactSpace o φ σ t

end Euclidean

section Sphere

open Manifold

attribute [local instance] sphereTriangulationCW finite_sphereTriangulationCW
  connectedSpace_sphere

/-- Every homomorphism from the first homology group of the 3-sphere, which vanishes, is
trivial. -/
theorem forall_eq_one_sphere
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →* ℂˣ)
    (g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) : φ g = 1 := by
  have := subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (k := 1) (d := 3) one_ne_zero (by norm_num)
  rw [Subsingleton.elim g 1, map_one]

/-- Example.  **The refined torsion of the 3-sphere is `0`.**  On the 3-sphere of unit vectors
of `ℝ⁴` with its standard orientation, for every homomorphism `φ : H₁(S³) → ℂ^*` and every
complex spin structure `σ`, a complex number is the refined torsion `τ^φ(S³, σ)` if and only if
it is `0`.  The sphere has a canonical homology orientation, that of the class of a point and
the fundamental class; it is triangulated by the boundary of the 4-simplex, with an Euler
structure that corresponds to `σ`; and its first homology vanishes, so `φ` is trivial and the
twisted complex of every triangulation is not acyclic. -/
theorem isRefinedTorsion_sphere_iff
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →* ℂˣ)
    (σ : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t : ℂ) :
    IsRefinedTorsion (sphereOrientation 3) φ σ t ↔ t = 0 := by
  refine ⟨fun h => h.eq_zero_of_forall_eq_one (forall_eq_one_sphere φ), ?_⟩
  rintro rfl
  obtain ⟨ξ, -⟩ := exists_eulerChain_sphereTriangulation
  exact (isRefinedTorsion_zero_iff_of_forall_eq_one (forall_eq_one_sphere φ)).2
    ⟨exists_isCanonicalHomologyOrientation_sphere, sphereTriangulation 3, inferInstance,
      inferInstance, EulerStructure.mk ξ,
      SmoothEulerStructure.isCanonical_sphereTriangulation _ σ⟩

/-- Example.  The 3-sphere with the opposite orientation: its refined torsion is `0` as well,
the canonical homology orientation being the opposite one. -/
theorem isRefinedTorsion_neg_sphere_iff
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →* ℂˣ)
    (σ : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t : ℂ) :
    IsRefinedTorsion (-sphereOrientation 3) φ σ t ↔ t = 0 := by
  refine ⟨fun h => h.eq_zero_of_forall_eq_one (forall_eq_one_sphere φ), ?_⟩
  rintro rfl
  obtain ⟨ξ, -⟩ := exists_eulerChain_sphereTriangulation
  obtain ⟨ω, hω⟩ := exists_isCanonicalHomologyOrientation_sphere
  exact (isRefinedTorsion_zero_iff_of_forall_eq_one (forall_eq_one_sphere φ)).2
    ⟨⟨-ω, hω.neg_sphere⟩, sphereTriangulation 3, inferInstance,
      inferInstance, EulerStructure.mk ξ,
      SmoothEulerStructure.isCanonical_sphereTriangulation _ σ⟩

/-- Non-example.  The number `1` is not the refined torsion of the 3-sphere. -/
theorem not_isRefinedTorsion_sphere_one
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →* ℂˣ)
    (σ : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsRefinedTorsion (sphereOrientation 3) φ σ 1 :=
  fun h => one_ne_zero ((isRefinedTorsion_sphere_iff φ σ 1).1 h)

end Sphere

section Torus

open Manifold

attribute [local instance] TorusKuhn.torusKuhnCW TorusKuhn.finite_torusKuhnCW

local instance : ConnectedSpace (FlatTorus 3) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))

variable {φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ}

/-- The 3-torus has non-trivial homomorphisms `H₁(T³) → ℂ^*`: every number is a value of one
whose other values are its powers. -/
theorem exists_monoidHom_torus (a : ℂˣ) :
    ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ,
      (∃ g, φ g = a) ∧ ∀ g, ∃ k : ℤ, φ g = a ^ k :=
  FlatTorus.exists_monoidHom_homology_eq_zpow a

/-- **The twisted complex of the 3-torus is acyclic.**  For every finite CW structure on the
3-torus, every Euler structure and every homology orientation, Turaev's torsion twisted by a
non-trivial homomorphism is not `0`: the maximal abelian covering is contractible. -/
theorem ne_zero_of_isEulerTorsion_torus [CWComplex (Set.univ : Set (FlatTorus 3))]
    [CWComplex.Finite (Set.univ : Set (FlatTorus 3))]
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1)
    {e : EulerStructure (FlatTorus 3)} {ω : HomologyOrientation (FlatTorus 3)} {t : ℂ}
    (h : Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω t) : t ≠ 0 := by
  refine (FlatTorus.exists_unit_eq_of_isEulerTorsion (ι := RingHom.id ℂ)
    (ψ := (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom) h g
    (isUnit_iff_ne_zero.2 (sub_ne_zero.2 ?_))).1
  show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ g) ≠ 1
  rw [MonoidAlgebra.lift_of]
  exact fun h1 => hg (Units.ext h1)

/-- Non-example.  **`0` is not the refined torsion of the 3-torus** for a non-trivial
homomorphism, whatever the orientation and the complex spin structure: every refined torsion is
different from `0`. -/
theorem IsRefinedTorsion.ne_zero_torus {o : Manifold.Orientation (𝓡 3) (FlatTorus 3)}
    {σ : SmoothEulerStructure (𝓡 3) (FlatTorus 3)} {t : ℂ}
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1)
    (h : IsRefinedTorsion o φ σ t) : t ≠ 0 := by
  obtain ⟨ωM, -, ⟨T, cw, fin, e, -, htor⟩, -⟩ := h
  exact ne_zero_of_isEulerTorsion_torus hg htor

/-- Example.  **The 3-torus has a non-zero torsion.**  For a non-trivial homomorphism `φ` and
the complex spin structure of a parallel field, a triangulation computes, with the canonical
homology orientation, a number `t ≠ 0`, and `t` is the only possible refined torsion. -/
theorem exists_ne_zero_isEulerTorsion_torus
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1) :
    ∃ (e : EulerStructure (FlatTorus 3)) (ωM : HomologyOrientation (FlatTorus 3)) (t : ℂ),
      Manifold.IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ωM ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (TorusKuhn.triangulation 3) e
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) ∧
      Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM t ∧ t ≠ 0 ∧
      ∀ t', IsRefinedTorsion (FlatTorus.orientation 3) φ
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t' → t' = t := by
  obtain ⟨ωM, hω⟩ := exists_isCanonicalHomologyOrientation_torus
  obtain ⟨e, hcan⟩ := TorusKuhn.exists_isCanonical_torusFrame
  obtain ⟨t, ht, -⟩ := Topology.CWComplex.IsEulerTorsion.existsUnique
    (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM
  exact ⟨e, ωM, t, hω, hcan, ht, ne_zero_of_isEulerTorsion_torus hg ht, fun t' h' =>
    Topology.CWComplex.IsEulerTorsion.unique (h'.isEulerTorsion hω _ e hcan) ht⟩

/-- Value.  **The torsion of the 3-torus is `1`.**  For the orientation of `ℝ³`, every non-trivial
homomorphism `φ` and the complex spin structure of a parallel field, the triangulation of the
torus by cubes cut into tetrahedra computes, with the canonical homology orientation, exactly
the number `1`; every refined torsion is `1`. -/
theorem exists_isEulerTorsion_one_torus
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1) :
    ∃ (e : EulerStructure (FlatTorus 3)) (ωM : HomologyOrientation (FlatTorus 3)),
      Manifold.IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ωM ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (TorusKuhn.triangulation 3) e
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) ∧
      Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM 1 ∧
      ∀ t, IsRefinedTorsion (FlatTorus.orientation 3) φ
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t → t = 1 := by
  obtain ⟨ωM, hω⟩ := exists_isCanonicalHomologyOrientation_torus
  obtain ⟨e, hcan, ht⟩ := TorusKuhn.exists_isCanonical_isEulerTorsion_one φ hg hω
  exact ⟨e, ωM, hω, hcan, ht, fun t h =>
    Topology.CWComplex.IsEulerTorsion.unique (h.isEulerTorsion hω _ e hcan) ht⟩

/-- Value.  **All subdivisions of the triangulated 3-torus compute the refined torsion `1`.**  For
the orientation of `ℝ³`, every non-trivial homomorphism `φ` and the complex spin structure of a
parallel field, every cellular subdivision of the Kuhn triangulation computes exactly the number
`1`, as for the triangulation itself, and every refined torsion. -/
theorem exists_forall_isEulerTorsion_subdivision_torus
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1) :
    ∃ (e : EulerStructure (FlatTorus 3)) (ωM : HomologyOrientation (FlatTorus 3)),
      Manifold.IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ωM ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (TorusKuhn.triangulation 3) e
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) ∧
      ∀ {cw' : CWComplex (Set.univ : Set (FlatTorus 3))}
        {fin' : letI := cw'; CWComplex.Finite (Set.univ : Set (FlatTorus 3))}
        {e' : EulerStructure (FlatTorus 3) (cw := cw') (fin := fin')},
        EulerStructure.IsSubdivisionImage e e' → ∀ t : ℂ,
          (Topology.CWComplex.IsEulerTorsion (cw := cw') (fin := fin')
            (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e' ωM t ↔ t = 1) ∧
          (IsRefinedTorsion (FlatTorus.orientation 3) φ
            (SmoothEulerStructure.mk _
              (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t →
            Topology.CWComplex.IsEulerTorsion (cw := cw') (fin := fin')
              (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e' ωM t) := by
  obtain ⟨e, ωM, hω, hcan, ht, hall⟩ := exists_isEulerTorsion_one_torus hg
  have key (t : ℂ) := Iff.intro (fun h => Topology.CWComplex.IsEulerTorsion.unique h ht)
    fun h : t = 1 => h ▸ ht
  refine ⟨e, ωM, hω, hcan, fun he t => ?_⟩
  have h := (Topology.CWComplex.IsEulerTorsion.iff_of_isSubdivisionImage he t).trans (key t)
  exact ⟨h, fun h' => h.2 (hall t h')⟩

/-- Value.  Every refined torsion of the 3-torus, with either orientation, of the parallel field
and a non-trivial homomorphism is `1`: the sign is that of the canonical homology orientation. -/
theorem IsRefinedTorsion.eq_one_torus {o : Manifold.Orientation (𝓡 3) (FlatTorus 3)}
    (ho : o = FlatTorus.orientation 3 ∨ o = -FlatTorus.orientation 3)
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1) {t : ℂ}
    (h : IsRefinedTorsion o φ
      (SmoothEulerStructure.mk _
        (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t) : t = 1 := by
  obtain ⟨e, ωM, hω, hcan, ht, -⟩ := exists_isEulerTorsion_one_torus hg
  have hω' : Manifold.IsCanonicalHomologyOrientation o ωM := by
    rcases ho with rfl | rfl
    exacts [hω, hω.neg_torus]
  exact Topology.CWComplex.IsEulerTorsion.unique (h.isEulerTorsion hω' _ e hcan) ht

/-- Non-example.  **`-1` is not the refined torsion of the 3-torus**: the opposite homology
orientation would give it. -/
theorem not_isRefinedTorsion_torus_neg_one
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))} (hg : φ g ≠ 1) :
    ¬ IsRefinedTorsion (FlatTorus.orientation 3) φ
      (SmoothEulerStructure.mk _
        (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) (-1) :=
  fun h => absurd (h.eq_one_torus (Or.inl rfl) hg) (by norm_num)

/-- Example.  **The trivial homomorphism on the 3-torus**: the refined torsion of the parallel
field is `0`, and no other number is. -/
theorem isRefinedTorsion_torus_iff_of_forall_eq_one (hφ : ∀ g, φ g = 1) (t : ℂ) :
    IsRefinedTorsion (FlatTorus.orientation 3) φ
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t ↔ t = 0 := by
  refine ⟨fun h => h.eq_zero_of_forall_eq_one hφ, ?_⟩
  rintro rfl
  obtain ⟨e, hcan⟩ := TorusKuhn.exists_isCanonical_torusFrame
  exact (isRefinedTorsion_zero_iff_of_forall_eq_one hφ).2
    ⟨exists_isCanonicalHomologyOrientation_torus, TorusKuhn.triangulation 3, inferInstance,
      inferInstance, e, hcan⟩

/-- Value.  **Sixth roots of unity on the 3-torus.**  Let `a² = a - 1`, let `φ` take the value
`a` and only powers of `a`.  Then `a - 1` is a unit of `ℤ[a]`, the twisted complex is acyclic
over `ℤ[a]`, and so the torsion of every finite CW structure has absolute value one. -/
theorem norm_eq_one_of_isEulerTorsion_torus [CWComplex (Set.univ : Set (FlatTorus 3))]
    [CWComplex.Finite (Set.univ : Set (FlatTorus 3))] {a : ℂˣ}
    (ha : (a : ℂ) ^ 2 = a - 1) (hex : ∃ g, φ g = a) (hφ : ∀ g, ∃ k : ℤ, φ g = a ^ k)
    {e : EulerStructure (FlatTorus 3)} {ω : HomologyOrientation (FlatTorus 3)} {t : ℂ}
    (htor : Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω t) : ‖t‖ = 1 := by
  obtain ⟨g, hg⟩ := hex
  let χ := (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom
  have hof : ∀ x, χ (MonoidAlgebra.of ℤ _ x) = φ x := fun x => by
    show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ x) = _
    rw [MonoidAlgebra.lift_of]
    rfl
  have hmem : ∀ z, χ z ∈ Subring.closure {(a : ℂ)} := fun z => by
    induction z using MonoidAlgebra.induction_on with
    | of x =>
      obtain ⟨k, hk⟩ := hφ x
      rw [hof, hk, Units.val_zpow_eq_zpow_val]
      exact Complex.zpow_mem_closure_sixthRoot ha k
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul r f h₁ => rw [map_zsmul]; exact zsmul_mem h₁ r
  obtain ⟨-, u, rfl⟩ := FlatTorus.exists_unit_eq_of_isEulerTorsion
    (ι := (Subring.closure {(a : ℂ)}).subtype) (ψ := χ.codRestrict _ hmem) htor g (by
      have := Complex.isUnit_sub_one_closure_sixthRoot ha (Subring.subset_closure rfl)
      convert this
      exact (hof g).trans (by rw [hg]))
  exact Complex.norm_eq_one_of_unit_closure_sixthRoot ha u

/-- Every refined torsion of the 3-torus twisted by such a `φ` has absolute value one. -/
theorem IsRefinedTorsion.norm_eq_one_torus {o : Manifold.Orientation (𝓡 3) (FlatTorus 3)}
    {σ : SmoothEulerStructure (𝓡 3) (FlatTorus 3)} {t : ℂ} {a : ℂˣ}
    (ha : (a : ℂ) ^ 2 = a - 1) (hex : ∃ g, φ g = a) (hφ : ∀ g, ∃ k : ℤ, φ g = a ^ k)
    (h : IsRefinedTorsion o φ σ t) : ‖t‖ = 1 := by
  obtain ⟨ωM, -, ⟨T, cw, fin, e, -, htor⟩, -⟩ := h
  exact norm_eq_one_of_isEulerTorsion_torus ha hex hφ htor

/-- Example.  **A homomorphism and a torsion of absolute value one on the 3-torus.**  Some `φ`
takes as values the sixth roots of unity; for it a triangulation computes, with the canonical
homology orientation and the Euler structure of a parallel field, a number of absolute value
one, and no other number can be the refined torsion. -/
theorem exists_norm_eq_one_torus :
    ∃ (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ)
      (e : EulerStructure (FlatTorus 3)) (ωM : HomologyOrientation (FlatTorus 3)) (t : ℂ),
      Manifold.IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ωM ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (TorusKuhn.triangulation 3) e
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) ∧
      Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM t ∧ ‖t‖ = 1 ∧
      ∀ t', IsRefinedTorsion (FlatTorus.orientation 3) φ
        (SmoothEulerStructure.mk _
          (SmoothEulerStructure.isRelativeVectorField_torusFrame (d := 3) 0)) t' → t' = t := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = z - 1 := by
    refine ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, Complex.ext ?_ ?_⟩ <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im] <;>
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨φ, ⟨g, hg⟩, hφ⟩ := exists_monoidHom_torus (Units.mk0 z hz0)
  have hne : φ g ≠ 1 := fun h => by
    have h1 : z = 1 := congrArg Units.val (hg.symm.trans h)
    simp [h1] at hz
  obtain ⟨e, ωM, t, hω, hcan, ht, -, huniq⟩ := exists_ne_zero_isEulerTorsion_torus hne
  exact ⟨φ, e, ωM, t, hω, hcan, ht, norm_eq_one_of_isEulerTorsion_torus hz ⟨g, hg⟩ hφ ht, huniq⟩

/-- Value.  The two orientations of the 3-torus give the same refined torsion, `b₀ + b₁ = 4`
being even. -/
theorem IsRefinedTorsion.neg_torus {σ : SmoothEulerStructure (𝓡 3) (FlatTorus 3)} {t : ℂ}
    (h : IsRefinedTorsion (FlatTorus.orientation 3) φ σ t) :
    IsRefinedTorsion (-FlatTorus.orientation 3) φ σ t := by
  obtain ⟨ωM, hω, hex, hall⟩ := h
  exact ⟨ωM, hω.neg_torus, hex, hall⟩

/-- Value.  **The sheared field on the 3-torus.**  For a class `h` of `H₁(T³)`, which
homomorphisms send to every number, there is a complex spin structure `σ` whose refined torsion
twisted by a non-trivial `φ` can only be `φ(h)`. -/
theorem exists_forall_eq_apply_torus :
    ∃ (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)))
      (σ : SmoothEulerStructure (𝓡 3) (FlatTorus 3)),
      (∀ a : ℂˣ, ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ,
          φ (Multiplicative.ofAdd h) = a) ∧
      ∀ (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ) (g) (t : ℂ),
        φ g ≠ 1 → IsRefinedTorsion (FlatTorus.orientation 3) φ σ t →
          t = (φ (Multiplicative.ofAdd h) : ℂ) := by
  obtain ⟨h, σ, e, hex, hcan, htor⟩ := TorusKuhn.exists_isCanonical_isEulerTorsion_apply
  refine ⟨h, σ, hex, fun φ g t hg ht => ?_⟩
  obtain ⟨ωM, hω⟩ := exists_isCanonicalHomologyOrientation_torus
  exact Topology.CWComplex.IsEulerTorsion.unique (ht.isEulerTorsion hω _ e hcan)
    (htor φ g hg ωM hω)

/-- Value.  **A torsion `2` on the 3-torus.**  There are a homomorphism `φ` and a complex spin
structure `σ` for which a triangulation computes, with the canonical homology orientation, the
number `2`; so `2` is the only possible refined torsion and its inverse `1 / 2` is none. -/
theorem exists_isEulerTorsion_two_torus :
    ∃ (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →* ℂˣ)
      (σ : SmoothEulerStructure (𝓡 3) (FlatTorus 3))
      (e : EulerStructure (FlatTorus 3)) (ωM : HomologyOrientation (FlatTorus 3)),
      Manifold.IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ωM ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (TorusKuhn.triangulation 3) e σ ∧
      Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM 2 ∧
      (∀ t, IsRefinedTorsion (FlatTorus.orientation 3) φ σ t → t = 2) ∧
      ¬ IsRefinedTorsion (FlatTorus.orientation 3) φ σ (1 / 2) := by
  obtain ⟨φ, σ, e, -, hcan, htor⟩ := TorusKuhn.exists_isCanonical_isEulerTorsion_eq
    (Units.mk0 (2 : ℂ) two_ne_zero) (fun h => by simpa using congrArg Units.val h)
  obtain ⟨ωM, hω⟩ := exists_isCanonicalHomologyOrientation_torus
  have key : ∀ t, IsRefinedTorsion (FlatTorus.orientation 3) φ σ t → t = 2 := fun t ht =>
    Topology.CWComplex.IsEulerTorsion.unique (ht.isEulerTorsion hω _ e hcan) (htor ωM hω)
  exact ⟨φ, σ, e, ωM, hω, hcan, htor ωM hω, key, fun ht => by
    have := key _ ht
    norm_num at this⟩

end Torus

section Projective

open Manifold

variable {φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →* ℂˣ}

/-- Example.  **Real projective three-space has a torsion `± 1 / 4`.**  It has a non-trivial
homomorphism `φ : H₁ → ℂ^*`, with the value `-1`, and a finite CW structure with an Euler
structure and a homology orientation, for which the torsion twisted by `φ` is `1 / 4` or
`-1 / 4`. -/
theorem exists_isEulerTorsion_quarter_projectiveSpace :
    ∃ (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →* ℂˣ)
      (_ : CWComplex (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)))
      (_ : CWComplex.Finite (Set.univ : Set (SphereQuotient Quaternion.signSubgroup)))
      (e : EulerStructure (SphereQuotient Quaternion.signSubgroup))
      (ω : HomologyOrientation (SphereQuotient Quaternion.signSubgroup)) (t : ℂ),
      (∃ g, φ g = -1) ∧ Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω t ∧
        (t = 1 / 4 ∨ t = -(1 / 4)) := by
  obtain ⟨φ, g, hg⟩ := exists_monoidHom_projectiveSpace
  obtain ⟨cw, fin, e, ω, t, ht⟩ := exists_isEulerTorsion_projectiveSpace φ
  refine ⟨φ, cw, fin, e, ω, t, ⟨g, hg⟩, ht,
    eq_quarter_or_neg_of_isEulerTorsion_projectiveSpace (g := g) (fun h => ?_) ht⟩
  have h1 := congrArg Units.val (hg.symm.trans h)
  norm_num at h1

/-- Value.  **The torsion of real projective three-space is `± 1 / 4`**: for every orientation,
every complex spin structure and every non-trivial homomorphism `φ`, a refined torsion is
`1 / 4` or `-1 / 4`. -/
theorem IsRefinedTorsion.eq_quarter_or_neg_projectiveSpace
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    {σ : SmoothEulerStructure (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))} (hg : φ g ≠ 1) {t : ℂ}
    (h : IsRefinedTorsion o φ σ t) : t = 1 / 4 ∨ t = -(1 / 4) := by
  obtain ⟨ωM, -, ⟨T, cw, fin, e, -, htor⟩, -⟩ := h
  exact eq_quarter_or_neg_of_isEulerTorsion_projectiveSpace hg htor

/-- Value.  The absolute value of every refined torsion of real projective three-space twisted
by a non-trivial homomorphism is `1 / 4`. -/
theorem IsRefinedTorsion.norm_eq_quarter_projectiveSpace
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    {σ : SmoothEulerStructure (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))} (hg : φ g ≠ 1) {t : ℂ}
    (h : IsRefinedTorsion o φ σ t) : ‖t‖ = 1 / 4 := by
  rcases h.eq_quarter_or_neg_projectiveSpace hg with rfl | rfl <;> norm_num

/-- Non-example.  **The inverse `4` of the torsion is no refined torsion of real projective
three-space**, and neither are `-4` and `0`, whatever the orientation, the complex spin structure
and the non-trivial homomorphism. -/
theorem not_isRefinedTorsion_projectiveSpace_inverse
    {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    {σ : SmoothEulerStructure (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))} (hg : φ g ≠ 1) :
    ¬ IsRefinedTorsion o φ σ 4 ∧ ¬ IsRefinedTorsion o φ σ (-4) ∧
      ¬ IsRefinedTorsion o φ σ 0 :=
  ⟨fun h => by have := h.norm_eq_quarter_projectiveSpace hg; norm_num at this,
    fun h => by have := h.norm_eq_quarter_projectiveSpace hg; norm_num at this,
    fun h => by have := h.norm_eq_quarter_projectiveSpace hg; norm_num at this⟩

end Projective

end Manifold3
