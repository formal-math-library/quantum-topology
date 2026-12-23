/-
The piecewise linear classification of lens spaces and Brody's theorem.
-/
import Canon.Manifold3.LensSpace.Statements
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.LensClassification
import Canon.Bridge.Proofs.Triangulation.PLEquiv
import Canon.Lemmas.Manifold3.LensSpace.ProjectionConj

/-!
# The piecewise linear classification of lens spaces

* `Manifold3.LensSpace.plEquiv_iff_proved`: the classification up to piecewise linear
  homeomorphism.
* `Manifold3.LensSpace.nonempty_homeomorph_iff_plEquiv_proved`: it agrees with the
  classification up to homeomorphism.
-/

open Geometry Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.LensSpace

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- For coprime parameters `L(p, q)` is an orientable smooth manifold covered by the sphere and
has a smooth triangulation. -/
theorem exists_projection_and_triangulation {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p q)),
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) ∧
        Nonempty (Manifold.Orientation (𝓡 3) (LensSpace p q)) ∧
        ∃ T : TriangulationB (LensSpace p q), T.IsOfClass (𝓡 3) ∞ := by
  obtain ⟨cs, hM, hloc⟩ := exists_chartedSpace_isManifold_smooth p hp q hq
  have hπ : IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q (mk p q) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have := hπ.t2Space hp
  have := hπ.compactSpace
  have : Nonempty (LensSpace p q) := hπ.connectedSpace.toNonempty
  obtain ⟨o⟩ := ComplexSphere.nonempty_manifoldOrientation_of_rot hloc Quotient.mk_surjective
    fun x y hxy => by
      obtain ⟨k, h0, h1⟩ := (Quotient.eq (r := lensSetoid p q)).1 hxy
      exact ⟨_, _, ComplexSphere.rot_eq_iff.2 ⟨h0, h1⟩,
        fun z => ((Quotient.eq (r := lensSetoid p q)).2 ⟨k, rfl, rfl⟩).symm⟩
  exact ⟨cs, hM, ⟨_, hπ⟩, ⟨Manifold.Orientation.ofOther o⟩, TriangulationB.exists_isOfClass_infty⟩

/-- Manifolds covered by the sphere as `L(p, q)` and `L(p, q')`, with congruent parameters, have
piecewise linearly homeomorphic smooth triangulations. -/
theorem nonempty_plEquiv_of_modEq {p : ℕ} (hp : 0 < p) {q q' : ℤ} {M M' : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    {π' : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M'}
    (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hπ' : IsLensSpaceProjection (𝓡 3) p q' π')
    (h : q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p])
    {T : TriangulationB M} {T' : TriangulationB M'} (hT : T.IsOfClass (𝓡 3) ∞)
    (hT' : T'.IsOfClass (𝓡 3) ∞) :
    Nonempty (SimplicialComplex.PLEquiv
      (SimplicialComplex.onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
      (SimplicialComplex.onFinsupp (𝕜 := ℝ) T'.complex.toPreAbstractSimplicialComplex)) := by
  have := hπ'.t2Space hp
  have := hπ'.compactSpace
  obtain ⟨Φ⟩ := hπ.nonempty_diffeomorph_of_modEq hπ' h
  exact TriangulationB.nonempty_plEquiv_of_diffeomorph hT hT' Φ

/-- The piecewise linear classification of lens spaces.

Route: the smooth structure is that of the quotient, oriented by pushing down the orientation of the
sphere, which rotations preserve, and has a smooth triangulation by Whitehead's existence theorem
(`TriangulationB.exists_isOfClass_infty`); congruent parameters give diffeomorphisms from symmetries
of the sphere, and Whitehead's uniqueness theorem (`TriangulationB.nonempty_plEquiv_of_diffeomorph`)
gives the piecewise linear homeomorphism (`Manifold3.LensSpace.nonempty_plEquiv_of_modEq`); the
converse is Reidemeister's necessity, here for all homeomorphisms
(`Manifold3.LensSpace.modEq_of_homeomorph`), which Moise's theorem makes smooth
(`Canon.nonempty_diffeomorph_of_homeomorph`). Franz's theorem on roots of unity is needed for two
factors only (`Manifold3.LensClassification.modEq_or_modEq_of_norm_eq`). Departure: the
combinatorial torsion is not used, neither its invariance nor its value for lens spaces; the
equation between roots of unity comes from the Alexander polynomial of a link that a diffeomorphism
gives in the sphere (`Canon.Link.modEq_of_solidTorus_filling`). -/
theorem plEquiv_iff_proved (p : ℕ) (hp : 2 ≤ p) (q q' : ℤ) (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') :
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p q)),
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) ∧
        Nonempty (Manifold.Orientation (𝓡 3) (LensSpace p q)) ∧
        ∃ T : TriangulationB (LensSpace p q), T.IsOfClass (𝓡 3) ∞) ∧
    ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q)]
      [IsManifold (𝓡 3) ∞ (LensSpace p q)]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q')]
      [IsManifold (𝓡 3) ∞ (LensSpace p q')],
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) →
      (∃ π, IsLensSpaceProjection (M := LensSpace p q') (𝓡 3) p q' π) →
      ∀ (T : TriangulationB (LensSpace p q)) (T' : TriangulationB (LensSpace p q')),
        T.IsOfClass (𝓡 3) ∞ → T'.IsOfClass (𝓡 3) ∞ →
        (Nonempty (SimplicialComplex.PLEquiv
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T'.complex.toPreAbstractSimplicialComplex)) ↔
          (q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p]) ∨
            (q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p])) := by
  refine ⟨exists_projection_and_triangulation (by omega) hq, ?_⟩
  intro _ _ _ _ hπ hπ' T T' hT hT'
  obtain ⟨π, hπ⟩ := hπ
  obtain ⟨π', hπ'⟩ := hπ'
  rw [or_assoc]
  refine ⟨fun h => ?_, fun h => nonempty_plEquiv_of_modEq (by omega) hπ hπ' h hT hT'⟩
  obtain ⟨e⟩ := h
  obtain ⟨E⟩ := T.nonempty_homeomorph_of_plEquiv T' e
  exact modEq_of_homeomorph (by omega) hq hq' E

/-- Brody's theorem on lens spaces.

Route: a homeomorphism forces `p = p'` by the fundamental group
(`Manifold3.ComplexSphere.isEmpty_homeomorph_of_cyclic_of_ne`) and the congruences on `q`, `q'` by
`Manifold3.LensSpace.modEq_of_homeomorph`; these give a diffeomorphism, hence by Whitehead a
piecewise linear homeomorphism (`Manifold3.LensSpace.nonempty_plEquiv_of_modEq`). Moise's theorem,
from which the source deduces the result, is used for the congruences, in its smooth form:
homeomorphic closed orientable 3-manifolds are diffeomorphic
(`Canon.nonempty_diffeomorph_of_homeomorph`). Departure: the torsion of Reidemeister and Whitehead
is not used. Instead, as in the approach of Brody, the diffeomorphism carries a core circle to a
knot, and the complement of this knot is an open solid torus; this gives the congruences by an
Alexander polynomial (`Canon.Link.modEq_of_solidTorus_filling`). -/
theorem nonempty_homeomorph_iff_plEquiv_proved (p p' : ℕ) (hp : 2 ≤ p) (hp' : 2 ≤ p') (q q' : ℤ)
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p' : ℤ) q') :
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p q)),
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) ∧
        Nonempty (Manifold.Orientation (𝓡 3) (LensSpace p q)) ∧
        ∃ T : TriangulationB (LensSpace p q), T.IsOfClass (𝓡 3) ∞) ∧
    ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q)]
      [IsManifold (𝓡 3) ∞ (LensSpace p q)]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p' q')]
      [IsManifold (𝓡 3) ∞ (LensSpace p' q')],
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) →
      (∃ π, IsLensSpaceProjection (M := LensSpace p' q') (𝓡 3) p' q' π) →
      ∀ (T : TriangulationB (LensSpace p q)) (T' : TriangulationB (LensSpace p' q')),
        T.IsOfClass (𝓡 3) ∞ → T'.IsOfClass (𝓡 3) ∞ →
        (Nonempty (LensSpace p q ≃ₜ LensSpace p' q') ↔
          Nonempty (SimplicialComplex.PLEquiv
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
            (SimplicialComplex.onFinsupp (𝕜 := ℝ)
              T'.complex.toPreAbstractSimplicialComplex))) := by
  refine ⟨exists_projection_and_triangulation (by omega) hq, ?_⟩
  intro _ _ _ _ hπ hπ' T T' hT hT'
  refine ⟨fun h => ?_, fun h => T.nonempty_homeomorph_of_plEquiv T' h.some⟩
  obtain ⟨e⟩ := h
  obtain ⟨π, hπ⟩ := hπ
  obtain ⟨π', hπ'⟩ := hπ'
  obtain rfl : p = p' := by
    by_contra hne
    exact (ComplexSphere.isEmpty_homeomorph_of_cyclic_of_ne (f := mk p q) (f' := mk p' q')
      isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p (by omega)) (by omega)
      hq (mk_eq_mk_iff p q) isQuotientMap_quotient_mk'
      (Circle.isPrimitiveRoot_exp_two_pi_div p' (by omega)) (by omega) hq' (mk_eq_mk_iff p' q')
      hne).false e
  exact nonempty_plEquiv_of_modEq (by omega) hπ hπ' (modEq_of_homeomorph (by omega) hq hq' e) hT hT'

end Manifold3.LensSpace
