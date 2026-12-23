/-
The twists which carry finitely many classes of multicurves into the cone of a pants pattern
preserve the even skeins.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeTwist
import Canon.Lemmas.Skein.ClosedDomain.ClassIsotopy
import Canon.Lemmas.Skein.ChebyshevFrobenius.Uniqueness
import Canon.Lemmas.Skein.EvenTransfer

/-!
# Reaching the cone of a pants pattern, with the even skeins

Let the closed surface `S` be triangulated by the closed triangles of a pants pattern `Q`, with
one vertex on every pants curve.  Every finite set of isotopy classes of smooth multicurves of
`S` is carried into the cone of the pattern by one diffeomorphism of `S`, a composite of twists
about the pants curves (`Skein.exists_diffeo_forall_mem_coneVectors`).  The automorphisms which
this diffeomorphism induces on the skein algebras of `S` at two parameters are intertwined by
every Chebyshev-Frobenius homomorphism, and each of them maps the even skeins onto the even
skeins, a diffeomorphism carrying even diagrams to even diagrams.

## Main statements

* `Skein.SkeinAlgebra.exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors_evenSubmodule`:
  the automorphisms of the two skein algebras which carry a finite set of isotopy classes of
  smooth multicurves into the cone, intertwined by a Chebyshev-Frobenius homomorphism `Ch`; the
  inverse of the automorphism of the source of `Ch` maps the even skeins into themselves.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum Surface

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] {P Γ : Type*}
  [Finite P] [Finite Γ] {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ}

/-- **Twists carry finitely many classes into the cone and preserve the even skeins.**  Let `T`
be a triangulation of the oriented surface `S` without boundary by a pants pattern `Q` and
`lam` its restriction to the complement `U` of the vertices, a smooth ideal triangulation, and
let `Ch` be a Chebyshev-Frobenius homomorphism from the skein algebra of `S` at `Aε` to the
skein algebra at `Aζ`.  For every finite set of isotopy classes of smooth multicurves of `S`
there are automorphisms `eζ` and `eε` of the two skein algebras and a map `φ` of subsets of `S`
such that

* `φ` carries smooth multicurves to smooth multicurves, and `eζ` and `eε` send the class of a
  smooth multicurve `C` to the class of `φ C`;
* `Ch` intertwines `eε` and `eζ`;
* the inverse of `eε` maps the even skeins at `Aε` into themselves;
* for every `C` in one of the given classes, `φ C` is isotopic to a subset in normal position
  with edge numbers in the cone.

Here `φ` is the image under a composite of powers of the twists about the pants curves, and
`eζ`, `eε` are the automorphisms which this diffeomorphism induces: they map the class of every
subset to the class of its image, and the image of an even diagram is an even diagram. -/
theorem SkeinAlgebra.exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors_evenSubmodule
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) {R : Type*} [CommRing R]
    {Aε Aζ : Rˣ} {N : ℕ} {Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R Aζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) (s : Finset (SmoothMulticurveClass S)) :
    ∃ (eζ : SkeinAlgebra o R Aζ ≃ₐ[R] SkeinAlgebra o R Aζ)
      (eε : SkeinAlgebra o R Aε ≃ₐ[R] SkeinAlgebra o R Aε) (φ : Set S → Set S),
      (∀ C, IsSmoothMulticurve C → IsSmoothMulticurve (φ C) ∧
        eζ (curveClass o R Aζ C) = curveClass o R Aζ (φ C) ∧
        eε (curveClass o R Aε C) = curveClass o R Aε (φ C)) ∧
      (∀ y, eζ (Ch y) = Ch (eε y)) ∧
      (∀ y ∈ evenSubmodule o R Aε, eε.symm y ∈ evenSubmodule o R Aε) ∧
      ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ),
        lam.IsNormalCurve C' k ∧ k ∈ Q.coneVectors ∧
        SmoothIsotopic (φ C) (Subtype.val '' C' : Set S) := by
  cases nonempty_fintype P
  cases nonempty_fintype Γ
  obtain ⟨f, hf, h⟩ := exists_diffeo_forall_mem_coneVectors.{0} hST hQ s
  let Φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S := ⟨f.toEquiv, hf.1.1.1, hf.1.1.2.1⟩
  have hΦ : o.Preserves o Φ := hf.1.1.2.2
  have hS : ∀ x : S, (𝓡∂ 2).IsInteriorPoint x := fun x =>
    BoundarylessManifold.isInteriorPoint
  refine ⟨SkeinAlgebra.mapAlgEquiv Φ hΦ, SkeinAlgebra.mapAlgEquiv Φ hΦ, fun C => f '' C,
    fun C hC => ⟨SkeinAlgebra.isSmoothMulticurve_image_of_mem_diffeoGroup hf hC,
      SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ hS C,
      SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ hS C⟩,
    fun y => SkeinAlgebra.mapAlgEquiv_chebyshevFrobenius Φ hΦ hCh hCh y, fun y hy => ?_,
    fun c hc C hC => ?_⟩
  · rw [← SkeinAlgebra.map_mapAlgEquiv_evenSubmodule (R := R) (A := Aε) Φ hΦ hS] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxy : (SkeinAlgebra.mapAlgEquiv (R := R) (A := Aε) Φ hΦ).symm
        ((SkeinAlgebra.mapAlgEquiv (R := R) (A := Aε) Φ hΦ).toLinearMap x) = x :=
      AlgEquiv.symm_apply_apply _ x
    rw [hxy]
    exact hx
  · obtain ⟨C', k, hC', hk, hclass⟩ := h c hc C hC
    exact ⟨C', k, hC', hk, (isSmoothMulticurve_and_smoothIsotopic_of_curveClass_eq o
      (SkeinAlgebra.isSmoothMulticurve_image_of_mem_diffeoGroup hf
        (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC)) hC' (hclass ℤ 1)).2⟩

end Skein
