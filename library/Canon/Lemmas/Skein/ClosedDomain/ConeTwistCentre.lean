/-
The twists which carry finitely many classes of multicurves into the cone of a pants pattern act
on the skein algebras at two parameters, compatibly with a Chebyshev-Frobenius homomorphism.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Uniqueness
import Canon.Lemmas.Skein.ClosedDomain.ClassIsotopy
import Canon.Lemmas.Skein.ClosedDomain.ConeTwist

/-!
# Reaching the cone of a pants pattern, at two parameters

Let the closed surface `S` be triangulated by the closed triangles of a pants pattern `Q`, with
one vertex on every pants curve.  Every finite set of isotopy classes of smooth multicurves of
`S` is carried into the cone of the pattern by one diffeomorphism `f` of `S`, a composite of
twists about the pants curves (`Skein.exists_diffeo_forall_mem_coneVectors`).  The diffeomorphism
induces an automorphism of the skein algebra of `S` at every parameter, and these automorphisms
are intertwined by every Chebyshev-Frobenius homomorphism between the skein algebras at two
parameters.

## Main statements

* `Skein.SkeinAlgebra.exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors`: for a
  Chebyshev-Frobenius homomorphism `Ch` from the skein algebra at `Aε` to the skein algebra at
  `Aζ` and a finite set of isotopy classes of smooth multicurves there are automorphisms of the
  two skein algebras, intertwined by `Ch`, which send the class of every smooth multicurve `C`
  to the class of one and the same smooth multicurve `φ C`, and such that `φ C` is isotopic to a
  subset in normal position with edge numbers in the cone for every `C` in one of the classes.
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

/-- **Twists carry finitely many classes into the cone, compatibly with a Chebyshev-Frobenius
homomorphism.**  Let `T` be a triangulation of the oriented surface `S` without boundary by a
pants pattern `Q` and `lam` its restriction to the complement `U` of the vertices, a smooth
ideal triangulation, and let `Ch` be a Chebyshev-Frobenius homomorphism from the skein algebra
of `S` at `Aε` to the skein algebra at `Aζ`.  For every finite set of isotopy classes of smooth
multicurves of `S` there are automorphisms `eζ` and `eε` of the two skein algebras and a map
`φ` of subsets of `S` such that

* `φ` carries smooth multicurves to smooth multicurves, and `eζ` and `eε` send the class of a
  smooth multicurve `C` to the class of `φ C`;
* `Ch` intertwines `eε` and `eζ`;
* for every `C` in one of the given classes, `φ C` is isotopic to a subset in normal position
  with edge numbers in the cone.

Here `φ` is the image under a composite of powers of the twists about the pants curves, and
`eζ`, `eε` are the automorphisms which this diffeomorphism induces. -/
theorem SkeinAlgebra.exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) {R : Type*} [CommRing R]
    {Aε Aζ : Rˣ} {N : ℕ} {Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R Aζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) (s : Finset (SmoothMulticurveClass S)) :
    ∃ (eζ : SkeinAlgebra o R Aζ ≃ₐ[R] SkeinAlgebra o R Aζ)
      (eε : SkeinAlgebra o R Aε ≃ₐ[R] SkeinAlgebra o R Aε) (φ : Set S → Set S),
      (∀ C, IsSmoothMulticurve C → IsSmoothMulticurve (φ C) ∧
        eζ (curveClass o R Aζ C) = curveClass o R Aζ (φ C) ∧
        eε (curveClass o R Aε C) = curveClass o R Aε (φ C)) ∧
      (∀ y, eζ (Ch y) = Ch (eε y)) ∧
      ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ),
        lam.IsNormalCurve C' k ∧ k ∈ Q.coneVectors ∧
        SmoothIsotopic (φ C) (Subtype.val '' C' : Set S) := by
  cases nonempty_fintype P
  cases nonempty_fintype Γ
  obtain ⟨f, hf, h⟩ := exists_diffeo_forall_mem_coneVectors.{0} hST hQ s
  let Φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S := ⟨f.toEquiv, hf.1.1.1, hf.1.1.2.1⟩
  have hΦ : o.Preserves o Φ := hf.1.1.2.2
  have hcl : ∀ (A : Rˣ) (C : Set S), IsSmoothMulticurve C →
      SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ (curveClass o R A C) =
        curveClass o R A (f '' C) := by
    rintro A _ ⟨n, c, hc, hd, rfl⟩
    obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc (fun i => (hc i).1) hd
    exact mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL
  refine ⟨SkeinAlgebra.mapAlgEquiv Φ hΦ, SkeinAlgebra.mapAlgEquiv Φ hΦ, fun C => f '' C,
    fun C hC => ⟨SkeinAlgebra.isSmoothMulticurve_image_of_mem_diffeoGroup hf hC, hcl Aζ C hC,
      hcl Aε C hC⟩,
    fun y => SkeinAlgebra.mapAlgEquiv_chebyshevFrobenius Φ hΦ hCh hCh y, fun c hc C hC => ?_⟩
  obtain ⟨C', k, hC', hk, hclass⟩ := h c hc C hC
  exact ⟨C', k, hC', hk, (isSmoothMulticurve_and_smoothIsotopic_of_curveClass_eq o
    (SkeinAlgebra.isSmoothMulticurve_image_of_mem_diffeoGroup hf
      (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC)) hC' (hclass ℤ 1)).2⟩

end Skein
