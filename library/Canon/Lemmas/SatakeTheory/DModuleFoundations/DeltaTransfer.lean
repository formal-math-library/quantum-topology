import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates
import Canon.Lemmas.SatakeTheory.DModuleFoundations.TransferCharts

/-!
# The transfer bimodule of a point

For a point `i` of a scheme `Z` smooth over a field of characteristic zero the sections of
`D_{Z←pt}` are the derivatives of the delta function at `i`.

## Main results

* `ClassicalLanglands.exists_deltaEquiv`, `ClassicalLanglands.exists_deltaEquiv_affineSpace`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry MvPolynomial TopologicalSpace

attribute [local instance] sectionsAlgebra

open Point

variable {k : Type u} [Field k]

theorem top_le_dimensionLocus_point : ⊤ ≤ dimensionLocus (point k) 0 :=
  le_sSup (inferInstanceAs (SmoothOfRelativeDimension 0 ((⊤ : (point k).left.Opens).ι ≫ 𝟙 _)))

local instance : Smooth (point k).hom := inferInstanceAs (Smooth (𝟙 _))

/-- For a point `i` of `Z` the sections of `D_{Z←pt}` are the derivatives of the delta function at
`i`: they are the polynomials in the derivations of `Z`, a function multiplies the delta function
by its value at `i`, and `[∂ⱼ, xⱼ] = 1`. -/
theorem exists_deltaEquiv [CharZero k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    (i : point k ⟶ Z) {V : Z.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(Z.left, V) (Fin n)) (hn : V ≤ dimensionLocus Z n)
    (h : ⊤ ≤ i.left ⁻¹ᵁ V) :
    ∃ e : MvPolynomial (Fin n) k ≃+ (formRelativeAction i).carrier.obj (.op ⊤),
      (∀ j q, (formRelativeAction i).act h ((differentialFrameOn Z hV c).op j) (e q) =
        e (q * X j)) ∧
      (∀ (a : Γ(Z.left, V)) (r : k), pullbackSections i h a = algebraMap k _ r →
        (formRelativeAction i).act h (mulOn Z V a) (e 1) = e (C r)) ∧
      ∀ (j : Fin n) (r : k), pullbackSections i h (c.coord j) = algebraMap k _ r →
        ∀ q, (formRelativeAction i).act h (mulOn Z V (c.coord j)) (e q) =
          e (C r * q - pderiv j q) :=
  exists_deltaEquiv_of_bijective i (isAffineOpen_top (Spec (.of k)))
    (emptyCoordinates algebraMap_top_bijective.2) top_le_dimensionLocus_point hV c hn h
    algebraMap_top_bijective

/-- On affine space the sections of `D_{𝔸ⁿ←pt}` at the point `x` have the basis `∂ᵐδ`, where
`p δ = p(x) δ` for the polynomials `p`. -/
theorem exists_deltaEquiv_affineSpace [CharZero k] {n : ℕ} (i : point k ⟶ affineSpaceOver k n)
    [Smooth (affineSpaceOver k n).hom] :
    ∃ (x : Fin n → k) (e : MvPolynomial (Fin n) k ≃+ (formRelativeAction i).carrier.obj (.op ⊤)),
      (∀ j q, (formRelativeAction i).act le_top ((differentialFrameOn (affineSpaceOver k n)
        (isAffineOpen_top (Spec _)) (affineSpaceCoordinates k n)).op j) (e q) = e (q * X j)) ∧
      (∀ p, (formRelativeAction i).act le_top (mulOn _ ⊤ (functionsOnSpec k _ p)) (e 1) =
        e (C (eval x p))) ∧
      ∀ j q, (formRelativeAction i).act le_top (mulOn _ ⊤ (functionsOnSpec k _ (X j))) (e q) =
        e (C (x j) * q - pderiv j q) := by
  let v : MvPolynomial (Fin n) k →ₐ[k] Γ((point k).left, ⊤) :=
    (pullbackSections i le_top).comp (functionsOnSpec k (MvPolynomial (Fin n) k)).toAlgHom
  choose x hx using fun j => algebraMap_top_bijective.2 (v (X j))
  have hv : v = (Algebra.ofId k _).comp (aeval x) := algHom_ext fun j => by
    rw [← hx, AlgHom.comp_apply, aeval_X]
    rfl
  have hn : (⊤ : (affineSpaceOver k n).left.Opens) ≤ dimensionLocus (affineSpaceOver k n) n :=
    (LanglandsStatement.dimensionLocus_eq_top _ n).ge
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_deltaEquiv i (isAffineOpen_top (Spec _))
    (affineSpaceCoordinates k n) hn le_top
  refine ⟨x, e, h₁, fun p => h₂ _ _ ?_, fun j q => h₃ j _ (hx j).symm q⟩
  exact (DFunLike.congr_fun hv p).trans (congrArg (algebraMap k _) (congrFun (aeval_eq_eval x) p))

end ClassicalLanglands
