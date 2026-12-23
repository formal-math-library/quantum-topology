import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LineFactor
import Canon.Lemmas.FurtherProofs.BundleProducts.AffineSpaces

/-!
# Affine spaces and covector factors

Products of projective lines are covector factors: projections from products with them see isolated
covectors. Affine spaces are open in them.

## Main results

* `SatakeTheory.MainEquivalence.isCovectorFactor_id`: a point is a covector factor.
* `SatakeTheory.MainEquivalence.exists_isOpenImmersion_affineSpace`: affine spaces.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory
open LanglandsStatement (testScheme)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **A point is a covector factor.** -/
theorem isCovectorFactor_id : IsCovectorFactor (𝟙 (Spec (CommRingCat.of k))) := by
  refine ⟨inferInstance, inferInstance, fun U _ hU => ?_⟩
  have := hU.1
  have : IsIso (productProjection U (𝟙 (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsIso (pullback.fst U.hom (𝟙 (Spec (CommRingCat.of k)))))
  have : IsIso ((Over.forget _).map (productProjection U (𝟙 (Spec (CommRingCat.of k))))) := this
  have := isIso_of_reflects_iso (productProjection U (𝟙 (Spec (CommRingCat.of k)))) (Over.forget _)
  exact .of_isIso _

variable (k) in
/-- **Affine spaces are open in covector factors.** -/
theorem exists_isOpenImmersion_affineSpace (d : ℕ) :
    ∃ (Q : Over (Spec (CommRingCat.of k))) (j : testScheme (.of k (MvPolynomial (Fin d) k)) ⟶ Q),
      IsCovectorFactor Q.hom ∧ IsOpenImmersion j.left := by
  let A (d : ℕ) : Over (Spec (CommRingCat.of k)) := testScheme (.of k (MvPolynomial (Fin d) k))
  induction d with
  | zero =>
    refine ⟨Over.mk (𝟙 _), Over.homMk (A 0).hom (Category.comp_id _), isCovectorFactor_id, ?_⟩
    have : IsIso (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 0) k))) :=
      (MvPolynomial.isEmptyRingEquiv k (Fin 0)).symm.toCommRingCatIso.isIso_hom
    exact inferInstanceAs
      (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 0) k)))))
  | succ d ih =>
    obtain ⟨Q, j, hQ, hj⟩ := ih
    obtain ⟨e⟩ := nonempty_iso_affineSpace_of_isLimit (tensorProductIsBinaryProduct (A d) (A 1))
      (Iso.refl _) (Iso.refl _)
    let c : A 1 ⟶ projectiveLine k := Over.homMk (projectiveLine.chart k 0)
      (projectiveLine.chart_hom k 0)
    have hc : IsOpenImmersion c.left := inferInstanceAs (IsOpenImmersion (projectiveLine.chart k 0))
    have he : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    have hjc : IsOpenImmersion (j ⊗ₘ c).left := by
      rw [Over.tensorHom_left]
      infer_instance
    exact ⟨Q ⊗ projectiveLine k, e.inv ≫ (j ⊗ₘ c), hQ.prod (isCovectorFactor_projectiveLine k),
      inferInstanceAs (IsOpenImmersion (e.inv.left ≫ (j ⊗ₘ c).left))⟩

end SatakeTheory.MainEquivalence

end
