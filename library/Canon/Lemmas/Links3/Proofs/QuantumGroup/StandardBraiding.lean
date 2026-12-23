import Canon.Lemmas.Links3.Proofs.QuantumGroup.IntegralRepresentations

/-!
# The standard braiding of the integral representations

The proofs choose a braiding `Canon.RepQFd.standardBraided` of the integral representations of the
root datum of a connected reductive group `G`. It is the braiding of the official ribbon category
`QuantumGroup.RibbonDatum.laurentRibbon`, carried over by the comparison functor, and no other
braiding of the integral representations is.

## Main result

* `Published3.Links.IntegralRepresentations.eq_standardBraided_iff`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal QuantumGroup
open scoped LaurentPolynomial

noncomputable section

namespace Published3.Links.IntegralRepresentations

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {J X : Type} [AddCommGroup X] (eI : J ≃ I)
  (eX : X ≃+ Λ) {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

/-- A braiding of the integral representations is the chosen standard one exactly when the
comparison takes the official braiding to it. -/
theorem eq_standardBraided_iff
    (B : BraidedCategory (Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom)) :
    B = Canon.RepQFd.standardBraided (D.otherForm eX)
        (G.isReductive_otherRootDatum eI eX).finiteType (D.isBraidingForm_otherForm eI eX) ↔
      ∀ V W : (D.laurentRibbon hD).Obj,
        μ (comparison eI eX D hD) V W ≫ (comparison eI eX D hD).map (β_ V W).hom =
          (B.braiding ((comparison eI eX D hD).obj V) ((comparison eI eX D hD).obj W)).hom ≫
            μ (comparison eI eX D hD) W V := by
  let S := Canon.RepQFd.standardBraided (D.otherForm eX)
    (G.isReductive_otherRootDatum eI eX).finiteType (D.isBraidingForm_otherForm eI eX)
  have hS := (@isStandardBraiding_iff _ _ _ _ _ _ _ _ _ _ eI eX _ D hD S).1
    (Canon.RepQFd.isStandardBraiding_standardBraided _ _)
  refine ⟨fun h => h ▸ hS, fun h =>
    braidedCategory_eq_of_essSurj (comparison eI eX D hD) B S fun V W => ?_⟩
  rw [← cancel_mono (μ (comparison eI eX D hD) W V)]
  exact (h V W).symm.trans (hS V W)

end Published3.Links.IntegralRepresentations
