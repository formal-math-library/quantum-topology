/-
The form of a Feynman graph by the factors of its pairing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Vanishing

/-!
# The form of a Feynman graph by the factors of its pairing

The faces of configuration integrals are defined for a product of factors.  The form of a Feynman
graph, on any number of vectors, is such a product up to a sign.

* `FieldTheoryResults.BVBFV.ResidualSpace.formValue_graphForm_eq_valueList`: the form as a product.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- **The form of a Feynman graph** is the signed product of the factors of its pairing. -/
theorem formValue_graphForm_eq_valueList {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)
    (x : Fin k → P.M) (y : Fin (boundaryVertices l).length → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n k (boundaryVertices l).length) :
    Supplements.formValue (W.graphForm Γ δ x y) w =
      signValue (graphSign (V := V.toInteraction) (G := W.gaugeData) δ.next) *
        wedgeValue (valueList W.gaugeData
          (graphPointFactors (V := V.toInteraction) (G := W.gaugeData) δ.next) x y) w := by
  refine Eq.trans ?_ ((graphSign_mul_wedgeValue_slots (W.isGraph_next δ) x y w).symm.trans
      (congrArg (_ * wedgeValue · w) (map_value_graphPointFactors (V := V.toInteraction)
        (G := W.gaugeData) δ.next x y).symm))
  have key : ∀ s F, Γ.sign = s → W.graphFactors δ x y = F →
      Supplements.formValue (W.graphForm Γ δ x y) w =
        signValue s *
          signedProduct F (configurationDimension n k (boundaryVertices l).length) w := by
    rintro _ _ rfl rfl
    unfold ResidualSpace.graphForm Supplements.formValue signedProduct wedgeValue
    by_cases h : degreeSum (List.map Prod.fst (W.graphFactors δ x y)) = N
    · subst h
      simp [signValue, configurationDimension, Units.smul_def, mul_assoc]
    · simp [h]
  obtain ⟨f, hf, hs⟩ := W.exists_sign_eq δ
  refine Eq.trans ?_ (graphIntegrand_eq_signedProduct (W.isGraph_next δ) W.deg_le f
    (W.places_perm δ) ?_ x y w (configurationDimension n k (boundaryVertices l).length)).symm
  · refine key _ _ hs ?_
    first
      | exact (W.map_slotFactor_places δ x y).symm
      | rfl
  · simp only [W.parts_eq_slotBlock δ] at hf
    exact hf

end FieldTheoryResults.BVBFV.ResidualSpace
