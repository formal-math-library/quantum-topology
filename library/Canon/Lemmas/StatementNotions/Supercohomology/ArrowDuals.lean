import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Duals
import Canon.Lemmas.StatementNotions.Supercohomology.ArrowSummands

/-!
# Adjoints and duals among the summands of 1-morphisms

* `hasAdjoints_arrowFunctor`: the summands of 1-morphisms with adjoints have adjoints.
* `hasDuals_arrowFunctor`: the linear Gray category of summands of 1-morphisms has duals if `D`
  does.
-/

universe w u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open GrayCategories (Summand)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}

/-- The summands of 1-morphisms with adjoints have adjoints. -/
theorem hasAdjoints_arrowFunctor (hD : ∀ {i j : ι} {x y : D.hom i j} (f : x ⟶ y), HasAdjoints f)
    {i j : ι} {P Q : (arrowFunctor.obj D).hom i j} (F : P ⟶ Q) : HasAdjoints F := by
  obtain ⟨⟨G, ⟨a⟩⟩, G', ⟨a'⟩⟩ := Summand.hasAdjoints_hom hD (P := P.1) (Q := Q.1) F
  exact ⟨⟨G, ⟨⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩⟩⟩, G',
    ⟨⟨a'.unit, a'.counit, a'.left_triangle, a'.right_triangle⟩⟩⟩

/-- The linear Gray category of summands of 1-morphisms has duals if `D` does. -/
theorem hasDuals_arrowFunctor (hD : D.HasDuals) : (arrowFunctor.obj D).HasDuals := fun P => by
  obtain ⟨x, hx⟩ := P.2.down.down
  obtain rfl : P = (arrowInclusion.app D).obj _ _ x := Sigma.ext hx (IsWhole.heq hx _ _)
  obtain ⟨⟨y, hy⟩, z, hz⟩ := hD x
  exact ⟨⟨_, isDualPair_map (arrowInclusion.app D) hy⟩, _,
    isDualPair_map (arrowInclusion.app D) hz⟩

end FurtherProofs.MultifusionClassification
