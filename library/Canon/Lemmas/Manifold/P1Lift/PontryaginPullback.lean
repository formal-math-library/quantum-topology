import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginExistence
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginInvariance

/-!
# The first Pontryagin class of a map to the Grassmannian

The bundle of a composite `θ ∘ g` with a map `θ` to the Grassmannian is the pullback along `g` of
the bundle of `θ`, so over a compact space its first Pontryagin class is the pullback of that of
`θ`.

## Main results

* `TopCat.isFirstPontryaginClass_comp`
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle CobordismProgram

noncomputable section

namespace TopCat

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map from the bundle of a composite to the bundle of the second map. -/
def pullbackFibre (θ : C(X, infiniteGrassmannian d)) (g : C(Y, X)) :
    BundleMap ℝ (EuclideanSpace ℝ (Fin d)) (TangentialFibre (θ.comp g))
      (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) where
  baseMap := g
  fiberEquiv y := .refl ℝ (TangentialFibre θ (g y))
  continuous_toFun := continuous_induced_rng.2 <|
    (g.continuous.comp (continuous_fst.comp continuous_induced_dom)).prodMk
      (TangentialFibre.continuous_vec _)

/-- **The first Pontryagin class of a pullback** along a map from a compact space is the pullback of
the class. -/
theorem isFirstPontryaginClass_comp [CompactSpace Y] [Nonempty Y]
    {θ : C(X, infiniteGrassmannian d)} (g : C(Y, X)) {c : singularCohomologyB ℤ X ℤ 4}
    (hc : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) c) :
    IsFirstPontryaginClass (EuclideanSpace ℝ (Fin d)) (TangentialFibre (θ.comp g))
      (singularCohomologyB.map ℤ ℤ 4 g c) := by
  obtain ⟨c', hc', -⟩ := existsUnique_isFirstPontryaginClass (F := EuclideanSpace ℝ (Fin d))
    (E := TangentialFibre (θ.comp g))
  exact hc'.eq_map (pullbackFibre θ g) rfl hc ▸ hc'

end TopCat
