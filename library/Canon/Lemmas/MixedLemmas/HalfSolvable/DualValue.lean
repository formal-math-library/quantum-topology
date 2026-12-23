/-
The values of dual cocycles in the interior of an oriented topological manifold.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.DualCocycle
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorHomology
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# Values of dual cocycles in an oriented topological manifold

Two cocycles of the interior of an oriented topological manifold that are dual to the same class
have the same value on every class.

## Main results

* `MixedLemmas.singularCocycleEval_eq_of_orientation`
-/

open AlgebraicTopology CategoryTheory Manifold.IsHomologyIntersectionForm Set TopManifold

noncomputable section

namespace MixedLemmas

variable {X : Type} [TopologicalSpace X] {k : ℕ}
  {K K' : Set ↥(manifoldInterior (k + k) X)}
  {μ μ' : singularChain ↥(manifoldInterior (k + k) X) (k + k)}
  {α : relativeCocycles ℤ ↥(manifoldInterior (k + k) X) ℤ Kᶜ k}
  {α' : relativeCocycles ℤ ↥(manifoldInterior (k + k) X) ℤ K'ᶜ k}
  {x x' y y' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(manifoldInterior (k + k) X))}

/-- **The value of a dual cocycle on a class depends on the images of the two classes in the
manifold alone.** -/
theorem singularCocycleEval_eq_of_orientation (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)
    (o : Orientation (k + k) X) (hK : IsCompact K) (hK' : IsCompact K')
    (hμ : singularChainBoundary _ (k + k) μ ∈ singularChainsIn _ Kᶜ (k + k - 1))
    (hμ' : singularChainBoundary _ (k + k) μ' ∈ singularChainsIn _ K'ᶜ (k + k - 1))
    (hμo : ∀ p ∈ K, relChainClass {p}ᶜ (k + k) μ = (o.toFun p).val)
    (hμo' : ∀ p ∈ K', relChainClass {p}ᶜ (k + k) μ' = (o.toFun p).val)
    (hα : IsCapClass μ α.1 x) (hα' : IsCapClass μ' α'.1 x')
    (hx : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom x =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom x')
    (hy : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom y =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom y') :
    singularCocycleEval ℤ k ⟨α.1, α.2.2⟩ y = singularCocycleEval ℤ k ⟨α'.1, α'.2.2⟩ y' := by
  have := hX.2.1
  have : NeZero (k + k) := ⟨by omega⟩
  have hinj := (bijective_homologyMap_manifoldInterior hX k).1
  obtain rfl := hinj hx
  obtain rfl := hinj hy
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨O, hO, hOo⟩ := Orientation.exists_isOrientation (d := j + 1 + j) hX o
  have hfund : ∀ {K : Set ↥(manifoldInterior (j + 1 + (j + 1)) X)} {μ},
      singularChainBoundary _ (j + 1 + (j + 1)) μ ∈
        singularChainsIn _ Kᶜ (j + 1 + (j + 1) - 1) →
      (∀ p ∈ K, relChainClass {p}ᶜ (j + 1 + (j + 1)) μ = (o.toFun p).val) →
      IsOrientedFundamentalChain O K μ := fun hμ hμo =>
    ⟨hμ, fun p hp => (hOo _ p).2 ⟨singularChainsIn_mono
      (compl_subset_compl.2 (singleton_subset_iff.2 hp)) _ hμ, hμo p hp⟩⟩
  exact singularCocycleEval_eq_of_isCapClass hO hk hK α.2 (hfund hμ hμo) hK' α'.2
    (hfund hμ' hμo') hα hα' y

end MixedLemmas
