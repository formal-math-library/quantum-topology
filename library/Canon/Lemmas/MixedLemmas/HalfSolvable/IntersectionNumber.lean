/-
Intersection numbers are determined by the classes and read by dual cocycles.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber
import Canon.Lemmas.MixedLemmas.HalfSolvable.DualCocycle
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorHomology
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# Intersection numbers through dual cocycles

Two classes of a topological manifold have at most one intersection number.  A class with an
intersection number has a dual cocycle with compact support in the interior, which reads its
intersection numbers with all classes.

## Main results

* `MixedLemmas.exists_isOrientation_manifoldInterior`
* `MixedLemmas.IsIntersectionNumber.exists_dual`
* `MixedLemmas.IsIntersectionNumber.eq`
-/

open AlgebraicTopology CategoryTheory Set TopManifold

noncomputable section

namespace MixedLemmas

variable {X : Type} [TopologicalSpace X] {k : ℕ} (hX : IsTopologicalManifold (k + k) X)
  (hk : 0 < k) (o : Orientation (k + k) X)

include hX hk

/-- The interior of an oriented manifold is oriented on chains: a chain represents the orientation
at a point when its class there is the local orientation. -/
theorem exists_isOrientation_manifoldInterior :
    ∃ O : singularChain ↥(manifoldInterior (k + k) X) (k + k) →
        ↥(manifoldInterior (k + k) X) → Prop,
      IsOrientation O ∧ ∀ z p, O z p ↔
        singularChainBoundary _ (k + k) z ∈
            singularChainsIn ↥(manifoldInterior (k + k) X) {p}ᶜ (k + k - 1) ∧
          relChainClass {p}ᶜ (k + k) z = (o.toFun p).val := by
  have := hX.2.1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact Orientation.exists_isOrientation (d := j + 1 + j) hX o

variable {o} {O : singularChain ↥(manifoldInterior (k + k) X) (k + k) →
    ↥(manifoldInterior (k + k) X) → Prop} (hO : IsOrientation O)
  (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (k + k) z ∈
      singularChainsIn ↥(manifoldInterior (k + k) X) {p}ᶜ (k + k - 1) ∧
    relChainClass {p}ᶜ (k + k) z = (o.toFun p).val)

include hO hOo

/-- **A class with an intersection number has a dual cocycle**, with compact support in the
interior, whose values on the classes of the interior are the intersection numbers. -/
theorem IsIntersectionNumber.exists_dual {x y m} (h : IsIntersectionNumber o x y m) :
    ∃ (x' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(manifoldInterior (k + k) X)))
      (α : singularCocyclesB ℤ ↥(manifoldInterior (k + k) X) ℤ k),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom x' = x ∧
      ratCochain α.1 ∈ compactSupportCocycles (univ : Set ↥(manifoldInterior (k + k) X)) k ∧
      (∀ w : singularCocyclesB ℤ ↥(manifoldInterior (k + k) X) ℚ k,
        singularCocycleEval ℤ k w x' = Oriented.cupPairing O univ w.1 (ratCochain α.1)) ∧
      ∀ y' m', IsIntersectionNumber o x
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom y') m' →
        singularCocycleEval ℤ k α y' = m' := by
  have := hX.2.1
  have : NeZero (k + k) := ⟨by omega⟩
  have hinj := (bijective_homologyMap_manifoldInterior hX k).1
  have hfund : ∀ {K : Set ↥(manifoldInterior (k + k) X)} {μ},
      singularChainBoundary _ (k + k) μ ∈ singularChainsIn _ Kᶜ (k + k - 1) →
      (∀ p ∈ K, relChainClass {p}ᶜ (k + k) μ = (o.toFun p).val) →
      IsOrientedFundamentalChain O K μ := fun hμ hμo =>
    ⟨hμ, fun p hp => (hOo _ p).2 ⟨singularChainsIn_mono
      (compl_subset_compl.2 (singleton_subset_iff.2 hp)) _ hμ, hμo p hp⟩⟩
  obtain ⟨x', y₀, K, μ, α, hx, -, hK, hμ, hμo, hcap, -⟩ := h
  refine ⟨x', ⟨α.1, α.2.2⟩, hx, ratCochain_mem_compactSupportCocycles hK α.2,
    singularCocycleEval_eq_cupPairing_of_isCapClass hO hK α.2 (hfund hμ hμo) hcap,
    fun y' m' h' => ?_⟩
  obtain ⟨x'', y'', K', μ', α', hx', hy', hK', hμ', hμo', hcap', hm'⟩ := h'
  obtain rfl := hinj (hx'.trans hx.symm)
  obtain rfl := hinj hy'
  rw [← hm']
  exact singularCocycleEval_eq_of_isCapClass hO hk hK α.2 (hfund hμ hμo) hK' α'.2
    (hfund hμ' hμo') hcap hcap' y''

omit hO hOo

/-- **Two classes have at most one intersection number.** -/
theorem IsIntersectionNumber.eq {x y m m'} (h : IsIntersectionNumber o x y m)
    (h' : IsIntersectionNumber o x y m') : m = m' := by
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hX hk o
  obtain ⟨x', α, hx, -, -, hα⟩ := h.exists_dual hX hk hO hOo
  obtain ⟨-, y', -, -, -, -, rfl, -⟩ := id h
  rw [← hα y' m h, hα y' m' h']

end MixedLemmas
