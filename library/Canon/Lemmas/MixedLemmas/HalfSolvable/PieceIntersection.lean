/-
Intersection numbers read in a piece of a manifold.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.RelativeCohomology.CapCycle

/-!
# Intersection numbers read in a piece

Let `T` be a space embedded in the interior of an oriented 4-manifold, with a chain that
represents the orientation on a compact set `A`, and let `α` be a cocycle of the interior which
vanishes off `A`.  The cap product of the chain with `α` is a class of `T`, and its intersection
number with a class of the interior is the value of `α` on that class.

## Main results

* `MixedLemmas.HalfSolvable.exists_isCapClass`: relative cocycles have cap classes.
* `MixedLemmas.HalfSolvable.isIntersectionNumber_of_isCapClass`: the intersection number.
-/

open AlgebraicTopology CategoryTheory TopManifold Manifold.IsHomologyIntersectionForm

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- A relative cocycle has a cap class with every chain whose boundary lies in the subset. -/
theorem exists_isCapClass {X : Type} [TopologicalSpace X] {p q : ℕ} {S : Set X}
    {μ : singularChain X (p + q)} {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCocycles ℤ X ℤ S q)
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X S (p + q - 1)) :
    ∃ x, IsCapClass μ α x := by
  obtain ⟨c, hc, -⟩ := exists_cycles_iCycles_eq_symm (capChain p q (p + q) α μ)
    (singularChainBoundary_capChain_of_mem_relativeCocycles p q _ rfl hα hμ)
  refine ⟨_, c, rfl, fun φ => ?_⟩
  rw [hc, singularChainEval_symm_apply, linearCombination_capChain_eq_cochainCupAux,
    cochainCup_eq_cochainCupAux]

/-- **The intersection number of a cap class of a piece.**  It is the value of the cocycle. -/
theorem isIntersectionNumber_of_isCapClass {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {o : Orientation (2 + 2) X}
    {O : singularChain ↥(manifoldInterior (2 + 2) X) (2 + 2) →
      ↥(manifoldInterior (2 + 2) X) → Prop}
    (hO : ∀ z x, O z x → relChainClass {x}ᶜ (2 + 2) z = (o.toFun x).val)
    {O' : singularChain T (2 + 2) → T → Prop} {ν : C(T, ↥(manifoldInterior (2 + 2) X))}
    (hν : Function.Injective ν) (hνO : MapsOrientation ν O' O) {A : Set T} (hA : IsCompact A)
    {μ : singularChain T (2 + 2)} (hμ : IsOrientedFundamentalChain O' A μ)
    {α : singularCochain ↥(manifoldInterior (2 + 2) X) ℤ 2}
    (hα : α ∈ relativeCocycles ℤ ↥(manifoldInterior (2 + 2) X) ℤ (ν '' A)ᶜ 2)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of T)}
    (hx : IsCapClass μ (singularCochainMap ℤ ℤ 2 ν α) x)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(manifoldInterior (2 + 2) X))) :
    IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(manifoldInterior (2 + 2) X), X)).comp ν))).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom y)
      (singularCocycleEval ℤ 2 ⟨α, hα.2⟩ y) := by
  have hpush := hμ.singularChainPush hν hνO
  refine ⟨_, y, ν '' A, singularChainPush (2 + 2) ν μ, ⟨α, hα⟩, ?_, rfl,
    hA.image ν.continuous, hpush.1, fun p hp => hO _ _ (hpush.2 p hp), hx.map ν, rfl⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
  rfl

end MixedLemmas.HalfSolvable
