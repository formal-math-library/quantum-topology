/-
Intersection numbers read on singular cycles of the interior.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Cycles
import Canon.Lemmas.MixedLemmas.HalfSolvable.IntersectionNumber

/-!
# Intersection numbers of cycles

The classes of an oriented manifold come from cycles of the interior.  A cycle with an intersection
number has a dual cochain with compact support, whose values on the cycles of the interior are the
intersection numbers.

## Main definitions

* `MixedLemmas.chainClass`: the homology class of a cycle.

## Main results

* `MixedLemmas.IsIntersectionNumber.exists_dual_cochain`
-/

open AlgebraicTopology CategoryTheory Set TopManifold

noncomputable section

namespace MixedLemmas

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The homology class of a cycle. -/
def chainClass (c : singularChain X k) : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
  cycleClass ℤ (singularChainComplexB ℤ X) k ((singularChainLinearEquivFinsupp ℤ X k).symm c)

/-- Every class is the class of a cycle. -/
theorem exists_chainClass_eq (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    ∃ c : singularChain X k, singularChainBoundary X k c = 0 ∧ chainClass c = x := by
  obtain ⟨L, hL, hLc, -⟩ := FarTopology.Rank.exists_classMap (X := X) k
  obtain ⟨c, hc⟩ := hL x
  exact ⟨c.1, c.2, (hLc c).symm.trans hc⟩

/-- The class of the image of a cycle. -/
theorem map_chainClass (f : C(X, Y)) {c : singularChain X k}
    (hc : singularChainBoundary X k c = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f)).hom (chainClass c) = chainClass (singularChainPush k f c) :=
  homologyMap_cycleClass_symm f c hc

/-- The value of a cocycle on the class of a cycle. -/
theorem singularCocycleEval_chainClass {A : Type} [AddCommGroup A] (w : singularCocyclesB ℤ X A k)
    {c : singularChain X k} (hc : singularChainBoundary X k c = 0) :
    singularCocycleEval ℤ k w (chainClass c) = Finsupp.linearCombination ℤ w.1 c :=
  kronecker_mk_cycleClass_symm w c hc

/-- Every class of a manifold is the class of a cycle of the interior. -/
theorem exists_interior_chainClass_eq [NeZero k] (hX : IsTopologicalManifold k X) {n : ℕ}
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    ∃ c : singularChain ↥(manifoldInterior k X) n, singularChainBoundary _ n c = 0 ∧
      chainClass (singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ c) = x := by
  obtain ⟨x', rfl⟩ := (bijective_homologyMap_manifoldInterior hX n).2 x
  obtain ⟨c, hc, rfl⟩ := exists_chainClass_eq x'
  exact ⟨c, hc, (map_chainClass _ hc).symm⟩

/-- **A cycle with an intersection number has a dual cochain**, with compact support in the
interior, whose values on the cycles of the interior are the intersection numbers. -/
theorem IsIntersectionNumber.exists_dual_cochain (hX : IsTopologicalManifold (k + k) X)
    (hk : 0 < k) {o : Orientation (k + k) X}
    {O : singularChain ↥(manifoldInterior (k + k) X) (k + k) →
      ↥(manifoldInterior (k + k) X) → Prop} (hO : IsOrientation O)
    (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (k + k) z ∈
        singularChainsIn ↥(manifoldInterior (k + k) X) {p}ᶜ (k + k - 1) ∧
      relChainClass {p}ᶜ (k + k) z = (o.toFun p).val)
    {c : singularChain ↥(manifoldInterior (k + k) X) k} (hc : singularChainBoundary _ k c = 0)
    {x y m} (hx : chainClass (singularChainPush k ⟨Subtype.val, continuous_subtype_val⟩ c) = x)
    (h : IsIntersectionNumber o x y m) :
    ∃ α ∈ compactSupportCocycles (univ : Set ↥(manifoldInterior (k + k) X)) k,
      (∀ w : singularCochain ↥(manifoldInterior (k + k) X) ℚ k, singularCoboundary ℚ _ ℚ k w = 0 →
        Finsupp.linearCombination ℤ w c = Oriented.cupPairing O univ w α) ∧
      ∀ b, singularChainBoundary _ k b = 0 → ∀ m', IsIntersectionNumber o x
        (chainClass (singularChainPush k ⟨Subtype.val, continuous_subtype_val⟩ b)) m' →
        Finsupp.linearCombination ℤ α b = m' := by
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨x', α, hx', hα, hdual, hval⟩ := h.exists_dual hX hk hO hOo
  obtain rfl : chainClass c = x' := (bijective_homologyMap_manifoldInterior hX k).1
    ((map_chainClass _ hc).trans (hx.trans hx'.symm))
  refine ⟨ratCochain α.1, hα, fun w hw => ?_, fun b hb m' h' => ?_⟩
  · exact (singularCocycleEval_chainClass ⟨w, hw⟩ hc).symm.trans (hdual ⟨w, hw⟩)
  · rw [linearCombination_ratCochain, ← singularCocycleEval_chainClass α hb,
      hval _ m' (by rwa [map_chainClass _ hb])]

end MixedLemmas
