import Canon.Lemmas.MainEquivalence.Isogeny.RootedChains

/-!
# Maps of chains with roots and of the induced chains

Along a map of groups that keeps relative determinants, a map of induced points with roots is a map
of the points as soon as its map of chains is.

## Main results

* `MainEquivalence.exists_rootedMap_eq`, `MainEquivalence.rootedHom_eq_of_map`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (dφ : DetTransfer.{u, w} φ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Rooted

variable {A B : RootedChainPoint.{u, w} k H₁ X} {T : InducedBundles φ A.chain}
  {S : InducedBundles φ B.chain}

/-- **A map of induced points with roots comes from the points** if its map of chains does. -/
theorem exists_rootedMap_eq {f : ChainPoint.Hom A.chain B.chain}
    {g : RootedChainPoint.Hom (rootedChain dφ T) (rootedChain dφ S)}
    (h : InducedBundles.map T S f = g.chain) :
    ∃ m : RootedChainPoint.Hom A B, m.chain = f ∧ rootedMap dφ T S m = g := by
  obtain ⟨c, r, hs, hq, hm⟩ := g
  dsimp only at h
  subst h
  exact ⟨⟨f, r, hs, fun h x y => (dφ.isRunPushed_iff T S f h).1 (hq h x y), hm⟩, rfl, rfl⟩

/-- Maps of points with roots are determined by the maps of chains and of the induced points. -/
theorem rootedHom_eq_of_map {m m' : RootedChainPoint.Hom A B} (h : m.chain = m'.chain)
    (h' : rootedMap dφ T S m = rootedMap dφ T S m') : m = m' := by
  obtain ⟨c, r, _, _, _⟩ := m
  obtain ⟨c', r', _, _, _⟩ := m'
  dsimp only at h
  subst h
  obtain rfl : @r = @r' := eq_of_heq (RootedChainPoint.Hom.mk.inj h').2
  rfl

end Rooted

end MainEquivalence
