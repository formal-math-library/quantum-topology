import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor

/-!
# Crystals of stable systems are known from those on the levels

Two families of functors from the levels to crystals on the lattice ambients with the same functors
give isomorphic crystals for isomorphic stable systems.

## Main results

* `SatakeTheory.OneLabel.LatticeCrystals.nonempty_toCrystals_obj_iso`
-/

noncomputable section

universe u v w x v'

open CategoryTheory LanglandsStatement LanglandsTheory DerivedGeometry

namespace SatakeTheory.OneLabel.LatticeCrystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)} {L L' : LatticeCrystals ρ hP}

/-- **The crystals of stable systems** do not depend on the comparisons of the levels. -/
theorem nonempty_toCrystals_obj_iso (h : L.crystal = L'.crystal) {I : Type v}
    {T : ClassicalPrestack k} (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I)
    (R : Type v') [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
    [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {M N : (eventually R F P).FullSubcategory}
    (e : M ≅ N) :
    Nonempty ((L.toCrystals ℓ i j R).obj M ≅ (L'.toCrystals ℓ i j R).obj N) := by
  let n := LevelFunctors.start M
  have := L.isClosedUnderIsomorphisms n
  obtain ⟨f, -⟩ := SpreadFunctor.existsUnique_iso (isEquivalenceOnto_ofLevel ρ ℓ i j)
    (L.isEquivalenceOnto n le_rfl) (L.invariant_obj n) (L.spread ℓ i j n) (L'.spread ℓ i j n)
    (eqToIso (congrFun h n))
  exact ⟨f.app ⟨_, LevelFunctors.mem le_rfl⟩ ≪≫ (L'.toCrystals ℓ i j R).mapIso e⟩

end SatakeTheory.OneLabel.LatticeCrystals

end
