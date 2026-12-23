import Canon.Lemmas.MainEquivalence.Kunneth.RootedCurveBundles

/-!
# Maps of chains on the curve with roots from maps of their bundles

Chains of modifications on the curve with roots give chains of bundles of a second group with the
same roots.  So a map of the latter whose map of chains comes from one of the given chains comes
from a map of these with roots, and only from one.

## Main results

* `MainEquivalence.CurveBundles.exists_rootedMap_eq`
* `MainEquivalence.CurveBundles.eq_of_rootedMap_eq`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence.CurveBundles

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (ℓ : LineExtension 𝓔 L₁ L₂) {A B : RootedGlobalChain.{u, w} L₁} {a : R ⟶ A.chain.algebra}
  {b : R ⟶ B.chain.algebra} {T : CurveBundles 𝓔 A.chain a} {S : CurveBundles 𝓔 B.chain b}

/-- **A map of chains of bundles with roots comes from the given chains** if its map of chains
does. -/
theorem exists_rootedMap_eq {f : GlobalChain.Hom A.chain B.chain} {hf : a ≫ f.map = b}
    {g : RootedGlobalChain.Hom (T.rootedChain ℓ) (S.rootedChain ℓ)} (h : T.map S f hf = g.chain) :
    ∃ (m : RootedGlobalChain.Hom A B) (hm : a ≫ m.chain.map = b),
      m.chain = f ∧ T.rootedMap ℓ S m hm = g := by
  obtain ⟨c, r, hr⟩ := g
  dsimp only at h
  subst h
  let g : RootedGlobalChain.Hom (T.rootedChain ℓ) (S.rootedChain ℓ) := ⟨T.map S f hf, r, hr⟩
  let m : RootedGlobalChain.Hom A B :=
    { chain := f
      root := fun {_ c} h =>
        { point := GlobalChain.cutMap f (congrArg Subtype.val h).le
          root := (r h).root
          root_smul := fun s x => (g.rootMap h).map_smulₛₗ s x
          span_range_root := (r h).span_range_root
          map_square := fun x y => (ℓ.cutLine S c).injective
            ((ℓ.map_cutLine T S f hf (congrArg Subtype.val h).le _).symm.trans
              (g.square_rootMap h (congrArg Subtype.val h).le x y)) }
      root_point := fun _ => rfl }
  exact ⟨m, hf, rfl, RootedGlobalChain.Hom.ext' rfl fun _ _ => rfl⟩

/-- Maps of chains with roots are determined by the maps of chains and of chains of bundles. -/
theorem eq_of_rootedMap_eq {m m' : RootedGlobalChain.Hom A B} {h : a ≫ m.chain.map = b}
    {h' : a ≫ m'.chain.map = b} (hc : m.chain = m'.chain)
    (e : T.rootedMap ℓ S m h = T.rootedMap ℓ S m' h') : m = m' := by
  obtain ⟨c, r, hr⟩ := m
  obtain ⟨c', r', hr'⟩ := m'
  dsimp only at hc
  subst hc
  refine RootedGlobalChain.Hom.ext' rfl fun {D c} e' _ => ?_
  have h₁ := eq_of_heq (RootedGlobalChain.Hom.mk.inj e).2
  exact (SquareRootPoint.Hom.mk.inj (congrFun (congrFun (congrFun h₁ D) c) e')).2

end MainEquivalence.CurveBundles
