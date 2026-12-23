/-
The Wang sequence of the proofs is the official one.
-/
import Canon.Lemmas.TwistedAlexander.SpaceWang
import Canon.Published3.TwistedHomology.Wang

/-!
# The Wang sequence of twisted chains

The proofs and the official definition each have a Wang sequence for the chains of a simplicial set
with an action of a group, twisted by a character: they are the same sequence of complexes.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

namespace Published3.Links

variable {k G : Type u} [CommRing k] [Group G] (L : SimplicialObject (Action (Type u) G))
  {A : Rep.{u} k G}

/-- The official map from the chains to the twisted chains, which sends a simplex `x` to the class
of `x ⊗ a`, is the one of the proofs. -/
theorem chainsToTwistedChains_eq_chainsAug (a : A.V) :
    TwistedHomology.chainsToTwistedChains L A a = Rep.chainsAug A L a := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x =>
    ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have h := chainsToTwistedChains_f (A := A) a n x (1 : k)
  have h' := ConcreteCategory.congr_hom (Rep.ι_chainsAug_f A L a n x) (1 : k)
  exact h.trans h'.symm

/-- **The Wang sequence** of the proofs is the official one. -/
theorem wangSequence_eq (χ : G →* k) (hA : ∀ g a, A.ρ g a = χ g • a) (a : A.V) (z : G) :
    Published3.wangSequence L χ hA a z = Rep.chainsWangShortComplex L χ hA a z := by
  have key {X Y Z : ChainComplex (ModuleCat.{u} k) ℕ} (f : X ⟶ Y) {g g' : Y ⟶ Z} (h : g = g')
      (w : f ≫ g = 0) (w' : f ≫ g' = 0) : ShortComplex.mk f g w = ShortComplex.mk f g' w' := by
    subst h
    rfl
  exact key _ (chainsToTwistedChains_eq_chainsAug L a) _ _

end Published3.Links
