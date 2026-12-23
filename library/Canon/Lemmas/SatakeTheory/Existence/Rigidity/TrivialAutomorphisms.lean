import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SignedRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialChainMaps

/-!
# Automorphisms of trivial chains with roots

An automorphism of a chain of trivial bundles with the roots of square one over one operation is
translation by an element of the group over the disc around all labels, together with a change of
the roots by a system of signs.

## Main definitions and results

* `SatakeTheory.trivialAutomorphism`: the automorphism of an element and signs;
* `SatakeTheory.eq_trivialAutomorphism`: these are all;
* `SatakeTheory.trivialAutomorphism_natural`: they are natural in the tuple.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra InfinityCat
  LanglandsTheory LanglandsTheory.UnitSection LanglandsStatement.FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj

namespace SatakeTheory

section Disc

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{u + 1}} {R S : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {y : Label ρ → (testScheme S ⟶ X)}

/-- The map of the discs of a node at a tuple and at its image. -/
def discChange (n : ChainNode ρ) (f : R ⟶ S) (hf : ∀ i, y i = testHom f ≫ x i) :
    n.disc x ⟶ n.disc y where
  map := f
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩, (hf i).symm⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact .inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, hf i⟩)

end Disc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  {ρ : FactorisationOperation.{u + 1}} {R S : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {y : Label ρ → (testScheme S ⟶ X)}
  {hy : IsClusterDisjoint X (colour ρ) y} (hH : IsReductive k H) (h : (colour ρ).isHecke = true)

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- A tuple is its image under the identity. -/
theorem eq_testHom_id_comp (x : Label ρ → (testScheme R ⟶ X)) (i : Label ρ) :
    x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i) := by
  rw [PuncturedDiscData.testHom_id, Category.id_comp, labelMap_id]

/-- The automorphism of a trivial chain with roots given by an element of the group over the disc
around all labels and a system of signs. -/
def trivialAutomorphism
    (a : testScheme (functionsFunctor.obj ((startAround h).disc x)) ⟶ hopfGroup k H)
    {ε : RootSet ρ → R} (hε : IsSignSystem ε) :
    tupleRoots ρ x hx hH ⟶ tupleRoots ρ x hx hH :=
  tupleRootsMap hH (translateChain h (𝟙 ρ) (𝟙 R) (eq_testHom_id_comp x) a) ≫
    signMap (tupleRoots ρ x hx hH) hε

/-- Its map of chains. -/
theorem chain_trivialAutomorphism
    (a : testScheme (functionsFunctor.obj ((startAround h).disc x)) ⟶ hopfGroup k H)
    {ε : RootSet ρ → R} (hε : IsSignSystem ε) :
    RootedChainPoint.Hom.chain (trivialAutomorphism (hx := hx) hH h a hε) =
      translateChain h (𝟙 ρ) (𝟙 R) (eq_testHom_id_comp x) a :=
  ChainPoint.Hom.comp_id _

/-- Its signs. -/
theorem trivialSign_trivialAutomorphism
    (a : testScheme (functionsFunctor.obj ((startAround h).disc x)) ⟶ hopfGroup k H)
    {ε : RootSet ρ → R} (hε : IsSignSystem ε) :
    trivialSign (trivialAutomorphism (hx := hx) hH h a hε) = ε := by
  funext D
  rw [trivialAutomorphism, trivialSign_comp _ _ rfl rfl, trivialSign_tupleRootsMap,
    trivialSign_signMap]
  exact (congrArg (· * ε D) (map_one _)).trans (one_mul _)

/-- **The automorphisms of a trivial chain with roots.** -/
theorem eq_trivialAutomorphism (g : tupleRoots ρ x hx hH ⟶ tupleRoots ρ x hx hH)
    (ho : (RootedChainPoint.Hom.chain g).operation = 𝟙 ρ)
    (hm : (RootedChainPoint.Hom.chain g).map = 𝟙 R) :
    trivialAutomorphism hH h (nodeValue (RootedChainPoint.Hom.chain g) (startAround h))
      (isSignSystem_trivialSign g) = g :=
  eq_of_trivialSign_eq ((chain_trivialAutomorphism hH h _ _).trans
    (chainHom_eq_of_startAround h ho.symm hm.symm (nodeValue_translateChain h _ _ _ _)))
      (trivialSign_trivialAutomorphism hH h _ _)

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- Systems of signs map along maps of algebras. -/
theorem IsSignSystem.map {R S : Type u} [CommRing R] [CommRing S] {ε : RootSet ρ → R}
    (hε : IsSignSystem ε) (f : R →+* S) : IsSignSystem fun D => f (ε D) :=
  ⟨fun D => by rw [← map_mul, hε.mul_self, map_one], fun h => by rw [← map_mul, hε.mul_eq h]⟩

omit [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The maps of trivial chains over maps of tuples have elements one. -/
theorem nodeValue_trivialChainMap {f : R ⟶ S}
    (hf : ∀ i, y i = testHom f ≫ x (labelMap (𝟙 ρ) i)) (n : ChainNode ρ) :
    nodeValue (trivialChainMap H ρ x hx (𝟙 ρ) f y hy hf) n = 1 :=
  unitValue_trivialMap

/-- The automorphisms are natural. -/
theorem trivialAutomorphism_natural {f : R ⟶ S} (hf : ∀ i, y i = testHom f ≫ x (labelMap (𝟙 ρ) i))
    (a : testScheme (functionsFunctor.obj ((startAround h).disc x)) ⟶ hopfGroup k H)
    {ε : RootSet ρ → R} (hε : IsSignSystem ε) (d : (startAround h).disc x ⟶ (startAround h).disc y)
    (hd : d.map = f) :
    tupleRootsMap hH (trivialChainMap H ρ x hx (𝟙 ρ) f y hy hf) ≫
        trivialAutomorphism hH h (functionsTestHom X d ≫ a) (hε.map f.hom.toRingHom) =
      trivialAutomorphism hH h a hε ≫
        tupleRootsMap hH (trivialChainMap H ρ x hx (𝟙 ρ) f y hy hf) := by
  refine eq_of_trivialSign_eq ?_ (funext fun D => ?_)
  · let c := trivialChainMap H ρ x hx (𝟙 ρ) f y hy hf
    refine (congrArg (ChainPoint.Hom.comp c) (chain_trivialAutomorphism hH h _ _)).trans
      (Eq.trans ?_ (congrArg (ChainPoint.Hom.comp · c) (chain_trivialAutomorphism hH h _ _)).symm)
    refine chainHom_eq_of_startAround h rfl ((Category.comp_id f).trans (Category.id_comp f).symm)
      ?_
    refine (nodeValue_comp_right c (nodeValue_trivialChainMap hf) _ _).trans
      ((nodeValue_translateChain h _ _ _ _).trans ?_)
    refine Eq.trans ?_ (nodeValue_comp_left _ rfl (nodeValue_trivialChainMap hf _) d hd).symm
    exact congrArg (functionsTestHom X d ≫ ·) (nodeValue_translateChain h _ _ _ _).symm
  · have hc := chain_trivialAutomorphism (hx := hy) hH h (functionsTestHom X d ≫ a)
      (hε.map f.hom.toRingHom)
    rw [trivialSign_comp _ _ (congrArg ChainPoint.Hom.operation hc)
      (congrArg ChainPoint.Hom.map hc : _ = 𝟙 S), trivialSign_comp (f := f) _ _ rfl rfl,
      trivialSign_trivialAutomorphism, trivialSign_trivialAutomorphism, trivialSign_tupleRootsMap]
    exact mul_comm _ _

end SatakeTheory

end
