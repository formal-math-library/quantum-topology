import Canon.Lemmas.MainEquivalence.Kunneth.PairDeterminants
import Canon.Lemmas.MainEquivalence.Torsors.ConstantDiscs
import Canon.Lemmas.MainEquivalence.Torsors.FramedPairs

/-!
# Products of chains with a bundle that has sections

Let a family of bundles have sections over the discs around points that do not move.  Then the
products of a chain of modifications at such points with two members of the family are isomorphic.

## Main definitions

* `MainEquivalence.NodeLifts`: compatible lifts of the nodes of a chain to a torsor.
* `MainEquivalence.framedHomOver`: the maps of products that they give.

## Main results

* `MainEquivalence.nonempty_nodeLifts`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement AlgebraicGeometry.SchemeTorsor
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} {G₁ G₂ : Over (Spec (CommRingCat.of k))}
  [GrpObj G₁] [GrpObj G₂] (P : SchemeTorsor G₂ (X ⊗ testScheme R))

/-- **Lifts of the nodes of a chain** to a torsor on the curve times the spectrum of an algebra,
compatible with restriction. -/
structure NodeLifts (A : ChainPoint.{u, w} X G₁) (a : R ⟶ A.algebra) where
  /-- The lift of a node. -/
  lift (n : ChainNode A.operation) :
    testScheme (functionsFunctor.obj (n.disc A.points)) ⟶ P.tot
  lift_proj (n : ChainNode A.operation) : lift n ≫ P.proj = nodePoint A a n
  restrict {n n' : ChainNode A.operation} (h : n ≤ n') :
    functionsTestHom X (ChainNode.discHom A.disjoint h) ≫ lift n = lift n'

variable {P} {A B : ChainPoint.{u, w} X G₁} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}

/-- **Nodes at constant points have lifts** to bundles with sections over such discs. -/
theorem nonempty_nodeLifts (hP : HasConstantSections (⟨R, P⟩ : BunPoint X G₂))
    (hA : ∀ i, ∃ x, ∀ t, (A.points i).left t = x) (a : R ⟶ A.algebra) :
    Nonempty (NodeLifts P A a) := by
  classical
  let D : PuncturedDiscData X :=
    { algebra := A.algebra
      points := ChainNode.pointsAt A.points Set.univ
      punctured := ∅
      punctured_subset := Finset.empty_subset _ }
  let f (n : ChainNode A.operation) : D ⟶ n.disc A.points :=
    { map := 𝟙 _
      exists_eq := fun q hq => by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩, by
          rw [PuncturedDiscData.testHom_id, Category.id_comp]⟩
      mem_punctured := fun q hq => absurd hq (Finset.notMem_empty q) }
  obtain ⟨s, hs⟩ := hP (D := D) (fun q hq => by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hA i) (isDiscToCurve_discPoint D a)
  exact ⟨fun n => functionsTestHom X (f n) ≫ s, fun n => by
    rw [Category.assoc, hs]
    exact functionsTestHom_discPoint (f n) (Category.comp_id a), fun {n n'} h => by
    rw [← Category.assoc]
    exact congrArg (· ≫ s) (ChainPoint.functionsTestHom_comp (f n)
      (ChainNode.discHom A.disjoint h) (f n') (Category.comp_id _))⟩

section Groups

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}

variable {π₁ : hopfGroup k H₂ ⟶ hopfGroup k H₁} {π₂ : hopfGroup k H₂ ⟶ G₂} [IsMonHom π₁]
  [IsMonHom π₂] [IsIso (lift π₁ π₂)] (T : ChainBundles (productTransfer π₁ π₂ P) A a)
  (S : ChainBundles (productTransfer π₁ π₂ P) B b) (σ : NodeLifts P A a) (τ : NodeLifts P B b)
  (f : ChainPoint.Hom A B)

/-- **The maps of products with members of a family** that keep the components in the second group,
over a map of chains. -/
def framedHomOver : NodeBundles.HomOver T.nodeBundles S.nodeBundles f where
  torsor n := PairMaps.framedMap (T.along (n.lift f.operation)) (S.along n) (σ.lift_proj _)
    (τ.lift_proj n) (f.torsor n)
  naturality {n n'} h :=
    have hA := functionsTestHom_nodePoint A a (ChainNode.lift_monotone f.operation h)
    have hB := functionsTestHom_nodePoint B b h
    PairMaps.framedMap_natural (T.along (n.lift f.operation)) (S.along n) (σ.lift_proj _)
      (τ.lift_proj n) (f.torsor n) (n := T.restrict (ChainNode.lift_monotone f.operation h))
      (PairMaps.mapOver_left _ _ hA _) (PairMaps.mapOver_right _ _ hA _) (n' := S.restrict h)
      (PairMaps.mapOver_left _ _ hB _) (PairMaps.mapOver_right _ _ hB _) (f.naturality h)
      (σ.lift_proj _) (σ.restrict (ChainNode.lift_monotone f.operation h)) (τ.lift_proj n')
      (τ.restrict h)

/-- They lie over the maps of the bundles of the chains. -/
theorem framedHomOver_left (n : ChainNode B.operation) :
    ((framedHomOver T S σ τ f).torsor n).hom ≫ (T.along (n.lift f.operation)).left =
      (S.along n).left ≫ (f.torsor n).hom :=
  PairMaps.framedMap_left _ _ (σ.lift_proj _) (τ.lift_proj n) _

end Groups

end MainEquivalence

end
