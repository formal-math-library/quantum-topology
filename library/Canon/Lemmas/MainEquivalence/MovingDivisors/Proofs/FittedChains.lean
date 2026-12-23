import Canon.Lemmas.MainEquivalence.MovingDivisors.OffChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedSteps

/-!
# Pairs of bundles as chains of one step

Two bundles with roots that agree on a part of the curve are a chain of bundles in which one colour
acts at given points off the part.  We record such a chain with the maps that identify it, and say
which maps of chains belong to a map of pairs.

## Main definitions and results

* `SatakeTheory.MainEquivalence.FittedChain`: chains of a pair.
* `SatakeTheory.MainEquivalence.exists_fittedChain`: they exist.
* `SatakeTheory.MainEquivalence.FittedChain.exists_relabelled`: they are so at other points, too.
* `SatakeTheory.MainEquivalence.IsFittedHom`: maps of chains over maps of pairs.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}

/-- The isomorphism of the restrictions of the bundles of a pair. -/
abbrev agreement (y : (rootedPairsOff L p v).obj) :
    PartialBundle.restriction (p := p) v y.snd.point.fst
        (y.snd.point.snd.2 ≫ y.snd.point.iso.inv) ⟶
      PartialBundle.restriction v y.fst.point.fst (y.fst.point.snd.2 ≫ y.fst.point.iso.inv) :=
  ((forgetRoots L p v).obj y).iso.inv

/-- The modification of a pair at points off the part. -/
abbrev offModification (y : (rootedPairsOff L p v).obj)
    (x : ι → (testScheme y.fst.point.fst.algebra ⟶ X))
    (o : graphsComplement x ⟶ familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv))
    (ho : o ≫ familyPullbackToCurve v _ = graphsComplementι x) :
    HeckePoint X (hopfGroup k H) ι :=
  offPoint (agreement y) x o ho

/-- The second bundle of a pair, over the algebra of the first. -/
abbrev offModified (y : (rootedPairsOff L p v).obj) : BunPoint X (hopfGroup k H) :=
  ⟨_, y.snd.point.fst.torsor.pullback (X ◁ testHom (agreement y).map)⟩

/-- The map to it. -/
def toOffModified (y : (rootedPairsOff L p v).obj) : y.snd.point.fst ⟶ offModified y :=
  (⟨(agreement y).map, MapOver.ofPullback _ _⟩ : BunPoint.Hom y.snd.point.fst (offModified y))

/-- A chain of one step that is the modification of a pair at given points. -/
structure FittedChain (h : IsStep l) (y : (rootedPairsOff L p v).obj)
    (x : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X)) where
  /-- The chain. -/
  chain : (rootedCurveFibre L ρ).obj
  /-- It lives over the algebra of the pair. -/
  algebra_eq : y.fst.point.fst.algebra = chain.1.chain.algebra
  points_eq (j) : chain.1.chain.points (labelAt ((forgetCurveRoots L ρ).obj chain) j) =
    testHom (eqToHom algebra_eq) ≫ x j
  /-- The points lie off the part. -/
  part : graphsComplement (fun i => x (l i)) ⟶
    familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)
  part_comp : part ≫ familyPullbackToCurve v _ = graphsComplementι fun i => x (l i)
  /-- The modification. -/
  point : offModification y (fun i => x (l i)) part part_comp ⟶
    (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj chain)
  map_point : HeckePoint.Hom.map point = eqToHom algebra_eq
  /-- The root of the first bundle. -/
  first : (rootOver L).obj y.fst ⟶
    chain.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj chain) (GlobalCut.start ρ))
  first_point : first.point = (heckeSource X (hopfGroup k H) ι).map point
  /-- The root of the second bundle. -/
  second : (rootOver L).obj y.snd ⟶
    chain.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj chain) (finish ρ))
  /-- The map of the second bundles. -/
  modified : offModified y ⟶
    (chain.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj chain) (finish ρ))).point
  modified_eq : modified = (heckeModified X (hopfGroup k H) ι).map point
  second_point : second.point = toOffModified y ≫ modified

/-- **Every pair is the modification of a chain** at points off the part. -/
theorem exists_fittedChain [IsAlgClosed k] (h : IsStep l) (y : (rootedPairsOff L p v).obj)
    (x : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X))
    (hx : ∃ o : graphsComplement (fun i => x (l i)) ⟶
      familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv),
        o ≫ familyPullbackToCurve v _ = graphsComplementι fun i => x (l i)) :
    Nonempty (FittedChain h y x) := by
  obtain ⟨o, ho⟩ := hx
  obtain ⟨b, e, g, n₀, n₁, hg, hp, h₀, h₁⟩ := exists_rootedChain L h x
    (commonIso (ofRestriction (p := p) (v := v) y.fst.point.fst _) (toSecond (agreement y)) ho ho)
    ((rootOver L).obj y.fst) ((rootOver L).obj y.snd) (𝟙 y.fst.point.fst)
    (toOffModified y)
  exact ⟨⟨b, e, hp, o, ho, g, hg, n₀, h₀.trans (Category.id_comp _), n₁, _, rfl, h₁⟩⟩

section Relabelled

variable {h : IsStep l} {y : (rootedPairsOff L p v).obj}
  {x : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X)} (F : FittedChain h y x)
  {ι₂ : Type u} [Fintype ι₂] {x₂ : ι₂ → (testScheme y.fst.point.fst.algebra ⟶ X)}
  {o : graphsComplement x₂ ⟶ familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)}
  {ho : o ≫ familyPullbackToCurve v _ = graphsComplementι x₂}
  {l' : ι₂ → Fin F.chain.1.chain.operation.tgt.size}

include F in
/-- The chain of a pair is the modification of the pair at other points, too. -/
theorem FittedChain.exists_relabelled [Mono (lift v p)]
    (hl : ∀ i, F.chain.1.chain.points (l' i) = testHom (eqToHom F.algebra_eq) ≫ x₂ i)
    {M : GlobalNode F.chain.1.chain.operation}
    (hM : M = nodeAt ((forgetCurveRoots L ρ).obj F.chain) (offNode l))
    (hD : (cutAt ((forgetCurveRoots L ρ).obj F.chain) (GlobalCut.start ρ)).1 ≤ M)
    (hE : (cutAt ((forgetCurveRoots L ρ).obj F.chain) (finish ρ)).1 ≤ M)
    (hlM : M.punctured ⊆ Set.range l') :
    ∃ m : offModification y x₂ o ho ⟶ chainPoint hD hE hlM,
      HeckePoint.Hom.map m = eqToHom F.algebra_eq ∧
      F.first.point = (heckeSource X (hopfGroup k H) ι₂).map m ∧
      F.modified = (heckeModified X (hopfGroup k H) ι₂).map m := by
  subst hM
  have := mono_familyPullbackToCurve (p := p) (v := v)
    (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)
  have hr : Set.range (fun i => labelAt ((forgetCurveRoots L ρ).obj F.chain) (l i)) ⊆
      (nodeAt ((forgetCurveRoots L ρ).obj F.chain) (offNode l)).punctured :=
    (congrArg GlobalNode.punctured (offNode_lift_eqToHom
      (operation_eq ((forgetCurveRoots L ρ).obj F.chain)))).ge
  exact exists_relabelled_chainPoint (A := F.chain.1.chain) hlM hr F.point F.map_point
    F.first_point F.modified_eq hl

end Relabelled

section Maps

variable {y y' : (rootedPairsOff L p v).obj}
  {x : ι → (testScheme y.fst.point.fst.algebra ⟶ X)}
  {x' : ι → (testScheme y'.fst.point.fst.algebra ⟶ X)}
  {o : graphsComplement x ⟶ familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)}
  {ho : o ≫ familyPullbackToCurve v _ = graphsComplementι x}
  {o' : graphsComplement x' ⟶ familyPullback p (y'.fst.point.snd.2 ≫ y'.fst.point.iso.inv)}
  {ho' : o' ≫ familyPullbackToCurve v _ = graphsComplementι x'}

/-- **Maps of pairs are maps of the modifications**. -/
theorem exists_offModificationMap [Mono (lift v p)] (μ : y ⟶ y')
    (hx : ∀ i, x' i = testHom (BunPoint.Hom.map μ.fst.point.fst) ≫ x i) :
    ∃ (m : offModification y x o ho ⟶ offModification y' x' o' ho')
      (n : offModified y ⟶ offModified y'),
      (heckeSource X (hopfGroup k H) ι).map m = μ.fst.point.fst ∧
      n = (heckeModified X (hopfGroup k H) ι).map m ∧
      toOffModified y ≫ n = μ.snd.point.fst ≫ toOffModified y' := by
  have h := map_comp_inv ((forgetRoots L p v).map μ)
  let m : offModification y x o ho ⟶ offModification y' x' o' ho' :=
    offPointMap (agreement y) (agreement y') μ.fst.point.fst _ μ.snd.point.fst _ h hx
  let φ : y.fst.point.fst.algebra ⟶ y'.fst.point.fst.algebra := BunPoint.Hom.map μ.fst.point.fst
  let n : BunPoint.Hom (offModified y) (offModified y') :=
    ⟨φ, secondMap (agreement y) (agreement y') μ.fst.point.fst _ μ.snd.point.fst _ h⟩
  refine ⟨m, n, rfl, rfl, ?_⟩
  exact BunPoint.Hom.ext (congrArg (fun z => z.map) h).symm
    (secondMap_fst (agreement y) (agreement y') μ.fst.point.fst _ μ.snd.point.fst _ h)

end Maps

section Fitted

variable {ι' : Type u} [Fintype ι'] {ρ' : ModuleOperation.{u + 1}} {l' : ι' → Fin ρ'.tgt.size}
  {h : IsStep l} {h' : IsStep l'} {y y' : (rootedPairsOff L p v).obj}
  {x : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X)}
  {x' : Fin ρ'.tgt.size → (testScheme y'.fst.point.fst.algebra ⟶ X)} (F : FittedChain h y x)
  (F' : FittedChain h' y' x')

/-- The operation of the chain of a pair. -/
theorem FittedChain.operation : F.chain.1.chain.operation = ρ :=
  operation_eq ((forgetCurveRoots L ρ).obj F.chain)

/-- A map of chains of pairs over maps of operations and of pairs. -/
structure IsFittedHom (w : ρ ⟶ ρ') (μ : y ⟶ y') (f : F.chain.1 ⟶ F'.chain.1) : Prop where
  operation : GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain f) =
    eqToHom F.operation ≫ w ≫ eqToHom F'.operation.symm
  first (e) : F.first ≫ RootedGlobalChain.Hom.root f
      (D := cutAt ((forgetCurveRoots L ρ).obj F.chain) (GlobalCut.start ρ))
      (c := cutAt ((forgetCurveRoots L ρ').obj F'.chain) (GlobalCut.start ρ')) e =
    (rootOver L).map μ.fst ≫ F'.first
  second (e) : F.second ≫ RootedGlobalChain.Hom.root f
      (D := cutAt ((forgetCurveRoots L ρ).obj F.chain) (finish ρ))
      (c := cutAt ((forgetCurveRoots L ρ').obj F'.chain) (finish ρ')) e =
    (rootOver L).map μ.snd ≫ F'.second

end Fitted

end SatakeTheory.MainEquivalence

end
