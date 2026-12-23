import Canon.Lemmas.MainEquivalence.Families.IdentifiedLabels
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverChains

/-!
# Chains at points of the ordered zeros that permutations fix

Some labels of a colour that acts on pairs of bundles are identified.  At points of the cover that
the permutations of these labels fix, the chains come from chains in which the colour acts at the
identified labels, and the permutations do not change the latter.

## Main definitions

* `SatakeTheory.MainEquivalence.identifiedOperation`: the operation with identified labels, with its
  parts `SatakeTheory.MainEquivalence.toGiven` and `SatakeTheory.MainEquivalence.toIdentified`.
* `SatakeTheory.MainEquivalence.IdentifiedChains`: the chains over this operation.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

section Operations

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)

/-- The operation in which a colour acts at identified labels. -/
@[reducible] def identifiedOperation : ModuleOperation.{u + 1} :=
  moduleWhole (Stages.arrows (identifyBeside.{u + 1} hl) (colourAction r id)) ⟨2⟩ Stages.isInitial

/-- The labels of the module are identified after the action. -/
def toGiven : identifiedOperation.{u} hl ⟶ mapOperation (colourAction.{u + 1} n id) where
  pre := 𝟙 _
  post := moduleDiagonal l
  fac := (Category.id_comp _).trans (colourAction_comp_moduleDiagonal hl)
  map_root := ModuleOperation.positionsMap_modulePosition (moduleDiagonal.{u + 1} l)

/-- The labels are identified before the action. -/
def toIdentified : identifiedOperation.{u} hl ⟶ mapOperation (colourAction.{u + 1} r id) where
  pre := identifyBeside hl
  post := 𝟙 _
  fac := congrArg (identifyBeside hl ≫ ·) (Category.comp_id _)
  map_root := congrFun (positionMap_id (π := toFinPtd) (moduleObject.{u + 1} (r + 1))) _

end Operations

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)
  {G : Subgroup (Equiv.Perm (Fin (n + 1)))} (hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i)
  {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
  [Mono (lift v p)] {D : ClassicalPrestack k}
  (x : D.toBasedCategory ⥤ᵇ (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory)

/-- **The chains at points of the cover that permutations fix**, over the operation with identified
labels, with their maps to the chains over the given and over the identified labels. -/
structure IdentifiedChains where
  /-- The chains with the action. -/
  acted : Deck.ActedChains Stages.isInitial Stages.isTerminal (positionMap_identifyAction hl hG)
    (HeckeChain.toBase χ hχ) D.p
  point_eq (σ : G) : acted.point σ = 𝟭 D.obj
  /-- The maps to the chains of the cover. -/
  given : acted.chain ⟶ x.toFunctor ⋙ (coverChains χ hχ hq d hd hb hφ hz).chain
  isHomLift_given (a : D.obj) : (HeckeChain.toBase χ hχ).IsHomLift
    (Prod.mkHom (ModuleOperation.toOperation.map (toGiven hl)) (𝟙 (D.p.obj a))) (given.app a)
  move_given (σ : G) (a : D.obj) :
    ∃ h, (acted.move σ).app a ≫ eqToHom (congrArg acted.chain.obj
        (CategoryTheory.Functor.congr_obj (point_eq σ) a)) ≫ given.app a =
      given.app a ≫ ((coverChains χ hχ hq d hd hb hφ hz).move σ.1).app (x.obj a) ≫ eqToHom h
  /-- The chains over the identified labels. -/
  chain : D.obj ⥤ HeckeChain χ hχ
  chain_comp : chain ⋙ HeckeChain.toBase χ hχ = Functor.prod' ((Functor.const _).obj
    (ModuleOperation.toOperation.obj (mapOperation (colourAction r id)))) D.p
  /-- The maps to them. -/
  identified : acted.chain ⟶ chain
  isHomLift_identified (a : D.obj) : (HeckeChain.toBase χ hχ).IsHomLift
    (Prod.mkHom (ModuleOperation.toOperation.map (toIdentified hl)) (𝟙 (D.p.obj a)))
      (identified.app a)
  move_identified (σ : G) (a : D.obj) :
    (acted.move σ).app a ≫ eqToHom (congrArg acted.chain.obj
        (CategoryTheory.Functor.congr_obj (point_eq σ) a)) ≫ identified.app a = identified.app a

end SatakeTheory.MainEquivalence

end
