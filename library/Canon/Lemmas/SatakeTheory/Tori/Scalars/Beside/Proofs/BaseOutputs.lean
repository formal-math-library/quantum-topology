import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptCorrespond
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.MiddleOperation

/-!
# Objects correspond at scalars and their base colours

A part whose output is a base colour has no steps.  So the chains over an operation move to those
over its output along an equivalence, and so do those of a scalar, which are algebras alone.

## Main results

* `SatakeTheory.objectsCorrespond_of_base`: objects correspond at a base colour.
* `SatakeTheory.isEquivalence_pullFunctor_baseColour`, `SatakeTheory.isEquivalence_pullFunctor_scalar`:
  so the transports to the base colour of a scalar and to the scalar pull sections back by
  equivalences.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat Limits
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsStatement.FactorisationOperation
open LanglandsTheory LanglandsTheory.Hecke
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

/-- A part whose output is a base colour has no nodes, so it has those of the whole. -/
theorem isBijectivePart_of_base {ρ ρ' : FactorisationOperation.{u}} {o : ρ ⟶ ρ'}
    (hb : (colour ρ).isHecke = false) (hl : Function.Bijective (labelMap o))
    (hcluster : ∀ i j, (colour ρ').cluster i j → (colour ρ).cluster (labelMap o i) (labelMap o j)) :
    IsBijectivePart o := by
  have h : ∀ a, a ∉ heckeInputs ρ := fun a ha =>
    Bool.false_ne_true ((ρ.hom.isHecke_eq_false a _ ha.2 hb).symm.trans ha.1)
  exact isBijectivePart_of_inputs (fun ha => absurd ha (h _)) hcluster hl
    (fun h => absurd (hb.symm.trans h) Bool.false_ne_true)
    (Set.ext fun a => ⟨fun ha => inputsBelow_subset ha, fun ha => absurd ha (h a)⟩)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond at a base colour.** -/
theorem objectsCorrespond_of_base {a b z : HeckeActionOperad.{u + 1}} {w : a ⟶ z} {g : b ⟶ z}
    {c : Fin z.points.index.card} (hc : (z.points.colour c).isHecke = false)
    (f : (⟨a, z, w, Fin.castAdd _ c⟩ : HeckeOperation.{u}) ⟶ ⟨b, z, g, Fin.castAdd _ c⟩)
    (hpost : f.post = 𝟙 z) : ObjectsCorrespond χ hχ hG f := by
  intro R _
  let τ : ColourOperation.{u + 1} := ⟨a, z, w, c⟩
  let σ : ColourOperation.{u + 1} := ⟨b, z, g, c⟩
  let o : τ ⟶ σ := f
  have hl : ∀ i, labelMap (ColourOperation.toFactorisation.map o) i = i := by
    obtain ⟨pre, post, fac, hr⟩ := f
    dsimp only at hpost
    subst hpost
    exact fun i => Fin.ext rfl
  refine isEquivalence_fiber_colourTransport χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) hR hR' o R
    (isEquivalence_fiber_rootedTransport_of_isBijectivePart hinv hpush hmul hcomp hR hR'
      (isBijectivePart_of_base hc ?_ fun i j h => ?_) R)
  · rw [funext hl]
    exact Function.bijective_id
  · rwa [hl, hl]

variable [CharZero k] {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
  {i : Fin (σ.obj 1).scalars.card} {c : Fin (toFinPtd.obj ((σ ⋙ asColours).obj 1)).card}
  (hc : (σ.obj 1).slot (Fin.cast (ScalarReading.positions_eq (σ.obj 1)) c) = .scalar i)

include hR hR' hinv hpush hmul hcomp hG hc in
/-- **The transports to the base colour of a scalar** pull sections back by equivalences. -/
theorem isEquivalence_pullFunctor_baseColour (T : PartTransport (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    (pushHom (σ := σ ⋙ asColours) c)) : (T.pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  refine isEquivalence_pullFunctor_of_objectsCorrespond χ hχ hG ?_ T
  have key : ∀ {a z : HeckeActionOperad.{u + 1}} {w : a ⟶ z} (g : z ⟶ z) (_ : g = 𝟙 z)
      (r : Fin z.positions) (d : Fin z.points.index.card) (_ : Fin.castAdd _ d = r)
      (_ : (z.points.colour d).isHecke = false)
      (f : (⟨a, z, w, r⟩ : HeckeOperation.{u}) ⟶ ⟨z, z, g, r⟩), f.post = 𝟙 z →
        ObjectsCorrespond χ hχ hG f := by
    rintro a z w _ rfl _ d rfl hd f hpost
    exact objectsCorrespond_of_base χ hχ hR hR' hinv hpush hmul hcomp hG hd f hpost
  refine key _ ((σ ⋙ asColours).map_id 1) c (Fin.natAdd _ i) ?_ (WithBase.isHecke_right i) _
    ((σ ⋙ asColours).map_id 1)
  exact (congrArg (fun s => slotPosition (ScalarReading.slot s)) hc).symm.trans
    ((congrArg slotPosition (ScalarReading.slot_eq c)).symm.trans (slotPosition_slot c))

include hG hc in
/-- **The transports to a scalar** pull sections back by equivalences. -/
theorem isEquivalence_pullFunctor_scalar (T : PartTransport (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    ((SubOperation.span labelPositions σ).map (pushHom (σ := σ ⋙ asColours) c))) :
    (T.pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  refine isEquivalence_pullFunctor_of_objectsCorrespond χ hχ hG ?_ T
  have key : ∀ {a z : HeckeActionOperad.{u + 1}} {w : a ⟶ z} {g : z ⟶ z} (r : Fin z.positions)
      (s : Fin z.scalars.card) (_ : Fin.natAdd _ s.castSucc = r)
      (f : (⟨a, z, w, r⟩ : HeckeOperation.{u}) ⟶ ⟨z, z, g, r⟩), ObjectsCorrespond χ hχ hG f := by
    rintro a z w g _ s rfl f
    exact objectsCorrespond_scalar χ hχ hG s s f
  refine key (labelPositions.toFun (σ.obj 1) c) i ?_ _
  exact (congrArg (fun s => slotPosition (FurtherLabel.slot s)) hc).symm.trans
    ((congrArg slotPosition (FurtherLabel.slot_eq _)).symm.trans (slotPosition_slot _))

end SatakeTheory

end
