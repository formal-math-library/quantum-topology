import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptCorrespond
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLifts
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.BaseExtension

/-!
# Objects correspond where only base colours and scalars are new

Chains over two operations are the same when only base colours and scalars are new in one of them.
So objects correspond between the operations of scalars that stay, those of scalars that become base
colours, and the ones with both.

## Main results

* `SatakeTheory.IsBaseExtension.objectsCorrespond`: objects correspond where only base colours and
  scalars are new.
* `SatakeTheory.objectsCorrespond_middleToColours`, `SatakeTheory.objectsCorrespond_middleToLabel`: they
  correspond between scalars and their base colours.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory LanglandsTheory.Hecke
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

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
/-- **Objects correspond where only base colours and scalars are new.** -/
theorem IsBaseExtension.objectsCorrespond {ρ ρ' : HeckeOperation.{u}} {f : ρ ⟶ ρ'}
    (hpre : IsBaseExtension f.pre) (hpost : IsBaseExtension f.post)
    (hs : ∀ i, f.post.scalars i ≠ some (.inl ())) : ObjectsCorrespond χ hχ hG f := by
  obtain ⟨a, z, w, r⟩ := ρ
  obtain ⟨b, z', g, r'⟩ := ρ'
  change Fin z.positions at r
  change Fin z'.positions at r'
  have hr : slotMap f.post (z'.slot r') = some (z.slot r) :=
    (positionsMap_eq_some f.post).1 f.map_root
  obtain ⟨s, rfl⟩ : ∃ s, slotPosition s = r := ⟨_, slotPosition_slot r⟩
  obtain ⟨s', rfl⟩ : ∃ s', slotPosition s' = r' := ⟨_, slotPosition_slot r'⟩
  rw [slot_slotPosition, slot_slotPosition] at hr
  rcases s' with c' | i' | _
  · obtain ⟨c, rfl⟩ : ∃ c : Fin z.points.index.card, Slot.colour c = s :=
      (Option.map_eq_some_iff.1 ((if_neg (by simp [hpost.act_eq_none])).symm.trans hr)).imp
        fun _ h => h.2
    intro R _
    let τ : ColourOperation.{u + 1} := ⟨a, z, w, c⟩
    let σ : ColourOperation.{u + 1} := ⟨b, z', g, c'⟩
    let o : τ ⟶ σ := f
    exact isEquivalence_fiber_colourTransport χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) hR hR' o R
      (isEquivalence_fiber_rootedTransport_of_isBijectivePart hinv hpush hmul hcomp hR hR'
        (IsBaseExtension.isBijectivePart (o := o) hpre hpost) R)
  · obtain ⟨i, rfl⟩ : ∃ i : Fin z.scalars.card, Slot.scalar i = s := by
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.1 hr
      rcases x with _ | i
      · exact absurd hx (hs i')
      · exact ⟨i, h⟩
    exact objectsCorrespond_scalar χ hχ hG i i' f
  · obtain rfl : .module = s := Option.some_injective _ hr
    intro R _
    let τ : ModuleOperation.{u + 1} := ⟨a, z, w⟩
    let σ : ModuleOperation.{u + 1} := ⟨b, z', g⟩
    let o : τ ⟶ σ := f
    exact isEquivalence_fiber_operationTransport_of_backLift
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f R
      fun y hy _ => DisjointAction.hasBackLift_module χ hχ
        (IsBaseExtension.isNodeBijective (o := o) hpre hpost) y hy

variable (κ : ColourScalarOperation.{u})

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond where scalars are colours** in an operation and stay in another. -/
theorem objectsCorrespond_middleToColours :
    ObjectsCorrespond χ hχ hG (middleToColours.app κ) :=
  (isBaseExtension_middleToColours κ).1.objectsCorrespond χ hχ hR hR' hinv hpush hmul hcomp hG
    (isBaseExtension_middleToColours κ).2 fun i => Fin.elim0 i

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond where scalars stay** in an operation and are also colours in another. -/
theorem objectsCorrespond_middleToLabel (h : κ.IsNoScalar) :
    ObjectsCorrespond χ hχ hG (ColourScalarOperation.middleToLabel h) :=
  (isBaseExtension_middleToLabel κ h).1.objectsCorrespond χ hχ hR hR' hinv hpush hmul hcomp hG
    (isBaseExtension_middleToLabel κ h).2 fun _ h => nomatch h

end SatakeTheory

end
