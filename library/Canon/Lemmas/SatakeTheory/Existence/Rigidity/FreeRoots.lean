import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.InputRoots

/-!
# Morphisms to chains with free roots

A morphism of chains to one whose relative determinants are identified with the algebra lifts to
the free roots when the scalars of the images of squares are squares of linear forms.

## Main results

* `SatakeTheory.exists_hom_multiplicativeRoots`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory (exists_runPushMap)
open LanglandsTheory.UnitSection (freeSquare scalar_freeSquare multiplicativeRoots)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Maps to free roots square to images when they do on scalars. -/
theorem isRootSquare_freeSquare (hH : IsReductive k H) {A : RootedChainPoint.{u, u + 1} k H X}
    (B : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (s : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
    (hs : ∀ D, Function.Bijective (s D)) (c : ChainPoint.Hom A.chain B)
    {D : RootSet A.chain.operation} {E : RootSet B.operation} (h : RootSet.IsComap c.operation D E)
    (r : A.root D →ₛₗ[c.map.hom.toRingHom] ModuleCat.of B.algebra B.algebra)
    (hr : ∀ x y w, ChainPoint.IsRunPushed c h (A.square D (x ⊗ₜ y)) w →
      s E w = (r x : B.algebra) * (r y : B.algebra)) :
    ∀ x y, ChainPoint.IsRunPushed c h (A.square D (x ⊗ₜ y)) (freeSquare B s hs E (r x ⊗ₜ r y)) :=
    fun x y => by
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH c h
  have hw := (hp (A.square D (x ⊗ₜ y)) _).2 rfl
  have e : p (A.square D (x ⊗ₜ y)) = freeSquare B s hs E (r x ⊗ₜ r y) :=
    (hs E).1 ((hr x y _ hw).trans (scalar_freeSquare B s hs E (r x) (r y)).symm)
  exact e ▸ hw

/-- **A morphism to free roots from linear forms** whose squares are the scalars of the images of
squares of roots. -/
theorem exists_hom_multiplicativeRoots (hH : IsReductive k H)
    {A : RootedChainPoint.{u, u + 1} k H X}
    (B : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (s : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
    (hs : ∀ D, Function.Bijective (s D))
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s D₃ a₃ = s D₁ a₁ * s D₂ a₂ → B.IsRunComposite h a₁ a₂ a₃)
    (c : ChainPoint.Hom A.chain B)
    (hr : ∀ {D : RootSet A.chain.operation} {E : RootSet B.operation}
      (h : RootSet.IsComap c.operation D E),
        ∃ r : A.root D →ₛₗ[c.map.hom.toRingHom] ModuleCat.of B.algebra B.algebra,
          ∀ x y w, ChainPoint.IsRunPushed c h (A.square D (x ⊗ₜ y)) w →
            s E w = (r x : B.algebra) * (r y : B.algebra)) :
    ∃ m : A ⟶ multiplicativeRoots B s hs hmul, RootedChainPoint.Hom.chain m = c := by
  refine exists_rootedHom_of_inputs hH (B := multiplicativeRoots B s hs hmul) c fun {D E} h _ => ?_
  obtain ⟨r, hr⟩ := hr h
  refine ⟨r, ?_⟩
  dsimp only [multiplicativeRoots]
  exact isRootSquare_freeSquare hH B s hs c h r hr

end SatakeTheory
