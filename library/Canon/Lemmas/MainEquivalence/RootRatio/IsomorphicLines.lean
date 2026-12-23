import Canon.Lemmas.MainEquivalence.RootRatio.RunScalars

/-!
# Quotients of the values of isomorphic lines

When the quotients of the values of a line on the stack of bundles are functions in frames along
steps, so are those of an isomorphic line.

## Main definitions

* `MainEquivalence.isoRatio`: the quotients of the values of isomorphic lines correspond.

## Main results

* `MainEquivalence.StepScalars.nonempty_of_iso`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SatakeTheory

namespace MainEquivalence

/-- Maps of the values of a line that are carried to each other correspond to such maps of those of
an isomorphic line. -/
theorem carries_iso {k : Type u} [CommRing k] {Y : DerivedGeometry.ClassicalPrestack k}
    {R R' : StackLine Y} (i : StackLine.Iso R R') {P P' Q Q' : Y.obj} {φ : P ⟶ Q} {ψ : P' ⟶ Q'}
    {a : R.module P → R.module P'} {b : R.module Q → R.module Q'} (h : R.Carries φ ψ a b) :
    R'.Carries φ ψ (fun x => i.app P' (a ((i.app P).symm x)))
      fun x => i.app Q' (b ((i.app Q).symm x)) := fun x => by
  obtain ⟨y, rfl⟩ := (i.app P).surjective x
  dsimp only
  rw [← i.naturality, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h y, i.naturality]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R R' : StackLine (bunStack X (hopfGroup k H))} (i : StackLine.Iso R R')
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B)

/-- The values of isomorphic lines at a bundle of a chain correspond. -/
def cutIso (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    f.cutLine R n hn ≃ₗ[A.algebra] f.cutLine R' n hn :=
  i.app (f.cutPoint n hn)

/-- The quotients of the values of isomorphic lines correspond. -/
def isoRatio (n n' : ChainNode B.chain.operation) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.LineRatio R n n' hn hn' ≃ₗ[A.algebra] f.LineRatio R' n n' hn hn' :=
  LinearEquiv.arrowCongr (cutIso i f n hn) (cutIso i f n' hn')

include i in
/-- **Quotients of the values of isomorphic lines** are functions in frames along steps for one of
them when they are so for the other. -/
theorem StepScalars.nonempty_of_iso {V : FDComod.{u, u} k H} {𝒜 : HalfFormAtlas X}
    (S : StepScalars.{u, w} 𝒜 V R') : Nonempty (StepScalars.{u, w} 𝒜 V R) :=
  ⟨{  scalar := fun f => fun {_ D _} hi {_ _ _ _ _} h =>
        (S.scalar f hi h).comp (isoRatio i f D.before D.after rfl rfl).toLinearMap
      span_range := fun f => fun {_ D _} hi {_ _ _ _ _} h => by
        have e := S.span_range f hi h
        rwa [← (isoRatio i f D.before D.after rfl rfl).surjective.range_comp] at e
      det_mul := fun f => fun {_ _ _} hi {_ _ _ _ _ _ _} h h' {_ _} ha hb _ =>
        S.det_mul f hi h h' ha hb _
      append := fun f => fun {_ _ _} hi {_ _ _ _ _} he {_ _ _} hw h h' _ =>
        S.append f hi he hw h h' _
      natural := fun e => fun {_ _ _ _} hD h₀ h₁ {_ _} hi hj {_ _ _ _ _} h h' {_ _} hr =>
        S.natural e hD h₀ h₁ hi hj h h' (carries_iso i hr) }⟩

end MainEquivalence
