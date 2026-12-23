import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainRoots

/-!
# Chains with roots and the gerbe of pairs of roots on the Hecke stack

Let one colour act on the module by an operation `ρ`, at the labels `l`. A chain over `ρ` with roots
of a line `L` is then a modification of a bundle at a tuple of points, with a root at both bundles
(`ChainRoots`), and so is a point of the gerbe `heckeGerbe L Λ r` of pairs of roots, for each line
`Λ` and each isomorphism `φ` of `h^* L ⊗ r^* Λ` with `h'^* L`. This file compares the two.

## Main definitions

* `gerbeEnds l φ`: a pair of roots as roots at both bundles.
* `targetStart`, `targetFinish`: the first and the modified bundle with its root and the tuple.

## Main results

* `gerbeEnds_targetStart`, `gerbeEnds_targetFinish`: on pairs of roots these are
  `heckeGerbeSource` and `heckeGerbeTarget`.
* `chainRoots_targetStart`, `chainRoots_targetFinish`: on chains they are the bundles at the first
  and at the last cut.
* `exists_chainGerbe`: a functor from the chains with roots to the gerbe that keeps the ends, fully
  faithful and surjective over all algebras.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre LanglandsTheory.BunPicard

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {L : StackLine (bunStack X (hopfGroup k H))} {Hl : ClassicalPrestack k} {Λ : StackLine Hl}
  {r : (heckeStack X (hopfGroup k H) ι).toBasedCategory ⥤ᵇ Hl.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (heckeSource X (hopfGroup k H) ι)).tensor (Λ.pullback r))
    (L.pullback (heckeModified X (hopfGroup k H) ι)))

variable (l) in
/-- A pair of roots on the Hecke stack as roots at both bundles. -/
def gerbeEnds : (heckeGerbe L Λ r (stepTuple X l)).toBasedCategory ⥤ᵇ
    (stepTarget l L).toBasedCategory :=
  fiberProductMapFst (toEndRoots φ) (rootedModificationPoints L) (stepTuple X l)

instance : (gerbeEnds l φ).toFunctor.Faithful :=
  inferInstanceAs (fiberProductMapFst (toEndRoots φ) (rootedModificationPoints L)
    (stepTuple X l)).toFunctor.Faithful

instance : (gerbeEnds l φ).toFunctor.Full :=
  inferInstanceAs (fiberProductMapFst (toEndRoots φ) (rootedModificationPoints L)
    (stepTuple X l)).toFunctor.Full

/-- Roots at both bundles come from pairs of roots. -/
theorem reachesPoints_gerbeEnds : ReachesPoints (gerbeEnds l φ) :=
  reachesPoints_fiberProductMapFst (rootedModificationPoints L) (stepTuple X l)
    (reachesPoints_toEndRoots φ)

variable (l L) in
/-- The first bundle with its root, with the tuple. -/
def targetStart : (stepTarget l L).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  ClassicalPrestack.prodLift ((ClassicalPrestack.fiberProductFst _ _).comp
    (ClassicalPrestack.fiberProductSnd _ _)) (ClassicalPrestack.fiberProductSnd _ _)

variable (l L) in
/-- The modified bundle with its root, with the tuple. -/
def targetFinish : (stepTarget l L).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  ClassicalPrestack.prodLift ((ClassicalPrestack.fiberProductFst _ _).comp
    ((ClassicalPrestack.fiberProductFst _ _).comp (ClassicalPrestack.fiberProductSnd _ _)))
    (ClassicalPrestack.fiberProductSnd _ _)

theorem gerbeEnds_targetStart : (gerbeEnds l φ).comp (targetStart l L) =
    heckeGerbeSource L Λ r (stepTuple X l) :=
  rfl

theorem gerbeEnds_targetFinish : (gerbeEnds l φ).comp (targetFinish l L) =
    heckeGerbeTarget L Λ r (stepTuple X l) φ :=
  rfl

section Chains

variable [IsAlgClosed k] (h : IsStep l)

omit [IsAlgClosed k] in
variable (L) in
theorem chainRoots_targetStart :
    (chainRoots L h).comp (targetStart l L) = cutTuple L (GlobalCut.start ρ) :=
  rfl

omit [IsAlgClosed k] in
variable (L) in
theorem chainRoots_targetFinish :
    (chainRoots L h).comp (targetFinish l L) = cutTuple L (finish ρ) :=
  rfl

/-- **Chains with roots over an operation by which one colour acts are points of the gerbe of pairs
of roots on the Hecke stack**, with the bundle at the start of the chain over `h` and that at its
end over `h'`. -/
theorem exists_chainGerbe :
    ∃ Φ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
        (heckeGerbe L Λ r (stepTuple X l)).toBasedCategory,
      Φ.toFunctor.Full ∧ Φ.toFunctor.Faithful ∧ ReachesPoints Φ ∧
        Nonempty (Φ.comp (gerbeEnds l φ) ⟶ chainRoots L h) := by
  have := faithful_chainRoots L h
  have := full_chainRoots L h
  obtain ⟨Φ, ⟨τ⟩⟩ :=
    exists_lift_through (gerbeEnds l φ) (reachesPoints_gerbeEnds φ) (chainRoots L h)
  obtain ⟨h₁, h₂, h₃⟩ := fullyFaithful_of_lift (reachesPoints_chainRoots L h) τ
  exact ⟨Φ, h₁, h₂, h₃, ⟨τ⟩⟩

end Chains

end SatakeTheory.HeckeKernel

end
