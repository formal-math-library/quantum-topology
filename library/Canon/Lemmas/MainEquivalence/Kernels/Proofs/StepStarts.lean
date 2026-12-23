import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TwoSteps

/-!
# The first bundles of chains of two steps

A chain of two steps, the chain of its first and its last bundle and that of its first two bundles
have one first bundle, with its root.

## Main definitions

* `SatakeTheory.MainEquivalence.startTransport`: the first bundle of a part before which nothing acts.
* `SatakeTheory.MainEquivalence.joinedStart`, `SatakeTheory.MainEquivalence.firstStart`: the first
  bundles of the two chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Transport

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}

/-- The first bundle of a chain is that of a part before which nothing acts. -/
def startTransport (h : GlobalCut.start ρ = (GlobalCut.start σ).lift o) :
    rootFunctor L (GlobalCut.start ρ) ⟶
      (rootedCurveTransport L o).comp (rootFunctor L (GlobalCut.start σ)) where
  app a := rootAlong L h a
  naturality _ _ φ := rootAlong_naturality L h φ
  isHomLift' a := by
    refine IsHomLift.of_fac' _ _ _ rfl
      (((rootedCurveTransport L o).comp (rootFunctor L (GlobalCut.start σ))).w_obj a) ?_
    refine (congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point _ _)).trans
      ((map_algebra_transportHom L o a).trans ?_)
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

end Transport

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {m : ℕ} (e : Fin 1 → Fin (m + 1))

/-- Nothing acts before the first and the last bundle. -/
theorem start_joinedStep : GlobalCut.start (twoSteps.{u} e) =
    (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e))).lift (joinedStep e) :=
  start_eq_lift (joinedStep e) fun a => (act_dropPlace e 1 a).trans
    (if_neg (Fin.not_lt_zero _))

/-- **The first bundle** is that of the chain of the first and the last one. -/
def joinedStart : rootFunctor L (GlobalCut.start (twoSteps.{u} e)) ⟶
    (rootedCurveTransport L (joinedStep e)).comp (rootFunctor L (GlobalCut.start _)) :=
  startTransport L (start_joinedStep e)

/-- It is that of the chain without the second colour. -/
def partStart : rootFunctor L (GlobalCut.start (twoSteps.{u} e)) ⟶
    (firstPart e L).comp (rootFunctor L (GlobalCut.start (firstOfTwo.{u} e))) :=
  startTransport L (start_eq_lift (firstStep e) fun _ => rfl) ≫
    invTransformation (BasedCategory.whiskerRight (firstPartHom e L) (rootFunctor L _)) ≫
      BasedCategory.whiskerLeft (firstPart e L)
        (invTransformation (startTransport L (start_eq_lift (toKeptStep e) fun _ => rfl)))

/-- **The first bundle** is that of the chain of the first two bundles. -/
def firstStart : rootFunctor L (GlobalCut.start (twoSteps.{u} e)) ⟶
    (firstChain e L).comp (rootFunctor L (GlobalCut.start (mapOperation (colourAction 0 e)))) :=
  partStart L e ≫ BasedCategory.whiskerLeft (firstPart e L)
    (startTransport L (start_eq_lift (toFirstStep e) fun a => (act_dropPlace e 2 a).trans
      (if_neg (Fin.not_lt_zero _))))

end SatakeTheory.MainEquivalence

end
