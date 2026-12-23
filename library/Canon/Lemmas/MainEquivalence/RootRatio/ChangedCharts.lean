import Canon.Lemmas.MainEquivalence.RootRatio.RunCharts
import Canon.Lemmas.MainEquivalence.RootRatio.RunFrames

/-!
# Scalars of a run in two charts

In another chart the generators of half forms on the disc of a run differ by a function, and frames
multiplied by it have the same scalars.

## Main results

* `MainEquivalence.RootRatio.IsFrameScalar.change_chart`
* `MainEquivalence.RootRatio.bundleRestrict_change_smul`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) {L : Set (Label B.chain.operation)}
  {n n₁ n₂ n₀ : ChainNode B.chain.operation}
  {hL : L.Nonempty} {V : FDComod.{u, u} k H} {h₀ : ChainNode.AgreesOff n n₀ L}
  {h₁ : ChainNode.AgreesOff n₁ n₀ L} {h₂ : ChainNode.AgreesOff n₂ n₀ L}

section Change

variable {θ : CanonicalSquareRoot X.hom} {C C' : HalfFormChart θ} {U₀ U₁ : X.left.affineOpens}
  {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {l₀ : Γ(θ.lineBundle.obj, U₀.1)} {l₁ : Γ(θ.lineBundle.obj, U₁.1)}
  {hl₀ : IsGenerator θ.lineBundle.obj l₀} {hl₁ : IsGenerator θ.lineBundle.obj l₁}
  {hg : θ.lineBundle.obj.res inf_le_right l₁ = g • θ.lineBundle.obj.res inf_le_left l₀}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {R : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g R}
  {M M₁ M₂ p q : ℕ} {hF : (runSide f hL h₀).IsLattice (runSide f hL h₁) V M M₁}
  {hG : (runSide f hL h₀).IsLattice (runSide f hL h₂) V M M₂}
  {v : Fin p → NodeBundle B.chain V (n₁.around L)} {u : Fin q → NodeBundle B.chain V (n₂.around L)}
  {a : R.module (sideObj (runSide f hL h₁)) →ₗ[B.chain.algebra]
    R.module (sideObj (runSide f hL h₂))}
  {t : B.chain.algebra}

/-- **In another chart the frames multiplied by the quotient of the generators have the same
scalars.** -/
theorem IsFrameScalar.change_chart (h : C.Mem (runDisc B.chain L)) (h' : C'.Mem (runDisc B.chain L))
    (hv : IsFrame (runSide f hL h₀) M fun i => runSection f hL h₁ (v i))
    (hu : IsFrame (runSide f hL h₀) M fun i => runSection f hL h₂ (u i))
    (hs : IsFrameScalar (chartTwist C hl₀ hl₁ hg (le_discOver_runDiscSquare f h)) hcov hF hG ev
      (fun i => runSection f hL h₁ (v i)) (fun i => runSection f hL h₂ (u i)) a t) :
    IsFrameScalar (chartTwist C' hl₀ hl₁ hg (le_discOver_runDiscSquare f h')) hcov hF hG ev
      (fun i => runSection f hL h₁ ((C.discChange C' (runDisc B.chain L) :
        PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) • v i))
      (fun i => runSection f hL h₂ ((C.discChange C' (runDisc B.chain L) :
        PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) • u i)) a t := by
  have e := hs.twist (isQuotient_chartTwist_run f hl₀ hl₁ hg h h') hv hu
  have e₁ : (fun i => runSection f hL h₁ ((C.discChange C' (runDisc B.chain L) :
      PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) • v i)) = _ :=
    funext fun i => nodeGlobal_smul f h₁ _ (v i)
  have e₂ : (fun i => runSection f hL h₂ ((C.discChange C' (runDisc B.chain L) :
      PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) • u i)) = _ :=
    funext fun i => nodeGlobal_smul f h₂ _ (u i)
  rw [e₁, e₂]
  exact e

end Change

omit [IsAlgClosed k] in
/-- Off the points the multiples by the quotient of the generators of two charts are those of the
atlas. -/
theorem bundleRestrict_change_smul {𝒜 : HalfFormAtlas X} (i j : 𝒜.Chart)
    (hB : (colour B.chain.operation).isHecke = true) (hLu : L = Set.univ)
    (s : NodeBundle B.chain V (n.around L)) :
    bundleRestrict (around_le_topNode hB hLu n) ((𝒜.change i j (runDisc B.chain L) :
        PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) • s) =
      outerChange 𝒜 B.chain hB i j • bundleRestrict (around_le_topNode hB hLu n) s := by
  subst hLu
  exact map_smulₛₗ (BundleSections.pullback _ (B.chain.restrict (around_le_topNode hB rfl n))) _ s

end MainEquivalence.RootRatio
