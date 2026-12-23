import Canon.Lemmas.LanglandsTheory.DetRatio.RunDiscSquare
import Canon.Lemmas.MainEquivalence.RootRatio.ChartTwist
import Canon.Lemmas.SatakeTheory.Existence.Spinor.HalfFormAtlas

/-!
# Half forms on the disc of a run

The disc of a run lies in a chart of the curve when its points do, and the generators of half forms
of two charts differ on it by the quotient of the atlas.

## Main results

* `MainEquivalence.RootRatio.le_discOver_runDiscSquare`
* `MainEquivalence.RootRatio.isQuotient_chartTwist_run`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TopologicalSpace AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)} {n₀ : ChainNode B.chain.operation}

variable (B L) in
/-- The disc of a run as a point of the curve. -/
theorem discCurvePoint_runDisc :
    discCurvePoint (runDisc B.chain L) = runDiscι B L ≫ fst X (testScheme B.chain.algebra) := by
  obtain ⟨i, hi, e⟩ := exists_discCurvePoint_eq (runDisc B.chain L)
  obtain rfl := hi.unique (isDiscInclusion_runInclusion B L)
  exact e

variable {θ : CanonicalSquareRoot X.hom} {C C' : HalfFormChart θ}

/-- **The disc of a run lies in a chart** when its points do. -/
theorem le_discOver_runDiscSquare (h : C.Mem (runDisc B.chain L)) :
    ⊤ ≤ discOver (runDiscSquare f L n₀) C.domain := by
  have e := h.le
  rw [discCurvePoint_runDisc] at e
  exact e

/-- The values of functions of the curve on the disc of a run. -/
theorem runFunctions_curveValue {V : X.left.Opens}
    (h : ⊤ ≤ (discCurvePoint (runDisc B.chain L)).left ⁻¹ᵁ V)
    (h' : ⊤ ≤ discOver (runDiscSquare f L n₀) V) (a : Γ(X.left, V)) :
    runFunctions f L n₀ (curveValue (discCurvePoint (runDisc B.chain L)) h a) =
      discFunction (runDiscSquare f L n₀) h' a := by
  have e₁ : runFunctions f L n₀ (curveValue (discCurvePoint (runDisc B.chain L)) h a) =
      (discCurvePoint (runDisc B.chain L)).left.appLE V ⊤ h a :=
    (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj
      (runDisc B.chain L)))).commRingCatIsoToRingEquiv.symm_apply_apply _
  refine e₁.trans ?_
  simp only [discCurvePoint_runDisc]
  rfl

/-- **The generators of half forms of two charts on the disc of a run** differ by the quotient of
the atlas. -/
theorem isQuotient_chartTwist_run {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
    {l₀ : Γ(θ.lineBundle.obj, U₀.1)} {l₁ : Γ(θ.lineBundle.obj, U₁.1)}
    (hl₀ : IsGenerator θ.lineBundle.obj l₀) (hl₁ : IsGenerator θ.lineBundle.obj l₁)
    (hg : θ.lineBundle.obj.res inf_le_right l₁ = g • θ.lineBundle.obj.res inf_le_left l₀)
    (h : C.Mem (runDisc B.chain L)) (h' : C'.Mem (runDisc B.chain L)) :
    (chartTwist C hl₀ hl₁ hg (le_discOver_runDiscSquare f (n₀ := n₀) h)).IsQuotient
      (chartTwist C' hl₀ hl₁ hg (le_discOver_runDiscSquare f h'))
      (runFunctions f L n₀ (C.discChange C' (runDisc B.chain L))) := by
  refine isQuotient_chartTwist C C' hl₀ hl₁ hg _ _ ?_
  rw [HalfFormChart.val_discChange h h']
  exact runFunctions_curveValue f _ _ _

end MainEquivalence.RootRatio
