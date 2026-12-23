/-
More allowed pairs for a regular datum of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families

/-!
# More allowed pairs

A regular datum may stay regular if more pairs are allowed.  Then its critical classes are some of
those of the larger datum.

## Main definitions

* `FurtherProofs.MonopoleKnot.CountedDatum.Enlargement N`: more allowed pairs for `N`.
* `FurtherProofs.MonopoleKnot.CountedDatum.Enlargement.map`: the chains of the smaller datum.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.enlarge`: a four-manifold with one
  incoming and one outgoing end between these data.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsOn.isCylindrical_enlarge`: the
  equations on cylinders between these data.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace CountedDatum

/-- More allowed pairs for the regular datum `N`, such that it stays regular. -/
structure Enlargement (N : CountedDatum) where
  /-- The allowed pairs. -/
  allowed : Set (MonopoleFloer.Field N.Slice)
  gaugeField_mem (g : N.Slice → ℂ) (x : MonopoleFloer.Field N.Slice) : g ∈ gaugeGroup N.Slice →
    x ∈ allowed → gaugeField N.isLocalFrameOn N.field g x ∈ allowed
  subset : N.allowed ⊆ allowed
  isRegular : SliceDatum.IsRegular
    { N.toSliceDatum with allowed := allowed, gaugeField_mem := gaugeField_mem }

namespace Enlargement

variable {N : CountedDatum} (X : N.Enlargement)

/-- The datum with more allowed pairs. -/
abbrev datum : CountedDatum where
  toSliceDatum :=
    { N.toSliceDatum with allowed := X.allowed, gaugeField_mem := X.gaugeField_mem }
  isRegular := X.isRegular
  orientation := N.orientation

/-- The classes of the smaller datum are classes of the larger one. -/
def toClass (a : N.CriticalClass) : X.datum.CriticalClass :=
  ⟨a.1, a.2.imp fun _ h => ⟨X.subset h.1, h.2⟩⟩

/-- The chains of the smaller datum as chains of the larger one. -/
def map : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (X.datum.CriticalClass →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ X.toClass

end Enlargement

end CountedDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {N N' : CountedDatum}

/-- The four-manifold between two data, where more pairs are allowed for the second one. -/
def SpincBundle.Continuation.enlarge (W : S.Continuation N N') (X : N'.Enlargement) :
    S.Continuation N X.datum :=
  W.change ⟨N.perturbation, N.isTame, N.allowed, N.gaugeField_mem⟩
    ⟨N'.perturbation, N'.isTame, X.allowed, X.gaugeField_mem⟩

/-- **The equations on cylinders** have cylindrical ends if more pairs are allowed for the second
datum, too. -/
theorem SpincBundle.Cobordism.IsCylinder.IsOn.isCylindrical_enlarge {W : S.Continuation N N}
    {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M} {h : W.IsCylinder j} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} (hP : h.IsOn P) (X : N.Enlargement) :
    P.IsCylindrical (W.enlarge X) where
  posDef := hP.isCylindrical.posDef
  hasEnds :=
    ⟨hP.isAdapted.imp fun _ hR => Sum.rec (fun _ => hR (.inl ())) fun _ => hR (.inr ()),
      fun hv => hP.isConstantFarOut <|
        Sum.rec (fun _ => (hv (.inl ())).imp fun _ hx t ht => (hx.2 t ht).2) fun _ =>
          (hv (.inr ())).imp fun _ hx t ht => (hx.2 t ht).2⟩
  isPerturbation_or_disjoint := hP.isCylindrical.isPerturbation_or_disjoint

end FurtherProofs.MonopoleKnot
