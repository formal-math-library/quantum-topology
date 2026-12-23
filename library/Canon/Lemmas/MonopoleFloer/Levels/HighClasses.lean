/-
The degrees of the reducible classes for large perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.StableClasses
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree

/-!
# The degrees of the reducible classes

If the degrees of the reducible zeros are large, then so are those of the reducible critical classes
on the blow-up.  The degrees of zeros are relative to large constant spinors, and those of classes
to the operator without a part of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasDegree_blowDown`: the degrees of zeros and of classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasHighReducibles.lt_degree`: reducible classes.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open FarTopology.InstantonClosed
open SeibergWitten (imQCLM)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {k₀ m : ℤ}

/-- The degree of the pairs below the points of a class. -/
theorem hasDegree_blowDown (hf : HasFlatConnection D.isLocalFrameOn D.field) (hk₀ : D.HasFlow 0 k₀)
    {a : D.BlownUpClass} {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) :
    D.HasDegree c.blowDown (D.degree a + k₀) := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  refine hk₀.mono fun t ht => ?_
  rw [degree_eq_boundedFlow hf hc, ← ht]
  exact (boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn
    isFrameChange_one) (zeroPart_mem_symmOps (isSmoothField_blowDown hc.1.1.1)) zero_mem_symmOps
      (zeroPart_mem_symmOps (D := D.unperturbed) ⟨contMDiff_const, contMDiff_const⟩)).symm

/-- The degree of the pairs that represent a class. -/
theorem hasDegree_of_isRepresentedBy (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hk₀ : D.HasFlow 0 k₀) {a : D.BlownUpClass} {x : MonopoleFloer.Field D.Slice}
    (hx : a.IsRepresentedBy _ _ _ (blowUp D.frame x)) : D.HasDegree x (D.degree a + k₀) := by
  have h1 : IsMonopole D.isLocalFrameOn D.field D.perturbation x :=
    isMonopole_of_isCriticalPoint hx.choose
  exact blowDown_blowUp D.isLocalFrameOn h1.smooth h1.spinor_ne_zero ▸ hasDegree_blowDown hf hk₀ hx

/-- **Reducible classes of near perturbations have large degrees.** -/
theorem HasHighReducibles.lt_degree (h : D.HasHighReducibles m) {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) (hf : HasFlatConnection D.isLocalFrameOn D.field)
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (hch : D.IsSmallChange (3 + ‖imQCLM‖)⁻¹ q)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field q) (hk₀ : D.HasFlow 0 k₀)
    {a : (D.perturb hq).BlownUpClass} (haO : a ∉ irreducibleClasses _ _ _) :
    m < (D.perturb hq).degree a + k₀ := by
  obtain ⟨x, hx⟩ : ∃ x, a.IsRepresentedBy _ _ _ x := ⟨_, (Quot.out a).2, Quot.out_eq a⟩
  have h0 : x.radius = 0 := (hx.1.1.2.1.eq_or_lt.resolve_right fun h0 => haO ⟨x, hx, h0⟩).symm
  refine h.lt_of_hasDegree hc hq hch ha (isStationary_blowDown D.contMDiff_field D.field_ne_zero hq
    hx.1) ?_ (hasDegree_blowDown (D := D.perturb hq) hf hk₀ hx)
  change x.radius • x.spinor = 0
  rw [h0, zero_smul]

end FurtherProofs.MonopoleKnot.SliceDatum
