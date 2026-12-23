/-
The “to” homology of classes that are not torsion.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlatConnection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernDegree

/-!
# The homology of the complexes with levels

If the first Chern class of the spin-c structure is not torsion, then there are no reducible
classes, and pairs of all classes are allowed.  So the complexes with levels have the “to” homology.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isOver_refl_iff`: data of an oriented manifold.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasFlatConnection_iff`: torsion classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.isCheckHomology_of_mem_complexes`: **the homology**.
-/

open Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {o : Manifold.Orientation (𝓡 3) D.Slice}
  {s : Manifold.VectorFieldClass (𝓡 3) D.Slice}

/-- The frame of the data of an oriented manifold is positive, and the field is in the class. -/
theorem isOver_refl_iff : D.IsOver o s (.refl (𝓡 3) D.Slice ∞) ↔
    (∀ y, ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y) ∧
    ∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) D.field,
      Manifold.VectorFieldClass.mk D.field hu = s := by
  refine ⟨fun h => ?_, fun ⟨ho, hu, hs⟩ => hs ▸ D.isOver_refl ho hu⟩
  obtain ⟨u, hu, hs, h1⟩ := h.exists_field
  obtain rfl : u = D.field := funext fun y => (h1 y).trans
    (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y => L (D.field y)) mfderiv_id)
  refine ⟨fun y => (congrArg (fun b => (Module.Basis.reindex b _).orientation) ?_).trans
    (h.orientation_eq y), hu, hs⟩
  exact (Module.Basis.eq_of_apply_eq fun i =>
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y =>
      L (D.isLocalFrameOn.toBasisAt (mem_univ y) i)) mfderiv_id).symm

/-- **The spin-c structure is torsion** if and only if the first Chern class has no values. -/
theorem hasFlatConnection_iff (h : D.IsOver o s (.refl (𝓡 3) D.Slice ∞)) :
    HasFlatConnection D.isLocalFrameOn D.field ↔
      ¬ ∃ (θ : D.Slice → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k := by
  obtain ⟨ho, hu, hs⟩ := isOver_refl_iff.1 h
  refine ⟨fun hf ⟨θ, k, hk, hθ⟩ => ?_, fun hc => (hasFlatConnection_or_exists_hasChernValue
    D.isLocalFrameOn ho hu hs D.contMDiff_field).resolve_right hc⟩
  have h1 := hasChernValue_eq_degree hθ D.isLocalFrameOn ho hu hs D.contMDiff_field
  obtain ⟨-, -, -, -, -, -, -, hθ1, hθ2, -⟩ := hθ
  refine not_hasFlatConnection D.isLocalFrameOn ho D.contMDiff_field D.field_ne_zero hθ1 hθ2
    (fun h0 => hk ?_) hf
  rw [h0, mul_zero] at h1
  exact_mod_cast h1

/-- **The homology of the complexes** of a class that is not torsion. -/
theorem isCheckHomology_of_mem_complexes (h : D.IsOver o s (.refl (𝓡 3) D.Slice ∞))
    (hf : ¬ HasFlatConnection D.isLocalFrameOn D.field) {κ c δ : ℝ} {m : ℤ} {N : ℕ}
    {K : LevelComplex N ℤ} (hK : K ∈ D.complexes κ c m N ℤ δ) :
    IsCheckHomology o s (HeegaardFloer.polynomialHomology K.action K.differential) := by
  obtain ⟨q, hq, -, ha, -, d, p, σ, i, hK⟩ := hK
  let D' : SliceDatum := D.perturb hq
  have hi : IsIrreducible D.isLocalFrameOn D.field q :=
    isIrreducible_of_isAdmissiblePerturbation ha hf
  have h1 (a : D'.BlownUpClass) :
      ∃ x ∈ (D'.upTo m).allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x) := by
    obtain ⟨c, hc, hr⟩ : a ∈ irreducibleClasses _ _ _ := irreducibleClasses_eq_univ hi ▸ mem_univ a
    exact ⟨_, mem_allowed_upTo (D := D') hf (isSmoothField_blowDown hc.1.1.1) m, by
      rwa [blowUp_blowDown hc.1.1 hr.ne']⟩
  let φ : K.Generator ≃ D'.BlownUpClass := i.trans (Equiv.subtypeUnivEquiv h1)
  obtain ⟨f⟩ := nonempty_linearEquiv_matrixModuleHomology φ (irreducibleClasses_eq_univ hi)
    (stableClasses_eq_empty hi) (unstableClasses_eq_empty hi) (integralRigid d)
    (integralRigidReducible d) (integralCut d σ) (integralCutReducible d σ)
  have h2 {F : Module.End ℤ (K.Generator →₀ ℤ)} {k : K.Generator → K.Generator → ℤ}
      (h : ∀ a b, F (single a 1) b = k a b) : matrixEndomorphism k = F := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun b => ?_)
    refine (matrixEndomorphism_single_apply ((F (single a 1)).support.finite_toSet.subset
      fun b hb => mem_support_iff.2 fun h0 => hb ((h a b).symm.trans h0)) b).trans (h a b).symm
  obtain ⟨ho, hu⟩ := isOver_refl_iff.1 h
  refine ⟨inferInstance, D.frame, D.isLocalFrameOn, D.field, q,
    ⟨ho, hu, D.contMDiff_field, hq, ha⟩, d, p, σ, ⟨?_⟩⟩
  rw [← h2 hK.differential_apply, ← h2 hK.action_apply]
  exact f

end FurtherProofs.MonopoleKnot.SliceDatum
