/-
The complexes of closed sets of classes near a hill.
-/
import Canon.Lemmas.MonopoleFloer.CheckComplex
import Canon.Lemmas.MonopoleFloer.Complex.Graded
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Push.ClosedRanges
import Canon.Lemmas.MonopoleFloer.Push.ClosedSets
import Canon.Lemmas.MonopoleFloer.Push.RangeComplex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ActionCommutes

/-!
# Complexes of closed sets of classes

A finite set of irreducible classes which no trajectory leaves has a complex of its own: that of the
datum where only the monopoles in these classes are allowed.  For a torsion class it is graded by
the spectral flow.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isGradedComplex_of_isClosed`: closed sets of classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsClosedRange.isGradedComplex`: data with hills.
-/

open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The complex** of a closed set of classes is graded by the spectral flow. -/
theorem isGradedComplex_of_isClosed {D : SliceDatum}
    (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {A : Set D.BlownUpClass}
    (hA : A ⊆ irreducibleClasses D.isLocalFrameOn D.field D.perturbation) (hAf : A.Finite)
    (hcl : ∀ {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}, a ∈ A → IsTrajectory _ _ _ a b γ →
      b ∈ A) (d : D.OrientationData) {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}) :
    IsGradedComplex (fun x : A => D.degree x)
      (matrixEndomorphism fun x y : A => integralRigid d x y)
      (matrixEndomorphism fun x y : A => integralCut d σ x y) := by
  have h1 {S : Set D.BlownUpClass}
      (hS : {a | ∃ x ∈ (D.restrict A).allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x)} = S) :
      let δ := matrixEndomorphism fun x y : S => integralRigid d x y
      δ ∘ₗ δ = 0 ∧ Commute (matrixEndomorphism fun x y : S => integralCut d σ x y) δ := by
    subst hS
    let N : CountedDatum := ⟨D.restrict A, isRegular_restrict hA ha hcl, d⟩
    exact ⟨N.differential_comp_self, N.commute_integralCut σ⟩
  obtain ⟨h2, h3⟩ := h1 (ext fun _ => exists_isRepresentedBy_iff hA)
  have := hAf.to_subtype
  have h4 (x y : A) := degree_eq_of_ne_zero hf ha d (hA x.2) (hA y.2)
  exact ⟨fun _ => Set.toFinite _,
    hasDegree_matrixEndomorphism (fun _ => Set.toFinite _) fun x y h => (h4 x y).1 h,
    hasDegree_matrixEndomorphism (fun _ => Set.toFinite _) fun x y h => (h4 x y).2 σ h,
    fun x => LinearMap.congr_fun h2 x, h3⟩

/-- **The complexes of closed sets** of classes near a hill. -/
theorem Push.IsClosedRange.isGradedComplex {D : SliceDatum} {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k} {R L : ℝ} {n : ℕ}
    {A : Set (P.datum n).BlownUpClass} (h : P.IsClosedRange R L A)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) (d : (P.datum n).OrientationData) :
    IsGradedComplex (fun x : A => (P.datum n).degree x) (P.differential d A) (P.action d A) :=
  isGradedComplex_of_isClosed (D := P.datum n) hf (P.isAdmissiblePerturbation n)
    (fun x hx => let ⟨c, hc, hr⟩ := (h.isRange x).2 hx
      ⟨c, hc, (half_pos (P.isPush.pos n)).trans_le hr⟩) h.finite h.mem_of_isTrajectory d _

end FurtherProofs.MonopoleKnot.SliceDatum
