/-
Regular data from closed sets of critical classes.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Limits.FlowLines
import Canon.Lemmas.MonopoleFloer.Push.Datum

/-!
# Closed sets of classes

Let a set of irreducible critical classes of an admissible datum be closed: no trajectory leaves it.
Then the datum is regular as soon as only the monopoles in these classes are allowed, also if there
are reducible critical points.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.restrict D A`: the monopoles in the classes in `A`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isRepresentedBy_iff`: their classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.isRegular_restrict`: regular data.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The datum `D` where the pairs in the classes in `A` are allowed. -/
abbrev restrict (D : SliceDatum) (A : Set D.BlownUpClass) : SliceDatum :=
  { D with
    allowed := {x | ∃ a ∈ A, a.IsRepresentedBy _ _ _ (blowUp D.frame x)}
    gaugeField_mem := fun g x hg ⟨a, haA, ha⟩ => by
      have hx := isMonopole_of_isCriticalPoint ha.choose
      have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
        D.field_ne_zero
      exact ⟨a, haA, (isRepresentedBy_blowUp_iff D.field_ne_zero hx
        (hx.gaugeField D.isTame D.field_ne_zero hn hg) ha).2 ⟨g, hg, rfl⟩⟩ }

variable {D : SliceDatum} {A : Set D.BlownUpClass}
  (hA : A ⊆ irreducibleClasses D.isLocalFrameOn D.field D.perturbation)

include hA

/-- The classes of the allowed pairs are the classes in `A`. -/
theorem exists_isRepresentedBy_iff {a : D.BlownUpClass} :
    (∃ x ∈ (D.restrict A).allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x)) ↔ a ∈ A := by
  refine ⟨fun ⟨x, ⟨b, hb, hbx⟩, hax⟩ => ?_, fun ha => ?_⟩
  · rwa [hax.choose_spec.symm.trans hbx.choose_spec]
  · obtain ⟨c, hc, hr⟩ := hA ha
    have h1 : blowUp D.frame c.blowDown = c := blowUp_blowDown hc.1.1 hr.ne'
    exact ⟨c.blowDown, ⟨a, ha, h1.symm ▸ hc⟩, h1.symm ▸ hc⟩

variable (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (hcl : ∀ {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}, a ∈ A → IsTrajectory _ _ _ a b γ →
    b ∈ A)

include ha hcl

/-- Flow lines from pairs in the classes in a closed set end at such pairs. -/
private theorem exists_mem_of_isFlowLine {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : ∃ a ∈ A, a.IsRepresentedBy _ _ _ (blowUp D.frame x))
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    ∃ b ∈ A, b.IsRepresentedBy _ _ _ (blowUp D.frame y) := by
  have hr {a : D.BlownUpClass} (ha : a ∈ A) {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) :
      0 < c.radius :=
    let ⟨_, hd, h⟩ := hA ha
    h.trans_eq (hd.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc).1.symm
  obtain ⟨a, haA, hax⟩ := hx
  have h0 : x.2 ≠ 0 := fun h => (hr haA hax).ne' (by simp [blowUp, h])
  obtain ⟨a', b, c, h1, ha', hb, rfl⟩ := exists_isTrajectory_blowUp D.contMDiff_field
    D.field_ne_zero D.isTame ha.1 hz h0
  obtain rfl : a' = a := ha'.choose_spec.symm.trans hax.choose_spec
  have hbA := hcl haA h1
  exact ⟨b, hbA, by rwa [blowUp_blowDown hb.1.1 (hr hbA hb).ne']⟩

/-- **Regular data** from closed sets of classes. -/
theorem isRegular_restrict : (D.restrict A).IsRegular where
  isMorse := isMorse_of_isNondegenerate D.contMDiff_field D.field_ne_zero D.isTame ha.1
  spinor_ne_zero h _ := let ⟨_, _, h⟩ := h
    (isMonopole_of_isCriticalPoint h.choose).spinor_ne_zero
  isRegular a b := ha.2.1 a b
  mem_allowed h := exists_mem_of_isFlowLine hA ha hcl h

end FurtherProofs.MonopoleKnot.SliceDatum
