/-
The signed counts of rigid systems.
-/
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.Stable.Trajectories

/-!
# Signed counts of rigid systems

If the datum is regular, then the flow lines of a rigid system are all rigid trajectories between
its monopoles, so their signs give the differential of the Floer complex.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSystem.integralRigid_eq`
-/

open Manifold MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {G ι : Type*} [Finite ι] {A : ℝ}
  {x : G → MonopoleFloer.Field D.Slice} {lower upper : ι → G}
  {z : ι → ℝ → MonopoleFloer.Field D.Slice}

/-- **The signed counts** of a rigid system. -/
theorem IsRigidSystem.integralRigid_eq (h : D.IsRigidSystem A x lower upper z)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {d : D.OrientationData}
    {m p : G} {a b : D.BlownUpClass} (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame (x m)))
    (hb : b.IsRepresentedBy _ _ _ (blowUp D.frame (x p))) {s : ι → ℤ}
    (hs : ∀ i, lower i = m → upper i = p → ∀ n, d.IsSignOf (fun γ β => IsRigidBorder
      D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = 0) a b (unparametrisedOrbit
        D.isLocalFrameOn D.field fun t => blowUp D.frame (z i t)) n ↔ n = s i) :
    integralRigid d a b = ∑ᶠ i ∈ {i | lower i = m ∧ upper i = p}, s i := by
  have hO {m : G} {a : D.BlownUpClass} (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame (x m))) :
      a ∈ irreducibleClasses _ _ _ := ⟨_, ha, (isConfiguration_blowUp D.isLocalFrameOn
        (h.isMonopole m).smooth (h.isMonopole m).spinor_ne_zero).2⟩
  have h1 := h.bijOn_rigidTrajectories hD ha hb
  rw [integralRigid, if_neg fun h => (disjoint_classes D).1.notMem_of_mem_left (hO ha) h.1,
    signedCount, if_pos (h1.image_eq ▸ (toFinite {i | lower i = m ∧ upper i = p}).image _)]
  refine (finsum_mem_eq_of_bijOn _ h1 fun i hi => ?_).symm
  have h2 := hs i hi.1 hi.2
  have h3 := (existsUnique_congr h2).2 existsUnique_eq
  rw [dif_pos h3]
  exact ((h2 _).1 h3.choose_spec.1).symm

end FurtherProofs.MonopoleKnot.SliceDatum
