import Canon.Lemmas.Links3.Proofs.RingTheory.FusionRing
import Canon.Published3.BasedRing.Grading
import Canon.Published3.FusionRing.Integral

/-!
# Integral fusion rings and gradings of based rings: definitions that agree

Integrality, gradings and faithful gradings are stated in one place for a `ℤ`-basis of a ring and in
another for a fusion ring or a based ring.

## Main results

* `Published3.Links.BasedRing.isIntegralFusionRing_iff`, `isWeaklyIntegralFusionRing_iff`
* `Published3.Links.BasedRing.isGrading_iff`, `isFaithfulGrading_iff`
-/

open Module

namespace Published3.Links.BasedRing

variable {ι A : Type*} [Ring A]

/-- **The integral fusion rings are the same in both definitions.** -/
theorem isIntegralFusionRing_iff [Finite ι] (b : Basis ι ℤ A) :
    IsIntegralFusionRing b ↔ Canon.IsFusionRing b ∧ Canon.BasedRing.IsIntegral b :=
  and_congr (isFusionRing_iff b).symm (forall_congr' fun x => by rw [fpDim_eq_FPdim])

/-- The weakly integral fusion rings are the same in both definitions. -/
theorem isWeaklyIntegralFusionRing_iff [Finite ι] (b : Basis ι ℤ A) :
    IsWeaklyIntegralFusionRing b ↔ Canon.IsFusionRing b ∧ Canon.BasedRing.IsWeaklyIntegral b := by
  refine and_congr (isFusionRing_iff b).symm ?_
  simp only [Canon.BasedRing.IsWeaklyIntegral, Canon.BasedRing.fpDimTotal, fpDim_eq_FPdim]
  rfl

variable {G : Type*} [Group G] (R : BasedRing ι A) (deg : ι → G)

/-- **The gradings of a based ring are the same in both definitions.** -/
theorem isGrading_iff : IsGrading R deg ↔ Canon.BasedRing.IsGrading R.basis deg :=
  ⟨fun ⟨gr, h⟩ => h ▸ ⟨gr.deg_mul⟩, fun h => ⟨⟨deg, h.deg_mul⟩, rfl⟩⟩

/-- The faithful gradings of a based ring are the same in both definitions. -/
theorem isFaithfulGrading_iff :
    IsFaithfulGrading R deg ↔ Canon.BasedRing.IsFaithfulGrading R.basis deg :=
  ⟨fun h => ⟨(isGrading_iff R deg).1 h.1, h.2⟩,
    fun h => ⟨(isGrading_iff R deg).2 h.toIsGrading, h.surjective⟩⟩

end Published3.Links.BasedRing
