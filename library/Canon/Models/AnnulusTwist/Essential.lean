import Canon.Models.AnnulusTwist.Raw
import Canon.Models.AnnulusTwist.CircleEven

noncomputable section

namespace AnnulusTwist.Essential

open AnnulusTwist CircleEven

/-- The first coordinate of the core loop is the identity of the circle. -/
theorem fst_comp_gamC : (ContinuousMap.fst : C(F, Circle)).comp gamC = ContinuousMap.id Circle := by
  ext z
  rfl

theorem essential : AnnulusTwist.owed_essential := by
  rintro ⟨y, hy⟩
  have h := (ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(F, Circle))).comp hy
  rw [fst_comp_gamC] at h
  have hc : (ContinuousMap.fst : C(F, Circle)).comp (ContinuousMap.const Circle y) =
      ContinuousMap.const Circle y.1 := by
    ext z
    rfl
  rw [hc] at h
  exact not_hasSqrt_id (hasSqrt_of_homotopic h (hasSqrt_const _))

end AnnulusTwist.Essential
