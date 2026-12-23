import Canon.RingTheory.Perfectoid.Tilt
import Canon.RingTheory.Perfectoid.Tilt.Sanity

namespace NT.Witnesses.RingTheory.Perfectoid.Tilt

/-- The perfectoid field `ℂ_2` (complete, algebraically closed, `ϖ = 2^{1/2}`, `ϖ² = 2`) with its
identity splitting `ℂ_2 → ℂ_2 → ℂ_2`: `ℂ_2` is sousperfectoid at `p = 2` (Scholze–Weinstein,
*Berkeley lectures on p-adic geometry*, Definition 6.3.1). -/
noncomputable def cpTwo : SousperfectoidSplitting ℂ_[2] 2 :=
  PerfectoidTiltSanity.padicComplexSplitting 2

/-- `ℂ_2` is sousperfectoid at `p = 2`. -/
theorem isSousperfectoid_padicComplexTwo : IsSousperfectoid ℂ_[2] 2 :=
  ⟨cpTwo⟩

end NT.Witnesses.RingTheory.Perfectoid.Tilt

