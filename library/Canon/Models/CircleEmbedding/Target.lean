import Canon.Models.CircleEmbedding.StepOne
import Canon.Models.CircleEmbedding.Reduction

namespace KnotEmbedding

/-- The knot target follows from step 4 at each point. -/
theorem knotIffSmoothEmbedding_of_injectiveImmersionAt (h4 : InjectiveImmersionAt) :
    KnotIffSmoothEmbedding :=
  knotIffSmoothEmbedding_of contMDiffOfLift (injectiveImmersion_of h4)

/-- The link target, for every number of components, follows from step 4 at each point. -/
theorem linkIffSmoothEmbedding_of_injectiveImmersionAt (h4 : InjectiveImmersionAt) (n : ℕ) :
    LinkIffSmoothEmbedding n :=
  linkIffSmoothEmbedding_of contMDiffOfLift (injectiveImmersion_of h4) n

end KnotEmbedding
