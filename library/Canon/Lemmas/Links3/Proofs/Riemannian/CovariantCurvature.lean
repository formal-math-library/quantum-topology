import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Published3.Riemannian.RiemannTensor

/-!
# The curvature tensor with all indices down

## Main result

* `Published3.Links.Riemannian.rmComp_eq`: the tensor `R_ijk^p g_pl` is the official covariant
  curvature tensor.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.Riemannian

/-- The components `R_ijk^p g_pl` of the lowered curvature tensor are those of the official
covariant tensor `g(R(∂_i, ∂_j) ∂_k, ∂_l)`, for every function `g` and at every point. -/
theorem rmComp_eq {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    rmComp g = Published3.Riemannian.riemannTensor g :=
  funext fun I => funext fun y => (bilin_eq_sum (g y) _ (vec (I 3))).symm

end Published3.Links.Riemannian
