import Canon.Lemmas.DiscEmbedding.HandleModel.OrbitLift
import Canon.Published3.Seifert.HopfMap

/-!
# The orbits of the diagonal circle action and the Hopf map

The proofs on embedded discs describe the orbit of a point of `ℂ²` under the diagonal circle action
by its two invariants (`DiscEmbedding.StageHandle.orbit`). Up to a factor two and the order of the
coordinates these are the coordinates of the Hopf map.
-/

namespace Published3.Links

open DiscEmbedding StageHandle

/-- The invariants of an orbit are the third coordinate of the Hopf map and half of the complex
number made of the first two. -/
theorem orbit_eq_hopfMap (p : ℂ × ℂ) :
    orbit p = (hopfMap !₂[p.1, p.2] 2,
      ⟨hopfMap !₂[p.1, p.2] 0 / 2, hopfMap !₂[p.1, p.2] 1 / 2⟩) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [orbit, hopfMap]

end Published3.Links
