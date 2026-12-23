import Canon.Lemmas.NormalSurfaces.Haken.LiftGluing
import Canon.Published3.Triangulation.VoltageCover

/-!
# Coverings of triangulations given by voltages on the faces

The proofs glue copies of the tetrahedra of a triangulation, one for each element of a group, with
translations of the faces. This is the official covering with the translations as voltages.

## Main results

* `Published3.Links.VoltageCover.liftGluing_eq`
-/

namespace Published3.Links.VoltageCover

variable {τ G : Type} [Group G] (g : TetrahedralGluing τ) (κ : τ × Fin 4 → G)
  (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- **The gluing of the copies** of the tetrahedra with the translations `κ` is the official
covering with the voltages `κ`. -/
theorem liftGluing_eq : NormalSurfaces.Haken.liftGluing g κ hκ =
    voltageCover g κ fun f => eq_inv_of_mul_eq_one_right (hκ f) :=
  rfl

end Published3.Links.VoltageCover
