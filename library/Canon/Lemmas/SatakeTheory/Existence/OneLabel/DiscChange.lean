import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Maps of formal discs

A map of the formal discs over two algebras is a map of the algebras with one of the power series
over it that takes the variable to a generator of its ideal; it extends to Laurent series.  Two
coordinates on the disc of a moving point differ by such a map.

## Main definitions

* `SatakeTheory.OneLabel.DiscChange R S`: the maps, with their identities and composites.
* `SatakeTheory.OneLabel.DiscChange.arcs`, `SatakeTheory.OneLabel.DiscChange.loops`: their effect on
  arcs and loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

variable {k : Type u} [CommRing k]

/-- A map of the formal discs over two algebras. -/
@[ext]
structure DiscChange (R S : CommAlgCat.{u} k) where
  /-- The map of the algebras. -/
  base : R ⟶ S
  /-- The map of the functions on the discs. -/
  disc : (R : Type u)⟦X⟧ →ₐ[k] (S : Type u)⟦X⟧
  /-- The map of the functions on the punctured discs. -/
  laurent : (R : Type u)⸨X⸩ →ₐ[k] (S : Type u)⸨X⸩
  disc_C (r : R) : disc (PowerSeries.C r) = PowerSeries.C (base.hom r)
  associated_X : Associated (disc PowerSeries.X) PowerSeries.X
  laurent_comp : laurent.comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
    (LaurentSeries.ofPowerSeriesAlgHom k S).comp disc

namespace DiscChange

variable {R S T : CommAlgCat.{u} k}

theorem laurent_ofPowerSeries (c : DiscChange R S) (f : (R : Type u)⟦X⟧) :
    c.laurent (LaurentSeries.ofPowerSeriesAlgHom k R f) =
      LaurentSeries.ofPowerSeriesAlgHom k S (c.disc f) :=
  AlgHom.congr_fun c.laurent_comp f

variable (R) in
/-- The identity. -/
protected def id : DiscChange R R where
  base := 𝟙 R
  disc := AlgHom.id k _
  laurent := AlgHom.id k _
  disc_C _ := rfl
  associated_X := Associated.refl _
  laurent_comp := rfl

/-- The composite. -/
protected def comp (c : DiscChange R S) (d : DiscChange S T) : DiscChange R T where
  base := c.base ≫ d.base
  disc := d.disc.comp c.disc
  laurent := d.laurent.comp c.laurent
  disc_C r := (congrArg d.disc (c.disc_C r)).trans (d.disc_C _)
  associated_X := (c.associated_X.map d.disc).trans d.associated_X
  laurent_comp := by
    rw [AlgHom.comp_assoc, c.laurent_comp, ← AlgHom.comp_assoc, d.laurent_comp, AlgHom.comp_assoc]

variable (H : Type u) [CommRing H] [HopfAlgebra k H] (c : DiscChange R S) (d : DiscChange S T)

/-- The effect on arcs. -/
def arcs : ArcGroup k H R →* ArcGroup k H S :=
  HopfAlgebra.pointsMap k H c.disc

/-- The effect on loops. -/
def loops : LoopGroup k H R →* LoopGroup k H S :=
  HopfAlgebra.pointsMap k H c.laurent

theorem loops_toLoopGroup (a : ArcGroup k H R) :
    c.loops H (ArcGroup.toLoopGroup k H R a) = ArcGroup.toLoopGroup k H S (c.arcs H a) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
    c.laurent_ofPowerSeries (a.val.ofConv h)))

@[simp]
theorem loops_id (g : LoopGroup k H R) : (DiscChange.id R).loops H g = g :=
  rfl

@[simp]
theorem loops_comp (g : LoopGroup k H R) :
    (c.comp d).loops H g = d.loops H (c.loops H g) :=
  rfl

end DiscChange

end SatakeTheory.OneLabel
