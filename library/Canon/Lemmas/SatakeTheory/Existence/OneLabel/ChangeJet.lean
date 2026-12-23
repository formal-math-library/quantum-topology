import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJet

/-!
# Jets of maps of formal discs

A map of formal discs takes the variable `T` to `T u` for a unique unit `u`.  With an arc it has a
jet of every order, multiplicative in the map and the arc.

## Main definitions

* `SatakeTheory.OneLabel.DiscChange.factor`: the unit.
* `SatakeTheory.OneLabel.DiscChange.jet`: the jet.

## Main results

* `SatakeTheory.OneLabel.DiscChange.jet_comp`: the jet of a composite.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries

namespace SatakeTheory.OneLabel.DiscChange

variable {k : Type u} [CommRing k] {R S T : CommAlgCat.{u} k} (c : DiscChange R S)
  (d : DiscChange S T)

/-- The unit `u` for which `T` goes to `T u`. -/
def factor : (S : Type u)⟦X⟧ˣ :=
  c.associated_X.choose⁻¹

theorem disc_X : c.disc PowerSeries.X = PowerSeries.X * c.factor.val := by
  conv_rhs => rw [← c.associated_X.choose_spec, factor]
  rw [mul_assoc, Units.mul_inv, mul_one]

theorem factor_eq {u : (S : Type u)⟦X⟧ˣ} (h : c.disc PowerSeries.X = PowerSeries.X * u.val) :
    c.factor = u :=
  Units.ext (PowerSeries.X_mul_cancel (c.disc_X.symm.trans h))

theorem factor_id : (DiscChange.id R).factor = 1 :=
  factor_eq _ (mul_one _).symm

theorem factor_comp : (c.comp d).factor = d.factor * Units.map d.disc c.factor :=
  factor_eq _ (by
    change d.disc (c.disc PowerSeries.X) = _
    rw [c.disc_X, map_mul, d.disc_X, mul_assoc]
    rfl)

variable {m : ℕ}

/-- A map of discs modulo a power of the variable. -/
theorem ofSeries_disc (f : (R : Type u)⟦X⟧) : TruncatedDisc.ofSeries (c.disc f) =
    TruncatedDisc.rescale (TruncatedDisc.ofSeries c.factor.val : TruncatedDisc S m)
      (TruncatedDisc.map c.base.hom (TruncatedDisc.ofSeries f)) := by
  let F : (R : Type u)⟦X⟧ →+* TruncatedDisc S m :=
    (TruncatedDisc.ofSeries : _ →ₐ[S] _).toRingHom.comp c.disc.toRingHom
  let G : (R : Type u)⟦X⟧ →+* TruncatedDisc S m :=
    (TruncatedDisc.rescale (TruncatedDisc.ofSeries c.factor.val)).toRingHom.comp
      ((TruncatedDisc.map c.base.hom).toRingHom.comp (TruncatedDisc.ofSeries : _ →ₐ[R] _).toRingHom)
  have hF : F PowerSeries.X = TruncatedDisc.coord S m * TruncatedDisc.ofSeries c.factor.val := by
    change TruncatedDisc.ofSeries (c.disc PowerSeries.X) = _
    rw [c.disc_X, map_mul, TruncatedDisc.ofSeries_X]
  have hG : G PowerSeries.X = TruncatedDisc.coord S m * TruncatedDisc.ofSeries c.factor.val := by
    change TruncatedDisc.rescale _ (TruncatedDisc.map _ (TruncatedDisc.ofSeries PowerSeries.X)) = _
    rw [TruncatedDisc.ofSeries_X, TruncatedDisc.map_coord, TruncatedDisc.rescale_coord]
  have hpoly : F.comp Polynomial.coeToPowerSeries.ringHom =
      G.comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun r => by
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      change TruncatedDisc.ofSeries (c.disc (PowerSeries.C r)) = TruncatedDisc.rescale _
        (TruncatedDisc.map _ (TruncatedDisc.ofSeries (algebraMap R _ r)))
      rw [c.disc_C, AlgHom.commutes, TruncatedDisc.map_algebraMap, AlgHom.commutes]
      exact AlgHom.commutes _ _) (by simpa using hF.trans hG.symm)
  have hzero (E : (R : Type u)⟦X⟧ →+* TruncatedDisc S m)
      (hE : E PowerSeries.X = TruncatedDisc.coord S m * TruncatedDisc.ofSeries c.factor.val) (g) :
      E (PowerSeries.X ^ m * g) = 0 := by
    rw [map_mul, map_pow, hE, mul_pow, TruncatedDisc.coord_pow_eq_zero le_rfl, zero_mul, zero_mul]
  change F f = G f
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc m f, map_add, map_add, hzero F hF, hzero G hG]
  exact congrArg (0 + ·) (DFunLike.congr_fun hpoly (PowerSeries.trunc m f))

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (m) in
/-- The jet of a map of discs and an arc. -/
def jet (a : ArcGroup k H S) : DiscJet k H S m where
  factor := Units.map (TruncatedDisc.ofSeries : _ →ₐ[S] TruncatedDisc S m) c.factor
  arc := HopfAlgebra.pointsMap k H (TruncatedDisc.ofSeries.restrictScalars k) a

theorem jet_id : (DiscChange.id R).jet m (1 : ArcGroup k H R) = 1 :=
  DiscJet.ext ((congrArg (Units.map _) factor_id).trans (map_one _)) (map_one _)

theorem truncate_jet {n : ℕ} (h : m ≤ n) (a : ArcGroup k H S) :
    DiscJet.truncate h (c.jet n a) = c.jet m a :=
  DiscJet.ext (Units.ext (TruncatedDisc.truncate_ofSeries h _)) (Units.ext
    (WithConv.ofConv_injective (AlgHom.ext fun _ => TruncatedDisc.truncate_ofSeries h _)))

/-- **The jet of a composite.** -/
theorem jet_comp (a : ArcGroup k H S) (b : ArcGroup k H T) :
    (c.comp d).jet m (b * d.arcs H a) = d.jet m b * DiscJet.map d.base.hom (c.jet m a) := by
  refine DiscJet.ext ?_ ?_
  · rw [DiscJet.factor_mul]
    refine (congrArg (Units.map _) (c.factor_comp d)).trans ((map_mul _ _ _).trans
      (congrArg (_ * ·) (Units.ext ?_)))
    exact d.ofSeries_disc _
  · rw [DiscJet.arc_mul]
    refine (map_mul _ _ _).trans (congrArg (_ * ·) (Units.ext
      (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))))
    exact d.ofSeries_disc _

end SatakeTheory.OneLabel.DiscChange
