import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChangeJet
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetAlgebra
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Changes of coordinate on a formal disc

Every multiple of the variable by a unit is its image under a map of formal discs.  So over a field
every jet of a change of coordinate and an arc of a smooth group is that of a pair of these.

## Main definitions

* `SatakeTheory.OneLabel.DiscChange.ofUnit φ u`: the map that takes `T` to `T u`.

## Main results

* `SatakeTheory.OneLabel.DiscJet.exists_jet_eq`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

namespace DiscChange

variable {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}

theorem hasSubst_X_mul (u : (S : Type u)⟦X⟧) :
    PowerSeries.HasSubst (PowerSeries.X * u : (S : Type u)⟦X⟧) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

/-- The map of power series that takes `T` to `T u`. -/
def discOfUnit (φ : R ⟶ S) (u : (S : Type u)⟦X⟧) : (R : Type u)⟦X⟧ →ₐ[k] (S : Type u)⟦X⟧ :=
  ((PowerSeries.substAlgHom (R := S) (hasSubst_X_mul u)).restrictScalars k).comp
    (PowerSeries.mapAlgHom φ.hom)

theorem discOfUnit_apply (φ : R ⟶ S) (u : (S : Type u)⟦X⟧) (f : (R : Type u)⟦X⟧) :
    discOfUnit φ u f = (PowerSeries.map φ.hom.toRingHom f).subst (PowerSeries.X * u) :=
  congrFun (PowerSeries.coe_substAlgHom (hasSubst_X_mul u)) _

theorem discOfUnit_X (φ : R ⟶ S) (u : (S : Type u)⟦X⟧) :
    discOfUnit φ u PowerSeries.X = PowerSeries.X * u := by
  rw [discOfUnit_apply, PowerSeries.map_X, PowerSeries.subst_X (hasSubst_X_mul u)]

theorem isUnit_ofPowerSeries_discOfUnit (φ : R ⟶ S) (u : (S : Type u)⟦X⟧ˣ)
    (y : Submonoid.powers (PowerSeries.X : (R : Type u)⟦X⟧)) :
    IsUnit ((HahnSeries.ofPowerSeries ℤ S).comp (discOfUnit φ u).toRingHom y) := by
  obtain ⟨_, n, rfl⟩ := y
  simp only [map_pow]
  refine IsUnit.pow n ?_
  change IsUnit (HahnSeries.ofPowerSeries ℤ S (discOfUnit φ u PowerSeries.X))
  rw [discOfUnit_X, map_mul, HahnSeries.ofPowerSeries_X]
  exact .mul (IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1) (by simp))
    (u.isUnit.map (HahnSeries.ofPowerSeries ℤ S))

/-- The map of Laurent series that takes `T` to `T u`. -/
def ringHomOfUnit (φ : R ⟶ S) (u : (S : Type u)⟦X⟧ˣ) : (R : Type u)⸨X⸩ →+* (S : Type u)⸨X⸩ :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : (R : Type u)⟦X⟧))
    (isUnit_ofPowerSeries_discOfUnit φ u)

theorem ringHomOfUnit_ofPowerSeries (φ : R ⟶ S) (u : (S : Type u)⟦X⟧ˣ) (f : (R : Type u)⟦X⟧) :
    ringHomOfUnit φ u (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ S (discOfUnit φ u f) := by
  rw [← LaurentSeries.coe_algebraMap]
  exact IsLocalization.lift_eq (M := Submonoid.powers (PowerSeries.X : (R : Type u)⟦X⟧))
    (isUnit_ofPowerSeries_discOfUnit φ u) f

/-- The map of formal discs that takes `T` to `T u`. -/
def ofUnit (φ : R ⟶ S) (u : (S : Type u)⟦X⟧ˣ) : DiscChange R S where
  base := φ
  disc := discOfUnit φ u
  laurent :=
    { ringHomOfUnit φ u with
      commutes' r := (ringHomOfUnit_ofPowerSeries φ u (algebraMap k _ r)).trans
        (congrArg (HahnSeries.ofPowerSeries ℤ S) ((discOfUnit φ u).commutes r)) }
  disc_C r := by
    rw [discOfUnit_apply, PowerSeries.map_C, PowerSeries.subst_C]
    rfl
  associated_X := ⟨u⁻¹, by rw [discOfUnit_X, mul_assoc, Units.mul_inv, mul_one]⟩
  laurent_comp := AlgHom.ext (ringHomOfUnit_ofPowerSeries φ u)

theorem factor_ofUnit (φ : R ⟶ S) (u : (S : Type u)⟦X⟧ˣ) : (ofUnit φ u).factor = u :=
  factor_eq _ (discOfUnit_X φ u)

end DiscChange

/-- Units of truncated polynomials come from units of power series. -/
theorem TruncatedDisc.units_ofSeries_surjective {R : Type u} [CommRing R] {m : ℕ} :
    Function.Surjective (Units.map
      (TruncatedDisc.ofSeries : _ →ₐ[R] TruncatedDisc R m).toMonoidHom) := by
  intro u
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨1, Units.ext (TruncatedDisc.ext_coeff fun n hn => absurd hn n.not_lt_zero)⟩
  obtain ⟨f, hf⟩ := ofSeries_surjective u.val
  obtain ⟨f', hf'⟩ := ofSeries_surjective u⁻¹.val
  have h : PowerSeries.constantCoeff f * PowerSeries.constantCoeff f' = 1 := by
    rw [← map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_ofSeries hm, map_mul,
      hf, hf', Units.mul_inv, ← map_one ofSeries, coeff_ofSeries hm, PowerSeries.coeff_zero_one]
  exact ⟨(PowerSeries.isUnit_iff_constantCoeff.2 (.of_mul_eq_one _ h)).unit, Units.ext hf⟩

/-- **Over a field every jet is that of a change of coordinate and an arc.** -/
theorem DiscJet.exists_jet_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {m : ℕ} (g : DiscJet k H (CommAlgCat.of k k) m) :
    ∃ (c : DiscChange (CommAlgCat.of k k) (CommAlgCat.of k k)) (a : ArcGroup k H k),
      c.base = 𝟙 _ ∧ c.jet m a = g := by
  obtain ⟨u, hu⟩ := TruncatedDisc.units_ofSeries_surjective g.factor
  obtain ⟨φ, hφ, -⟩ := existsUnique_map_comp_universalJet (k := k) g.arc.val.ofConv
  obtain ⟨a, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
  have harc : HopfAlgebra.pointsMap k H (TruncatedDisc.ofSeries.restrictScalars k) a = g.arc := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      TruncatedDisc.ext_coeff fun n hn => (TruncatedDisc.coeff_ofSeries hn _).trans ?_))
    refine (ArcGroup.jetPoint_coordinate a hn h).symm.trans ?_
    rw [← coeff_universalJet hn, ← TruncatedDisc.coeff_map _ hn]
    exact congrArg _ (AlgHom.congr_fun hφ h)
  exact ⟨DiscChange.ofUnit (𝟙 _) u, a, rfl, DiscJet.ext
    ((congrArg (Units.map _) (DiscChange.factor_ofUnit _ u)).trans hu) harc⟩

end SatakeTheory.OneLabel
