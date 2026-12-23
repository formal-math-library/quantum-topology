import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Functions on a disc modulo a power of the coordinate

The functions on the formal disc over `R`, modulo the power `T ^ m` of the coordinate, are the
truncated polynomials.  A function `u` gives the endomorphism that takes `T` to `T u`; it is
bijective if `u` is a unit.

## Main definitions

* `SatakeTheory.OneLabel.TruncatedDisc R m`: the truncated polynomials.
* `SatakeTheory.OneLabel.TruncatedDisc.coeff`, `SatakeTheory.OneLabel.TruncatedDisc.ofSeries`: the
  coefficients, and the truncation of series.
* `SatakeTheory.OneLabel.TruncatedDisc.map`: the change of the ring.
* `SatakeTheory.OneLabel.TruncatedDisc.truncate`: the truncation at a lower power.
* `SatakeTheory.OneLabel.TruncatedDisc.rescale u`: the map that takes `T` to `T u`.

## Main results

* `SatakeTheory.OneLabel.TruncatedDisc.rescale_bijective`.
-/

noncomputable section

universe u

open Polynomial
open scoped PowerSeries

namespace SatakeTheory.OneLabel

/-- The functions on the disc over `R` modulo the power `T ^ m` of the coordinate. -/
abbrev TruncatedDisc (R : Type u) [CommRing R] (m : ℕ) : Type u :=
  AdjoinRoot (X ^ m : R[X])

namespace TruncatedDisc

variable {R : Type u} [CommRing R] {m : ℕ}

variable (R m) in
/-- The coordinate. -/
abbrev coord : TruncatedDisc R m :=
  AdjoinRoot.root (X ^ m : R[X])

theorem coord_pow_eq_zero {n : ℕ} (hn : m ≤ n) : coord R m ^ n = 0 := by
  change AdjoinRoot.mk (X ^ m : R[X]) X ^ n = 0
  rw [← map_pow, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow X hn

/-- The coefficients of a truncated polynomial. -/
def coeff (n : ℕ) : TruncatedDisc R m →ₗ[R] R :=
  Polynomial.lcoeff R n ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow m)

theorem coeff_mk {n : ℕ} (hn : n < m) (p : R[X]) :
    coeff n (AdjoinRoot.mk (X ^ m : R[X]) p) = p.coeff n := by
  have h : coeff n (AdjoinRoot.mk (X ^ m : R[X]) p) = (p %ₘ X ^ m).coeff n :=
    congrArg (Polynomial.coeff · n) (AdjoinRoot.modByMonicHom_mk (monic_X_pow m) p)
  conv_rhs => rw [← modByMonic_add_div p (X ^ m), Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', if_neg (not_le.2 hn), add_zero]
  exact h

/-- Truncated polynomials with the same coefficients agree. -/
theorem ext_coeff {a b : TruncatedDisc R m} (h : ∀ n < m, coeff n a = coeff n b) : a = b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
  intro n hn
  rw [Polynomial.coeff_sub, ← coeff_mk hn, ← coeff_mk hn, h n hn, sub_self]

/-- The truncation of power series. -/
def ofSeries : R⟦X⟧ →ₐ[R] TruncatedDisc R m :=
  AlgHom.ofLinearMap ((AdjoinRoot.mkₐ (X ^ m : R[X])).toLinearMap ∘ₗ PowerSeries.trunc m)
    (ext_coeff fun n hn => by
      change coeff n (AdjoinRoot.mk (X ^ m : R[X]) _) = coeff n (1 : TruncatedDisc R m)
      rw [← map_one (AdjoinRoot.mk (X ^ m : R[X])), coeff_mk hn, coeff_mk hn,
        PowerSeries.coeff_trunc, if_pos hn, PowerSeries.coeff_one, Polynomial.coeff_one])
    (fun f g => ext_coeff fun n hn => by
      change coeff n (AdjoinRoot.mk (X ^ m : R[X]) _) =
        coeff n (AdjoinRoot.mk (X ^ m : R[X]) _ * AdjoinRoot.mk (X ^ m : R[X]) _)
      rw [← map_mul, coeff_mk hn, coeff_mk hn, PowerSeries.coeff_trunc, if_pos hn,
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hn, ← Polynomial.coe_mul,
        Polynomial.coeff_coe])

theorem coeff_ofSeries {n : ℕ} (hn : n < m) (f : R⟦X⟧) :
    coeff n (ofSeries f : TruncatedDisc R m) = PowerSeries.coeff n f := by
  change coeff n (AdjoinRoot.mk (X ^ m : R[X]) _) = _
  rw [coeff_mk hn, PowerSeries.coeff_trunc, if_pos hn]

theorem ofSeries_surjective :
    Function.Surjective (ofSeries : R⟦X⟧ →ₐ[R] TruncatedDisc R m) := fun a =>
  ⟨PowerSeries.mk fun n => coeff n a, ext_coeff fun n hn => by
    rw [coeff_ofSeries hn, PowerSeries.coeff_mk]⟩

theorem ofSeries_X : (ofSeries PowerSeries.X : TruncatedDisc R m) = coord R m :=
  ext_coeff fun n hn => by
    change _ = coeff n (AdjoinRoot.mk (X ^ m : R[X]) X)
    rw [coeff_ofSeries hn, coeff_mk hn, PowerSeries.coeff_X, Polynomial.coeff_X]
    simp only [eq_comm]

/-- The map that takes the coordinate `T` to `T u`. -/
def rescale (u : TruncatedDisc R m) : TruncatedDisc R m →ₐ[R] TruncatedDisc R m :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (coord R m * u) (by
    rw [eval₂_X_pow, mul_pow, coord_pow_eq_zero le_rfl, zero_mul])

theorem rescale_coord (u : TruncatedDisc R m) : rescale u (coord R m) = coord R m * u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Two rescalings in a row. -/
theorem rescale_comp (u v : TruncatedDisc R m) :
    (rescale u).comp (rescale v) = rescale (u * rescale u v) :=
  AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, rescale_coord, map_mul, rescale_coord, rescale_coord, mul_assoc])

theorem rescale_one : rescale (1 : TruncatedDisc R m) = AlgHom.id R _ :=
  AdjoinRoot.algHom_ext (by rw [rescale_coord, mul_one, AlgHom.id_apply])

/-- **Rescalings by units are bijective.** -/
theorem rescale_bijective (u : (TruncatedDisc R m)ˣ) :
    Function.Bijective (rescale (u : TruncatedDisc R m)) := by
  have key : ∀ i ≤ m, ∀ a, ∃ b, rescale (u : TruncatedDisc R m) b = coord R m ^ (m - i) * a := by
    intro i
    induction i with
    | zero =>
      exact fun _ a => ⟨0, by rw [map_zero, Nat.sub_zero, coord_pow_eq_zero le_rfl, zero_mul]⟩
    | succ i ih =>
      intro hi a
      obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
        (((u ^ (m - (i + 1)))⁻¹ : (TruncatedDisc R m)ˣ).val * a)
      have ha : a = (u : TruncatedDisc R m) ^ (m - (i + 1)) *
          (AdjoinRoot.mk (X ^ m : R[X]) p.divX * coord R m + algebraMap R _ (p.coeff 0)) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.inv_mul_eq_iff_eq_mul, ← hp]
        conv_lhs => rw [← divX_mul_X_add p, map_add, map_mul]
        rfl
      obtain ⟨b, hb⟩ := ih (by omega) ((u : TruncatedDisc R m) ^ (m - (i + 1)) *
        AdjoinRoot.mk _ p.divX)
      refine ⟨b + coord R m ^ (m - (i + 1)) * algebraMap R _ (p.coeff 0), ?_⟩
      rw [map_add, hb, map_mul, map_pow, rescale_coord, AlgHom.commutes, ha,
        show m - i = m - (i + 1) + 1 by omega]
      ring
  have := (monic_X_pow (R := R) m).finite_adjoinRoot
  refine OrzechProperty.bijective_of_surjective_endomorphism (rescale u.val).toLinearMap fun a => ?_
  obtain ⟨b, hb⟩ := key m le_rfl a
  exact ⟨b, by simpa using hb⟩

section Map

variable {k : Type u} [CommRing k] {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) {m : ℕ}

/-- The map of truncated polynomials along a map of algebras. -/
def map : TruncatedDisc R m →ₐ[k] TruncatedDisc S m :=
  AdjoinRoot.mapAlgHom φ _ _ (by rw [Polynomial.map_pow, map_X])

theorem map_coord : map φ (coord R m) = coord S m := by
  simp [map]

theorem map_algebraMap (r : R) :
    map φ (algebraMap R (TruncatedDisc R m) r) = algebraMap S _ (φ r) := by
  simp [map]

theorem map_mk (p : R[X]) : map φ (AdjoinRoot.mk (X ^ m : R[X]) p) =
    AdjoinRoot.mk (X ^ m : S[X]) (p.map φ.toRingHom) := by
  have h : (map φ).toRingHom.comp (AdjoinRoot.mk (X ^ m : R[X])) =
      (AdjoinRoot.mk (X ^ m : S[X])).comp (mapRingHom φ.toRingHom) :=
    Polynomial.ringHom_ext (fun r => by simp [map]) (by simp [map])
  exact DFunLike.congr_fun h p

theorem coeff_map {n : ℕ} (hn : n < m) (a : TruncatedDisc R m) :
    coeff n (map φ a) = φ (coeff n a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [map_mk, coeff_mk hn, coeff_mk hn, Polynomial.coeff_map]
  rfl

theorem map_id (a : TruncatedDisc R m) : map (AlgHom.id k R) a = a :=
  ext_coeff fun _ hn => coeff_map _ hn a

theorem map_comp (a : TruncatedDisc R m) : map (ψ.comp φ) a = map ψ (map φ a) :=
  ext_coeff fun _ hn => by rw [coeff_map _ hn, coeff_map _ hn, coeff_map _ hn, AlgHom.comp_apply]

theorem map_rescale (u a : TruncatedDisc R m) :
    map φ (rescale u a) = rescale (map φ u) (map φ a) := by
  have h : (map φ).comp ((rescale u).restrictScalars k) =
      ((rescale (map φ u)).restrictScalars k).comp (map φ) :=
    AdjoinRoot.algHom_ext' (AlgHom.ext fun r => by
      simp [map, rescale]) (by
      simp [rescale_coord, map_coord])
  exact DFunLike.congr_fun h a

theorem map_ofSeries (f : R⟦X⟧) :
    map φ (ofSeries f : TruncatedDisc R m) = ofSeries (PowerSeries.map φ.toRingHom f) :=
  ext_coeff fun n hn => by
    rw [coeff_map φ hn, coeff_ofSeries hn, coeff_ofSeries hn, PowerSeries.coeff_map]
    rfl

end Map

section Truncate

variable {n : ℕ} (h : m ≤ n)

/-- The truncation at a lower power of the coordinate. -/
def truncate : TruncatedDisc R n →ₐ[R] TruncatedDisc R m :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (coord R m) (by
    rw [eval₂_X_pow, coord_pow_eq_zero h])

theorem truncate_coord : truncate h (coord R n) = coord R m :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem coeff_truncate {i : ℕ} (hi : i < m) (a : TruncatedDisc R n) :
    coeff i (truncate h a) = coeff i a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have e : (truncate h).comp (AdjoinRoot.mkₐ (X ^ n : R[X])) = AdjoinRoot.mkₐ (X ^ m : R[X]) :=
    Polynomial.algHom_ext (truncate_coord h)
  rw [coeff_mk (hi.trans_le h), ← coeff_mk hi]
  exact congrArg _ (DFunLike.congr_fun e p)

theorem truncate_rescale (u a : TruncatedDisc R n) :
    truncate h (rescale u a) = rescale (truncate h u) (truncate h a) := by
  have e : (truncate h).comp (rescale u) = (rescale (truncate h u)).comp (truncate h) :=
    AdjoinRoot.algHom_ext (by simp [rescale_coord, truncate_coord])
  exact DFunLike.congr_fun e a

theorem truncate_ofSeries (f : R⟦X⟧) :
    truncate h (ofSeries f : TruncatedDisc R n) = ofSeries f :=
  ext_coeff fun i hi => by
    rw [coeff_truncate h hi, coeff_ofSeries hi, coeff_ofSeries (hi.trans_le h)]

theorem truncate_map {k S : Type u} [CommRing k] [CommRing S] [Algebra k R] [Algebra k S]
    (φ : R →ₐ[k] S) (a : TruncatedDisc R n) : truncate h (map φ a) = map φ (truncate h a) :=
  ext_coeff fun i hi => by
    rw [coeff_truncate h hi, coeff_map φ (hi.trans_le h), coeff_map φ hi, coeff_truncate h hi]

end Truncate

end TruncatedDisc

end SatakeTheory.OneLabel
