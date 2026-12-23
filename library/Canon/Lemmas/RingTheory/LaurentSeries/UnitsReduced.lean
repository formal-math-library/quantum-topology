/-
The degree of a unit of Laurent series over a commutative ring.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Units of Laurent series over a commutative ring

A unit `f` of `R((t))` has at every prime `p` of `R` a degree: the order of its image in
`(R/p)((t))`.  The degree is locally constant on the prime spectrum and additive in `f`; every
locally constant function is a degree; and for reduced `R` the units of degree zero are the units
of `R[[t]]`.  So the units of `R((t))` modulo those of `R[[t]]` are the locally constant integer
functions on the spectrum.

## Main definitions

* `LaurentSeries.degreeAt f p`: the degree of a series at a prime.
* `LaurentSeries.unitsDegree R`: the degree of units, as a homomorphism to the locally constant
  functions.

## Main results

* `LaurentSeries.unitsDegree_surjective`: every locally constant function is the degree of a unit.
* `LaurentSeries.ker_unitsDegree`: over a reduced ring the units of degree zero are those of
  `R[[t]]`.
* `LaurentSeries.unitsDegree_map`: the degree commutes with a change of coefficients.
-/

noncomputable section

namespace LaurentSeries

variable {R : Type*} [CommRing R]

/-- The degree of a Laurent series at a prime `p`: the order of its image in `(R/p)((t))`. -/
def degreeAt (f : LaurentSeries R) (p : PrimeSpectrum R) : ℤ :=
  (f.map (Ideal.Quotient.mk p.asIdeal)).order

/-- Below the degree at `p` the coefficients lie in `p`. -/
theorem coeff_mem_of_lt_degreeAt {f : LaurentSeries R} {p : PrimeSpectrum R} {i : ℤ}
    (h : i < degreeAt f p) : f.coeff i ∈ p.asIdeal :=
  Ideal.Quotient.eq_zero_iff_mem.1
    ((HahnSeries.map_coeff f _ i).symm.trans (HahnSeries.coeff_eq_zero_of_lt_order h))

/-- A coefficient outside `p` bounds the degree at `p` from above. -/
theorem degreeAt_le {f : LaurentSeries R} {p : PrimeSpectrum R} {i : ℤ}
    (h : f.coeff i ∉ p.asIdeal) : degreeAt f p ≤ i :=
  HahnSeries.order_le_of_coeff_ne_zero <| by
    rw [HahnSeries.map_coeff]
    exact fun h' => h (Ideal.Quotient.eq_zero_iff_mem.1 h')

/-- If the coefficient at `n` is outside `p` and those below lie in `p`, the degree at `p` is
`n`. -/
theorem degreeAt_eq {f : LaurentSeries R} {p : PrimeSpectrum R} {n : ℤ}
    (hlow : ∀ i < n, f.coeff i ∈ p.asIdeal) (hn : f.coeff n ∉ p.asIdeal) : degreeAt f p = n := by
  refine (degreeAt_le hn).antisymm (le_of_not_gt fun h => ?_)
  have h0 : f.map (Ideal.Quotient.mk p.asIdeal) ≠ 0 := fun h0 => hn <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← HahnSeries.map_coeff f, h0]
    rfl
  refine HahnSeries.coeff_order_eq_zero.not.2 h0 ?_
  rw [HahnSeries.map_coeff]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hlow _ h)

/-- The image of a unit in `(R/p)((t))` is not zero. -/
theorem map_units_ne_zero (f : (LaurentSeries R)ˣ) (p : PrimeSpectrum R) :
    (f : LaurentSeries R).map (Ideal.Quotient.mk p.asIdeal) ≠ 0 := by
  intro h
  have e := HahnSeries.map_mul (Ideal.Quotient.mk p.asIdeal : R →ₙ+* R ⧸ p.asIdeal)
    (x := (f : LaurentSeries R)) (y := ((f⁻¹ : (LaurentSeries R)ˣ) : LaurentSeries R))
  rw [Units.mul_inv] at e
  have h' : (f : LaurentSeries R).map (Ideal.Quotient.mk p.asIdeal : R →ₙ+* R ⧸ p.asIdeal) = 0 := h
  rw [h', zero_mul] at e
  have e0 := congrArg (fun x : LaurentSeries (R ⧸ p.asIdeal) => x.coeff 0) e
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_one, if_pos, HahnSeries.coeff_zero] at e0
  exact one_ne_zero ((map_one (Ideal.Quotient.mk p.asIdeal)).symm.trans e0)

/-- The coefficient of a unit at its degree lies outside the prime. -/
theorem coeff_degreeAt_notMem (f : (LaurentSeries R)ˣ) (p : PrimeSpectrum R) :
    (f : LaurentSeries R).coeff (degreeAt f p) ∉ p.asIdeal := fun h =>
  HahnSeries.coeff_order_eq_zero.not.2 (map_units_ne_zero f p) <| by
    rw [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h

/-- The degree at a prime is additive on units. -/
theorem degreeAt_mul (f g : (LaurentSeries R)ˣ) (p : PrimeSpectrum R) :
    degreeAt ((f * g : (LaurentSeries R)ˣ) : LaurentSeries R) p =
      degreeAt f p + degreeAt g p := by
  have e := HahnSeries.map_mul (Ideal.Quotient.mk p.asIdeal : R →ₙ+* R ⧸ p.asIdeal)
    (x := (f : LaurentSeries R)) (y := (g : LaurentSeries R))
  exact (congrArg HahnSeries.order e).trans
    (HahnSeries.order_mul (map_units_ne_zero f p) (map_units_ne_zero g p))

/-- The degree of `1` is zero. -/
theorem degreeAt_one (p : PrimeSpectrum R) : degreeAt (1 : LaurentSeries R) p = 0 := by
  have h := degreeAt_mul (1 : (LaurentSeries R)ˣ) 1 p
  rw [mul_one, Units.val_one] at h
  omega

/-- The degree of the inverse of a unit is the negative of its degree. -/
theorem degreeAt_inv (f : (LaurentSeries R)ˣ) (p : PrimeSpectrum R) :
    degreeAt ((f⁻¹ : (LaurentSeries R)ˣ) : LaurentSeries R) p = -degreeAt f p := by
  have h := degreeAt_mul f f⁻¹ p
  rw [mul_inv_cancel, Units.val_one, degreeAt_one] at h
  omega

/-- The degree of a unit is locally constant: it and its negative are upper semicontinuous. -/
theorem isLocallyConstant_degreeAt (f : (LaurentSeries R)ˣ) :
    IsLocallyConstant (degreeAt (f : LaurentSeries R)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  have h1 := coeff_degreeAt_notMem f p
  have h2 := coeff_degreeAt_notMem f⁻¹ p
  filter_upwards [(PrimeSpectrum.basicOpen _).2.mem_nhds h1,
    (PrimeSpectrum.basicOpen _).2.mem_nhds h2] with q hq1 hq2
  have h3 := degreeAt_le hq1
  have h4 := degreeAt_le hq2
  rw [degreeAt_inv, degreeAt_inv] at h4
  omega

variable (R) in
/-- The degree of a unit of `R((t))`, as a homomorphism to the locally constant functions on the
prime spectrum of `R`. -/
def unitsDegree :
    (LaurentSeries R)ˣ →* Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ) where
  toFun f := Multiplicative.ofAdd ⟨degreeAt (f : LaurentSeries R), isLocallyConstant_degreeAt f⟩
  map_one' := Multiplicative.toAdd.injective (LocallyConstant.ext degreeAt_one)
  map_mul' f g := Multiplicative.toAdd.injective (LocallyConstant.ext (degreeAt_mul f g))

@[simp]
theorem unitsDegree_apply (f : (LaurentSeries R)ˣ) (p : PrimeSpectrum R) :
    Multiplicative.toAdd (unitsDegree R f) p = degreeAt (f : LaurentSeries R) p :=
  rfl

/-- The unit `e t + (1 - e)` for an idempotent `e`. -/
def idempotentShift (e : R) (he : IsIdempotentElem e) : (LaurentSeries R)ˣ where
  val := HahnSeries.single 1 e + HahnSeries.single 0 (1 - e)
  inv := HahnSeries.single (-1) e + HahnSeries.single 0 (1 - e)
  val_inv := by
    simp only [add_mul, mul_add, HahnSeries.single_mul_single, he.eq, he.one_sub.eq,
      he.mul_one_sub_self, he.one_sub_mul_self, add_neg_cancel, add_zero, map_zero, zero_add]
    rw [← HahnSeries.single_add, add_sub_cancel, HahnSeries.single_zero_one]
  inv_val := by
    simp only [add_mul, mul_add, HahnSeries.single_mul_single, he.eq, he.one_sub.eq,
      he.mul_one_sub_self, he.one_sub_mul_self, neg_add_cancel, add_zero, map_zero, zero_add]
    rw [← HahnSeries.single_add, add_sub_cancel, HahnSeries.single_zero_one]

/-- The degree of `e t + (1 - e)` is the indicator of the clopen set where `e` is nonzero. -/
theorem degreeAt_idempotentShift {e : R} (he : IsIdempotentElem e) (p : PrimeSpectrum R) :
    degreeAt (idempotentShift e he : LaurentSeries R) p =
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)).indicator (fun _ => 1) p := by
  classical
  change degreeAt (HahnSeries.single 1 e + HahnSeries.single 0 (1 - e)) p = _
  by_cases hp : e ∈ p.asIdeal
  · rw [Set.indicator_of_notMem fun h => (PrimeSpectrum.mem_basicOpen e p).1 h hp]
    refine degreeAt_eq (fun i hi => ?_) ?_
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne hi.ne,
        HahnSeries.coeff_single_of_ne (show i ≠ 1 by omega), zero_add]
      exact zero_mem _
    · simp only [HahnSeries.coeff_add, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by omega), zero_add]
      exact fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using p.asIdeal.add_mem hp h))
  · rw [Set.indicator_of_mem (show p ∈ (PrimeSpectrum.basicOpen e : Set _) from hp)]
    refine degreeAt_eq (fun i hi => ?_) ?_
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne hi.ne, zero_add]
      rcases eq_or_ne i 0 with rfl | h0
      · rw [HahnSeries.coeff_single_same]
        refine (p.2.mem_or_mem ?_).resolve_left hp
        rw [he.mul_one_sub_self]
        exact zero_mem _
      · rw [HahnSeries.coeff_single_of_ne h0]
        exact zero_mem _
    · simpa using hp

/-- The indicator of a clopen set is a degree. -/
theorem exists_unitsDegree_eq_indicator {s : Set (PrimeSpectrum R)} (hs : IsClopen s) :
    ∃ f : (LaurentSeries R)ˣ, ∀ p, degreeAt (f : LaurentSeries R) p =
      s.indicator (fun _ => 1) p := by
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
  exact ⟨idempotentShift e he, fun p => degreeAt_idempotentShift he p⟩

variable (R) in
/-- Every locally constant integer function on the spectrum is the degree of a unit. -/
theorem unitsDegree_surjective : Function.Surjective (unitsDegree R) := by
  classical
  intro d'
  obtain ⟨d, rfl⟩ := Multiplicative.ofAdd.surjective d'
  choose u hu using fun n : ℤ =>
    exists_unitsDegree_eq_indicator (R := R) (d.2.isClopen_fiber n)
  refine ⟨∏ n ∈ d.range_finite.toFinset, u n ^ n,
    Multiplicative.toAdd.injective (LocallyConstant.ext fun p => ?_)⟩
  let φ : (LaurentSeries R)ˣ →* Multiplicative ℤ :=
    { toFun := fun f => Multiplicative.ofAdd (degreeAt (f : LaurentSeries R) p)
      map_one' := congrArg Multiplicative.ofAdd (degreeAt_one p)
      map_mul' := fun f g => congrArg Multiplicative.ofAdd (degreeAt_mul f g p) }
  change Multiplicative.toAdd (φ _) = d p
  rw [map_prod, toAdd_prod, Finset.sum_eq_single (d p)]
  · rw [map_zpow, toAdd_zpow, smul_eq_mul]
    change d p * degreeAt (u (d p) : LaurentSeries R) p = d p
    simp [hu]
  · intro n _ hn
    rw [map_zpow, toAdd_zpow, smul_eq_mul]
    change n * degreeAt (u n : LaurentSeries R) p = 0
    simp [hu, Ne.symm hn]
  · exact fun h => (h (d.range_finite.mem_toFinset.2 ⟨p, rfl⟩)).elim

/-- A unit of `R[[t]]` has degree zero in `R((t))`. -/
theorem degreeAt_ofPowerSeries (f : (PowerSeries R)ˣ) (p : PrimeSpectrum R) :
    degreeAt (HahnSeries.ofPowerSeries ℤ R (f : PowerSeries R)) p = 0 := by
  refine degreeAt_eq (fun i hi => ?_) ?_
  · rw [PowerSeries.coeff_coe, if_pos hi]
    exact zero_mem _
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact fun h => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      (PowerSeries.isUnit_iff_constantCoeff.1 f.isUnit))

/-- Over a reduced ring the units of degree zero are the units of `R[[t]]`. -/
theorem ker_unitsDegree [IsReduced R] :
    (unitsDegree R).ker =
      (Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* LaurentSeries R)).range := by
  ext f
  rw [MonoidHom.mem_ker]
  constructor
  · intro hf
    have hdeg : ∀ p, degreeAt (f : LaurentSeries R) p = 0 := fun p =>
      DFunLike.congr_fun (congrArg Multiplicative.toAdd hf) p
    have hneg : ∀ i < 0, (f : LaurentSeries R).coeff i = 0 := fun i hi =>
      ((nilpotent_iff_mem_prime).2 fun J hJ =>
        coeff_mem_of_lt_degreeAt (p := ⟨J, hJ⟩) (hi.trans_eq (hdeg _).symm)).eq_zero
    let P : PowerSeries R := PowerSeries.mk fun n => (f : LaurentSeries R).coeff n
    have hP : HahnSeries.ofPowerSeries ℤ R P = f := by
      refine HahnSeries.ext (funext fun i => ?_)
      rw [PowerSeries.coeff_coe]
      split_ifs with hi
      · exact (hneg i hi).symm
      · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hi)]
    have hu : IsUnit P := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk]
      by_contra h
      obtain ⟨M, hM, hfM⟩ := exists_max_ideal_of_mem_nonunits h
      have := coeff_degreeAt_notMem f ⟨M, hM.isPrime⟩
      rw [hdeg] at this
      exact this (by simpa using hfM)
    exact ⟨hu.unit, Units.ext hP⟩
  · rintro ⟨g, rfl⟩
    exact Multiplicative.toAdd.injective (LocallyConstant.ext (degreeAt_ofPowerSeries g))

/-- The degree commutes with a change of coefficients. -/
theorem degreeAt_map {S : Type*} [CommRing S] (φ : R →+* S) (f : (LaurentSeries R)ˣ)
    (q : PrimeSpectrum S) :
    degreeAt ((f : LaurentSeries R).map φ) q =
      degreeAt (f : LaurentSeries R) (PrimeSpectrum.comap φ q) :=
  degreeAt_eq (fun _ hi => coeff_mem_of_lt_degreeAt (p := PrimeSpectrum.comap φ q) hi)
    (coeff_degreeAt_notMem f (PrimeSpectrum.comap φ q))

/-- The degree homomorphism commutes with a map of Laurent series given on coefficients. -/
theorem unitsDegree_map {S : Type*} [CommRing S] (φ : R →+* S)
    (Φ : LaurentSeries R →* LaurentSeries S) (hΦ : ∀ x n, (Φ x).coeff n = φ (x.coeff n))
    (f : (LaurentSeries R)ˣ) :
    Multiplicative.toAdd (unitsDegree S (Units.map Φ f)) =
      (Multiplicative.toAdd (unitsDegree R f)).comap
        ⟨PrimeSpectrum.comap φ, (PrimeSpectrum.continuous_comap φ)⟩ :=
  LocallyConstant.ext fun q => by
    have h : Φ (f : LaurentSeries R) = (f : LaurentSeries R).map φ :=
      HahnSeries.ext (funext fun n => hΦ f n)
    simp only [unitsDegree_apply, Units.coe_map, LocallyConstant.coe_comap, Function.comp_apply,
      ContinuousMap.coe_mk, h, degreeAt_map]

end LaurentSeries
