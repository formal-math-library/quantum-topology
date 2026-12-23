/-
Normal forms of units of Laurent series modulo units of power series.
-/
import Canon.Lemmas.RingTheory.LaurentSeries.UnitsReduced
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Normal forms of units of Laurent series

For any commutative ring `R` the units of `R((t))` that are, near each prime of `R`, a power
`t ^ n` plus terms of lower degree, with inverse of the same shape, form a subgroup which meets
the units of `R[[t]]` only in `1` and together with them generates all units.  The resulting
projection commutes with every change of coefficients.

## Main definitions

* `LaurentSeries.normalUnits R`: this subgroup.
* `LaurentSeries.normalPart R`: the projection onto it.

## Main results

* `LaurentSeries.normalPart_eq_one_iff`: the kernel of the projection is `R[[t]]ˣ`.
* `LaurentSeries.normalPart_map`: the projection commutes with a change of coefficients.
-/

noncomputable section

namespace LaurentSeries

variable {R : Type*} [CommRing R]

/-- After multiplication by `e` the series has top term `e t ^ n`. -/
def HasTopTerm (e : R) (n : ℤ) (f : LaurentSeries R) : Prop :=
  ∀ i, n ≤ i → e * f.coeff i = if i = n then e else 0

/-- The top term of `1`. -/
theorem hasTopTerm_one : HasTopTerm (1 : R) 0 1 := fun i _ => by simp [HahnSeries.coeff_one]

/-- Top terms multiply. -/
theorem HasTopTerm.mul {e e' : R} {n m : ℤ} {f g : LaurentSeries R} (hf : HasTopTerm e n f)
    (hg : HasTopTerm e' m g) : HasTopTerm (e * e') (n + m) (f * g) := by
  intro i hi
  rw [HahnSeries.coeff_mul, Finset.mul_sum]
  have hzero : ∀ a b : ℤ, a + b = i → (a, b) ≠ (n, m) →
      e * e' * (f.coeff a * g.coeff b) = 0 := by
    intro a b hab hne
    rcases lt_trichotomy a n with ha | rfl | ha
    · rw [mul_mul_mul_comm, hg b (by omega), if_neg (by omega), mul_zero]
    · rw [mul_mul_mul_comm, hg b (by omega), if_neg (fun h => hne (by rw [h])), mul_zero]
    · rw [mul_mul_mul_comm, hf a ha.le, if_neg ha.ne', zero_mul]
  have htop : e * e' * (f.coeff n * g.coeff m) = e * e' := by
    rw [mul_mul_mul_comm, hf n le_rfl, hg m le_rfl, if_pos rfl, if_pos rfl]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (n, m)]
    · exact htop
    · exact fun x hx hne => hzero x.1 x.2 (Finset.mem_antidiagonal.1 hx).2.2 hne
    · intro hnm
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, and_true] at hnm
      rcases not_and_or.1 hnm with hn | hm
      · rw [not_ne_iff.1 hn, zero_mul, mul_zero]
      · rw [not_ne_iff.1 hm, mul_zero, mul_zero]
  · refine Finset.sum_eq_zero fun x hx => hzero x.1 x.2 (Finset.mem_antidiagonal.1 hx).2.2 ?_
    intro hxy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
    exact h ((Finset.mem_antidiagonal.1 hx).2.2.symm.trans (by rw [h₁, h₂]))

variable (R) in
/-- The units that near every prime are a power of `t` plus terms of lower degree, with inverse
of the same shape. -/
def normalUnits : Subgroup (LaurentSeries R)ˣ where
  carrier := {f | ∀ p : PrimeSpectrum R, ∃ e ∉ p.asIdeal, ∃ n : ℤ,
    HasTopTerm e n (f : LaurentSeries R) ∧
      HasTopTerm e (-n) ((f⁻¹ : (LaurentSeries R)ˣ) : LaurentSeries R)}
  one_mem' p := ⟨1, fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 h), 0, hasTopTerm_one, by
    simpa using hasTopTerm_one⟩
  mul_mem' {f g} hf hg p := by
    obtain ⟨e, he, n, hn, hn'⟩ := hf p
    obtain ⟨e', he', m, hm, hm'⟩ := hg p
    refine ⟨e * e', fun h => (p.2.mem_or_mem h).elim he he', n + m, hn.mul hm, ?_⟩
    rw [mul_inv, neg_add]
    exact hn'.mul hm'
  inv_mem' {f} hf p := by
    obtain ⟨e, he, n, hn, hn'⟩ := hf p
    exact ⟨e, he, -n, hn', by simpa using hn⟩

/-- A scalar killed by elements outside every prime is zero. -/
theorem eq_zero_of_forall_exists_mul_eq_zero {c : R}
    (h : ∀ p : PrimeSpectrum R, ∃ e ∉ p.asIdeal, e * c = 0) : c = 0 := by
  by_contra hc
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {c}).annihilator fun htop =>
    hc (by simpa using Submodule.annihilator_eq_top_iff.1 htop)
  obtain ⟨e, he, hec⟩ := h ⟨m, hm.isPrime⟩
  exact he (hle ((Submodule.mem_annihilator_span_singleton c e).2 hec))

/-- The inclusion of the units of `R[[t]]` into those of `R((t))`. -/
abbrev powerSeriesUnits (R : Type*) [CommRing R] : Subgroup (LaurentSeries R)ˣ :=
  (Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* LaurentSeries R)).range

/-- A series from `R[[t]]` has no negative coefficients. -/
theorem coeff_ofPowerSeries_of_neg (f : PowerSeries R) {i : ℤ} (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ R f).coeff i = 0 := by
  rw [PowerSeries.coeff_coe, if_pos hi]

/-- A normal unit in `R[[t]]ˣ` is `1`. -/
theorem eq_one_of_mem_normalUnits {f : (LaurentSeries R)ˣ} (hf : f ∈ normalUnits R)
    (hf' : f ∈ powerSeriesUnits R) : f = 1 := by
  obtain ⟨u, rfl⟩ := hf'
  refine Units.ext (HahnSeries.ext (funext fun i => sub_eq_zero.1
    (eq_zero_of_forall_exists_mul_eq_zero fun p => ?_)))
  obtain ⟨e, he, n, hn, hn'⟩ := hf p
  refine ⟨e, he, ?_⟩
  rw [← map_inv] at hn'
  simp only [Units.coe_map, MonoidHom.coe_coe] at hn hn'
  have he0 : n = 0 := by
    by_contra h0
    refine he ?_
    rcases lt_or_gt_of_ne h0 with h | h
    · have := hn n le_rfl
      rw [coeff_ofPowerSeries_of_neg _ h, mul_zero, if_pos rfl] at this
      exact this ▸ zero_mem _
    · have := hn' (-n) le_rfl
      rw [coeff_ofPowerSeries_of_neg _ (neg_lt_zero.2 h), mul_zero, if_pos rfl] at this
      exact this ▸ zero_mem _
  subst he0
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_one, HahnSeries.coeff_one, mul_sub,
    mul_ite, mul_one, mul_zero]
  rcases lt_or_ge i 0 with hi | hi
  · rw [coeff_ofPowerSeries_of_neg _ hi, mul_zero, if_neg hi.ne, sub_zero]
  · rw [hn i hi, sub_self]

/-- Shifts along idempotents are normal. -/
theorem idempotentShift_mem_normalUnits {e : R} (he : IsIdempotentElem e) :
    idempotentShift e he ∈ normalUnits R := by
  intro p
  by_cases hp : e ∈ p.asIdeal
  · refine ⟨1 - e, fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2
      (by simpa using p.asIdeal.add_mem hp h)), 0, fun i hi => ?_, fun i hi => ?_⟩
    · change (1 - e) * (HahnSeries.single (1 : ℤ) e + HahnSeries.single 0 (1 - e)).coeff i = _
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]
      split_ifs <;> simp_all [he.one_sub.eq, he.one_sub_mul_self]
    · change (1 - e) * (HahnSeries.single (-1) e + HahnSeries.single 0 (1 - e)).coeff i = _
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]
      split_ifs <;> simp_all [he.one_sub.eq]
  · refine ⟨e, hp, 1, fun i hi => ?_, fun i hi => ?_⟩
    · change e * (HahnSeries.single (1 : ℤ) e + HahnSeries.single 0 (1 - e)).coeff i = _
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]
      split_ifs <;> simp_all [he.eq]
    · change e * (HahnSeries.single (-1) e + HahnSeries.single 0 (1 - e)).coeff i = _
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]
      split_ifs <;> simp_all [he.eq, he.mul_one_sub_self]

/-- Every degree is the degree of a normal unit. -/
theorem exists_mem_normalUnits_unitsDegree_eq
    (d : Multiplicative (LocallyConstant (PrimeSpectrum R) ℤ)) :
    ∃ f ∈ normalUnits R, unitsDegree R f = d := by
  classical
  obtain ⟨d, rfl⟩ := Multiplicative.ofAdd.surjective d
  choose e he hs using fun n : ℤ => PrimeSpectrum.isClopen_iff.1 (d.2.isClopen_fiber n)
  refine ⟨∏ n ∈ d.range_finite.toFinset, idempotentShift (e n) (he n) ^ n,
    prod_mem fun n _ => zpow_mem (idempotentShift_mem_normalUnits (he n)) n,
    Multiplicative.toAdd.injective (LocallyConstant.ext fun p => ?_)⟩
  rw [map_prod, toAdd_prod]
  change LocallyConstant.evalAddMonoidHom p (∑ n ∈ d.range_finite.toFinset, _) = d p
  rw [map_sum, Finset.sum_eq_single (d p)]
  simp only [LocallyConstant.evalAddMonoidHom_apply]
  · rw [map_zpow, toAdd_zpow, LocallyConstant.coe_smul, Pi.smul_apply, unitsDegree_apply,
      degreeAt_idempotentShift, ← hs,
      Set.indicator_of_mem (show p ∈ {q | d.toFun q = d p} from rfl)]
    simp
  · intro n _ hn
    rw [LocallyConstant.evalAddMonoidHom_apply, map_zpow, toAdd_zpow, LocallyConstant.coe_smul,
      Pi.smul_apply, unitsDegree_apply,
      degreeAt_idempotentShift, ← hs, Set.indicator_of_notMem (fun h => hn h.symm)]
    simp
  · exact fun h => (h (d.range_finite.mem_toFinset.2 ⟨p, rfl⟩)).elim

/-- The series with coefficients in an ideal. -/
def coeffIdeal (I : Ideal R) : Ideal (LaurentSeries R) where
  carrier := {f | ∀ i, f.coeff i ∈ I}
  add_mem' hf hg i := by simpa using add_mem (hf i) (hg i)
  zero_mem' i := by simp
  smul_mem' f g hg i := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact sum_mem fun x _ => I.mul_mem_left _ (hg x.2)

/-- Coefficient ideals multiply. -/
theorem mul_mem_coeffIdeal {I J : Ideal R} {f g : LaurentSeries R} (hf : f ∈ coeffIdeal I)
    (hg : g ∈ coeffIdeal J) : f * g ∈ coeffIdeal (I * J) := fun i => by
  rw [HahnSeries.coeff_mul]
  exact sum_mem fun x _ => Ideal.mul_mem_mul (hf x.1) (hg x.2)

/-- The terms of negative degree. -/
def negPart (f : LaurentSeries R) : LaurentSeries R where
  coeff i := if i < 0 then f.coeff i else 0
  isPWO_support' := f.isPWO_support.mono fun i hi => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hi
    exact hi.2

/-- The terms of nonnegative degree. -/
def nonnegPart (f : LaurentSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => f.coeff n

/-- A series is the sum of its two parts. -/
theorem negPart_add_nonnegPart (f : LaurentSeries R) :
    negPart f + HahnSeries.ofPowerSeries ℤ R (nonnegPart f) = f := by
  refine HahnSeries.ext (funext fun i => ?_)
  rw [HahnSeries.coeff_add, PowerSeries.coeff_coe]
  rcases lt_or_ge i 0 with hi | hi
  · simp [negPart, hi]
  · simp [negPart, nonnegPart, not_lt.2 hi, abs_of_nonneg hi]

/-- A power series congruent to a unit modulo a nilpotent ideal is a unit. -/
theorem isUnit_one_add_of_coeff_mem {I : Ideal R} (hI : I ≤ nilradical R) {f : PowerSeries R}
    (hf : ∀ n, PowerSeries.coeff n f ∈ I) : IsUnit (1 + f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact IsNilpotent.isUnit_one_add (hI (hf 0))

/-- A unit of degree zero is, up to `R[[t]]ˣ`, one plus negative terms with nilpotent
coefficients, to every order in the ideal of those coefficients. -/
theorem exists_approximation {f : (LaurentSeries R)ˣ} {I : Ideal R} (hI : I ≤ nilradical R)
    (hf : ∀ i < 0, (f : LaurentSeries R).coeff i ∈ I)
    (h0 : IsUnit ((f : LaurentSeries R).coeff 0)) : ∀ j : ℕ,
    ∃ (A : LaurentSeries R) (v : (PowerSeries R)ˣ), A ∈ coeffIdeal I ∧
      (∀ i, 0 ≤ i → A.coeff i = 0) ∧
      (f : LaurentSeries R) * HahnSeries.ofPowerSeries ℤ R ↑v⁻¹ - (1 + A) ∈
        coeffIdeal (I ^ (j + 1))
  | 0 => by
    have hu : IsUnit (nonnegPart (f : LaurentSeries R)) := by
      rwa [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        nonnegPart, PowerSeries.coeff_mk]
    refine ⟨0, hu.unit, zero_mem _, fun _ _ => rfl, ?_⟩
    have h : (f : LaurentSeries R) * HahnSeries.ofPowerSeries ℤ R ↑hu.unit⁻¹ - (1 + 0) =
        negPart (f : LaurentSeries R) * HahnSeries.ofPowerSeries ℤ R ↑hu.unit⁻¹ := by
      have h1 : HahnSeries.ofPowerSeries ℤ R (nonnegPart (f : LaurentSeries R)) *
          HahnSeries.ofPowerSeries ℤ R ↑hu.unit⁻¹ = 1 := by
        rw [← map_mul, hu.mul_val_inv, map_one]
      linear_combination h1 - HahnSeries.ofPowerSeries ℤ R ↑hu.unit⁻¹ *
        negPart_add_nonnegPart (f : LaurentSeries R)
    rw [h, zero_add, pow_one]
    refine Ideal.mul_mem_right _ _ fun i => ?_
    simp only [negPart]
    split_ifs with hi
    · exact hf i hi
    · exact zero_mem _
  | j + 1 => by
    obtain ⟨A, v, hA, hA', hE⟩ := exists_approximation hI hf h0 j
    set E := (f : LaurentSeries R) * HahnSeries.ofPowerSeries ℤ R ↑v⁻¹ - (1 + A) with hE'
    have hEneg : negPart E ∈ coeffIdeal (I ^ (j + 1)) := fun i => by
      simp only [negPart]
      split_ifs
      · exact hE i
      · exact zero_mem _
    have hEpos : HahnSeries.ofPowerSeries ℤ R (nonnegPart E) ∈ coeffIdeal (I ^ (j + 1)) := by
      rw [show HahnSeries.ofPowerSeries ℤ R (nonnegPart E) = E - negPart E from
        eq_sub_of_add_eq' (negPart_add_nonnegPart E)]
      exact sub_mem hE hEneg
    have hu := isUnit_one_add_of_coeff_mem ((Ideal.pow_le_self (j.succ_ne_zero)).trans hI)
      (f := nonnegPart E) fun n => by rw [nonnegPart, PowerSeries.coeff_mk]; exact hE n
    refine ⟨A + negPart E, v * hu.unit, add_mem hA fun i => Ideal.pow_le_self j.succ_ne_zero
      (hEneg i), fun i hi => by simp [negPart, hA' i hi, not_lt.2 hi], ?_⟩
    set w := HahnSeries.ofPowerSeries ℤ R ↑hu.unit⁻¹ with hw'
    have hw : w * (1 + HahnSeries.ofPowerSeries ℤ R (nonnegPart E)) = 1 := by
      rw [hw', ← map_one (HahnSeries.ofPowerSeries ℤ R), ← map_add, ← map_mul,
        hu.val_inv_mul, map_one]
    have h : (f : LaurentSeries R) * HahnSeries.ofPowerSeries ℤ R ↑(v * hu.unit)⁻¹ -
        (1 + (A + negPart E)) =
        -(w * ((A + negPart E) * HahnSeries.ofPowerSeries ℤ R (nonnegPart E))) := by
      have hf' : (f : LaurentSeries R) * HahnSeries.ofPowerSeries ℤ R ↑v⁻¹ = E + (1 + A) := by
        rw [hE', sub_add_cancel]
      rw [mul_inv, Units.val_mul, map_mul, ← mul_assoc, hf']
      linear_combination (1 + (A + negPart E)) * hw - w * negPart_add_nonnegPart E
    rw [h]
    refine neg_mem (Ideal.mul_mem_left _ _ ?_)
    rw [pow_succ' I (j + 1)]
    exact mul_mem_coeffIdeal (add_mem hA fun i => Ideal.pow_le_self j.succ_ne_zero (hEneg i))
      hEpos

/-- An inverse of one plus negative terms with nilpotent coefficients has top term `1`. -/
theorem hasTopTerm_inv {I : Ideal R} {N : ℕ} (hN : I ^ N = ⊥) {A g : LaurentSeries R}
    (hA : A ∈ coeffIdeal I) (hA' : ∀ i, 0 ≤ i → A.coeff i = 0) (hg : (1 + A) * g = 1) :
    HasTopTerm (1 : R) 0 g := by
  have key : ∀ j : ℕ, ∀ i : ℤ, 0 ≤ i → g.coeff i - (1 : LaurentSeries R).coeff i ∈ I ^ j := by
    intro j
    induction j with
    | zero => intro i _; simp
    | succ j ih =>
      intro i hi
      rw [show g.coeff i - (1 : LaurentSeries R).coeff i = -(A * g).coeff i by
        rw [← HahnSeries.coeff_sub, ← HahnSeries.coeff_neg]
        exact congrArg (fun x : LaurentSeries R => x.coeff i) (by linear_combination hg),
        HahnSeries.coeff_mul]
      refine neg_mem (sum_mem fun x hx => ?_)
      obtain ⟨hx1, -, hx3⟩ := Finset.mem_antidiagonal.1 hx
      rw [pow_succ']
      have hneg : x.1 < 0 := lt_of_not_ge fun h => hx1 (hA' x.1 h)
      refine Ideal.mul_mem_mul (hA x.1) ?_
      have := ih x.2 (by omega)
      rwa [HahnSeries.coeff_one, if_neg (by omega), sub_zero] at this
  intro i hi
  have := key N i hi
  rw [hN, Submodule.mem_bot, sub_eq_zero] at this
  rw [one_mul, this, HahnSeries.coeff_one]
  split_ifs <;> rfl

/-- Every unit is a normal unit times a unit of `R[[t]]`. -/
theorem exists_mem_normalUnits_inv_mul_mem (f : (LaurentSeries R)ˣ) :
    ∃ h ∈ normalUnits R, h⁻¹ * f ∈ powerSeriesUnits R := by
  classical
  obtain ⟨d, hd, hdeg⟩ := exists_mem_normalUnits_unitsDegree_eq (unitsDegree R f)
  set g := d⁻¹ * f with hg'
  have hg0 : ∀ p, degreeAt (g : LaurentSeries R) p = 0 := fun p => by
    rw [hg', degreeAt_mul, degreeAt_inv,
      show degreeAt (d : LaurentSeries R) p = degreeAt (f : LaurentSeries R) p from
        DFunLike.congr_fun (congrArg Multiplicative.toAdd hdeg) p, neg_add_cancel]
  have hneg : ∀ i < 0, IsNilpotent ((g : LaurentSeries R).coeff i) := fun i hi =>
    nilpotent_iff_mem_prime.2 fun J hJ =>
      coeff_mem_of_lt_degreeAt (p := ⟨J, hJ⟩) (hi.trans_eq (hg0 _).symm)
  have hunit : IsUnit ((g : LaurentSeries R).coeff 0) := by
    by_contra h
    obtain ⟨m, hm, hfm⟩ := exists_max_ideal_of_mem_nonunits h
    have := coeff_degreeAt_notMem g ⟨m, hm.isPrime⟩
    rw [hg0] at this
    exact this hfm
  set I := Ideal.span (((Finset.Ico (g : LaurentSeries R).order 0).image
    (g : LaurentSeries R).coeff : Finset R) : Set R) with hI'
  have hInil : I ≤ nilradical R := by
    rw [hI', Ideal.span_le, Finset.coe_image]
    rintro _ ⟨i, hi, rfl⟩
    exact hneg i (Finset.mem_Ico.1 hi).2
  have hmem : ∀ i < 0, (g : LaurentSeries R).coeff i ∈ I := by
    intro i hi
    by_cases h : (g : LaurentSeries R).order ≤ i
    · exact Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨h, hi⟩))
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 h)]
      exact zero_mem _
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := (⊥ : Ideal R)) hInil ⟨_, hI'.symm⟩
  rw [le_bot_iff] at hN
  obtain ⟨A, v, hA, hA', hE⟩ := exists_approximation hInil hmem hunit N
  have hAg : ((g * (Units.map (HahnSeries.ofPowerSeries ℤ R :
      PowerSeries R →* LaurentSeries R) v)⁻¹ : (LaurentSeries R)ˣ) : LaurentSeries R) = 1 + A := by
    rw [Units.val_mul, ← map_inv, Units.coe_map, MonoidHom.coe_coe, ← sub_eq_zero]
    refine HahnSeries.ext (funext fun i => ?_)
    have hEi := hE i
    rw [pow_succ, hN, Submodule.bot_mul, Submodule.mem_bot] at hEi
    simpa using hEi
  set h1 := g * (Units.map (HahnSeries.ofPowerSeries ℤ R :
    PowerSeries R →* LaurentSeries R) v)⁻¹ with h1'
  have h1mem : h1 ∈ normalUnits R := by
    intro p
    refine ⟨1, fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 h), 0, fun i hi => ?_, ?_⟩
    · rw [hAg, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_one, hA' i hi, add_zero]
      split_ifs <;> rfl
    · rw [neg_zero]
      exact hasTopTerm_inv hN hA hA' (by rw [← hAg, Units.mul_inv])
  refine ⟨d * h1, mul_mem hd h1mem, v, ?_⟩
  rw [h1', hg']
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- Two decompositions have the same normal part. -/
theorem eq_of_inv_mul_mem {f h h' : (LaurentSeries R)ˣ} (hh : h ∈ normalUnits R)
    (hh' : h' ∈ normalUnits R) (hf : h⁻¹ * f ∈ powerSeriesUnits R)
    (hf' : h'⁻¹ * f ∈ powerSeriesUnits R) : h = h' := by
  refine inv_mul_eq_one.1 (eq_one_of_mem_normalUnits (mul_mem (inv_mem hh) hh') ?_)
  have := mul_mem hf (inv_mem hf')
  rwa [mul_inv, inv_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one] at this

variable (R) in
/-- The projection of the units of `R((t))` onto the normal ones along `R[[t]]ˣ`. -/
def normalPart : (LaurentSeries R)ˣ →* (LaurentSeries R)ˣ :=
  MonoidHom.mk' (fun f => (exists_mem_normalUnits_inv_mul_mem f).choose) fun f g =>
    eq_of_inv_mul_mem (exists_mem_normalUnits_inv_mul_mem (f * g)).choose_spec.1
      (mul_mem (exists_mem_normalUnits_inv_mul_mem f).choose_spec.1
        (exists_mem_normalUnits_inv_mul_mem g).choose_spec.1)
      (exists_mem_normalUnits_inv_mul_mem (f * g)).choose_spec.2
      (by
        rw [mul_inv, mul_mul_mul_comm]
        exact mul_mem (exists_mem_normalUnits_inv_mul_mem f).choose_spec.2
          (exists_mem_normalUnits_inv_mul_mem g).choose_spec.2)

/-- The normal part is normal. -/
theorem normalPart_mem (f : (LaurentSeries R)ˣ) : normalPart R f ∈ normalUnits R :=
  (exists_mem_normalUnits_inv_mul_mem f).choose_spec.1

/-- A unit differs from its normal part by a unit of `R[[t]]`. -/
theorem inv_normalPart_mul_mem (f : (LaurentSeries R)ˣ) :
    (normalPart R f)⁻¹ * f ∈ powerSeriesUnits R :=
  (exists_mem_normalUnits_inv_mul_mem f).choose_spec.2

/-- The units with trivial normal part are those of `R[[t]]`. -/
theorem normalPart_eq_one_iff {f : (LaurentSeries R)ˣ} :
    normalPart R f = 1 ↔ f ∈ powerSeriesUnits R := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using inv_normalPart_mul_mem f
  · exact eq_of_inv_mul_mem (normalPart_mem f) (one_mem _) (inv_normalPart_mul_mem f)
      (by simpa using h)

/-- The normal part of a normal part. -/
theorem normalPart_normalPart (f : (LaurentSeries R)ˣ) :
    normalPart R (normalPart R f) = normalPart R f := by
  have := normalPart_eq_one_iff.2 (inv_normalPart_mul_mem f)
  rwa [map_mul, map_inv, inv_mul_eq_one] at this

/-- The normal part commutes with a map of series given on coefficients. -/
theorem normalPart_map {S : Type*} [CommRing S] (φ : R →+* S)
    (Φ : LaurentSeries R →* LaurentSeries S) (hΦ : ∀ x n, (Φ x).coeff n = φ (x.coeff n))
    (f : (LaurentSeries R)ˣ) :
    normalPart S (Units.map Φ f) = Units.map Φ (normalPart R f) := by
  have htop : ∀ (e : R) (n : ℤ) (x : LaurentSeries R), HasTopTerm e n x →
      HasTopTerm (φ e) n (Φ x) := fun e n x hx i hi => by
    rw [hΦ, ← map_mul, hx i hi]
    split_ifs <;> simp
  refine eq_of_inv_mul_mem (normalPart_mem _) ?_ (inv_normalPart_mul_mem _) ?_
  · intro q
    obtain ⟨e, he, n, hn, hn'⟩ := normalPart_mem f (PrimeSpectrum.comap φ q)
    refine ⟨φ e, he, n, htop e n _ hn, ?_⟩
    rw [← map_inv]
    exact htop e (-n) _ hn'
  · obtain ⟨u, hu⟩ := inv_normalPart_mul_mem f
    refine ⟨Units.map (PowerSeries.map φ : PowerSeries R →* PowerSeries S) u, ?_⟩
    rw [← map_inv, ← map_mul, ← hu]
    refine Units.ext (HahnSeries.ext (funext fun i => ?_))
    simp only [Units.coe_map, MonoidHom.coe_coe, hΦ, PowerSeries.coeff_coe]
    split_ifs <;> simp [PowerSeries.coeff_map]

end LaurentSeries
