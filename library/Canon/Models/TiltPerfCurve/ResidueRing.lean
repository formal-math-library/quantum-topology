/-
The perfect valuation ring of a point of an adic spectrum in characteristic `p`.
-/
import Canon.Models.TiltPerf
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The perfect valuation ring of a point

A valuation `x` of a ring `B` of characteristic `p`, bounded by `1`, comes from a map of `B` to a
perfect valuation ring: the elements of value at most `1` in the perfect closure of the residue
field of `x`.
-/

namespace Canon.Models.TiltPerfCurve

variable {B : Type*} [CommRing B] (p : ℕ) [Fact p.Prime] [CharP B p] (x : ValuativeRel B)

/-- The residue field of a valuation of `B`, the fractions of the quotient by its support. -/
abbrev PointField : Type _ := (@ValuativeRel.supp B _ x).ResidueField

/-- The valuation of the residue field. -/
noncomputable def pointValuation :
    Valuation (PointField x) (@ValuativeRel.ValueGroupWithZero B _ x) :=
  letI := x
  ((ValuativeRel.valuation B).onQuot
    ValuativeRel.supp_eq_valuation_supp.le).extendToLocalization
      (S := nonZeroDivisors (B ⧸ ValuativeRel.supp B)) (fun s hs h => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        refine nonZeroDivisors.ne_zero hs (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
        rw [ValuativeRel.supp_eq_valuation_supp]
        exact h) _

/-- The valuation of the residue field extends that of `B`. -/
theorem pointValuation_algebraMap (b : B) :
    pointValuation x (algebraMap B _ b) = @ValuativeRel.valuation B _ x b :=
  letI := x
  Valuation.extendToLocalization_apply_map_apply _ _ _ (Ideal.Quotient.mk _ b)

/-- The residue field has characteristic `p`. -/
instance : CharP (PointField x) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap B _), CharP.cast_eq_zero, map_zero])

/-- The perfect closure of the residue field. -/
abbrev PerfectField : Type _ := PerfectClosure (PointField x) p

/-- The valuation of the perfect closure of the residue field. -/
@[instance_reducible]
noncomputable def perfectRel : ValuativeRel (PerfectField p x) :=
  TiltPerf.extend p (ValuativeRel.ofValuation (pointValuation x))

/-- The valuation ring of the perfect closure of the residue field. -/
noncomputable abbrev pointRing : ValuationSubring (PerfectField p x) :=
  (@ValuativeRel.valuation _ _ (perfectRel p x)).valuationSubring

/-- An element lies in the valuation ring when its value is at most `1`. -/
theorem mem_pointRing_iff {a : PerfectField p x} :
    a ∈ pointRing p x ↔ (perfectRel p x).vle a 1 := by
  let := perfectRel p x
  rw [Valuation.mem_valuationSubring_iff, ← map_one (ValuativeRel.valuation (PerfectField p x))]
  exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation (PerfectField p x)) a 1).symm

/-- The values of elements of `B` in the perfect closure. -/
theorem perfectRel_vle_iff (a b : B) :
    (perfectRel p x).vle (PerfectClosure.of _ p (algebraMap B _ a))
      (PerfectClosure.of _ p (algebraMap B _ b)) ↔ x.vle a b := by
  refine (TiltPerf.extend_vle_of p _ _ _).trans ?_
  change pointValuation x _ ≤ pointValuation x _ ↔ _
  rw [pointValuation_algebraMap, pointValuation_algebraMap]
  let := x
  exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation B) a b).symm

instance : CharP (pointRing p x) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (Subtype.ext (CharP.cast_eq_zero (PerfectField p x) p))

instance : PerfectRing (pointRing p x) p := by
  refine .ofSurjective _ p fun a => ?_
  obtain ⟨b, hb⟩ := surjective_frobenius (PerfectField p x) p a.1
  refine ⟨⟨b, (mem_pointRing_iff p x).2 ?_⟩, Subtype.ext hb⟩
  have h := (mem_pointRing_iff p x).1 a.2
  rw [← hb, frobenius_def, ← one_pow p] at h
  exact (TiltPerf.vle_pow_iff _ (Fact.out : p.Prime).ne_zero).1 h

/-- Divisibility in the valuation ring. -/
theorem pointRing_dvd_iff {a b : pointRing p x} : b ∣ a ↔ (perfectRel p x).vle a b := by
  let := perfectRel p x
  rw [(Valuation.valuationSubring.integers (ValuativeRel.valuation (PerfectField p x))).dvd_iff_le]
  exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation (PerfectField p x)) a.1
    b.1).symm

/-- The support of `x` is the kernel of the map to the perfect closure of the residue field. -/
theorem of_algebraMap_eq_zero_iff {b : B} :
    PerfectClosure.of _ p (algebraMap B (PointField x) b) = 0 ↔ x.vle b 0 := by
  rw [map_eq_zero_iff _ (TiltPerf.of_injective p), Ideal.algebraMap_residueField_eq_zero]
  exact Iff.rfl

/-- A power of an element of the perfect closure of the residue field is a fraction of elements of
`B`. -/
theorem exists_pow_mul_eq (c : PerfectField p x) : ∃ (n : ℕ) (a b : B), ¬x.vle b 0 ∧
    c ^ p ^ n * PerfectClosure.of _ p (algebraMap B _ b) =
      PerfectClosure.of _ p (algebraMap B _ a) := by
  obtain ⟨n, hn⟩ := TiltPerf.exists_level p c
  obtain ⟨c', hc'⟩ := hn n le_rfl
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := B ⧸ @ValuativeRel.supp B _ x) c'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hb' : ¬x.vle b 0 := fun h =>
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  rw [Ideal.algebraMap_quotient_residueField_mk, Ideal.algebraMap_quotient_residueField_mk,
    div_eq_iff fun h => hb' ((@ValuativeRel.supp B _ x).algebraMap_residueField_eq_zero.1 h)] at hab
  exact ⟨n, a, b, hb', by rw [hc', ← map_mul, ← hab]⟩

variable {x} (hx : ∀ b, x.vle b 1)

/-- The map of `B` to the valuation ring of a point of value at most `1`. -/
noncomputable def toPointRing : B →+* pointRing p x :=
  ((PerfectClosure.of (PointField x) p).comp (algebraMap B _)).codRestrict (pointRing p x) fun b =>
    (mem_pointRing_iff p x).2 (by
      rw [← map_one (PerfectClosure.of _ p), ← map_one (algebraMap B _)]
      exact (perfectRel_vle_iff p x b 1).2 (hx b))

/-- The values of elements of `B` are compared by divisibility in the valuation ring. -/
theorem toPointRing_dvd_iff {a b : B} : toPointRing p hx b ∣ toPointRing p hx a ↔ x.vle a b :=
  (pointRing_dvd_iff p x).trans (perfectRel_vle_iff p x a b)

/-- An element of `B` vanishes in the valuation ring when its value is zero. -/
theorem toPointRing_eq_zero_iff {b : B} : toPointRing p hx b = 0 ↔ x.vle b 0 := by
  rw [← toPointRing_dvd_iff p hx, map_zero, zero_dvd_iff]

/-- A nonzero element of the valuation ring divides an element of `B` of nonzero value. -/
theorem exists_dvd_toPointRing {c : pointRing p x} (hc : c ≠ 0) :
    ∃ a : B, ¬x.vle a 0 ∧ c ∣ toPointRing p hx a := by
  obtain ⟨n, a, b, hb, h⟩ := exists_pow_mul_eq p x c.1
  refine ⟨a, fun ha => ?_, ?_⟩
  · rw [(of_algebraMap_eq_zero_iff p x).2 ha, mul_eq_zero, of_algebraMap_eq_zero_iff] at h
    exact hc (Subtype.ext (eq_zero_of_pow_eq_zero (h.resolve_right hb)))
  · have e : toPointRing p hx a = c ^ p ^ n * toPointRing p hx b := Subtype.ext h.symm
    rw [e]
    exact (dvd_pow_self c (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mul_right _

end Canon.Models.TiltPerfCurve
