import Canon.NumberTheory.GlobalField.Arithmetic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

open scoped NumberField

noncomputable section

namespace AbsoluteValue

variable {K : Type*} [Field K]

/-- The chosen representative of `Place.mk a` is equivalent to `a`. -/
theorem Place.out_mk_isEquiv (a : AbsoluteValue K ℝ) (ha : a.IsNontrivial) :
    (Quotient.out (s := placeSetoid K) (Place.mk a ha)).1.IsEquiv a :=
  Quotient.mk_out (s := placeSetoid K) (⟨a, ha⟩ : {v : AbsoluteValue K ℝ // v.IsNontrivial})

/-- `Place.mk a` is non-archimedean iff `a` is. -/
theorem Place.mk_isNonarchimedean_iff' (a : AbsoluteValue K ℝ) (ha : a.IsNontrivial) :
    (Place.mk a ha).IsNonarchimedean ↔ _root_.IsNonarchimedean ⇑a := by
  have key : ∀ {u w : AbsoluteValue K ℝ}, u.IsEquiv w →
      _root_.IsNonarchimedean ⇑u → _root_.IsNonarchimedean ⇑w := fun huw hu x y => by
    rcases le_sup_iff.mp (hu x y) with h | h
    · exact le_sup_of_le_left (huw.le_iff_le.mp h)
    · exact le_sup_of_le_right (huw.le_iff_le.mp h)
  have h := Place.out_mk_isEquiv a ha
  exact ⟨key h, key h.symm⟩

/-- `Place.mk a` has residual characteristic `p` iff `|n|_a < 1 ↔ p ∣ n` for all `n : ℕ`. -/
theorem Place.mk_hasResidueChar_iff (a : AbsoluteValue K ℝ) (ha : a.IsNontrivial) (p : ℕ) :
    (Place.mk a ha).HasResidueChar p ↔ ∀ n : ℕ, a n < 1 ↔ p ∣ n := by
  simp only [Place.HasResidueChar, (Place.out_mk_isEquiv a ha).lt_one_iff]

end AbsoluteValue

namespace Rat.AbsoluteValue

/-- The real absolute value of `ℚ` is nontrivial. -/
theorem real_isNontrivial : real.IsNontrivial :=
  ⟨2, two_ne_zero, by norm_num [real_eq_abs]⟩

/-- The `p`-adic absolute value of `ℚ` is nontrivial. -/
theorem padic_isNontrivial (p : ℕ) [hp : Fact p.Prime] : (padic p).IsNontrivial := by
  refine ⟨p, Nat.cast_ne_zero.2 hp.out.ne_zero, ?_⟩
  rw [padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
  have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  push_cast
  exact (inv_lt_one_of_one_lt₀ this).ne

/-- `|n|_p < 1 ↔ p ∣ n` for `n : ℕ`. -/
theorem padic_natCast_lt_one_iff (p : ℕ) [Fact p.Prime] (n : ℕ) : padic p n < 1 ↔ p ∣ n := by
  rw [padic_eq_padicNorm, ← padicNorm.nat_lt_one_iff]
  exact_mod_cast Iff.rfl

/-- The `p`-adic absolute value is non-archimedean. -/
theorem padic_isNonarchimedean (p : ℕ) [Fact p.Prime] : IsNonarchimedean ⇑(padic p) :=
  fun x y => by
    simp only [padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean

/-- The archimedean place `∞` of `ℚ`. -/
abbrev placeInfty : AbsoluteValue.Place ℚ := .mk real real_isNontrivial

/-- The `p`-adic place of `ℚ`. -/
abbrev placeP (p : ℕ) [Fact p.Prime] : AbsoluteValue.Place ℚ := .mk (padic p) (padic_isNontrivial p)

/-- The place `∞` of `ℚ` is archimedean: `|1 + 1| = 2 > 1 = max |1| |1|`. -/
theorem placeInfty_isArchimedean : placeInfty.IsArchimedean := fun h => by
  have h2 := (AbsoluteValue.Place.mk_isNonarchimedean_iff' _ _).1 h 1 1
  norm_num [real_eq_abs] at h2

/-- The `p`-adic place is non-archimedean. -/
theorem placeP_isNonarchimedean (p : ℕ) [Fact p.Prime] : (placeP p).IsNonarchimedean :=
  (AbsoluteValue.Place.mk_isNonarchimedean_iff' _ _).2 (padic_isNonarchimedean p)

/-- The `p`-adic place has residual characteristic `p`. -/
theorem placeP_hasResidueChar (p : ℕ) [Fact p.Prime] : (placeP p).HasResidueChar p :=
  (AbsoluteValue.Place.mk_hasResidueChar_iff _ _ p).2 (padic_natCast_lt_one_iff p)

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

end Rat.AbsoluteValue

open Rat.AbsoluteValue

namespace AbsoluteValue.Place

/-- An infinite place `w` of `L` lies over its restriction `w|_K` to `K`.
Catalogue: nt-not-place-lying-over-a-place. -/
theorem liesOver_comap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (w : NumberField.InfinitePlace L) :
    w.toPlace.LiesOver (w.comap (algebraMap K L)).toPlace :=
  ⟨w.1, w.isNontrivial, (w.comap (algebraMap K L)).isNontrivial, rfl, rfl⟩

/-- In the trivial extension `ℚ / ℚ`, the archimedean place does not lie over a `p`-adic place.
Catalogue: nt-not-place-lying-over-a-place. -/
theorem not_liesOver_infty_padic (p : ℕ) [Fact p.Prime] :
    ¬ placeInfty.LiesOver (K := ℚ) (placeP p) := by
  rintro ⟨a, ha, hb, hw, hv⟩
  have h1 : a.IsEquiv real := Quotient.exact (s := placeSetoid ℚ) hw
  have h2 : (a.comp (algebraMap ℚ ℚ).injective).IsEquiv (padic p) :=
    Quotient.exact (s := placeSetoid ℚ) hv
  have h3 : (a.comp (algebraMap ℚ ℚ).injective).IsEquiv a := fun x y => by
    change a (algebraMap ℚ ℚ x) ≤ a (algebraMap ℚ ℚ y) ↔ a x ≤ a y
    simp
  exact not_real_isEquiv_padic p (h1.symm.trans (h3.symm.trans h2))

end AbsoluteValue.Place

namespace AbsoluteValue

/-- The place `∞` of `ℚ` lies in `S_∞`.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
theorem placeInfty_mem_archimedeanPlaces : placeInfty ∈ archimedeanPlaces ℚ :=
  placeInfty_isArchimedean

/-- No `p`-adic place of `ℚ` lies in `S_∞`.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
theorem placeP_not_mem_archimedeanPlaces (p : ℕ) [Fact p.Prime] :
    placeP p ∉ archimedeanPlaces ℚ :=
  fun h => h (placeP_isNonarchimedean p)

/-- Degenerate case: a finite field has no archimedean place, `S_∞ = ∅`. It has no nontrivial
absolute value at all, since `x ^ (q - 1) = 1` for `x ≠ 0` forces `|x| = 1`.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
theorem archimedeanPlaces_eq_empty_of_finite (K : Type*) [Field K] [Finite K] :
    archimedeanPlaces K = ∅ := by
  have : Fintype K := Fintype.ofFinite K
  refine Set.eq_empty_of_forall_notMem fun w _ => ?_
  obtain ⟨⟨a, x, hx, hax⟩⟩ := Quotient.exists_rep w
  refine hax ?_
  have hq : Fintype.card K - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := K); omega
  have h := congrArg a (FiniteField.pow_card_sub_one_eq_one x hx)
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (a.nonneg x) hq).1 h

end AbsoluteValue

namespace IsDedekindDomain.HeightOneSpectrum

/-- For `ℚ` at the prime `p` of `𝓞_ℚ`, `q_v = p`: the residue field of `ℤ_p` is `ℤ/pℤ`.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
theorem residueFieldCard_rat (p : Nat.Primes) :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).residueFieldCard ℚ = p := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [residueFieldCard, ← Nat.card_zmod (p : ℕ)]
  exact (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv).symm.toEquiv).trans
    (Nat.card_congr PadicInt.residueField.toEquiv)

/-- Every finite place of `ℚ` has `q_v` prime.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
theorem residueFieldCard_rat_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (v.residueFieldCard ℚ).Prime := by
  obtain ⟨p, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  rw [residueFieldCard_rat]
  exact p.2

/-- If `R` is a `ℚ`-algebra, every residue field of a completion of `K` receives `ℚ`, so it is
infinite and `q_v = 0` (the decided junk value of `Nat.card`). -/
theorem residueFieldCard_eq_zero_of_algebraRat {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra ℚ R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) : v.residueFieldCard K = 0 := by
  let f : ℚ →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue _).comp
      ((algebraMap R (v.adicCompletionIntegers K)).comp (algebraMap ℚ R))
  have : Infinite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Infinite.of_injective f f.injective
  exact Nat.card_eq_zero_of_infinite

/-- Degenerate case: for `R = ℚ[X]` and `v = (X)` the residue field of `K_v = ℚ((X))` is `ℚ`,
which is infinite, so `q_v = 0`, the decided junk value.
Catalogue: nt-not-archimedean-places-s-and-residue-field-order-qv-for-a-number. -/
theorem residueFieldCard_idealX_rat :
    (Polynomial.idealX ℚ).residueFieldCard (RatFunc ℚ) = 0 :=
  residueFieldCard_eq_zero_of_algebraRat _ _

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

universe u

/-- Every number field is unramified over itself.
Catalogue: nt-def-hilbert-class-field. -/
theorem isUnramifiedEverywhere_self_globalField (K : Type*) [Field K] [NumberField K] :
    IsUnramifiedEverywhere K K := by
  refine ⟨fun P hP _ => ?_, fun v hv => ⟨hv, fun w hw => ?_⟩⟩
  · let : Algebra (𝓞 K) (𝓞 K) := Algebra.id _
    exact Ideal.ramificationIdx_eq_one P (𝓞 K)
  · have : w = v := by rw [← hw, Algebra.algebraMap_self, InfinitePlace.comap_id]
    exact this ▸ hv

/-- `K` is its own Hilbert class field iff every unramified abelian extension of `K` is trivial.
Catalogue: nt-def-hilbert-class-field. -/
theorem isHilbertClassField_self_iff (K : Type u) [Field K] [NumberField K] :
    IsHilbertClassField K K ↔ ∀ (M : Type u) [Field M] [NumberField M] [Algebra K M],
      IsUnramifiedEverywhere K M → IsAbelianGalois K M → Module.finrank K M = 1 := by
  constructor
  · rintro ⟨-, -, h⟩ M _ _ _ hM hab
    obtain ⟨f⟩ := h M hM hab
    have := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
    rw [Module.finrank_self] at this
    exact le_antisymm this Module.finrank_pos
  · intro h
    refine ⟨isUnramifiedEverywhere_self_globalField K, inferInstance, fun M _ _ _ hM hab => ?_⟩
    have hb := (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := K) (E := M)).1 (h M hM hab)
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K M) hb).symm.toAlgHom⟩

/-- `ℚ` is its own Hilbert class field: by Minkowski, every proper extension of `ℚ` ramifies.
Catalogue: nt-def-hilbert-class-field. -/
theorem isHilbertClassField_rat : IsHilbertClassField ℚ ℚ := by
  refine (isHilbertClassField_self_iff ℚ).2 fun M _ _ alg hM _ => ?_
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  by_contra H
  obtain ⟨P, hPmax, hP⟩ := NumberField.exists_not_isUnramifiedAt_int (K := M) (𝒪 := 𝓞 M) H
  have hne : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPmax (RingOfIntegers.not_isField M)
  have he := hM.1 P hPmax.isPrime hne
  have hs : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := Rat.int_algebraMap_surjective (𝓞 ℚ)
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    .of_surjective (Algebra.ofId ℤ (𝓞 ℚ)) hs
  have hq : (P.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ _
  have he' : P.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (S := 𝓞 ℚ) (q := P.under (𝓞 ℚ)) (r := P), hq, he]
  exact hP (Ideal.ramificationIdx_eq_one_iff.1 he')

end NumberField

namespace profiniteIntegersPrimeTo

/-- If `2 y = 0` in `ℤ/2kℤ` then `y ↦ 0` in `ℤ/kℤ`. -/
theorem castHom_eq_zero_of_two_mul {M : ℕ} (k : ℕ+) (hk : (k : ℕ) ∣ M) (hM : M = 2 * k)
    (y : ZMod M) (hy : 2 * y = 0) : ZMod.castHom hk (ZMod k) y = 0 := by
  subst hM
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff]
  have h1 : ((2 * y.val : ℕ) : ZMod (2 * (k : ℕ))) = 0 := by
    push_cast [ZMod.natCast_zmod_val]
    exact hy
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact Nat.dvd_of_mul_dvd_mul_left two_pos h1

/-- For `p` odd, `Ẑ^p` has no `2`-torsion: `2 x = 0 → x = 0` (false in `∏ ℤ/nℤ`, where the
family `1 ∈ ℤ/2ℤ`, `0` elsewhere, is killed by `2`).
Catalogue: nt-not-profinite-completion-of-the-integers. -/
theorem eq_zero_of_two_mul_eq_zero {p : ℕ} (hp : Nat.Coprime 2 p)
    (x : profiniteIntegersPrimeTo p) (hx : 2 * x = 0) : x = 0 := by
  obtain ⟨f, hf⟩ := x
  refine Subtype.ext (funext fun n => ?_)
  let m : {n : ℕ+ // Nat.Coprime n p} :=
    ⟨2 * n.1, by simpa using Nat.coprime_mul_iff_left.2 ⟨hp, n.2⟩⟩
  have hdvd : ((n : ℕ+) : ℕ) ∣ ((m : ℕ+) : ℕ) := ⟨2, by simp [m, mul_comm]⟩
  have h2 : (2 : ZMod ((m : ℕ+) : ℕ)) * f m = 0 := congrFun (congrArg Subtype.val hx) m
  change f n = 0
  rw [← hf n m hdvd]
  exact castHom_eq_zero_of_two_mul n hdvd (by simp [m]) _ h2

/-- `p` is a unit of `Ẑ^p`: it is invertible modulo every `n` prime to `p`.
Catalogue: nt-not-profinite-completion-of-the-integers. -/
theorem isUnit_natCast (p : ℕ) : IsUnit (p : profiniteIntegersPrimeTo p) := by
  let u : ∀ n : {n : ℕ+ // Nat.Coprime n p}, (ZMod n)ˣ := fun n =>
    ZMod.unitOfCoprime p (Nat.Coprime.symm n.2)
  let g : ∀ n : {n : ℕ+ // Nat.Coprime n p}, ZMod n := fun n => ((u n)⁻¹ : (ZMod n)ˣ)
  have hg : g ∈ profiniteIntegersPrimeTo p := by
    intro d n h
    refine Units.eq_inv_of_mul_eq_one_left ?_
    have hn : (p : ZMod n) * (((u n)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := (u n).mul_inv
    change (p : ZMod d) * ZMod.castHom h (ZMod d) (g n) = 1
    rw [← map_natCast (ZMod.castHom h (ZMod d)) p, ← map_mul]
    change ZMod.castHom h (ZMod d) ((p : ZMod n) * (((u n)⁻¹ : (ZMod n)ˣ) : ZMod n)) = 1
    rw [hn, map_one]
  refine IsUnit.of_mul_eq_one ⟨g, hg⟩ (Subtype.ext (funext fun n => ?_))
  exact (u n).mul_inv

/-- `3` is not a unit of `Ẑ^2`: its image in `ℤ/3ℤ` is `0`.
Catalogue: nt-not-profinite-completion-of-the-integers. -/
theorem not_isUnit_three : ¬ IsUnit (3 : profiniteIntegersPrimeTo 2) := fun h => by
  have := h.map ((Pi.evalRingHom (fun n : {n : ℕ+ // Nat.Coprime n 2} => ZMod n)
    ⟨3, by decide⟩).comp (profiniteIntegersPrimeTo 2).subtype)
  rw [map_ofNat] at this
  change IsUnit (3 : ZMod 3) at this
  exact not_isUnit_zero (M₀ := ZMod 3) this

end profiniteIntegersPrimeTo

namespace AbsoluteValue.Place

open scoped Classical in
/-- `{∞, 2}` has the closure property (it contains an archimedean place).
Catalogue: nt-def-closure-property-of-a-finite-set-of-valuations. -/
theorem hasClosureProperty_infty_two :
    HasClosureProperty ({placeInfty, placeP 2} : Finset (Place ℚ)) :=
  Or.inl ⟨placeInfty, by simp, placeInfty_isArchimedean⟩

/-- `{p}` has the closure property (residual characteristic `p`).
Catalogue: nt-def-closure-property-of-a-finite-set-of-valuations. -/
theorem hasClosureProperty_singleton_padic (p : ℕ) [Fact p.Prime] :
    HasClosureProperty ({placeP p} : Finset (Place ℚ)) :=
  Or.inr ⟨p, fun v hv => by
    rw [Finset.mem_singleton.1 hv]
    exact ⟨placeP_isNonarchimedean p, placeP_hasResidueChar p⟩⟩

open scoped Classical in
/-- `{2, 3}` does not have the closure property: no archimedean place, and the residual
characteristics differ.
Catalogue: nt-def-closure-property-of-a-finite-set-of-valuations. -/
theorem not_hasClosureProperty_two_three :
    ¬ HasClosureProperty ({placeP 2, placeP 3} : Finset (Place ℚ)) := by
  rintro (⟨v, hv, hva⟩ | ⟨p, hp⟩)
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hva (placeP_isNonarchimedean 2)
    · rw [Finset.mem_singleton.1 hv] at hva
      exact hva (placeP_isNonarchimedean 3)
  · have h2 := (mk_hasResidueChar_iff _ _ p).1 (hp (placeP 2) (by simp)).2
    have h3 := (mk_hasResidueChar_iff _ _ p).1 (hp (placeP 3) (by simp)).2
    have d2 : p ∣ 2 := (h2 2).1 ((padic_natCast_lt_one_iff 2 2).2 dvd_rfl)
    have d3 : p ∣ 3 := (h3 3).1 ((padic_natCast_lt_one_iff 3 3).2 dvd_rfl)
    have d1 : p ∣ 1 := (Nat.dvd_add_right d2).1 d3
    have h1 := (h2 1).2 d1
    simp at h1

/-- The empty set of places has the closure property (vacuously).
Catalogue: nt-def-closure-property-of-a-finite-set-of-valuations. -/
theorem hasClosureProperty_empty {K : Type*} [Field K] :
    HasClosureProperty (∅ : Finset (Place K)) :=
  Or.inr ⟨0, by simp⟩

end AbsoluteValue.Place
