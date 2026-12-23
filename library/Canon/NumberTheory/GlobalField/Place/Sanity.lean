import Canon.NumberTheory.GlobalField.Place
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Baire.CompleteMetrizable

open scoped Polynomial RestrictedProduct NNReal

/-- `ℚ` is a global field.
Catalogue: nt-def-global-field. -/
theorem globalField_rat : GlobalField ℚ := Or.inl inferInstance

/-- `𝔽_p(t)` is a global field.
Catalogue: nt-def-global-field. -/
theorem globalField_ratFunc_zmod (p : ℕ) [Fact p.Prime] : GlobalField (RatFunc (ZMod p)) :=
  Or.inr ⟨p, inferInstance, Algebra.id _, Module.Finite.self _⟩

/-- `ℝ` is not a global field: it is uncountable, so not finite over `ℚ`, and has
characteristic `0`, so receives no map from `𝔽_p(t)`.
Catalogue: nt-def-global-field. -/
theorem not_globalField_real : ¬ GlobalField ℝ := by
  rintro (h | ⟨p, hp, _, -⟩)
  · have : Countable ℝ := Finsupp.Countable.of_moduleFinite (R := ℚ)
    exact Cardinal.not_countable_real Set.countable_univ
  · have h := map_natCast (algebraMap (RatFunc (ZMod p)) ℝ) p
    rw [CharP.cast_eq_zero (RatFunc (ZMod p)) p, map_zero] at h
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp h.symm)

/-- `ℂ` is not a global field.
Catalogue: nt-def-global-field. -/
theorem not_globalField_complex : ¬ GlobalField ℂ := by
  rintro (h | ⟨p, hp, _, -⟩)
  · have : Countable ℂ := Finsupp.Countable.of_moduleFinite (R := ℚ)
    exact not_countable_complex Set.countable_univ
  · have h := map_natCast (algebraMap (RatFunc (ZMod p)) ℂ) p
    rw [CharP.cast_eq_zero (RatFunc (ZMod p)) p, map_zero] at h
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp h.symm)

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra in
/-- `𝔽_q(t)` is a global field for every finite field `𝔽_q` (`q = p^r`, not only `q = p`): with
`p` the characteristic, `𝔽_q(t)` is finite over `𝔽_p(t)` of degree `[𝔽_q : 𝔽_p]`.
Catalogue: nt-def-global-field. -/
theorem globalField_ratFunc_of_finite (Fq : Type*) [Field Fq] [Finite Fq] :
    GlobalField (RatFunc Fq) := by
  obtain ⟨p, hp⟩ := CharP.exists Fq
  have hp' : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  let := ZMod.algebra Fq p
  have : Module.Finite (ZMod p) Fq := Module.Finite.of_finite
  refine Or.inr ⟨p, hp', inferInstance, ?_⟩
  refine Module.rank_lt_aleph0_iff.mp ?_
  rw [RatFunc.rank_ratFunc_ratFunc]
  exact Module.rank_lt_aleph0_iff.mpr this

/-- `𝔽_4(t)` is a global field (`𝔽_4 = GaloisField 2 2`, a finite field that is not prime).
Catalogue: nt-def-global-field. -/
theorem globalField_ratFunc_galoisField : GlobalField (RatFunc (GaloisField 2 2)) :=
  globalField_ratFunc_of_finite _

/-- A global field is countable: it is finite over `ℚ` or over `𝔽_p(t)`, both countable.
Catalogue: nt-def-global-field. -/
theorem GlobalField.countable {K : Type*} [Field K] (h : GlobalField K) : Countable K := by
  rcases h with h | ⟨q, hq, _, hK⟩
  · exact Finsupp.Countable.of_moduleFinite (R := ℚ)
  · have : Countable (ZMod q)[X] :=
      (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
    have : Countable (RatFunc (ZMod q)) := Function.Surjective.countable
      (f := fun ab : (ZMod q)[X] × (ZMod q)[X] =>
        algebraMap _ (RatFunc (ZMod q)) ab.1 / algebraMap _ _ ab.2) fun z => by
        obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (ZMod q)[X] z
        exact ⟨(a, b), h⟩
    exact Finsupp.Countable.of_moduleFinite (R := RatFunc (ZMod q))

/-- A finite field is not a global field (transcendence degree `0`): it is not a number field,
having characteristic `p`, and `𝔽_p(t)`, being infinite, does not embed in it.
Catalogue: nt-def-global-field. -/
theorem not_globalField_of_finite (F : Type*) [Field F] [Finite F] : ¬ GlobalField F := by
  rintro (h | ⟨p, hp, _, _⟩)
  · exact not_finite F
  · have : Infinite (RatFunc (ZMod p)) :=
      Infinite.of_injective _ (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)))
    have : Finite (RatFunc (ZMod p)) :=
      Finite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
    exact not_finite (RatFunc (ZMod p))

/-- `ℚ_p` is not a global field: a global field is countable, while `ℚ_p` is a complete
nontrivially normed field, so by Baire's theorem it is not the countable union of its points.
Catalogue: nt-def-global-field. -/
theorem not_globalField_padic (p : ℕ) [Fact p.Prime] : ¬ GlobalField ℚ_[p] := by
  intro h
  have := h.countable
  have hd := dense_iInter_of_isOpen (f := fun x : ℚ_[p] => ({x}ᶜ : Set ℚ_[p]))
    (fun _ => isOpen_compl_singleton) (fun x => dense_compl_singleton x)
  obtain ⟨y, hy⟩ := hd.nonempty
  exact Set.mem_iInter.mp hy y rfl

/-- `𝔽_p((T))` is not a global field: a global field is countable, while `s ↦ ∑_{n ∈ s} T^n`
embeds `Set ℕ` into `𝔽_p((T))`.
Catalogue: nt-def-global-field. -/
theorem not_globalField_laurentSeries (p : ℕ) [Fact p.Prime] :
    ¬ GlobalField (LaurentSeries (ZMod p)) := by
  classical
  intro h
  have := h.countable
  let f : Set ℕ → LaurentSeries (ZMod p) := fun s =>
    HahnSeries.ofPowerSeries ℤ _ (PowerSeries.mk fun n => if n ∈ s then 1 else 0)
  have hf : Function.Injective f := fun s t hst => by
    have h' := PowerSeries.ext_iff.mp (HahnSeries.ofPowerSeries_injective hst)
    ext n
    have := h' n
    simp only [PowerSeries.coeff_mk] at this
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;>
      simp_all only [PowerSeries.coeff_mk, ↓reduceIte, one_ne_zero, zero_ne_one]
  have : Countable (Set ℕ) := hf.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

namespace AbsoluteValue

variable {K : Type*} [Field K]

/-- Being non-archimedean is a property of the class: `Place.mk v` is non-archimedean iff `v` is.
Catalogue: nt-def-place-of-a-global-field. -/
theorem Place.mk_isNonarchimedean_iff (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    (Place.mk v hv).IsNonarchimedean ↔ _root_.IsNonarchimedean ⇑v := by
  have key : ∀ {u w : AbsoluteValue K ℝ}, u.IsEquiv w →
      _root_.IsNonarchimedean ⇑u → _root_.IsNonarchimedean ⇑w := fun huw hu a b => by
    rcases le_sup_iff.mp (hu a b) with h | h
    · exact le_sup_of_le_left (huw.le_iff_le.mp h)
    · exact le_sup_of_le_right (huw.le_iff_le.mp h)
  have h : (Quotient.out (s := placeSetoid K) (Place.mk v hv)).1.IsEquiv v :=
    Quotient.mk_out (s := placeSetoid K) (⟨v, hv⟩ : {v : AbsoluteValue K ℝ // v.IsNontrivial})
  exact ⟨key h, key h.symm⟩

/-- Changing the base `b > 1` of `x ↦ b^{-v(x)}` does not change the place: the absolute values
differ but are equivalent.
Catalogue: nt-def-place-of-a-global-field. -/
theorem Place.mk_adicAbv_eq {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R) {b c : ℝ≥0} (hb : 1 < b)
    (hc : 1 < c) (hb' : (v.adicAbv (K := K) hb).IsNontrivial)
    (hc' : (v.adicAbv (K := K) hc).IsNontrivial) :
    Place.mk _ hb' = Place.mk _ hc' := by
  refine Quotient.sound (s := placeSetoid K)
    (show (v.adicAbv (K := K) hb).IsEquiv (v.adicAbv hc) from fun x y => ?_)
  change ((v.adicAbvDef hb x : ℝ≥0) : ℝ) ≤ (v.adicAbvDef hb y : ℝ) ↔
    ((v.adicAbvDef hc x : ℝ≥0) : ℝ) ≤ (v.adicAbvDef hc y : ℝ)
  simp only [NNReal.coe_le_coe, IsDedekindDomain.HeightOneSpectrum.adicAbvDef]
  rw [(WithZeroMulInt.toNNReal_strictMono hb).le_iff_le,
    (WithZeroMulInt.toNNReal_strictMono hc).le_iff_le]

/-- A finite field has no places: every absolute value on it is trivial.
Catalogue: nt-def-place-of-a-global-field. -/
theorem Place.isEmpty_of_finite [Finite K] : IsEmpty (Place K) := by
  classical
  have := Fintype.ofFinite K
  refine ⟨fun w => ?_⟩
  obtain ⟨v, x, hx0, hx1⟩ := Quotient.out (s := placeSetoid K) w
  have hn : Fintype.card K - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  have h := congrArg v (FiniteField.pow_card_sub_one_eq_one x hx0)
  rw [map_pow, map_one] at h
  exact hx1 ((pow_eq_one_iff_of_nonneg (v.nonneg x) hn).mp h)

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K]

/-- At a real embedding the normalised absolute value is `|ι x|`.
Catalogue: nt-con-archimedean-place-from-a-complex-embedding. -/
theorem ComplexEmbedding.normalizedAbs_of_isReal {ι : K →+* ℂ}
    (h : NumberField.ComplexEmbedding.IsReal ι) (x : K) : normalizedAbs ι x = ‖ι x‖ := by
  rw [normalizedAbs, (InfinitePlace.isReal_mk_iff.mpr h).mult_eq_one, pow_one]

/-- At a non-real embedding the normalised absolute value is `|ι x|²`.
Catalogue: nt-con-archimedean-place-from-a-complex-embedding. -/
theorem ComplexEmbedding.normalizedAbs_of_not_isReal {ι : K →+* ℂ}
    (h : ¬ NumberField.ComplexEmbedding.IsReal ι) (x : K) : normalizedAbs ι x = ‖ι x‖ ^ 2 := by
  rw [normalizedAbs, (InfinitePlace.isComplex_mk_iff.mpr h).mult_eq_two]

/-- The place of a complex embedding is archimedean: `|1 + 1| = 2 > max |1| |1|`.
Catalogue: nt-con-archimedean-place-from-a-complex-embedding. -/
theorem InfinitePlace.toPlace_isArchimedean (w : InfinitePlace K) : w.toPlace.IsArchimedean := by
  intro h
  rw [InfinitePlace.toPlace, AbsoluteValue.Place.mk_isNonarchimedean_iff] at h
  obtain ⟨φ, hφ⟩ := w.2
  have h2 := h 1 1
  rw [← hφ, NumberField.place_apply, NumberField.place_apply, map_add, map_one, one_add_one_eq_two,
    Complex.norm_two, norm_one, max_self] at h2
  norm_num at h2

/-- Distinct infinite places give distinct places: if `|·|_w ~ |·|_{w'}` then `|·|_{w'} = |·|_w^c`,
and evaluating at `2` (where both are `2`) forces `c = 1`.
Catalogue: nt-con-archimedean-place-from-a-complex-embedding. -/
theorem InfinitePlace.toPlace_injective : Function.Injective (InfinitePlace.toPlace (K := K)) := by
  intro w w' h
  have hequiv : w.1.IsEquiv w'.1 := Quotient.exact (s := AbsoluteValue.placeSetoid K) h
  obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hequiv
  have h2 : ∀ u : InfinitePlace K, u.1 2 = 2 := fun u => by
    obtain ⟨φ, hφ⟩ := u.2
    rw [← hφ, NumberField.place_apply, map_ofNat, Complex.norm_two]
  have hc1 : c = 1 := by
    have h2c := congrFun hc 2
    simp only [h2] at h2c
    have h' : (2 : ℝ) ^ c = (2 : ℝ) ^ (1 : ℝ) := by rw [h2c, Real.rpow_one]
    exact (Real.rpow_right_inj two_pos (by norm_num)).mp h'
  subst hc1
  exact InfinitePlace.ext w w' fun x => by
    have hx := congrFun hc x
    simp only [Real.rpow_one] at hx
    exact hx

end NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- `|π|_v = q⁻¹` for a generator `π` of the prime `v`, `q = |R/v|`.
Catalogue: nt-con-normalized-absolute-value-at-a-finite-place. -/
theorem normalizedAbv_generator (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] {π : R}
    (hπ : π ≠ 0) (hv : v.asIdeal = Ideal.span {π}) :
    v.normalizedAbv K (algebraMap R K π) = (Nat.card (R ⧸ v.asIdeal) : ℝ)⁻¹ := by
  rw [normalizedAbv, adicAbv_of_algebraMap]
  change ((v.intAdicAbvDef _ π : ℝ≥0) : ℝ) = _
  rw [intAdicAbvDef, intValuation_singleton v hπ hv,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.toAdd_unzero_eq_log,
    WithZero.log_exp]
  simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, NNReal.coe_inv, NNReal.coe_natCast]

/-- For a number-field-like `R` (free of finite rank over `ℤ`) the normalised absolute value is
Mathlib's `|·|_v = N(v)^{-v(·)}`.
Catalogue: nt-con-normalized-absolute-value-at-a-finite-place. -/
theorem normalizedAbv_eq_adicAbv [Module.Finite ℤ R] [Module.Free ℤ R] (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] :
    v.normalizedAbv K = NumberField.HeightOneSpectrum.adicAbv K v := by
  unfold normalizedAbv NumberField.HeightOneSpectrum.adicAbv
  congr 1

/-- The place of a prime is non-archimedean.
Catalogue: nt-con-normalized-absolute-value-at-a-finite-place. -/
theorem place_isNonarchimedean (v : HeightOneSpectrum R) : (v.place K).IsNonarchimedean :=
  (AbsoluteValue.Place.mk_isNonarchimedean_iff _ _).mpr (v.isNonarchimedean_adicAbv _)

/-- Distinct primes give distinct places.
Catalogue: nt-con-normalized-absolute-value-at-a-finite-place. -/
theorem place_injective : Function.Injective (place (R := R) K) := by
  intro v w h
  by_contra hvw
  have hle : ¬ v.asIdeal ≤ w.asIdeal := fun hle =>
    hvw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle))
  obtain ⟨r, hrv, hrw⟩ := Set.not_subset.mp hle
  have hequiv : (v.adicAbv (K := K) (b := 2) one_lt_two).IsEquiv (w.adicAbv one_lt_two) :=
    Quotient.exact (s := AbsoluteValue.placeSetoid K) h
  have h1 := (v.adicAbv_coe_lt_one_iff (K := K) one_lt_two r).mpr hrv
  rw [hequiv.lt_one_iff, w.adicAbv_coe_lt_one_iff] at h1
  exact hrw h1

end IsDedekindDomain.HeightOneSpectrum

namespace RestrictedProduct

variable {V : Type*} (R : V → Type*) {S : V → Type*} [∀ v, SetLike (S v) (R v)] (O : ∀ v, S v)

/-- Away from every place the restricted product is a point (the zero ring).
Catalogue: nt-not-adeles-away-from-supported-at-a-finite-set-of-places. -/
theorem subsingleton_awayFrom_univ : Subsingleton (awayFrom R O Set.univ) :=
  ⟨fun _ _ => Subtype.ext (funext fun v => absurd (Set.mem_univ v.1) v.2)⟩

/-- The product over no places is a point.
Catalogue: nt-not-adeles-away-from-supported-at-a-finite-set-of-places. -/
theorem subsingleton_atPlaces_empty : Subsingleton (atPlaces R (∅ : Set V)) :=
  ⟨fun _ _ => funext fun v => absurd v.2 (Set.notMem_empty v.1)⟩

/-- The restriction is imposed: with `V = ℕ`, `R_v = ℚ`, `O_v = ℤ`, no element of `A^∅` is the
constant `1/2`, which lies outside `O_v` at every place.
Catalogue: nt-not-adeles-away-from-supported-at-a-finite-set-of-places. -/
theorem not_exists_awayFrom_empty_eq_half :
    ¬ ∃ x : awayFrom (fun _ : ℕ => ℚ) (fun _ => (⊥ : Subring ℚ)) ∅, ∀ v, x v = 1 / 2 := by
  rintro ⟨x, hx⟩
  have : Infinite (↥(∅ : Set ℕ)ᶜ) := by
    rw [Set.compl_empty]; exact Set.infinite_univ_iff.mpr inferInstance |>.to_subtype
  obtain ⟨v, hv⟩ := x.2.exists
  have hv' : (1 / 2 : ℚ) ∈ (⊥ : Subring ℚ) := by rw [← hx v]; exact hv
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp hv'
  have : (n : ℚ) * 2 = 1 := by rw [hn]; norm_num
  have : (n * 2 : ℤ) = 1 := by exact_mod_cast this
  omega

/-- The product over a single place `v₀` is `R v₀`.
Catalogue: nt-not-adeles-away-from-supported-at-a-finite-set-of-places. -/
theorem atPlaces_singleton (v₀ : V) : Nonempty (atPlaces R {v₀} ≃ R v₀) :=
  ⟨Equiv.piUnique _⟩

/-- The diagonal is defined on non-integral elements: with one place, `R = ℚ`, `O = ℤ`, the
diagonal image of `1/2` is `1/2`.
Catalogue: nt-con-diagonal-embedding-into-the-adeles. -/
theorem diagonal_half :
    diagonal (R := fun _ : Unit => ℚ) (O := fun _ => (Int.castRingHom ℚ).range)
      (fun _ => RingHom.id ℚ) (fun _ => by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot)
      (1 / 2) () = 1 / 2 := rfl

/-- The diagonal of a field into a restricted product with at least one place is injective.
Catalogue: nt-con-diagonal-embedding-into-the-adeles. -/
theorem diagonal_injective {F : Type*} [Field F] [∀ v, Ring (R v)] [∀ v, Nontrivial (R v)]
    [∀ v, SubringClass (S v) (R v)] [Nonempty V] (ι : ∀ v, F →+* R v)
    (h : ∀ x, ∀ᶠ v in Filter.cofinite, ι v x ∈ O v) : Function.Injective (diagonal ι h) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact fun x y hxy => (ι v).injective (congrArg (fun a : Πʳ v, [R v, O v] => a v) hxy)

/-- The coordinates of the diagonal are the maps `ι_v`: with one place, `R = ℂ`, `O = ℂ` and
`ι` complex conjugation, the diagonal image of `i` is `-i`.
Catalogue: nt-con-diagonal-embedding-into-the-adeles. -/
theorem diagonal_conj_I :
    diagonal (R := fun _ : Unit => ℂ) (O := fun _ => (⊤ : Subring ℂ)) (fun _ => starRingEnd ℂ)
      (fun _ => Filter.Eventually.of_forall fun _ => trivial) Complex.I () = -Complex.I :=
  Complex.conj_I

/-- For a Dedekind domain `R` with fraction field `K`, the diagonal of the completion maps
`K → K_v` into `∏'_v [K_v, O_v]` is Mathlib's `K → 𝔸_K^∞`.
Catalogue: nt-con-diagonal-embedding-into-the-adeles. -/
theorem diagonal_adicCompletion_eq_algebraMap (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    ⇑(diagonal (R := fun v : IsDedekindDomain.HeightOneSpectrum R => v.adicCompletion K)
      (O := fun v => v.adicCompletionIntegers K) (fun v => algebraMap K (v.adicCompletion K))
      fun x => (algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) x).2) =
      ⇑(algebraMap K (IsDedekindDomain.FiniteAdeleRing R K)) :=
  rfl

end RestrictedProduct
