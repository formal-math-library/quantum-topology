import Canon.Bridge.Proofs.QHolonomic.Recurrence
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.QHolonomic.MEssentialEquality

/-!
# Recurrence ideals and recurrence polynomials

`Canon.QuantumTorus R q` has generators with `L M = q M L`, and
`Skein.QuantumTorus R t Skein.detForm` has `L M = t² M L`.  At `q = t²` they are isomorphic, by an
isomorphism that respects the actions on the functions `ℤ → R`.  Along it the recurrence ideals of
a function agree, and so do its recurrence polynomials.

## Main results

* `Published3.Links.Recurrence.torusEquiv`: the isomorphism of the quantum tori.
* `Published3.Links.Recurrence.mem_recurrenceIdeal_iff`: the recurrence ideals agree.
* `Published3.Links.Recurrence.localizedEquiv_toLocalized`, `map_extendedRecurrenceIdeal`: so do the
  inclusions of the tori in their localisations, and the extensions of the recurrence ideals.
* `Published3.Links.Recurrence.isRecurrencePolynomial_iff`: the recurrence polynomials agree.
* `Published3.Links.Recurrence.mEssentiallyEqual_iff`: `M`-essential equality is the same for
  polynomials that do not vanish.
-/

noncomputable section

open Polynomial SkewMonoidAlgebra QHolonomic

open scoped LaurentPolynomial

namespace Published3.Links.Recurrence

variable {R : Type*} [CommRing R] (t : Rˣ)

/-- The linear bijection of the quantum tori that takes the monomial `M ^ a L ^ b` to the generator
of `(b, a)`, up to a power of `t`. -/
def torusLinearEquiv :
    Canon.QuantumTorus R (t ^ 2) ≃ₗ[R] Skein.QuantumTorus R t Skein.detForm :=
  (Canon.QuantumTorus.monomialBasis (t ^ 2)).equiv
    ((Skein.QuantumTorus.basis t Skein.detForm).unitsSMul fun p => t ^ (-(p.1 * p.2)))
    (Equiv.prodComm ℤ ℤ)

/-- The map of quantum tori is that bijection. -/
theorem fromCanonTorus_eq_torusLinearEquiv (x : Canon.QuantumTorus R (t ^ 2)) :
    fromCanonTorus t x = torusLinearEquiv t x := by
  induction x using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a =>
    rw [show single g a = Canon.QuantumTorus.term (t ^ 2) a g.exp from rfl, fromCanonTorus_term]
    induction a using LaurentPolynomial.induction_on' with
    | add p p' hp hp' =>
      rw [map_add, add_mul, hp, hp', ← map_add]
      exact congrArg _ (SkewMonoidAlgebra.single_add _ _ _).symm
    | C_mul_T n r =>
      have h : Canon.QuantumTorus.term (t ^ 2) (LaurentPolynomial.C r * LaurentPolynomial.T n)
          g.exp = r • Canon.QuantumTorus.monomialBasis (t ^ 2) (n, g.exp) := by
        rw [Canon.QuantumTorus.monomialBasis_apply, Canon.QuantumTorus.monomial,
          Canon.QuantumTorus.term, Canon.QuantumTorus.term, smul_single,
          LaurentPolynomial.smul_eq_C_mul]
      rw [h, map_smul, torusLinearEquiv, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply,
        Skein.QuantumTorus.basis_apply, laurentInM_C_mul_T, smul_mul_assoc, e_mul_e_det]
      simp [Units.smul_def, mul_comm]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The quantum torus with `L M = t² M L` of the two parts of the library: `a(M) L ^ k` goes to
`a(M) e (k, 0)`. -/
def torusEquiv : Canon.QuantumTorus R (t ^ 2) ≃+* Skein.QuantumTorus R t Skein.detForm :=
  RingEquiv.ofBijective (fromCanonTorus t) (by
    rw [show ⇑(fromCanonTorus t) = torusLinearEquiv t from
      funext (fromCanonTorus_eq_torusLinearEquiv t)]
    exact (torusLinearEquiv t).bijective)

/-- The isomorphism takes the generators `M` and `L` to the generators `M` and `L`. -/
theorem torusEquiv_M_L :
    torusEquiv t (Canon.QuantumTorus.M (t ^ 2) : Canon.QuantumTorus R (t ^ 2)) =
        Skein.QuantumTorus.e t Skein.detForm (0, 1) ∧
      torusEquiv t (Canon.QuantumTorus.L (t ^ 2) : Canon.QuantumTorus R (t ^ 2)) =
        Skein.QuantumTorus.e t Skein.detForm (1, 0) := by
  have h (a b : ℤ) : torusEquiv t (Canon.QuantumTorus.monomial (t ^ 2) a b) =
      Skein.QuantumTorus.e t Skein.detForm (0, a) *
        Skein.QuantumTorus.e t Skein.detForm (b, 0) := by
    refine (fromCanonTorus_term t _ b).trans ?_
    rw [← one_mul (LaurentPolynomial.T a : R[T;T⁻¹]), ← map_one LaurentPolynomial.C,
      laurentInM_C_mul_T, one_smul]
  refine ⟨(h 1 0).trans ?_, (h 0 1).trans ?_⟩
  · rw [e_zero_zero, mul_one]
  · rw [e_zero_zero, one_mul]

/-- An operator annihilates `f` in one library exactly when its image does in the other: the
recurrence ideals agree. -/
theorem mem_recurrenceIdeal_iff (f : ℤ → R) (P : Canon.QuantumTorus R (t ^ 2)) :
    P ∈ Canon.recurrenceIdeal (t ^ 2) f ↔ torusEquiv t P ∈ QHolonomic.recurrenceIdeal t f := by
  change Canon.QuantumTorus.act (t ^ 2) P f = 0 ↔ torusAction t (fromCanonTorus t P) f = 0
  rw [torusAction_fromCanonTorus]

variable [IsDomain R]

/-- The image of a term in the localised torus. -/
theorem fromCanonLocalized_single (g : Canon.QShift (t ^ 2) ℤ) (a : RatFunc R) :
    fromCanonLocalized t (single g a) =
      (single (Multiplicative.ofAdd g.exp) (toScaled t a) : LocalizedTorus R t) := by
  change liftNC _ _ (single g a) = _
  rw [liftNC_single]
  change (single 1 (toScaled t a) : LocalizedTorus R t) *
    single (Multiplicative.ofAdd g.exp) (1 : ScaledField R t) = _
  rw [single_mul_single, one_mul, one_smul, mul_one]

/-- The two localised tori have the same coefficients. -/
theorem coeff_fromCanonLocalized (x : Canon.LocalizedQuantumTorus R (t ^ 2)) (k : ℤ) :
    (fromCanonLocalized t x).coeff (Multiplicative.ofAdd k) =
      toScaled t (x.coeff (Canon.QShift.of (t ^ 2) k)) := by
  classical
  induction x using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a =>
    rw [fromCanonLocalized_single, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, apply_ite (toScaled t), map_zero]
    exact if_congr Iff.rfl rfl rfl
  | add x y hx hy => simp [hx, hy]

/-- The localised tori are isomorphic. -/
theorem fromCanonLocalized_bijective : Function.Bijective (fromCanonLocalized (R := R) t) := by
  refine ⟨fun x y h => SkewMonoidAlgebra.ext fun g => ?_, fun y => ?_⟩
  · exact (coeff_fromCanonLocalized t x g.exp).symm.trans
      ((congrArg (fun z => z.coeff (Multiplicative.ofAdd g.exp)) h).trans
        (coeff_fromCanonLocalized t y g.exp))
  · induction y using SkewMonoidAlgebra.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | single g a =>
      exact ⟨single (Canon.QShift.of (t ^ 2) g.toAdd) a, fromCanonLocalized_single _ _ _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩

/-- The quantum torus with the polynomials in `M` inverted, in the two parts of the library: `a(M) L ^ k` goes
to `a(M) L ^ k`. -/
def localizedEquiv : Canon.LocalizedQuantumTorus R (t ^ 2) ≃+* LocalizedTorus R t :=
  RingEquiv.ofBijective (fromCanonLocalized t) (fromCanonLocalized_bijective t)

/-- The inclusions of the quantum torus in its localisation agree. -/
theorem localizedEquiv_toLocalized (x : Canon.QuantumTorus R (t ^ 2)) :
    localizedEquiv t (Canon.QuantumTorus.toLocalized (t ^ 2) x) =
      LocalizedTorus.ofTorus t (torusEquiv t x) :=
  (ofTorus_fromCanonTorus t x).symm

/-- The extensions of the recurrence ideals to the localised tori agree. -/
theorem map_extendedRecurrenceIdeal (f : ℤ → R) :
    (Canon.extendedRecurrenceIdeal (t ^ 2) f).map (localizedEquiv t) =
      (QHolonomic.recurrenceIdeal t f).map (LocalizedTorus.ofTorus t) := by
  rw [← map_fromCanonTorus_recurrenceIdeal, Canon.extendedRecurrenceIdeal,
    show (Canon.recurrenceIdeal (t ^ 2) f).map (Canon.QuantumTorus.toLocalized (t ^ 2)) =
      Ideal.span (Canon.QuantumTorus.toLocalized (t ^ 2) '' (Canon.recurrenceIdeal (t ^ 2) f :
        Set _)) from rfl,
    show (Canon.recurrenceIdeal (t ^ 2) f).map (fromCanonTorus t) =
      Ideal.span (fromCanonTorus t '' (Canon.recurrenceIdeal (t ^ 2) f : Set _)) from rfl,
    Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_image]
  simp_rw [localizedEquiv_toLocalized]
  rfl

/-- A polynomial in `L` generates the extended recurrence ideal in one library exactly when it does
in the other. -/
theorem generatesRecurrence_iff {S : Type*} [CommRing S] (ι : S →+* R) (f : ℤ → R) (α : S[X][X]) :
    GeneratesRecurrence t f (α.map (mapRingHom ι)) ↔
      Ideal.span {Canon.QuantumTorus.toLocalized (t ^ 2)
        (Canon.QuantumTorus.normalOrdered (t ^ 2) ι α)} =
          Canon.extendedRecurrenceIdeal (t ^ 2) f := by
  have hinj : Function.Injective (Ideal.map (localizedEquiv (R := R) t)) :=
    Function.LeftInverse.injective (g := Ideal.comap (localizedEquiv t)) fun I =>
      I.comap_map_of_bijective _ (localizedEquiv t).bijective
  rw [← hinj.eq_iff, Ideal.map_span, Set.image_singleton, localizedEquiv_toLocalized,
    map_extendedRecurrenceIdeal, GeneratesRecurrence]
  change _ ↔ Ideal.span {LocalizedTorus.ofTorus t (fromCanonTorus t _)} = _
  rw [fromCanonTorus_normalOrdered]

/-- A polynomial in `L` with coefficients over a subring `A` of `R` is a recurrence polynomial of a
function `ℤ → R` in one library exactly when it is one in the other. -/
theorem isRecurrencePolynomial_iff {A : Type*} [CommRing A] [Algebra A R] [FaithfulSMul A R]
    (f : ℤ → R) (α : A[X][X]) :
    Canon.IsRecurrencePolynomial (algebraMap A R) (t ^ 2) f α ↔
      QHolonomic.IsRecurrencePolynomial t f α := by
  constructor
  · intro h
    have hg := (generatesRecurrence_iff t (algebraMap A R) f α).2 h.span_eq
    refine ⟨hg, h.isPrimitive, fun β hβ => ?_⟩
    refine natDegree_le_of_span_eq t (by rw [coeff_map]; exact h.coeff_zero_ne_zero) ?_
    exact ((generatesRecurrence_iff_span_ofPolynomial t f _).1 hg).trans
      ((generatesRecurrence_iff_span_ofPolynomial t f β).1 hβ).symm
  · intro h
    refine ⟨h.2.1, fun h0 => h.constantCoeff_ne_zero ?_,
      (generatesRecurrence_iff t (algebraMap A R) f α).1 h.1⟩
    exact Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A R)
      (h0.trans (Polynomial.map_zero _).symm)

/-- The two notions of `M`-essential equality agree, except that the zero polynomial is
`M`-essentially equal to itself only in the official one. -/
theorem mEssentiallyEqual_iff {k : Type*} [CommRing k] [IsDomain k] {f g : k[X][X]} :
    Canon.MEssentiallyEqual f g ↔ f ≠ 0 ∧ IsMEssentiallyEqual f g := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hf, a, b, ha, hb, h⟩ => ⟨hf, ?_, a, b, ha, hb, h⟩⟩
  rintro rfl
  rw [mul_zero] at h
  exact (mul_ne_zero (C_ne_zero.2 ha) hf) h

end Published3.Links.Recurrence

end
