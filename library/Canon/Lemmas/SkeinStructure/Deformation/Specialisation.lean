/-
The specialisation of regular elements, symmetric functions and their operators.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.SymmetricFunction.Macdonald
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# Specialisation

For a homomorphism `g` of a ring `A` to a field `R` an element of the field of fractions `L` of
`A` is regular when it has a denominator that `g` does not kill; the values give a homomorphism of
the regular elements to `R`.  Polynomials with regular coefficients specialise coefficient by
coefficient, and an operator specialises to another when it carries such polynomials to such
polynomials with the specialised values.

## Main definitions

* `SkeinStructure.Deformation.regularSubring`: the regular elements.
* `SkeinStructure.Deformation.specializeHom`: their values.
* `SkeinStructure.Deformation.SpecializesTo`: a regular element and its value.
* `SkeinStructure.Deformation.PolySpecializesTo`: the same for polynomials.
* `SkeinStructure.Deformation.OperatorSpecializesTo`: the same for operators.

## Main results

* `SkeinStructure.Deformation.specializingOperators`: such pairs of operators form a subring.
* `SkeinStructure.Deformation.OperatorSpecializesTo.unique`: the specialised operator is unique.
* `SkeinStructure.Deformation.polySpecializesTo_schur`: Schur functions specialise.
* `SkeinStructure.Deformation.PolySpecializesTo.principalSpecialization`: so does the principal
  specialisation.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial SymmetricFunction

variable {A L R : Type*} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L] [Field R]
  (g : A →+* R)

/-- The elements of `L` with a denominator that `g` does not kill. -/
def regularSubring : Subring L where
  carrier := {x | ∃ a b, g b ≠ 0 ∧ x * algebraMap A L b = algebraMap A L a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination y * algebraMap A L b' * hx + algebraMap A L a * hy
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    simp only [map_mul, map_add]
    linear_combination algebraMap A L b' * hx + algebraMap A L b * hy
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    exact ⟨-a, b, hb, by rw [map_neg, ← hx, neg_mul]⟩

/-- The regular elements are Mathlib's localisation inside `L` at the elements outside the
kernel of `g`. -/
theorem regularSubring_eq (hS : (nonZeroDivisors R).comap g ≤ nonZeroDivisors A) :
    regularSubring g =
      (Localization.subalgebra.ofField L ((nonZeroDivisors R).comap g) hS).toSubring := by
  have h0 {b : A} (hb : g b ≠ 0) : algebraMap A L b ≠ 0 :=
    fun h => hb (by rw [(map_eq_zero_iff _ (IsFractionRing.injective A L)).1 h, map_zero])
  ext x
  constructor
  · rintro ⟨a, b, hb, hx⟩
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.2 hb, by
      rw [← hx, mul_inv_cancel_right₀ (h0 hb)]⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' := mem_nonZeroDivisors_iff_ne_zero.1 hb
    exact ⟨a, b, hb', inv_mul_cancel_right₀ (h0 hb') _⟩

/-- The value of a regular element, from some fraction. -/
def specializeValue (x : regularSubring (L := L) g) : R :=
  g x.2.choose / g x.2.choose_spec.choose

/-- Every fraction gives the value. -/
theorem specializeValue_eq (x : regularSubring (L := L) g) {a b : A} (hb : g b ≠ 0)
    (hx : (x : L) * algebraMap A L b = algebraMap A L a) :
    specializeValue g x = g a / g b := by
  obtain ⟨hb', hx'⟩ := x.2.choose_spec.choose_spec
  have h : x.2.choose * b = a * x.2.choose_spec.choose := IsFractionRing.injective A L (by
    rw [map_mul, map_mul]
    linear_combination algebraMap A L x.2.choose_spec.choose * hx - algebraMap A L b * hx')
  rw [specializeValue, div_eq_div_iff hb' hb, ← map_mul, ← map_mul, h]

/-- The values of regular elements as a homomorphism. -/
def specializeHom : regularSubring (L := L) g →+* R where
  toFun := specializeValue g
  map_one' := by rw [specializeValue_eq g 1 (b := 1) (a := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [specializeValue_eq g 0 (b := 1) (a := 0) (by simp) (by simp)]; simp
  map_mul' := fun x y => by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    rw [specializeValue_eq g x hb hx, specializeValue_eq g y hb' hy,
      specializeValue_eq g (x * y) (a := a * a') (b := b * b')
        (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [map_mul, map_mul, Subring.coe_mul]
            linear_combination (y : L) * algebraMap A L b' * hx + algebraMap A L a * hy),
      map_mul, map_mul, div_mul_div_comm]
  map_add' := fun x y => by
    obtain ⟨a, b, hb, hx⟩ := x.2
    obtain ⟨a', b', hb', hy⟩ := y.2
    rw [specializeValue_eq g x hb hx, specializeValue_eq g y hb' hy,
      specializeValue_eq g (x + y) (a := a * b' + a' * b) (b := b * b')
        (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by simp only [map_mul, map_add, Subring.coe_add]
            linear_combination algebraMap A L b' * hx + algebraMap A L b * hy),
      map_mul, map_add, map_mul, map_mul, div_add_div _ _ hb hb']
    ring

/-- The element `x` of `L` is regular with value `c`. -/
def SpecializesTo (x : L) (c : R) : Prop :=
  ∃ h : x ∈ regularSubring g, specializeHom g ⟨x, h⟩ = c

variable {g}

/-- A fraction whose denominator survives specialises to the fraction of the values. -/
theorem specializesTo_iff {x : L} {c : R} :
    SpecializesTo g x c ↔
      ∃ a b, g b ≠ 0 ∧ x * algebraMap A L b = algebraMap A L a ∧ c = g a / g b := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨a, b, hb, hx⟩ := h
    exact ⟨a, b, hb, hx, specializeValue_eq g _ hb hx⟩
  · rintro ⟨a, b, hb, hx, rfl⟩
    exact ⟨⟨a, b, hb, hx⟩, specializeValue_eq g _ hb hx⟩

/-- An element of `A` specialises to its image. -/
theorem specializesTo_algebraMap (a : A) : SpecializesTo g (algebraMap A L a) (g a) :=
  specializesTo_iff.2 ⟨a, 1, by simp, by simp, by simp⟩

namespace SpecializesTo

variable {x y : L} {c d : R}

/-- The value is unique. -/
theorem unique (h : SpecializesTo g x c) (h' : SpecializesTo g x d) : c = d :=
  h.2.symm.trans h'.2

/-- Zero. -/
theorem zero : SpecializesTo g (0 : L) 0 := ⟨zero_mem _, map_zero _⟩

/-- One. -/
theorem one : SpecializesTo g (1 : L) 1 := ⟨one_mem _, map_one _⟩

/-- Sums. -/
theorem add (h : SpecializesTo g x c) (h' : SpecializesTo g y d) :
    SpecializesTo g (x + y) (c + d) :=
  ⟨add_mem h.1 h'.1, (map_add (specializeHom g) ⟨x, h.1⟩ ⟨y, h'.1⟩).trans (by rw [h.2, h'.2])⟩

/-- Negatives. -/
theorem neg (h : SpecializesTo g x c) : SpecializesTo g (-x) (-c) :=
  ⟨neg_mem h.1, (map_neg (specializeHom g) ⟨x, h.1⟩).trans (by rw [h.2])⟩

/-- Differences. -/
theorem sub (h : SpecializesTo g x c) (h' : SpecializesTo g y d) :
    SpecializesTo g (x - y) (c - d) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Products. -/
theorem mul (h : SpecializesTo g x c) (h' : SpecializesTo g y d) :
    SpecializesTo g (x * y) (c * d) :=
  ⟨mul_mem h.1 h'.1, (map_mul (specializeHom g) ⟨x, h.1⟩ ⟨y, h'.1⟩).trans (by rw [h.2, h'.2])⟩

/-- Powers. -/
theorem pow (h : SpecializesTo g x c) (n : ℕ) : SpecializesTo g (x ^ n) (c ^ n) :=
  ⟨pow_mem h.1 n, (map_pow (specializeHom g) ⟨x, h.1⟩ n).trans (by rw [h.2])⟩

/-- Natural numbers. -/
theorem natCast (n : ℕ) : SpecializesTo g (n : L) (n : R) :=
  ⟨natCast_mem _ n, map_natCast (specializeHom g) n⟩

/-- Integers. -/
theorem intCast (n : ℤ) : SpecializesTo g (n : L) (n : R) :=
  ⟨intCast_mem _ n, map_intCast (specializeHom g) n⟩

/-- Finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → L} {f' : ι → R}
    (h : ∀ i ∈ s, SpecializesTo g (f i) (f' i)) :
    SpecializesTo g (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finite products. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → L} {f' : ι → R}
    (h : ∀ i ∈ s, SpecializesTo g (f i) (f' i)) :
    SpecializesTo g (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Inverses of elements with a value other than zero. -/
theorem inv (h : SpecializesTo g x c) (hc : c ≠ 0) : SpecializesTo g x⁻¹ c⁻¹ := by
  obtain ⟨a, b, hb, hx, rfl⟩ := specializesTo_iff.1 h
  have ha : g a ≠ 0 := fun e => hc (by rw [e, zero_div])
  refine specializesTo_iff.2 ⟨b, a, ha, ?_, (inv_div _ _)⟩
  have hx0 : x ≠ 0 := fun e => ha (by
    rw [e, zero_mul] at hx
    rw [IsFractionRing.injective A L (hx.symm.trans (map_zero _).symm), map_zero])
  rw [← hx, inv_mul_cancel_left₀ hx0]

end SpecializesTo

variable (g) in
/-- The polynomial `x` has regular coefficients with the values the coefficients of `y`. -/
def PolySpecializesTo {σ : Type*} (x : MvPolynomial σ L) (y : MvPolynomial σ R) : Prop :=
  ∀ m, SpecializesTo g (x.coeff m) (y.coeff m)

variable {σ : Type*}

/-- A polynomial with regular coefficients specialises to its image. -/
theorem polySpecializesTo_map (z : MvPolynomial σ (regularSubring (L := L) g)) :
    PolySpecializesTo g (map (regularSubring (L := L) g).subtype z) (map (specializeHom g) z) :=
  fun m => by
    rw [coeff_map, coeff_map]
    exact ⟨(z.coeff m).2, rfl⟩

namespace PolySpecializesTo

variable {x x' : MvPolynomial σ L} {y y' : MvPolynomial σ R}

/-- The specialised polynomial is unique. -/
theorem unique (h : PolySpecializesTo g x y) (h' : PolySpecializesTo g x y') : y = y' :=
  MvPolynomial.ext _ _ fun m => (h m).unique (h' m)

/-- Zero. -/
theorem zero : PolySpecializesTo g (0 : MvPolynomial σ L) 0 := fun m => by
  simpa using SpecializesTo.zero

/-- Sums. -/
theorem add (h : PolySpecializesTo g x y) (h' : PolySpecializesTo g x' y') :
    PolySpecializesTo g (x + x') (y + y') := fun m => by
  simpa using (h m).add (h' m)

/-- Negatives. -/
theorem neg (h : PolySpecializesTo g x y) : PolySpecializesTo g (-x) (-y) := fun m => by
  simpa using (h m).neg

/-- Differences. -/
theorem sub (h : PolySpecializesTo g x y) (h' : PolySpecializesTo g x' y') :
    PolySpecializesTo g (x - x') (y - y') := fun m => by
  simpa using (h m).sub (h' m)

/-- Scalar multiples. -/
theorem smul {a : L} {c : R} (hc : SpecializesTo g a c) (h : PolySpecializesTo g x y) :
    PolySpecializesTo g (a • x) (c • y) := fun m => by
  simpa using hc.mul (h m)

/-- Finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ L} {f' : ι → MvPolynomial σ R}
    (h : ∀ i ∈ s, PolySpecializesTo g (f i) (f' i)) :
    PolySpecializesTo g (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := fun m => by
  simpa [coeff_sum] using SpecializesTo.sum fun i hi => h i hi m

/-- It is the image of a polynomial with regular coefficients. -/
theorem exists_map (h : PolySpecializesTo g x y) :
    ∃ z : MvPolynomial σ (regularSubring (L := L) g),
      map (regularSubring (L := L) g).subtype z = x ∧ map (specializeHom g) z = y := by
  obtain ⟨z, hz⟩ : x ∈ (map (regularSubring (L := L) g).subtype).range := by
    rw [x.as_sum]
    exact sum_mem fun m _ => ⟨monomial m ⟨x.coeff m, (h m).1⟩, map_monomial _ _ _⟩
  exact ⟨z, hz, unique (hz ▸ polySpecializesTo_map z) h⟩

/-- Products. -/
theorem mul (h : PolySpecializesTo g x y) (h' : PolySpecializesTo g x' y') :
    PolySpecializesTo g (x * x') (y * y') := by
  obtain ⟨z, rfl, rfl⟩ := h.exists_map
  obtain ⟨z', rfl, rfl⟩ := h'.exists_map
  rw [← map_mul, ← map_mul]
  exact polySpecializesTo_map _

/-- A substitution of regular values. -/
theorem aeval {u : σ → L} {u' : σ → R} (hu : ∀ i, SpecializesTo g (u i) (u' i))
    (h : PolySpecializesTo g x y) :
    SpecializesTo g (MvPolynomial.aeval u x) (MvPolynomial.aeval u' y) := by
  obtain ⟨z, rfl, rfl⟩ := h.exists_map
  induction z using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, map_C, aeval_C, aeval_C]
    exact ⟨a.2, rfl⟩
  | add p q hp hq => simpa using (hp (polySpecializesTo_map p)).add (hq (polySpecializesTo_map q))
  | mul_X p i hp => simpa using (hp (polySpecializesTo_map p)).mul (hu i)

end PolySpecializesTo

/-- A constant polynomial. -/
theorem polySpecializesTo_one : PolySpecializesTo g (1 : MvPolynomial σ L) 1 := by
  have h := polySpecializesTo_map (g := g) (L := L) (1 : MvPolynomial σ _)
  rwa [map_one, map_one] at h

/-- Complete functions do not depend on the coefficients. -/
theorem map_complete {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (k : ℤ) :
    MvPolynomial.map f (complete S k) = complete T k := by
  unfold complete
  split_ifs <;> simp

/-- Power sums specialise. -/
theorem polySpecializesTo_powerSum (k : ℕ) :
    PolySpecializesTo g (powerSum L k) (powerSum R k) := by
  have h := polySpecializesTo_map (g := g) (L := L) (powerSum _ k)
  rwa [map_powerSum_ringHom, map_powerSum_ringHom] at h

/-- Schur functions do not depend on the coefficients. -/
theorem map_schur {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (μ : YoungDiagram) :
    MvPolynomial.map f (schur S μ) = schur T μ := by
  rw [schur, schur, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [map_complete]

/-- Schur functions specialise. -/
theorem polySpecializesTo_schur (μ : YoungDiagram) :
    PolySpecializesTo g (schur L μ) (schur R μ) := by
  have h := polySpecializesTo_map (g := g) (L := L) (schur _ μ)
  rwa [map_schur, map_schur] at h

/-- The principal specialisation commutes with the specialisation. -/
theorem PolySpecializesTo.principalSpecialization {x : MvPolynomial ℕ L} {y : MvPolynomial ℕ R}
    (h : PolySpecializesTo g x y) {t a : L} {t' a' : R} (ht : SpecializesTo g t t')
    (ha : SpecializesTo g a a') (ht' : ∀ k, 0 < k → t' ^ k ≠ 1) :
    SpecializesTo g (SymmetricFunction.principalSpecialization t a x)
      (SymmetricFunction.principalSpecialization t' a' y) := by
  rw [aeval_unique (SymmetricFunction.principalSpecialization t a),
    aeval_unique (SymmetricFunction.principalSpecialization t' a')]
  refine h.aeval fun m => ?_
  simp only [Function.comp_apply, principalSpecialization_X, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine SpecializesTo.prod fun i _ => ?_
  exact (SpecializesTo.one.sub (ha.mul (ht.pow i))).mul
    ((SpecializesTo.one.sub (ht.pow (i + 1))).inv
      (sub_ne_zero.2 (ht' _ i.succ_pos).symm))

variable (g) in
/-- The operator `F` carries polynomials with regular coefficients to such, and `G` is what it
does on the values. -/
def OperatorSpecializesTo (F : Module.End L (MvPolynomial σ L))
    (G : Module.End R (MvPolynomial σ R)) : Prop :=
  ∀ x y, PolySpecializesTo g x y → PolySpecializesTo g (F x) (G y)

variable (g σ) in
/-- The pairs of an operator and its specialisation form a subring. -/
def specializingOperators :
    Subring (Module.End L (MvPolynomial σ L) × Module.End R (MvPolynomial σ R)) where
  carrier := {p | OperatorSpecializesTo g p.1 p.2}
  mul_mem' := fun hp hq x y h => hp _ _ (hq x y h)
  one_mem' := fun _ _ h => h
  add_mem' := fun hp hq x y h => (hp x y h).add (hq x y h)
  zero_mem' := fun _ _ _ => PolySpecializesTo.zero
  neg_mem' := fun hp x y h => (hp x y h).neg

namespace OperatorSpecializesTo

variable {F F' : Module.End L (MvPolynomial σ L)} {G G' : Module.End R (MvPolynomial σ R)}

/-- Sums. -/
theorem add (h : OperatorSpecializesTo g F G) (h' : OperatorSpecializesTo g F' G') :
    OperatorSpecializesTo g (F + F') (G + G') :=
  (specializingOperators g σ).add_mem (x := (F, G)) (y := (F', G')) h h'

/-- Differences. -/
theorem sub (h : OperatorSpecializesTo g F G) (h' : OperatorSpecializesTo g F' G') :
    OperatorSpecializesTo g (F - F') (G - G') :=
  (specializingOperators g σ).sub_mem (x := (F, G)) (y := (F', G')) h h'

/-- Composites. -/
theorem mul (h : OperatorSpecializesTo g F G) (h' : OperatorSpecializesTo g F' G') :
    OperatorSpecializesTo g (F * F') (G * G') :=
  (specializingOperators g σ).mul_mem (x := (F, G)) (y := (F', G')) h h'

/-- Scalar multiples. -/
theorem smul {a : L} {c : R} (hc : SpecializesTo g a c) (h : OperatorSpecializesTo g F G) :
    OperatorSpecializesTo g (a • F) (c • G) :=
  fun x y hxy => (h x y hxy).smul hc

/-- The specialised operator is unique. -/
theorem unique (h : OperatorSpecializesTo g F G) (h' : OperatorSpecializesTo g F G') : G = G' := by
  refine linearMap_ext fun m => LinearMap.ext_ring ?_
  have hm : PolySpecializesTo g (monomial m (1 : L)) (monomial m (1 : R)) := fun n => by
    classical
    rw [coeff_monomial, coeff_monomial]
    split_ifs
    · exact SpecializesTo.one
    · exact SpecializesTo.zero
  exact (h _ _ hm).unique (h' _ _ hm)

end OperatorSpecializesTo

/-- Multiplication by a specialising polynomial. -/
theorem operatorSpecializesTo_mulLeft {x : MvPolynomial σ L} {y : MvPolynomial σ R}
    (h : PolySpecializesTo g x y) :
    OperatorSpecializesTo g (LinearMap.mulLeft L x) (LinearMap.mulLeft R y) :=
  fun _ _ h' => h.mul h'

end SkeinStructure.Deformation

end
