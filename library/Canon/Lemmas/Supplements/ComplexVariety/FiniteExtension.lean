/-
Rings of continuous rational functions on an affine chart are finite.
-/
import Canon.Lemmas.Supplements.ComplexVariety.Components
import Canon.Lemmas.Supplements.ComplexVariety.ContinuousIntegral
import Canon.Lemmas.Supplements.ComplexVariety.IntegralClosure

/-!
# Rings of continuous rational functions on an affine chart

Let `f` be coordinates on a set `U`, whose image is algebraic.  A continuous function that is on
every irreducible component a quotient of two polynomials in the coordinates is integral over them,
and the integral closure of an affine domain is finite.

## Main definitions

* `Supplements.IsQuotientOn f U P b r`: on the component of the prime ideal `P` the function `b`
  is the rational function `r`.

## Main results

* `Supplements.eq_zero_of_forall_eval_ne_zero`: a continuous function is known from its values
  where a polynomial is not zero.
* `Supplements.exists_generators`: rings of such functions are finite over the polynomials.
-/

open MvPolynomial Set Topology

namespace Supplements

variable {M : Type} {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}

/-- On the component of the prime ideal `P` the function `b` is the element `r` of the field of
rational functions. -/
def IsQuotientOn (f : M → Fin n → ℂ) (U : Set M) (P : Ideal (MvPolynomial (Fin n) ℂ)) [P.IsPrime]
    (b : M → ℂ) (r : FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)) : Prop :=
  ∃ N Q : MvPolynomial (Fin n) ℂ, Q ∉ P ∧
    (∀ y ∈ component f U P, eval (f y) Q * b y = eval (f y) N) ∧
      algebraMap _ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)) Q * r = algebraMap _ _ N

/-! ## Functions on the image of a chart -/

/-- The zeros of the ideal of a component are the coordinates of its points. -/
theorem exists_mem_component_eq (ha : AffineVariety.IsAlgebraicSet (f '' U))
    {P : Ideal (MvPolynomial (Fin n) ℂ)} (hP : vanishing f U ≤ P) {x : Fin n → ℂ}
    (hx : ∀ p ∈ P, eval x p = 0) : ∃ y ∈ component f U P, f y = x := by
  obtain ⟨T, hT⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hT.ge fun p hp =>
    hx p (hP fun y hy => hT.le (mem_image_of_mem f hy) p hp)
  exact ⟨y, ⟨hy, hx⟩, rfl⟩

/-- A continuous function on a chart is a continuous function of the coordinates. -/
theorem exists_continuousOn_image [TopologicalSpace M] (hf : IsEmbedding (U.domRestrict f))
    {b : M → ℂ} (hb : ContinuousOn b U) : ∃ b' : (Fin n → ℂ) → ℂ, ContinuousOn b' (f '' U) ∧
      ∀ y ∈ U, b' (f y) = b y := by
  have hi : Function.Injective (U.domRestrict f) := hf.injective
  have hb' (y : U) : Function.extend (U.domRestrict f) (fun y => b y) 0 (f y) = b y :=
    hi.extend_apply _ 0 y
  refine ⟨Function.extend (U.domRestrict f) (fun y => b y) 0, ?_, fun y hy => hb' ⟨y, hy⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  have h := hf.map_nhds_eq ⟨y, hy⟩
  rw [range_domRestrict, domRestrict_apply] at h
  rw [ContinuousWithinAt, ← h, Filter.tendsto_map'_iff, hb' ⟨y, hy⟩]
  exact ((continuousOn_iff_continuous_domRestrict.1 hb).tendsto ⟨y, hy⟩).congr fun y => (hb' y).symm

section Component

variable [TopologicalSpace M] {P : Ideal (MvPolynomial (Fin n) ℂ)} [P.IsPrime]
  (hf : IsEmbedding (U.domRestrict f)) (ha : AffineVariety.IsAlgebraicSet (f '' U))
  (hP : P ∈ (vanishing f U).minimalPrimes) {b b' : M → ℂ} (hb : ContinuousOn b U)
  {r r' : FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)}

include hf ha hP in
/-- The non-zeros of a polynomial that is not zero on a component are dense there. -/
theorem mem_closure_component {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∉ P) {y : M}
    (hy : y ∈ component f U P) : y ∈ closure {y ∈ component f U P | eval (f y) Q ≠ 0} := by
  have h : (⟨y, hy.1⟩ : U) ∈ closure {y : U | y.1 ∈ component f U P ∧ eval (f y) Q ≠ 0} := by
    rw [hf.isInducing.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (FurtherTheory.mem_closure_of_isPrime hQ hy.2)
    rintro x ⟨hx, hxQ⟩
    obtain ⟨y, hy, rfl⟩ := exists_mem_component_eq ha hP.1.2 hx
    exact ⟨⟨y, hy.1⟩, ⟨hy, hxQ⟩, rfl⟩
  refine closure_mono ?_ (closure_subtype.1 h)
  rintro _ ⟨y, hy, rfl⟩
  exact hy

include hf ha hP hb in
/-- A continuous function on a chart is zero on a component if it is zero where a polynomial that is
not zero on the component does not vanish. -/
theorem eq_zero_of_forall_eval_ne_zero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∉ P)
    (h : ∀ y ∈ component f U P, eval (f y) Q ≠ 0 → b y = 0) {y : M} (hy : y ∈ component f U P) :
    b y = 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_component hf ha hP hQ hy)
  have hb : ContinuousWithinAt b {y ∈ component f U P | eval (f y) Q ≠ 0} y :=
    (hb y hy.1).mono fun y hy => hy.1.1
  refine tendsto_nhds_unique hb (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy using (h y hy.1 hy.2).symm

include hf ha hP hb in
/-- A continuous function on a chart that is zero as a rational function on a component is zero
there. -/
theorem IsQuotientOn.eq_zero (h : IsQuotientOn f U P b 0) {y : M} (hy : y ∈ component f U P) :
    b y = 0 := by
  obtain ⟨N, Q, hQ, hN, hr⟩ := h
  have hN0 : N ∈ P := by
    rw [mul_zero, eq_comm, IsScalarTower.algebraMap_apply _ (MvPolynomial (Fin n) ℂ ⧸ P),
      FaithfulSMul.algebraMap_eq_zero_iff] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.1 hr
  exact eq_zero_of_forall_eval_ne_zero hf ha hP hb hQ (fun y hy hyQ =>
    (mul_eq_zero.1 ((hN y hy).trans (hy.2 N hN0))).resolve_left hyQ) hy

omit [TopologicalSpace M] in
theorem IsQuotientOn.add (h : IsQuotientOn f U P b r) (h' : IsQuotientOn f U P b' r') :
    IsQuotientOn f U P (fun y => b y + b' y) (r + r') := by
  obtain ⟨N, Q, hQ, hN, hr⟩ := h
  obtain ⟨N', Q', hQ', hN', hr'⟩ := h'
  refine ⟨Q' * N + Q * N', Q * Q', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hQ hQ',
    fun y hy => ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← hN y hy, ← hN' y hy]
    ring
  · rw [map_add, map_mul, map_mul, map_mul, ← hr, ← hr']
    ring

omit [TopologicalSpace M] in
theorem IsQuotientOn.smul (h : IsQuotientOn f U P b r) (c : MvPolynomial (Fin n) ℂ) :
    IsQuotientOn f U P (fun y => eval (f y) c * b y) (c • r) := by
  obtain ⟨N, Q, hQ, hN, hr⟩ := h
  refine ⟨c * N, Q, hQ, fun y hy => ?_, ?_⟩
  · rw [map_mul, ← hN y hy]
    ring
  · rw [map_mul, ← hr, Algebra.smul_def]
    ring

omit [TopologicalSpace M] in
theorem isQuotientOn_zero : IsQuotientOn f U P (fun _ => 0) 0 :=
  ⟨0, 1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 h), by simp, by simp⟩

omit [TopologicalSpace M] in
theorem IsQuotientOn.sum {ι : Type*} {s : Finset ι} {b : ι → M → ℂ}
    {r : ι → FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)} (h : ∀ i, IsQuotientOn f U P (b i) (r i)) :
    IsQuotientOn f U P (fun y => ∑ i ∈ s, b i y) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuotientOn_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- The value of a polynomial at a fraction, without denominators. -/
theorem map_sum_homogenize {A F : Type*} [CommRing A] [CommRing F] (m : Polynomial A) {N Q : A}
    (φ : A →+* F) {t : F} (ht : φ Q * t = φ N) :
    φ (∑ i ∈ Finset.range (m.natDegree + 1), m.coeff i * N ^ i * Q ^ (m.natDegree - i)) =
      φ Q ^ m.natDegree * m.eval₂ φ t := by
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, map_mul, map_pow, map_pow, ← ht, mul_pow,
    ← pow_sub_mul_pow (φ Q) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  ring

include hf ha hP hb in
/-- A continuous quotient of two polynomials is integral as a rational function. -/
theorem exists_isIntegral {N Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∉ P)
    (hN : ∀ y ∈ component f U P, eval (f y) Q * b y = eval (f y) N) :
    ∃ r : integralClosure (MvPolynomial (Fin n) ℂ ⧸ P) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)),
      IsQuotientOn f U P b r := by
  obtain ⟨b', hb', hbb'⟩ := exists_continuousOn_image hf hb
  obtain ⟨e, m, hm, hmb⟩ := exists_monic_of_continuousOn (P := P) (b := b') (s := 1)
    (fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 h)) (hb'.mono fun x hx => by
      obtain ⟨y, hy, rfl⟩ := exists_mem_component_eq ha hP.1.2 hx.1
      exact mem_image_of_mem f hy.1) hQ (N := N) fun x hx _ => by
        obtain ⟨y, hy, rfl⟩ := exists_mem_component_eq ha hP.1.2 hx
        rw [hbb' y hy.1, hN y hy]
  have hQ0 : algebraMap _ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ P)) Q ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial (Fin n) ℂ ⧸ P), Ne,
      FaithfulSMul.algebraMap_eq_zero_iff]
    exact fun h => hQ (Ideal.Quotient.eq_zero_iff_mem.1 h)
  refine ⟨⟨algebraMap _ _ N / algebraMap _ _ Q, m.map (Ideal.Quotient.mk P), hm.map _, ?_⟩,
    N, Q, hQ, hN, mul_div_cancel₀ _ hQ0⟩
  rw [Polynomial.eval₂_map]
  refine (mul_eq_zero.1 ((map_sum_homogenize m (N := N) _ (mul_div_cancel₀ _ hQ0)).symm.trans
    ?_)).resolve_left (pow_ne_zero _ hQ0)
  rw [IsScalarTower.algebraMap_apply _ (MvPolynomial (Fin n) ℂ ⧸ P),
    FaithfulSMul.algebraMap_eq_zero_iff]
  refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_forall_component hP fun y hy => ?_)
  have hby := hmb _ hy.2 (by simp)
  rw [map_one, one_pow, one_mul, hbb' y hy.1] at hby
  rw [map_sum_homogenize m (eval (f y)) (hN y hy), ← Polynomial.eval_map, hby, mul_zero]

end Component

/-- **Rings of continuous rational functions are finite**: a set of continuous functions on a chart
that are quotients of polynomials on every component is finitely generated as soon as it is closed
under sums and under products with polynomials. -/
theorem exists_generators [TopologicalSpace M] (hf : IsEmbedding (U.domRestrict f))
    (ha : AffineVariety.IsAlgebraicSet (f '' U)) {B : Set (M → ℂ)} (hB : ∀ b ∈ B, ContinuousOn b U)
    (hB' : ∀ b ∈ B, ∀ P ∈ (vanishing f U).minimalPrimes, ∃ N Q : MvPolynomial (Fin n) ℂ, Q ∉ P ∧
      ∀ y ∈ component f U P, eval (f y) Q * b y = eval (f y) N)
    (h0 : (fun _ => 0) ∈ B) (hadd : ∀ b ∈ B, ∀ b' ∈ B, (fun y => b y + b' y) ∈ B)
    (hsmul : ∀ (c : MvPolynomial (Fin n) ℂ), ∀ b ∈ B, (fun y => eval (f y) c * b y) ∈ B) :
    ∃ (k : ℕ) (g : Fin k → M → ℂ), (∀ j, g j ∈ B) ∧
      ∀ b ∈ B, ∃ c : Fin k → MvPolynomial (Fin n) ℂ,
        ∀ y ∈ U, b y = ∑ j, eval (f y) (c j) * g j y := by
  let ι := {P // P ∈ (vanishing f U).minimalPrimes}
  have : Finite ι := (vanishing f U).finite_minimalPrimes_of_isNoetherianRing
  have (P : ι) : P.1.IsPrime := P.2.1.1
  let K (P : ι) := FractionRing (MvPolynomial (Fin n) ℂ ⧸ P.1)
  let C (P : ι) := integralClosure (MvPolynomial (Fin n) ℂ ⧸ P.1) (K P)
  have (P : ι) : Module.Finite (MvPolynomial (Fin n) ℂ) (C P) :=
    have := finite_integralClosure ℂ (MvPolynomial (Fin n) ℂ ⧸ P.1)
    Module.Finite.trans (MvPolynomial (Fin n) ℂ ⧸ P.1) _
  let L : Submodule (MvPolynomial (Fin n) ℂ) (∀ P, C P) :=
    { carrier := {c | ∃ b ∈ B, ∀ P, IsQuotientOn f U P.1 b (c P)}
      zero_mem' := ⟨_, h0, fun P => isQuotientOn_zero⟩
      add_mem' := by
        rintro c c' ⟨b, hb, h⟩ ⟨b', hb', h'⟩
        exact ⟨_, hadd b hb b' hb', fun P => (h P).add (h' P)⟩
      smul_mem' := by
        rintro a c ⟨b, hb, h⟩
        exact ⟨_, hsmul a b hb, fun P => (h P).smul a⟩ }
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian L)
  choose g hgB hg using fun j => show s j ∈ L from hs ▸ Submodule.subset_span (mem_range_self j)
  refine ⟨k, g, hgB, fun b hb => ?_⟩
  choose N Q hQ hN using hB' b hb
  choose c hc using fun P : ι => exists_isIntegral hf ha P.2 (hB b hb) (hQ P.1 P.2) (hN P.1 P.2)
  have hcL : c ∈ Submodule.span (MvPolynomial (Fin n) ℂ) (range s) := by
    rw [hs]
    exact ⟨b, hb, hc⟩
  obtain ⟨a, hac⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hcL
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨P, hP, hyP⟩ := exists_mem_component (f := f) hy
  have h1 := (hc ⟨P, hP⟩).add (IsQuotientOn.sum (s := Finset.univ) fun j =>
    (hg j ⟨P, hP⟩).smul (-a j))
  have hr : (c ⟨P, hP⟩ : K ⟨P, hP⟩) + ∑ j, (-a j) • (s j ⟨P, hP⟩ : K ⟨P, hP⟩) = 0 := by
    have := congrArg (fun c => ((c ⟨P, hP⟩ : C ⟨P, hP⟩) : K ⟨P, hP⟩)) hac
    simp only [← this, Finset.sum_apply, Pi.smul_apply, neg_smul, Finset.sum_neg_distrib]
    rw [add_neg_eq_zero, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hr] at h1
  have := hP.1.1
  have hf' (p : MvPolynomial (Fin n) ℂ) : ContinuousOn (fun y => eval (f y) p) U :=
    (MvPolynomial.continuous_eval p).comp_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 hf.continuous)
  have := h1.eq_zero hf ha hP ((hB b hb).add (continuousOn_finsetSum _ fun j _ =>
    (hf' _).mul (hB _ (hgB j)))) hyP
  simpa [add_neg_eq_zero] using this

end Supplements
