import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The algebra of banded operators

Scalars in the parameter, sums, products and powers of banded operators. An operator acting as
`T` composed with one acting as `P` acts as the product `T * P`, and a denominator of a sum or of a
product vanishes only where one of the factors has a vanishing denominator.

## Main definitions

* `Canon.BandedFamily.translate`: a polynomial read at a translated point;
* `Canon.BandedFamily.radius`: the largest coordinate of a shift;
* `Canon.BandedFamily.scalar`: a power of the parameter as a banded operator.
-/

noncomputable section

open MvPolynomial Finset

namespace Canon

namespace BandedFamily

variable {ι κ : Type*}

/-! ### Evaluation at points of the lattice -/

variable {K : Type*} [Field K]

/-- Products of integral powers add up the exponents. -/
lemma prod_zpow {A : K} (hA : A ≠ 0) {α : Type*} (s : Finset α) (g : α → ℤ) :
    ∏ a ∈ s, A ^ g a = A ^ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hA]

variable [Algebra ℂ K]

/-- The value of a monomial at a point of the lattice is a power of the parameter. -/
lemma aeval_point_monomial [Fintype ι] {A : K} (hA : A ≠ 0) (σ : ι → ℤ) (m : Option ι →₀ ℕ)
    (c : ℂ) : aeval (point A σ) (monomial m c) =
      algebraMap ℂ K c * A ^ ((m none : ℤ) + ∑ i, (m (some i) : ℤ) * σ i) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option,
    zpow_add₀ hA, ← prod_zpow hA]
  simp only [point, Option.elim_none, Option.elim_some, zpow_natCast]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_mul, mul_comm]

variable [Fintype ι]

/-- A multiple by a power of the parameter of `p` read at the point translated by `s`, as a
polynomial: `A ^ D * p (A, A ^ s x)`. -/
def translate (D : ℕ) (s : ι → ℤ) (p : MvPolynomial (Option ι) ℂ) : MvPolynomial (Option ι) ℂ :=
  p.support.sum fun m =>
    monomial (m.update none ((D : ℤ) + m none + ∑ i, (m (some i) : ℤ) * s i).toNat) (p.coeff m)

/-- The exponent that makes a translation by `s` of a polynomial of degree `d` polynomial. -/
def translationExponent (d : ℕ) (s : ι → ℤ) : ℕ := d * ∑ i, (s i).natAbs

/-- The translated polynomial takes at a point the value of the polynomial at the translated
point, up to a power of the parameter. -/
lemma aeval_translate {A : K} (hA : A ≠ 0) (σ s : ι → ℤ) {d : ℕ}
    {p : MvPolynomial (Option ι) ℂ} (hp : p.totalDegree ≤ d) :
    aeval (point A σ) (translate (translationExponent d s) s p) =
      A ^ (translationExponent d s) * aeval (point A (σ + s)) p := by
  conv_rhs => rw [← support_sum_monomial_coeff p]
  simp only [translate, map_sum, mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∀ i, m (some i) ≤ d := fun i => by
    refine le_trans ?_ ((le_totalDegree hm).trans hp)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_option]
    exact le_add_left (Finset.single_le_sum (f := fun j => m (some j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i))
  have hlow : 0 ≤ (translationExponent d s : ℤ) + m none + ∑ i, (m (some i) : ℤ) * s i := by
    have : ∀ i, -((d : ℤ) * (s i).natAbs) ≤ (m (some i) : ℤ) * s i := fun i => by
      have h₁ : -((s i).natAbs : ℤ) ≤ s i := by omega
      have h₂ : (m (some i) : ℤ) * (s i).natAbs ≤ d * (s i).natAbs :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg (m (some i)))]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => this i
    rw [sum_neg_distrib, ← mul_sum] at hsum
    have : (translationExponent d s : ℤ) = d * ∑ i, ((s i).natAbs : ℤ) := by
      simp [translationExponent]
    omega
  rw [aeval_point_monomial hA, aeval_point_monomial hA, mul_left_comm, ← zpow_natCast A,
    ← zpow_add₀ hA]
  congr 2
  classical
  simp only [Finsupp.update_apply, if_true, reduceCtorEq, if_false, Int.toNat_of_nonneg hlow,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

variable [Fintype κ]

/-- A bound on the degrees of the numerators and of the denominator. -/
def degree (T : BandedFamily ι κ) : ℕ :=
  max T.den.totalDegree
    (T.shifts.sup fun s => univ.sup fun l : κ × κ => (T.num s l.1 l.2).totalDegree)

omit [Fintype ι] in
/-- The numerators have degree at most `degree`. -/
lemma totalDegree_num_le (T : BandedFamily ι κ) {s : ι → ℤ} (hs : s ∈ T.shifts) (l l' : κ) :
    (T.num s l l').totalDegree ≤ T.degree :=
  le_max_of_le_right <|
    (Finset.le_sup (f := fun l : κ × κ => (T.num s l.1 l.2).totalDegree) (mem_univ (l, l'))).trans
      (Finset.le_sup (f := fun s => univ.sup fun l : κ × κ => (T.num s l.1 l.2).totalDegree) hs)

/-- A polynomial of `T` read at the point translated by `s`. -/
abbrev shifted (T : BandedFamily ι κ) (s : ι → ℤ) (p : MvPolynomial (Option ι) ℂ) :
    MvPolynomial (Option ι) ℂ :=
  translate (translationExponent T.degree s) s p

/-- The product `T * P` of two banded operators acts by `P` first. -/
instance instMul : Mul (BandedFamily ι κ) where
  mul T P :=
    { shifts := (P.shifts ×ˢ T.shifts).image fun p => p.1 + p.2
      num := fun u l l' => ∑ p ∈ (P.shifts ×ˢ T.shifts).filter (fun p => p.1 + p.2 = u),
        ∑ l₁, P.num p.1 l l₁ * T.shifted p.1 (T.num p.2 l₁ l') *
          ∏ s ∈ P.shifts.erase p.1, T.shifted s T.den
      den := P.den * ∏ s ∈ P.shifts, T.shifted s T.den }

/-- The denominator of a product does not vanish at a point where that of the first factor applied
does not and that of the second does not at the translates. -/
lemma aeval_den_mul_ne_zero {T P : BandedFamily ι κ} {A : K} (hA : A ≠ 0) {σ : ι → ℤ}
    (hP : aeval (point A σ) P.den ≠ 0)
    (hT : ∀ s ∈ P.shifts, aeval (point A (σ + s)) T.den ≠ 0) :
    aeval (point A σ) (T * P).den ≠ 0 := by
  change aeval (point A σ) (P.den * ∏ s ∈ P.shifts, T.shifted s T.den) ≠ 0
  rw [map_mul, map_prod]
  refine mul_ne_zero hP (prod_ne_zero_iff.2 fun s hs => ?_)
  rw [aeval_translate hA σ s (d := T.degree) (p := T.den) (le_max_left _ _)]
  exact mul_ne_zero (pow_ne_zero _ hA) (hT s hs)

/-- The largest absolute value of a coordinate of a shift. -/
def radius (T : BandedFamily ι κ) : ℕ := T.shifts.sup fun s => univ.sup fun i => (s i).natAbs

omit [Fintype κ] in
/-- A shift moves every coordinate by at most the radius. -/
lemma abs_le_radius (T : BandedFamily ι κ) {s : ι → ℤ} (hs : s ∈ T.shifts) (i : ι) :
    |s i| ≤ T.radius := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun i => (s i).natAbs) (mem_univ i)).trans
    (Finset.le_sup (f := fun s : ι → ℤ => univ.sup fun i => (s i).natAbs) hs)

omit [Fintype κ] in
/-- A point within `n` radii of a translate by a shift is within `n + 1` radii of the point. -/
lemma abs_sub_le_succ_mul {T : BandedFamily ι κ} {s : ι → ℤ} (hs : s ∈ T.shifts) {n : ℕ}
    {σ τ : ι → ℤ} (i : ι) (h : |τ i - (σ + s) i| ≤ n * T.radius) :
    |τ i - σ i| ≤ (n + 1 : ℕ) * T.radius :=
  calc |τ i - σ i| = |(τ i - (σ + s) i) + s i| := by simp [sub_add_eq_sub_sub]
    _ ≤ |τ i - (σ + s) i| + |s i| := abs_add_le _ _
    _ ≤ n * T.radius + T.radius := add_le_add h (abs_le_radius T hs i)
    _ = _ := by push_cast; ring

/-- The radius of a product is at most the sum of the radii. -/
lemma radius_mul_le (T P : BandedFamily ι κ) : (T * P).radius ≤ T.radius + P.radius := by
  refine Finset.sup_le fun u hu => Finset.sup_le fun i _ => ?_
  obtain ⟨⟨s, t⟩, hp, rfl⟩ := mem_image.1 hu
  have hs := abs_le_radius P (mem_product.1 hp).1 i
  have ht := abs_le_radius T (mem_product.1 hp).2 i
  simp only [Pi.add_apply, Int.abs_eq_natAbs] at *
  omega

/-- Composition: `T * P` acts as `f ∘ g` where `P` acts as `g` at `σ` and `T` acts as `f` at all
its translates by shifts of `P`. -/
lemma ActsAt.mul {T P : BandedFamily ι κ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {e : (ι → ℤ) → κ → W} {f g : W →ₗ[ℂ] W} {A : ℂ} (hA : A ≠ 0) {σ : ι → ℤ}
    (hg : P.ActsAt e g A σ) (hf : ∀ s ∈ P.shifts, T.ActsAt e f A (σ + s)) :
    (T * P).ActsAt e (f * g) A σ := by
  intro hden l
  change aeval (point A σ) (P.den * ∏ s ∈ P.shifts, T.shifted s T.den) ≠ 0 at hden
  rw [map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hden
  have heval : ∀ s (p : MvPolynomial (Option ι) ℂ), p.totalDegree ≤ T.degree →
      aeval (point A σ) (T.shifted s p) =
        A ^ translationExponent T.degree s * aeval (point A (σ + s)) p :=
    fun s p hp => aeval_translate hA σ s hp
  have hdT : ∀ s ∈ P.shifts, aeval (point A (σ + s)) T.den ≠ 0 := fun s hs h => hden.2 s hs <| by
    rw [heval s _ (le_max_left _ _), h, mul_zero]
  have hc : ∀ u l' , (T * P).coeff A σ u l l' =
      ∑ p ∈ (P.shifts ×ˢ T.shifts).filter (fun p => p.1 + p.2 = u),
        ∑ l₁, P.coeff A σ p.1 l l₁ * T.coeff A (σ + p.1) p.2 l₁ l' := by
    intro u l'
    change aeval (point A σ) (∑ p ∈ _, ∑ l₁, _) / aeval (point A σ) (P.den * _) = _
    simp only [map_sum, sum_div]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun l₁ _ => ?_
    obtain ⟨hp₁, hp₂⟩ := mem_product.1 (mem_filter.1 hp).1
    simp only [map_mul, map_prod, coeff]
    rw [← mul_prod_erase _ _ hp₁, heval p.1 _ (totalDegree_num_le T hp₂ l₁ l'),
      heval p.1 _ (le_max_left _ _)]
    have h₁ : ∏ s ∈ P.shifts.erase p.1, aeval (point A σ) (T.shifted s T.den) ≠ 0 :=
      prod_ne_zero_iff.2 fun s hs => hden.2 s (mem_of_mem_erase hs)
    have h₂ := hdT p.1 hp₁
    have h₃ : A ^ translationExponent T.degree p.1 ≠ 0 := pow_ne_zero _ hA
    have h₄ := hden.1
    field_simp
  rw [Module.End.mul_apply, hg hden.1 l]
  simp only [map_sum, map_smul]
  calc _ = ∑ s ∈ P.shifts, ∑ l₁, ∑ t ∈ T.shifts, ∑ l',
        (P.coeff A σ s l l₁ * T.coeff A (σ + s) t l₁ l') • e (σ + (s + t)) l' :=
        Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l₁ _ => by
          rw [hf s hs (hdT s hs) l₁]
          simp only [smul_sum, smul_smul, add_assoc]
    _ = ∑ p ∈ P.shifts ×ˢ T.shifts, ∑ l', (∑ l₁, P.coeff A σ p.1 l l₁ *
        T.coeff A (σ + p.1) p.2 l₁ l') • e (σ + (p.1 + p.2)) l' := by
        rw [sum_product]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [sum_smul]
        rw [sum_comm]
        exact Finset.sum_congr rfl fun t _ => sum_comm
    _ = _ := by
        change _ = ∑ u ∈ (P.shifts ×ˢ T.shifts).image (fun p => p.1 + p.2), _
        simp only [hc, sum_smul]
        rw [← sum_fiberwise_of_maps_to (g := fun p : (ι → ℤ) × (ι → ℤ) => p.1 + p.2)
          fun p hp => mem_image_of_mem _ hp]
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_rhs => rw [sum_comm]
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun l' _ => ?_
        rw [(mem_filter.1 hp).2]

/-! ### Scalars, sums and powers -/

/-- The multiplication by `A ^ m`. -/
def scalar [DecidableEq κ] (m : ℤ) : BandedFamily ι κ where
  shifts := {0}
  num _ l l' := if l = l' then X none ^ m.toNat else 0
  den := X none ^ (-m).toNat

omit [Fintype ι] [Fintype κ] in
/-- The denominator of a scalar vanishes nowhere. -/
lemma aeval_den_scalar_ne_zero [DecidableEq κ] (m : ℤ) {A : K} (hA : A ≠ 0) (σ : ι → ℤ) :
    aeval (point A σ) (scalar m : BandedFamily ι κ).den ≠ 0 := by
  simp [scalar, point, hA]

omit [Fintype ι] in
/-- The scalar family acts as multiplication by that power of the parameter. -/
lemma actsAt_scalar [DecidableEq κ] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : (ι → ℤ) → κ → W) {A : ℂ} (hA : A ≠ 0) (m : ℤ) (σ : ι → ℤ) :
    (scalar m : BandedFamily ι κ).ActsAt e (A ^ m • 1) A σ := by
  intro _ l
  simp only [scalar, coeff, sum_singleton, add_zero, LinearMap.smul_apply, Module.End.one_apply,
    apply_ite, map_pow, map_zero, aeval_X]
  rw [Finset.sum_eq_single l (fun l' _ h => by simp [h.symm]) (fun h => absurd (mem_univ l) h),
    if_pos rfl]
  congr 1
  simp only [point, Option.elim_none]
  rw [eq_div_iff (pow_ne_zero _ hA), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hA]
  congr 1
  omega

/-- The identity as a banded operator. -/
instance instOne [DecidableEq κ] : One (BandedFamily ι κ) := ⟨scalar 0⟩

omit [Fintype ι] in
/-- The identity family acts as the identity. -/
lemma actsAt_one [DecidableEq κ] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : (ι → ℤ) → κ → W) {A : ℂ} (hA : A ≠ 0) (σ : ι → ℤ) :
    (1 : BandedFamily ι κ).ActsAt e 1 A σ := by
  change (scalar 0 : BandedFamily ι κ).ActsAt e 1 A σ
  simpa using (actsAt_scalar e hA 0 σ : (scalar 0 : BandedFamily ι κ).ActsAt e _ A σ)

/-- The negative of a banded operator. -/
instance instNeg : Neg (BandedFamily ι κ) where
  neg T := { T with num := fun s l l' => -T.num s l l' }

omit [Fintype ι] in
/-- The negative family acts as the negative map. -/
lemma ActsAt.neg {T : BandedFamily ι κ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {e : (ι → ℤ) → κ → W} {f : W →ₗ[ℂ] W} {A : ℂ} {σ : ι → ℤ} (hf : T.ActsAt e f A σ) :
    (-T).ActsAt e (-f) A σ := by
  intro hden l
  change _ = ∑ s ∈ T.shifts, ∑ l', (aeval (point A σ) (-T.num s l l') / _) • _
  rw [LinearMap.neg_apply, hf hden l]
  simp [coeff, neg_div]
  rfl

/-- The sum of two banded operators. -/
instance instAdd : Add (BandedFamily ι κ) where
  add T P :=
    { shifts := T.shifts ∪ P.shifts
      num := fun s l l' => (if s ∈ T.shifts then T.num s l l' * P.den else 0) +
        (if s ∈ P.shifts then P.num s l l' * T.den else 0)
      den := T.den * P.den }

omit [Fintype κ] in
/-- The denominator of a sum does not vanish where those of the summands do not. -/
lemma aeval_den_add_ne_zero {T P : BandedFamily ι κ} {A : K} {σ : ι → ℤ}
    (hT : aeval (point A σ) T.den ≠ 0) (hP : aeval (point A σ) P.den ≠ 0) :
    aeval (point A σ) (T + P).den ≠ 0 := by
  change aeval (point A σ) (T.den * P.den) ≠ 0
  rw [map_mul]
  exact mul_ne_zero hT hP

/-- A sum acts as the sum of the maps. -/
lemma ActsAt.add {T P : BandedFamily ι κ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {e : (ι → ℤ) → κ → W} {f g : W →ₗ[ℂ] W} {A : ℂ} {σ : ι → ℤ} (hf : T.ActsAt e f A σ)
    (hg : P.ActsAt e g A σ) : (T + P).ActsAt e (f + g) A σ := by
  intro hden l
  change aeval (point A σ) (T.den * P.den) ≠ 0 at hden
  rw [map_mul, mul_ne_zero_iff] at hden
  rw [LinearMap.add_apply, hf hden.1 l, hg hden.2 l]
  have hT := hden.1
  have hP := hden.2
  change _ = ∑ s ∈ T.shifts ∪ P.shifts, ∑ l' : κ,
    (aeval (point A σ) ((if s ∈ T.shifts then T.num s l l' * P.den else 0) +
      (if s ∈ P.shifts then P.num s l l' * T.den else 0)) /
        aeval (point A σ) (T.den * P.den)) • e (σ + s) l'
  simp only [map_add, add_div, add_smul, sum_add_distrib]
  congr 1
  · rw [← sum_subset subset_union_left fun s _ hs => by simp [hs]]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l' _ => ?_
    rw [if_pos hs, map_mul, map_mul, coeff]
    congr 1
    field_simp
  · rw [← sum_subset subset_union_right fun s _ hs => by simp [hs]]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l' _ => ?_
    rw [if_pos hs, map_mul, map_mul, coeff]
    congr 1
    field_simp

/-- The difference of two banded operators. -/
instance instSub : Sub (BandedFamily ι κ) := ⟨fun T P => T + -P⟩

omit [Fintype κ] in
/-- The denominator of a difference does not vanish where those of the terms do not. -/
lemma aeval_den_sub_ne_zero {T P : BandedFamily ι κ} {A : K} {σ : ι → ℤ}
    (hT : aeval (point A σ) T.den ≠ 0) (hP : aeval (point A σ) P.den ≠ 0) :
    aeval (point A σ) (T - P).den ≠ 0 :=
  aeval_den_add_ne_zero (P := -P) hT hP

/-- A difference acts as the difference of the maps. -/
lemma ActsAt.sub {T P : BandedFamily ι κ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {e : (ι → ℤ) → κ → W} {f g : W →ₗ[ℂ] W} {A : ℂ} {σ : ι → ℤ} (hf : T.ActsAt e f A σ)
    (hg : P.ActsAt e g A σ) : (T - P).ActsAt e (f - g) A σ := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [Fintype κ] in
/-- The radius of a difference is at most the larger radius. -/
lemma radius_sub_le (T P : BandedFamily ι κ) : (T - P).radius ≤ max T.radius P.radius :=
  le_of_eq Finset.sup_union

omit [Fintype κ] in
/-- The radius of a scalar is zero. -/
@[simp] lemma radius_scalar [DecidableEq κ] (m : ℤ) :
    (scalar m : BandedFamily ι κ).radius = 0 := by simp [radius, scalar]

variable [DecidableEq κ]

/-- Powers of a banded operator. -/
instance instPow : Pow (BandedFamily ι κ) ℕ := ⟨fun T n => npowRec n T⟩

/-- The radius of the `n`-th power is at most `n` times the radius. -/
lemma radius_pow_le (T : BandedFamily ι κ) (n : ℕ) : (T ^ n).radius ≤ n * T.radius := by
  induction n with
  | zero => simp [show T ^ 0 = 1 from rfl, show (1 : BandedFamily ι κ) = scalar 0 from rfl]
  | succ n ih =>
    rw [show T ^ (n + 1) = T ^ n * T from rfl, Nat.succ_mul]
    exact (radius_mul_le _ _).trans (Nat.add_le_add_right ih _)

/-- The denominator of a power does not vanish where that of the family does not within reach. -/
lemma aeval_den_pow_ne_zero {T : BandedFamily ι κ} {A : K} (hA : A ≠ 0) (n : ℕ) {σ : ι → ℤ}
    (hT : ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ n * T.radius) → aeval (point A τ) T.den ≠ 0) :
    aeval (point A σ) (T ^ n).den ≠ 0 := by
  induction n generalizing σ with
  | zero => exact aeval_den_scalar_ne_zero 0 hA σ
  | succ n ih =>
    rw [show T ^ (n + 1) = T ^ n * T from rfl]
    refine aeval_den_mul_ne_zero hA (hT σ fun i => by simp) fun s hs => ih fun τ hτ => ?_
    exact hT τ fun i => abs_sub_le_succ_mul hs i (hτ i)

/-- A power acts as the power of the map where the family acts at all points within reach. -/
lemma ActsAt.pow {T : BandedFamily ι κ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {e : (ι → ℤ) → κ → W} {f : W →ₗ[ℂ] W} {A : ℂ} (hA : A ≠ 0) (n : ℕ) {σ : ι → ℤ}
    (hf : ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ n * T.radius) → T.ActsAt e f A τ) :
    (T ^ n).ActsAt e (f ^ n) A σ := by
  induction n generalizing σ with
  | zero => simpa [show T ^ 0 = 1 from rfl] using actsAt_one e hA σ
  | succ n ih =>
    rw [show T ^ (n + 1) = T ^ n * T from rfl, pow_succ]
    refine ActsAt.mul hA (hf σ fun i => by simp) fun s hs => ih fun τ hτ => ?_
    exact hf τ fun i => abs_sub_le_succ_mul hs i (hτ i)

end BandedFamily

end Canon

end
