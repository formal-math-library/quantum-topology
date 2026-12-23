/-
Two generators and one relator with commutative quotient: the Fox derivatives.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# A relator of the free group on two letters with commutative quotient

The Fox derivatives of a word at a weighting of the letters by powers of `t` are read from the
action by affine maps `x ↦ t ^ w * x + d` of a ring.  If the quotient of the free group on `b`, `c`
by the relator `W` is commutative, and `b`, `c` have coprime weights `-l`, `L` and `W` has weight
zero, then the derivative by `c` is, up to a unit, the sum `1 + t + ⋯ + t ^ (l - 1)` (with `t`
inverted).  So if all letters `c` of `W` are positive, their weights are `l` consecutive integers.

## Main results

* `Manifold3.SeifertIsotopy.exists_unit_foxValue_eq`
* `Manifold3.SeifertIsotopy.laurent_eq_or_eq_neg_T_of_isUnit`
* `Manifold3.SeifertIsotopy.signedWeights_eq_consecutive`
* `Manifold3.SeifertIsotopy.weights_eq_consecutive`
* `Manifold3.SeifertIsotopy.abs_sub_mul_lt`
* `Manifold3.SeifertIsotopy.eq_one_or_neg_one_of_progression`
-/

open LaurentPolynomial Finset
open scoped commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The affine map `x ↦ u * x + a`. -/
def affinePerm (u : Rˣ) (a : R) : Equiv.Perm R :=
  (Units.mulLeft u).trans (Equiv.addRight a)

@[simp] theorem affinePerm_apply (u : Rˣ) (a x : R) : affinePerm u a x = u * x + a := rfl

/-- The weight of a word when the letter `i` weighs `w i`. -/
def wordWeight (w : ι → ℤ) : FreeGroup ι →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (w i)

@[simp] theorem wordWeight_of (w : ι → ℤ) (i : ι) :
    wordWeight w (.of i) = Multiplicative.ofAdd (w i) :=
  FreeGroup.lift_apply_of

/-- The action of words by affine maps, the letter `i` by `x ↦ t ^ w i * x + v i`. -/
def affineWord (t : Rˣ) (w : ι → ℤ) (v : ι → R) : FreeGroup ι →* Equiv.Perm R :=
  FreeGroup.lift fun i => affinePerm (t ^ w i) (v i)

/-- The value at `0` of the action of a word: linear in `v`, with the Fox derivatives at the
weights as coefficients. -/
def foxValue (t : Rˣ) (w : ι → ℤ) (v : ι → R) (g : FreeGroup ι) : R :=
  affineWord t w v g 0

variable (t : Rˣ) (w : ι → ℤ) (v : ι → R)

@[simp] theorem foxValue_one : foxValue t w v 1 = 0 := by simp [foxValue]

@[simp] theorem affineWord_of (i : ι) :
    affineWord t w v (.of i) = affinePerm (t ^ w i) (v i) :=
  FreeGroup.lift_apply_of

@[simp] theorem foxValue_of (i : ι) : foxValue t w v (.of i) = v i := by simp [foxValue]

theorem affineWord_apply (g : FreeGroup ι) (x : R) :
    affineWord t w v g x = ((t ^ (wordWeight w g).toAdd : Rˣ) : R) * x + foxValue t w v g := by
  induction g using FreeGroup.induction_on generalizing x with
  | C1 => simp
  | of i => simp
  | inv_of i _ =>
    have key : ∀ y, affineWord t w v (FreeGroup.of i)⁻¹ y
        = ((t ^ (-w i) : Rˣ) : R) * y - ((t ^ (-w i) : Rˣ) : R) * v i := fun y => by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, affineWord_of, affinePerm_apply,
        mul_sub, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_mul, one_mul, sub_add_cancel]
    rw [key, foxValue, key, map_inv, toAdd_inv, wordWeight_of, toAdd_ofAdd]
    ring
  | mul a b ha hb =>
    simp only [foxValue, map_mul, Equiv.Perm.mul_apply, toAdd_mul, zpow_add, Units.val_mul]
    rw [hb, ha, hb 0, ha (((t ^ (wordWeight w b).toAdd : Rˣ) : R) * 0 + foxValue t w v b)]
    simp only [foxValue]
    ring

theorem foxValue_mul (g h : FreeGroup ι) :
    foxValue t w v (g * h) =
      foxValue t w v g + ((t ^ (wordWeight w g).toAdd : Rˣ) : R) * foxValue t w v h := by
  rw [foxValue, map_mul, Equiv.Perm.mul_apply, affineWord_apply, add_comm]
  rfl

theorem foxValue_inv (g : FreeGroup ι) :
    foxValue t w v g⁻¹ = -((((t ^ (wordWeight w g).toAdd : Rˣ)⁻¹ : Rˣ) : R) * foxValue t w v g) := by
  have h := foxValue_mul t w v g⁻¹ g
  rw [inv_mul_cancel, foxValue_one, map_inv, toAdd_inv, zpow_neg] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The fundamental identity of the free differential calculus. -/
theorem foxValue_self (g : FreeGroup ι) :
    foxValue t w (fun i => ((t ^ w i : Rˣ) : R) - 1) g =
      ((t ^ (wordWeight w g).toAdd : Rˣ) : R) - 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp
  | inv_of i _ =>
    rw [foxValue_inv, foxValue_of, map_inv, toAdd_inv, wordWeight_of, toAdd_ofAdd, zpow_neg,
      mul_sub, mul_one, Units.inv_mul, neg_sub]
  | mul a b ha hb =>
    rw [foxValue_mul, ha, hb, map_mul, toAdd_mul, zpow_add, Units.val_mul]
    ring

/-- The derivatives are natural in the ring. -/
theorem map_foxValue {S : Type*} [CommRing S] (f : R →+* S) (g : FreeGroup ι) :
    f (foxValue t w v g) = foxValue (Units.map (f : R →* S) t) w (f ∘ v) g := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp
  | inv_of i _ =>
    simp only [foxValue_inv, map_neg, map_mul, foxValue_of, Function.comp_apply, ← map_zpow,
      ← map_inv, Units.coe_map, MonoidHom.coe_coe]
  | mul a b ha hb =>
    simp only [foxValue_mul, map_add, map_mul, ha, hb, ← map_zpow, Units.coe_map,
      MonoidHom.coe_coe]

/-- On two letters the value is linear in the values at the letters. -/
theorem foxValue_bool (w : Bool → ℤ) (v : Bool → R) (g : FreeGroup Bool) :
    foxValue t w v g = v false * foxValue t w (fun i => if i then 0 else 1) g
      + v true * foxValue t w (fun i => if i then 1 else 0) g := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => cases i <;> simp
  | inv_of i _ => cases i <;> simp [foxValue_inv, mul_comm]
  | mul a b ha hb =>
    simp only [foxValue_mul]
    rw [ha, hb]
    ring

/-- Coprime exponents of a root of one give one. -/
theorem units_eq_one_of_coprime {l L : ℕ} (h : Nat.Coprime l L) {u : Rˣ}
    (hl : ((u ^ l : Rˣ) : R) = 1) (hL : ((u ^ L : Rˣ) : R) = 1) : u = 1 := by
  have := pow_gcd_eq_one.2 ⟨(Units.ext hl : u ^ l = 1), (Units.ext hL : u ^ L = 1)⟩
  rwa [Nat.Coprime.gcd_eq_one h, pow_one] at this

/-- The geometric sums of coprime lengths generate the unit ideal. -/
theorem isCoprime_geomSum {l L : ℕ} (h : Nat.Coprime l L) (u : Rˣ) :
    IsCoprime (∑ i ∈ range l, (((u⁻¹ : Rˣ) : R)) ^ i) (∑ i ∈ range L, (u : R) ^ i) := by
  set A := ∑ i ∈ range l, (((u⁻¹ : Rˣ) : R)) ^ i
  set B := ∑ i ∈ range L, (u : R) ^ i
  set I := Ideal.span ({A, B} : Set R)
  suffices hI : (1 : R) ∈ I by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hI
    exact ⟨a, b, hab⟩
  let q := Ideal.Quotient.mk I
  set s : (R ⧸ I)ˣ := Units.map (q : R →* R ⧸ I) u
  have hA : q A = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hB : q B = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hA' : ∑ i ∈ range l, ((s⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) ^ i = 0 := by
    simpa [A, s, map_sum, map_pow] using hA
  have hB' : ∑ i ∈ range L, ((s : (R ⧸ I)ˣ) : R ⧸ I) ^ i = 0 := by
    simpa [B, s, map_sum, map_pow] using hB
  have h1 : s = 1 := by
    refine inv_eq_one.1 (units_eq_one_of_coprime h ?_ ?_)
    · have := geom_sum_mul ((s⁻¹ : (R ⧸ I)ˣ) : R ⧸ I) l
      rw [hA', zero_mul, eq_comm, sub_eq_zero] at this
      simpa using this
    · have := geom_sum_mul ((s : (R ⧸ I)ˣ) : R ⧸ I) L
      rw [hB', zero_mul, eq_comm, sub_eq_zero] at this
      rw [← Units.val_pow_eq_pow_val] at this
      rw [inv_pow, (Units.ext this : s ^ L = 1), inv_one, Units.val_one]
  simp only [h1, inv_one, Units.val_one, one_pow, sum_const, card_range, nsmul_one] at hA' hB'
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have := congrArg (fun n : ℤ => (n : R ⧸ I)) hab
  push_cast at this
  rw [hA', hB', mul_zero, mul_zero, add_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_one q).trans this.symm)

variable {W : FreeGroup Bool} {l L : ℕ}

/-- Where both derivatives of a relator with commutative quotient vanish, `t` is one. -/
theorem eq_one_of_foxValue_eq_zero (h : Nat.Coprime l L)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ Subgroup.normalClosure {W})
    (t : Rˣ) (hw : wordWeight (fun i => if i then (L : ℤ) else -(l : ℤ)) W = 1)
    (hP : foxValue t (fun i => if i then (L : ℤ) else -(l : ℤ)) (fun i => if i then 1 else 0) W = 0)
    (hQ : foxValue t (fun i => if i then (L : ℤ) else -(l : ℤ)) (fun i => if i then 0 else 1) W = 0) :
    t = 1 := by
  set w : Bool → ℤ := fun i => if i then (L : ℤ) else -(l : ℤ)
  have key : ∀ v : Bool → R,
      affineWord t w v (FreeGroup.of false) * affineWord t w v (FreeGroup.of true) =
        affineWord t w v (FreeGroup.of true) * affineWord t w v (FreeGroup.of false) := fun v => by
    have hW : W ∈ (affineWord t w v).ker := by
      ext x
      rw [affineWord_apply, hw, foxValue_bool, hP, hQ]
      simp
    have := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hW) hcomm
    rw [MonoidHom.mem_ker, map_commutatorElement] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  refine units_eq_one_of_coprime h ?_ ?_
  · have := congrArg (fun σ : Equiv.Perm R => σ 0) (key fun i => if i then 1 else 0)
    simp [w] at this
    rw [← Units.val_pow_eq_pow_val, inv_pow] at this
    rw [inv_eq_one.1 (Units.ext this : (t ^ l)⁻¹ = 1), Units.val_one]
  · have := congrArg (fun σ : Equiv.Perm R => σ 0) (key fun i => if i then 0 else 1)
    simpa [w] using this.symm

/-- **Relator with commutative quotient.** The derivative by `c` is a unit times the geometric sum
of the weight of `b`. -/
theorem exists_unit_foxValue_eq [IsDomain R] (h : Nat.Coprime l L)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ Subgroup.normalClosure {W})
    (t : Rˣ) (ht : ((t⁻¹ : Rˣ) : R) ≠ 1) (hA : ∑ i ∈ range l, (((t⁻¹ : Rˣ) : R)) ^ i ≠ 0)
    (hW : wordWeight (fun i => if i then (L : ℤ) else -(l : ℤ)) W = 1)
    (hexp : IsCoprime (foxValue (1 : ℤˣ) (fun i => if i then (L : ℤ) else -(l : ℤ))
      (fun i => if i then 1 else 0) W) (foxValue (1 : ℤˣ)
      (fun i => if i then (L : ℤ) else -(l : ℤ)) (fun i => if i then 0 else 1) W)) :
    ∃ u : Rˣ, foxValue t (fun i => if i then (L : ℤ) else -(l : ℤ))
      (fun i => if i then 1 else 0) W = u * ∑ i ∈ range l, (((t⁻¹ : Rˣ) : R)) ^ i := by
  set w : Bool → ℤ := fun i => if i then (L : ℤ) else -(l : ℤ)
  set P := foxValue t w (fun i => if i then 1 else 0) W with hPd
  set Q := foxValue t w (fun i => if i then 0 else 1) W with hQd
  set A := ∑ i ∈ range l, (((t⁻¹ : Rˣ) : R)) ^ i with hAd
  set B := ∑ i ∈ range L, (t : R) ^ i with hBd
  -- the fundamental identity
  have hfun : A * Q = (t : R) * (B * P) := by
    have := foxValue_self t w W
    rw [hW, toAdd_one, zpow_zero, Units.val_one, sub_self, foxValue_bool, ← hPd, ← hQd] at this
    simp only [w, Bool.false_eq_true, if_false, if_true, zpow_neg, zpow_natCast] at this
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← geom_sum_mul,
      ← geom_sum_mul, ← hAd, ← hBd] at this
    have e : ((t⁻¹ : Rˣ) : R) - 1 ≠ 0 := sub_ne_zero.2 ht
    apply mul_left_cancel₀ e
    linear_combination this - B * P * t.inv_mul
  have hco : IsCoprime A ((t : R) * B) :=
    (isCoprime_mul_unit_left_right t.isUnit _ _).2 (isCoprime_geomSum h t)
  obtain ⟨u, hu⟩ : A ∣ P :=
    hco.dvd_of_dvd_mul_left ⟨Q, by rw [hfun]; ring⟩
  refine ⟨(IsUnit.unit (a := u) ?_), by rw [IsUnit.unit_spec, hu, mul_comm]⟩
  -- both derivatives generate the unit ideal
  have hQ : Q = (t : R) * B * u := mul_left_cancel₀ hA (by rw [hfun, hu]; ring)
  suffices hPQ : IsCoprime P Q by
    obtain ⟨a, b, hab⟩ := hPQ
    exact IsUnit.of_mul_eq_one (a * A + b * ((t : R) * B)) (by rw [← hab, hu, hQ]; ring)
  set I := Ideal.span ({P, Q} : Set R)
  let q := Ideal.Quotient.mk I
  have hqP : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hqQ : q Q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  set s := Units.map (q : R →* R ⧸ I) t with hs
  have hev : ∀ v : Bool → ℤ, q (foxValue t w (fun i => (v i : R)) W) =
      foxValue s w (fun i => (v i : R ⧸ I)) W := fun v => by
    rw [map_foxValue]
    congr 1
  have hevP := hev fun i => if i then 1 else 0
  have hevQ := hev fun i => if i then 0 else 1
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero] at hevP hevQ
  rw [← hPd, hqP] at hevP
  rw [← hQd, hqQ] at hevQ
  have hs1 := eq_one_of_foxValue_eq_zero h hcomm s hW hevP.symm hevQ.symm
  have hcast : ∀ v : Bool → ℤ, ((foxValue (1 : ℤˣ) w v W : ℤ) : R ⧸ I) =
      foxValue s w (fun i => (v i : R ⧸ I)) W := fun v => by
    rw [hs1]
    have := map_foxValue (1 : ℤˣ) w v (Int.castRingHom (R ⧸ I)) W
    simpa [Function.comp_def] using this
  obtain ⟨a, b, hab⟩ := hexp
  have h1 := congrArg (fun n : ℤ => (n : R ⧸ I)) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, hcast, Int.cast_ite, Int.cast_zero,
    ← hevP, ← hevQ, mul_zero, add_zero] at h1
  obtain ⟨a', b', hab'⟩ := Ideal.mem_span_pair.1
    (Ideal.Quotient.eq_zero_iff_mem.1 ((map_one q).trans h1.symm) : (1 : R) ∈ I)
  exact ⟨a', b', hab'⟩

/-- A unit of the Laurent polynomials over the integers is a signed power of `T`. -/
theorem laurent_eq_or_eq_neg_T_of_isUnit {f : ℤ[T;T⁻¹]} (hf : IsUnit f) :
    ∃ k : ℤ, f = T k ∨ f = -T k := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨m, p, hp⟩ := f.exists_T_pow
  obtain ⟨n, q, hq⟩ := g.exists_T_pow
  have hpq : p * q = Polynomial.X ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, hg, one_mul, ← T_add]
    push_cast
    ring_nf
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro q hpq)
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hf' : f = p.toLaurent * T (-(m : ℤ)) := by
    rw [hp, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  refine ⟨(i : ℤ) - m, ?_⟩
  rw [hf', ← hu, map_mul, Polynomial.toLaurent_X_pow, ← hau, Polynomial.toLaurent_C,
    mul_right_comm, ← T_add, sub_eq_add_neg]
  rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp

/-- At `t = 1` the value is the weighted exponent sum. -/
theorem foxValue_one_units (w v : ι → ℤ) (g : FreeGroup ι) :
    foxValue (1 : ℤˣ) w v g = (wordWeight v g).toAdd := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp
  | inv_of i _ => simp [foxValue_inv]
  | mul a b ha hb => simp [foxValue_mul, ha, hb]

/-- The letters `c` of a spelling with their signs and weights: a positive letter weighs what
stands before it, a negative one the same and its own inverse. -/
def letterTerms (w : Bool → ℤ) : List (Bool × Bool) → List (Bool × ℤ)
  | [] => []
  | (i, s) :: xs => (if i then [(s, if s then 0 else -w i)] else []) ++
      (letterTerms w xs).map fun p => (p.1, (if s then w i else -w i) + p.2)

/-- The derivative by `c` of a spelling is the signed sum over its letters `c`. -/
theorem foxValue_mk_letterTerms (w : Bool → ℤ) (t : Rˣ) (xs : List (Bool × Bool)) :
    foxValue t w (fun i => if i then 1 else 0) (FreeGroup.mk xs) =
      ((letterTerms w xs).map fun p =>
        (if p.1 then 1 else -1) * ((t ^ p.2 : Rˣ) : R)).sum := by
  induction xs with
  | nil =>
    change foxValue t w _ 1 = _
    simp [letterTerms]
  | cons x xs ih =>
    rw [show FreeGroup.mk (x :: xs) = FreeGroup.mk [x] * FreeGroup.mk xs from rfl, foxValue_mul, ih]
    obtain ⟨i, s⟩ := x
    have hx : FreeGroup.mk [(i, s)] = if s then FreeGroup.of i else (FreeGroup.of i)⁻¹ := by
      cases s
      · exact FreeGroup.inv_mk (L := [(i, true)]) ▸ rfl
      · rfl
    rw [hx]
    cases i <;> cases s <;>
      simp [letterTerms, foxValue_inv, List.map_map, Function.comp_def, zpow_add] <;>
      (rw [← List.sum_map_mul_left]
       exact congrArg List.sum (List.map_congr_left fun p _ => by split_ifs <;> ring))

/-- The letter `c` after `pre` carries the weight of `pre`. -/
theorem mem_letterTerms (w : Bool → ℤ) (pre post : List (Bool × Bool)) :
    (true, (wordWeight w (FreeGroup.mk pre)).toAdd) ∈
      letterTerms w (pre ++ (true, true) :: post) := by
  induction pre with
  | nil =>
    change (true, (wordWeight w 1).toAdd) ∈ _
    simp [letterTerms]
  | cons x pre ih =>
    obtain ⟨i, s⟩ := x
    rw [List.cons_append, letterTerms, List.mem_append, List.mem_map]
    refine Or.inr ⟨_, ih, ?_⟩
    rw [show FreeGroup.mk ((i, s) :: pre) = FreeGroup.mk [(i, s)] * FreeGroup.mk pre from rfl,
      map_mul, toAdd_mul, wordWeight, FreeGroup.lift_mk]
    cases s <;> simp

/-- A spelling without negative `c` has no negative term. -/
theorem fst_of_mem_letterTerms (w : Bool → ℤ) {xs : List (Bool × Bool)}
    (hpos : ∀ x ∈ xs, x.1 = true → x.2 = true) : ∀ p ∈ letterTerms w xs, p.1 = true := by
  induction xs with
  | nil => simp [letterTerms]
  | cons x xs ih =>
    intro p hp
    obtain ⟨i, s⟩ := x
    rw [letterTerms, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · cases i
      · simp at hp
      · rw [if_pos rfl, List.mem_singleton] at hp
        exact hp ▸ hpos _ List.mem_cons_self rfl
    · exact ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) q hq

theorem coeff_sum_T (ks : List ℤ) (a : ℤ) :
    ((ks.map fun k => (T k : ℤ[T;T⁻¹])).sum).coeff a = ks.count a := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply, ih,
      List.count_cons]
    push_cast
    split_ifs <;> simp_all [add_comm]

theorem coeff_sum_signed_T (ps : List (Bool × ℤ)) (a : ℤ) :
    ((ps.map fun p => (if p.1 then 1 else -1) * (T p.2 : ℤ[T;T⁻¹])).sum).coeff a =
      (ps.count (true, a) : ℤ) - ps.count (false, a) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      List.count_cons, List.count_cons]
    obtain ⟨s, k⟩ := p
    cases s <;> simp [AddMonoidAlgebra.coeff_neg, T_apply] <;> split_ifs <;> simp_all <;> ring

/-- **Signed weights.** The letters `c` of a relator with commutative quotient, counted with signs
by weight, form a signed interval of `l` consecutive integers. -/
theorem signedWeights_eq_consecutive (hl : 0 < l) (h : Nat.Coprime l L)
    {xs : List (Bool × Bool)} (hxs : FreeGroup.mk xs = W)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ Subgroup.normalClosure {W})
    (hb : (wordWeight (fun i => if i then (0 : ℤ) else 1) W).toAdd = L)
    (hc : (wordWeight (fun i => if i then (1 : ℤ) else 0) W).toAdd = l) :
    ∃ a : ℤ, ∀ k : ℤ,
      ((letterTerms (fun i => if i then (L : ℤ) else -(l : ℤ)) xs).count (true, k) : ℤ) -
          (letterTerms (fun i => if i then (L : ℤ) else -(l : ℤ)) xs).count (false, k) =
        ((List.range l).map fun i : ℕ => a - i).count k := by
  set w : Bool → ℤ := fun i => if i then (L : ℤ) else -(l : ℤ)
  have hW : wordWeight w W = 1 := by
    apply Multiplicative.toAdd.injective
    rw [← foxValue_one_units w w W, foxValue_bool, foxValue_one_units, foxValue_one_units, hb, hc,
      toAdd_one]
    simp only [w, Bool.false_eq_true, if_false, if_true]
    ring
  have hP1 : foxValue (1 : ℤˣ) w (fun i => if i then 1 else 0) W = l := by
    rw [foxValue_one_units, hc]
  have hexp : IsCoprime (foxValue (1 : ℤˣ) w (fun i => if i then 1 else 0) W)
      (foxValue (1 : ℤˣ) w (fun i => if i then 0 else 1) W) := by
    rw [hP1, foxValue_one_units, hb]
    exact Nat.isCoprime_iff_coprime.2 h
  set t : (ℤ[T;T⁻¹])ˣ := (isUnit_T 1).unit with htd
  have htz : ∀ k : ℤ, ((t ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T k := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, htd, IsUnit.unit_spec, ← T_add]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Units.inv_eq_of_mul_eq_one_right
        (show (t : ℤ[T;T⁻¹]) * T (-1) = 1 by rw [htd, IsUnit.unit_spec, ← T_add]; simp), ← T_add,
        sub_eq_add_neg]
  set ks := (List.range l).map fun i : ℕ => -(i : ℤ)
  have hsum : ∑ i ∈ range l, (((t⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) ^ i =
      (ks.map fun k => (T k : ℤ[T;T⁻¹])).sum := by
    rw [show (ks.map fun k => (T k : ℤ[T;T⁻¹])) =
      (List.range l).map fun i => (((t⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) ^ i from ?_]
    · rfl
    · simp only [ks, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      rw [Function.comp_apply, ← htz, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨u, hu⟩ := exists_unit_foxValue_eq h hcomm t
    (fun e => by
      have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) e
      rw [← zpow_neg_one, htz] at this
      simp [← T_zero] at this)
    (fun e => by
      have h0 : (0 : ℤ) ∈ ks := List.mem_map.2 ⟨0, List.mem_range.2 hl, rfl⟩
      rw [← List.count_pos_iff] at h0
      have := coeff_sum_T ks 0
      rw [← hsum, e] at this
      simp at this
      omega)
    hW hexp
  obtain ⟨a, ha⟩ := laurent_eq_or_eq_neg_T_of_isUnit u.isUnit
  have hshift : T a * (ks.map fun k => (T k : ℤ[T;T⁻¹])).sum =
      (((List.range l).map fun i : ℕ => a - i).map fun k => (T k : ℤ[T;T⁻¹])).sum := by
    simp only [ks, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
    simp only [← T_add, sub_eq_add_neg]
  -- at `t = 1` the sign is positive
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have hevT : ∀ k : ℤ, ev (T k) = 1 := fun k => by simp [ev]
  have hev : ev (foxValue t w (fun i => if i then 1 else 0) W) = l := by
    rw [map_foxValue]
    refine Eq.trans ?_ hP1
    congr 1
    · ext
      simp [htd, hevT]
    · ext i
      cases i <;> simp
  rw [hsum] at hu
  have hu' := congrArg ev hu
  rw [hev, map_mul, map_list_sum, List.map_map] at hu'
  simp only [ks, Function.comp_def, hevT, List.map_map, List.map_const', List.length_range,
    List.sum_replicate, nsmul_one] at hu'
  rcases ha with ha | ha
  · refine ⟨a, fun k => ?_⟩
    rw [← coeff_sum_signed_T, ← coeff_sum_T, ← hshift, ← ha, ← hu, ← hxs, foxValue_mk_letterTerms]
    simp only [htz]
    rfl
  · rw [ha, map_neg, hevT] at hu'
    simp at hu'
    omega

/-- **Consecutive weights.** If moreover all letters `c` are positive, their weights are `l`
consecutive integers. -/
theorem weights_eq_consecutive (hl : 0 < l) (h : Nat.Coprime l L) {xs : List (Bool × Bool)}
    (hxs : FreeGroup.mk xs = W) (hpos : ∀ x ∈ xs, x.1 = true → x.2 = true)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ Subgroup.normalClosure {W})
    (hb : (wordWeight (fun i => if i then (0 : ℤ) else 1) W).toAdd = L)
    (hc : (wordWeight (fun i => if i then (1 : ℤ) else 0) W).toAdd = l) :
    ∃ a : ℤ, ((letterTerms (fun i => if i then (L : ℤ) else -(l : ℤ)) xs).map Prod.snd).Perm
      ((List.range l).map fun i : ℕ => a - i) := by
  obtain ⟨a, ha⟩ := signedWeights_eq_consecutive hl h hxs hcomm hb hc
  refine ⟨a, List.perm_iff_count.2 fun k => ?_⟩
  set ps := letterTerms (fun i => if i then (L : ℤ) else -(l : ℤ)) xs
  have hp : ∀ p ∈ ps, p.1 = true := fst_of_mem_letterTerms _ hpos
  have h0 : ps.count (false, k) = 0 :=
    List.count_eq_zero.2 fun hm => Bool.noConfusion (hp _ hm)
  have h1 : (ps.map Prod.snd).count k = ps.count (true, k) := by
    rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
    refine List.countP_congr fun p hm => ?_
    obtain ⟨s, j⟩ := p
    obtain rfl : s = true := hp _ hm
    simp
  have := ha k
  omega

/-- The weight of a spelling in `b` alone is that of `b` times the exponent. -/
theorem wordWeight_mk_of_forall_fst_false (w : Bool → ℤ) {mid : List (Bool × Bool)}
    (hmid : ∀ x ∈ mid, x.1 = false) :
    (wordWeight w (FreeGroup.mk mid)).toAdd =
      w false * (wordWeight (fun i => if i then (0 : ℤ) else 1) (FreeGroup.mk mid)).toAdd := by
  induction mid with
  | nil =>
    change (wordWeight w 1).toAdd = w false * (wordWeight _ 1).toAdd
    simp
  | cons x mid ih =>
    obtain ⟨i, s⟩ := x
    obtain rfl : i = false := hmid _ List.mem_cons_self
    simp only [show FreeGroup.mk ((false, s) :: mid) =
      FreeGroup.mk [(false, s)] * FreeGroup.mk mid from rfl, map_mul, toAdd_mul,
      ih fun y hy => hmid y (List.mem_cons_of_mem _ hy), mul_add]
    cases s <;> simp [wordWeight, FreeGroup.lift_mk]

/-- **No returns.** If all letters `c` are positive, two consecutive ones enclose a multiple `n` of
`b` with `|L - l n| < l`: so `n` rounds `L / l` down or up and is not negative. -/
theorem abs_sub_mul_lt (hl : 0 < l) (h : Nat.Coprime l L) {pre mid post : List (Bool × Bool)}
    (hxs : FreeGroup.mk (pre ++ (true, true) :: (mid ++ (true, true) :: post)) = W)
    (hpos : ∀ x ∈ pre ++ (true, true) :: (mid ++ (true, true) :: post), x.1 = true → x.2 = true)
    (hmid : ∀ x ∈ mid, x.1 = false)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ Subgroup.normalClosure {W})
    (hb : (wordWeight (fun i => if i then (0 : ℤ) else 1) W).toAdd = L)
    (hc : (wordWeight (fun i => if i then (1 : ℤ) else 0) W).toAdd = l) :
    |(L : ℤ) - l * (wordWeight (fun i => if i then (0 : ℤ) else 1) (FreeGroup.mk mid)).toAdd|
      < l := by
  set w : Bool → ℤ := fun i => if i then (L : ℤ) else -(l : ℤ)
  set xs := pre ++ (true, true) :: (mid ++ (true, true) :: post) with hxd
  set k := (wordWeight w (FreeGroup.mk pre)).toAdd
  set n := (wordWeight (fun i => if i then (0 : ℤ) else 1) (FreeGroup.mk mid)).toAdd
  obtain ⟨a, ha⟩ := weights_eq_consecutive hl h hxs hpos hcomm hb hc
  have m1 : (true, k) ∈ letterTerms w xs := mem_letterTerms w pre _
  have m2 : (true, (wordWeight w (FreeGroup.mk (pre ++ (true, true) :: mid))).toAdd) ∈
      letterTerms w xs := by
    have := mem_letterTerms w (pre ++ (true, true) :: mid) post
    rwa [List.append_assoc, List.cons_append] at this
  have hmid' : (wordWeight w (FreeGroup.mk mid)).toAdd = -(l : ℤ) * n :=
    wordWeight_mk_of_forall_fst_false w hmid
  have hk : (wordWeight w (FreeGroup.mk (pre ++ (true, true) :: mid))).toAdd =
      k + ((L : ℤ) - l * n) := by
    rw [← FreeGroup.mul_mk, show FreeGroup.mk ((true, true) :: mid) =
      FreeGroup.mk [(true, true)] * FreeGroup.mk mid from rfl]
    simp only [map_mul, toAdd_mul, hmid']
    simp [k, wordWeight, FreeGroup.lift_mk, w]
    ring
  rw [hk] at m2
  obtain ⟨i, hi, e1⟩ := List.mem_map.1 (ha.mem_iff.1 (List.mem_map.2 ⟨_, m1, rfl⟩))
  obtain ⟨j, hj, e2⟩ := List.mem_map.1 (ha.mem_iff.1 (List.mem_map.2 ⟨_, m2, rfl⟩))
  rw [List.mem_range] at hi hj
  simp only at e1 e2
  rw [abs_lt]
  omega

/-- **Progression and interval.** An arithmetic progression modulo `L` of length prime to `L` that
runs through an interval, with multiplicities, has step `±1` or length `±1` modulo `L`. -/
theorem eq_one_or_neg_one_of_progression {L l : ℕ} [Fact (1 < L)] (h : Nat.Coprime l L)
    {s a : ZMod L} (hs : IsUnit s)
    (H : ((List.range l).map fun g : ℕ => (g : ZMod L) * s).Perm
      ((List.range l).map fun i : ℕ => a - i)) :
    (l : ZMod L) = 1 ∨ (l : ZMod L) = -1 ∨ s = 1 ∨ s = -1 := by
  have hl : IsUnit (l : ZMod L) := (ZMod.isUnit_iff_coprime l L).2 h
  set M : Multiset (ZMod L) := ↑((List.range l).map fun g : ℕ => (g : ZMod L) * s) with hMd
  have hM : M = ↑((List.range l).map fun i : ℕ => a - i) := Multiset.coe_eq_coe.2 H
  have hstep : ∀ f : ℕ → ZMod L, (((List.range l).map fun i => f (i + 1) : List (ZMod L)) :
      Multiset (ZMod L)) + {f 0} = (((List.range l).map f : List (ZMod L)) :
      Multiset (ZMod L)) + {f l} := fun f => by
    have h1 := congrArg (List.map f) (List.range_succ_eq_map (n := l))
    rw [List.range_succ, List.map_append, List.map_singleton, List.map_cons, List.map_map] at h1
    rw [add_comm, Multiset.singleton_add, Multiset.cons_coe, ← Multiset.coe_singleton,
      Multiset.coe_add, Multiset.coe_eq_coe, h1]
    rfl
  have h1 : M.map (· + s) + {0} = M + {(l : ZMod L) * s} := by
    simpa [hMd, List.map_map, Function.comp_def, add_mul] using hstep fun g => (g : ZMod L) * s
  have h2 : M.map (· - 1) + {a} = M + {a - l} := by
    rw [hM]
    simpa [List.map_map, Function.comp_def, sub_add_eq_sub_sub] using hstep fun i => a - (i : ZMod L)
  have e1 := congrArg (Multiset.map (· - 1)) h1
  have e2 := congrArg (Multiset.map (· + s)) h2
  simp only [Multiset.map_add, Multiset.map_map, Multiset.map_singleton, zero_sub,
    Function.comp_def] at e1 e2
  simp only [show ∀ x : ZMod L, x + s - 1 = x - 1 + s from fun x => by ring] at e1
  set N := M.map fun x => x - 1 + s
  have key : ({a - (l : ZMod L)} + {(l : ZMod L) * s - 1} + {a + s} + {0} : Multiset (ZMod L)) =
      {-1} + {a} + {a - l + s} + {(l : ZMod L) * s} := by
    apply add_left_cancel (a := M)
    calc M + ({a - (l : ZMod L)} + {(l : ZMod L) * s - 1} + {a + s} + {0})
        = (M + {a - (l : ZMod L)}) + {(l : ZMod L) * s - 1} + {a + s} + {0} := by abel
      _ = (M.map (· - 1) + {(l : ZMod L) * s - 1}) + {a} + {a + s} + {0} := by rw [← h2]; abel
      _ = (N + {a + s}) + {-1} + {a} + {0} := by rw [← e1]; abel
      _ = (M.map (· + s) + {0}) + {a - (l : ZMod L) + s} + {-1} + {a} := by rw [e2]; abel
      _ = M + ({-1} + {a} + {a - l + s} + {(l : ZMod L) * s}) := by rw [h1]; abel
  have h0 : (0 : ZMod L) ∈ ({-1} + {a} + {a - l + s} + {(l : ZMod L) * s} : Multiset (ZMod L)) :=
    key ▸ by simp
  simp only [Multiset.mem_add, Multiset.mem_singleton] at h0
  rcases h0 with ((h0 | h0) | h0) | h0
  · exact absurd (neg_eq_zero.1 h0.symm) one_ne_zero
  · subst h0
    simp only [zero_sub, zero_add] at key
    have key' : ({-(l : ZMod L)} + {(l : ZMod L) * s - 1} + {s} : Multiset (ZMod L)) =
        {-1} + {-(l : ZMod L) + s} + {(l : ZMod L) * s} := by
      apply add_right_cancel (b := {(0 : ZMod L)})
      rw [key]
      abel
    have hs' : s ∈ ({-1} + {-(l : ZMod L) + s} + {(l : ZMod L) * s} : Multiset (ZMod L)) :=
      key' ▸ by simp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hs'
    rcases hs' with (hs' | hs') | hs'
    · exact Or.inr (Or.inr (Or.inr hs'))
    · exact absurd (neg_eq_zero.1 (add_eq_right.1 hs'.symm)) hl.ne_zero
    · exact Or.inl (hs.mul_right_cancel (by rw [one_mul, ← hs']))
  · obtain rfl : a = (l : ZMod L) - s := by linear_combination -h0
    simp only [sub_add_cancel, show (l : ZMod L) - s - l = -s by ring,
      neg_add_cancel] at key
    have key' : ({-s} + {(l : ZMod L) * s - 1} + {(l : ZMod L)} : Multiset (ZMod L)) =
        {-1} + {(l : ZMod L) - s} + {(l : ZMod L) * s} := by
      apply add_right_cancel (b := {(0 : ZMod L)})
      rw [key]
      abel
    have hl' : (l : ZMod L) ∈ ({-1} + {(l : ZMod L) - s} + {(l : ZMod L) * s} :
        Multiset (ZMod L)) := key' ▸ by simp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hl'
    rcases hl' with (hl' | hl') | hl'
    · exact Or.inr (Or.inl hl')
    · exact absurd (sub_eq_self.1 hl'.symm) hs.ne_zero
    · exact Or.inr (Or.inr (Or.inl (hl.mul_left_cancel (by rw [mul_one, ← hl']))))
  · exact absurd h0.symm (hl.mul hs).ne_zero

end Manifold3.SeifertIsotopy
