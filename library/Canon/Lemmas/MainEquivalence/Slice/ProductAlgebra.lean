import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Pairs of elements with a given product

For an element `s` of an algebra `R` the algebra `R[a, b]` with `a b = s` is universal for pairs
with product `s`. It is a domain if `R` is one and `s` is not zero.

## Main definitions

* `MainEquivalence.ProductAlgebra`: the algebra.
* `MainEquivalence.ProductAlgebra.lift`: the maps given by pairs.

## Main results

* `MainEquivalence.ProductAlgebra.isDomain`
-/

noncomputable section

open MvPolynomial

universe u v w

namespace MainEquivalence

variable {R : Type u} [CommRing R] (s : R)

/-- The algebra `R[a, b]`, `a b = s`. -/
abbrev ProductAlgebra : Type u :=
  MvPolynomial Bool R ⧸ Ideal.span {X true * X false - C s}

namespace ProductAlgebra

/-- The elements `a` and `b`. -/
def gen (i : Bool) : ProductAlgebra s :=
  Ideal.Quotient.mk _ (X i)

/-- The product of `a` and `b`. -/
theorem gen_mul_gen : gen s true * gen s false = algebraMap R _ s :=
  sub_eq_zero.1 ((map_sub (Ideal.Quotient.mk _) _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)))

/-- The powers of `a` and of `b`. -/
def power (n : ℤ) : ProductAlgebra s :=
  gen s true ^ n.toNat * gen s false ^ (-n).toNat

/-- Products of `a` with powers. -/
theorem gen_true_mul_power {n : ℤ} : ∃ r : R, gen s true * power s n = r • power s (n + 1) := by
  rcases le_or_gt 0 n with h | h
  · refine ⟨1, ?_⟩
    rw [one_smul, power, power, ← mul_assoc, ← pow_succ', show (n + 1).toNat = n.toNat + 1 by omega,
      show (-n).toNat = 0 by omega, show (-(n + 1)).toNat = 0 by omega]
  · refine ⟨s, ?_⟩
    rw [power, power, show (-n).toNat = (-(n + 1)).toNat + 1 by omega, show n.toNat = 0 by omega,
      show (n + 1).toNat = 0 by omega, pow_zero, one_mul, pow_succ', ← mul_assoc, gen_mul_gen,
      one_mul]
    exact (Algebra.smul_def _ _).symm

/-- Products of `b` with powers. -/
theorem gen_false_mul_power {n : ℤ} : ∃ r : R, gen s false * power s n = r • power s (n - 1) := by
  rcases le_or_gt n 0 with h | h
  · refine ⟨1, ?_⟩
    rw [one_smul, power, power, mul_left_comm, ← pow_succ',
      show (-(n - 1)).toNat = (-n).toNat + 1 by omega, show n.toNat = 0 by omega,
      show (n - 1).toNat = 0 by omega]
  · refine ⟨s, ?_⟩
    rw [power, power, show n.toNat = (n - 1).toNat + 1 by omega, show (-n).toNat = 0 by omega,
      show (-(n - 1)).toNat = 0 by omega, pow_zero, mul_one, mul_one, pow_succ', ← mul_assoc,
      mul_comm (gen s false), gen_mul_gen]
    exact (Algebra.smul_def _ _).symm

/-- The powers span the algebra. -/
theorem span_power : Submodule.span R (Set.range (power s)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : Ideal.Quotient.mk (Ideal.span {X true * X false - C s}) (C r) = r • power s 0 := by
      rw [power, neg_zero, Int.toNat_zero, pow_zero, pow_zero, one_mul]
      exact Algebra.algebraMap_eq_smul_one (A := ProductAlgebra s) r
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add p q hp hq =>
    exact (map_add (Ideal.Quotient.mk (Ideal.span {X true * X false - C s})) p q) ▸
      add_mem (hp trivial) (hq trivial)
  | mul_X p i hp =>
    have h : ∀ y ∈ Submodule.span R (Set.range (power s)), gen s i * y ∈
        Submodule.span R (Set.range (power s)) := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n, rfl⟩ := hy
        cases i
        · obtain ⟨r, hr⟩ := gen_false_mul_power s (n := n)
          exact hr ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        · obtain ⟨r, hr⟩ := gen_true_mul_power s (n := n)
          exact hr ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      | zero => simp
      | add y z _ _ hy hz => exact (mul_add (gen s i) y z) ▸ add_mem hy hz
      | smul r y _ hy => exact (mul_smul_comm r (gen s i) y) ▸ Submodule.smul_mem _ _ hy
    have h' : Ideal.Quotient.mk (Ideal.span {X true * X false - C s}) (p * X i) =
        gen s i * Ideal.Quotient.mk _ p :=
      (map_mul (Ideal.Quotient.mk _) p (X i)).trans (mul_comm _ _)
    exact h' ▸ h _ (hp trivial)

section Lift

variable {k : Type v} [CommRing k] [Algebra k R] {S : Type w} [CommRing S] [Algebra k S]
  (r : R →ₐ[k] S) {a b : S} (h : a * b = r s)

/-- The map given by a pair of elements with the right product. -/
def lift : ProductAlgebra s →ₐ[k] S :=
  Ideal.Quotient.liftₐ _ { eval₂Hom (r : R →+* S) (Bool.rec b a) with
    commutes' := fun c => (eval₂Hom_C _ _ _).trans (r.commutes c) } fun x hx => by
      refine (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_) :
        Ideal.span {X true * X false - C s} ≤ RingHom.ker (eval₂Hom (r : R →+* S)
          (Bool.rec b a))) hx
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, eval₂Hom_X', eval₂Hom_X',
        eval₂Hom_C]
      exact sub_eq_zero.2 h

/-- The values on `a` and `b`. -/
theorem lift_gen (i : Bool) : lift s r h (gen s i) = Bool.rec b a i :=
  eval₂Hom_X' _ _ i

/-- The values on `R`. -/
theorem lift_algebraMap (x : R) : lift s r h (algebraMap R _ x) = r x :=
  eval₂Hom_C _ _ x

end Lift

/-- The algebra contains `R`. -/
theorem injective_algebraMap : Function.Injective (algebraMap R (ProductAlgebra s)) :=
  Function.LeftInverse.injective (g := lift s (AlgHom.id R R) (one_mul s))
    (lift_algebraMap s _ _)

/-- The algebra is generated by `a` and `b`. -/
theorem exists_eval₂_eq (x : ProductAlgebra s) :
    ∃ q : MvPolynomial Bool R, q.eval₂ (algebraMap R _) (gen s) = x := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, (congrArg (fun f : MvPolynomial Bool R →+* ProductAlgebra s => f q)
    (MvPolynomial.ringHom_ext (f := eval₂Hom (algebraMap R (ProductAlgebra s)) (gen s))
      (g := Ideal.Quotient.mk _) (fun r => eval₂Hom_C _ _ r) fun i => eval₂Hom_X' _ _ i))⟩

/-- Maps are determined by their values on `R`, on `a` and on `b`. -/
theorem algHom_ext {k : Type v} [CommRing k] [Algebra k R] {S : Type w} [CommRing S] [Algebra k S]
    {f g : ProductAlgebra s →ₐ[k] S} (h : ∀ x, f (algebraMap R _ x) = g (algebraMap R _ x))
    (h' : ∀ i, f (gen s i) = g (gen s i)) : f = g :=
  AlgHom.ext fun x => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun f : MvPolynomial Bool R →+* S => f q) (MvPolynomial.ringHom_ext
      (f := (f : ProductAlgebra s →+* S).comp (Ideal.Quotient.mk _))
      (g := (g : ProductAlgebra s →+* S).comp (Ideal.Quotient.mk _)) h h')

/-- The map to Laurent polynomials. -/
def toLaurent : ProductAlgebra s →ₐ[R] LaurentPolynomial R :=
  lift s (Algebra.ofId R _) (a := LaurentPolynomial.T 1)
    (b := LaurentPolynomial.C s * LaurentPolynomial.T (-1)) (by
      rw [mul_left_comm, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_one]
      rfl)

/-- The images of the powers. -/
theorem toLaurent_power (n : ℤ) :
    toLaurent s (power s n) = AddMonoidAlgebra.single n (s ^ (-n).toNat) := by
  rw [power, map_mul, map_pow, map_pow, toLaurent, lift_gen, lift_gen, mul_pow, mul_left_comm,
    ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
    LaurentPolynomial.single_eq_C_mul_T]
  congr 2
  omega

/-- **The algebra is a domain** if `R` is one and `s` is not zero. -/
theorem isDomain [IsDomain R] (hs : s ≠ 0) : IsDomain (ProductAlgebra s) := by
  refine Function.Injective.isDomain (toLaurent s).toRingHom
    ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((span_power s).symm ▸ trivial : x ∈ Submodule.span R (Set.range (power s)))
  have h' : toLaurent s (c.sum fun n r => r • power s n) =
      c.sum fun n r => AddMonoidAlgebra.single n (r * s ^ (-n).toNat) := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [map_smul, toLaurent_power, AddMonoidAlgebra.smul_single, smul_eq_mul]
  have h (n : ℤ) : c n = 0 := by
    have h'' := congrArg (fun q : LaurentPolynomial R => q.coeff n) (h'.symm.trans hx)
    rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply] at h''
    have e := Finsupp.sum_eq_single (f := c) (g := fun m r =>
      (AddMonoidAlgebra.single m (r * s ^ (-m).toNat)).coeff n) n
      (fun m _ hm => Finsupp.single_eq_of_ne' hm) fun _ => by
        rw [zero_mul, AddMonoidAlgebra.single_zero]
        rfl
    exact (mul_eq_zero.1 (Finsupp.single_eq_same.symm.trans (e.symm.trans h''))).resolve_right
      (pow_ne_zero (-n).toNat hs)
  exact Finset.sum_eq_zero fun n _ => (congrArg (· • power s n) (h n)).trans (zero_smul _ _)

end ProductAlgebra

end MainEquivalence

end
