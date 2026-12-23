/-
Determinants that are seen modulo `p` are seen at almost all characters.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.Arithmetic
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants seen modulo `p`

For `N` a power of the prime `p`, an element of `ℤ[ℤ/N × ℤ]` which is not zero in the rational
functions over `𝔽_p` is not zero at `(ξ, ω)` for every `N`-th root of unity `ξ` and all but
finitely many `ω`.  A matrix whose sums over `ℤ/N` are, modulo `p`, a diagonal of units times one
polynomial that is not zero modulo `p` has such a determinant.

## Main results

* `FarTopology.CG.residueHom_det_ne_zero`: the determinant.
* `FarTopology.CG.exists_polynomial_lift_ne_zero`: almost all characters.
-/

open Polynomial LaurentPolynomial
open scoped LaurentPolynomial Polynomial

noncomputable section

namespace FarTopology.CG

variable (N p : ℕ) [Fact p.Prime] [NeZero N]

/-- The sums over `ℤ/N` of the coefficients. -/
def fibreSum (f : MonoidAlgebra ℤ (Values N)) (a : ℤ) : ℤ :=
  ∑ c : ZMod N, f.coeff (Multiplicative.ofAdd (c, a))

/-- The polynomial of the coefficients of one degree. -/
def fibrePolynomial (f : MonoidAlgebra ℤ (Values N)) (a : ℤ) : ℤ[X] :=
  ∑ c : ZMod N, Polynomial.C (f.coeff (Multiplicative.ofAdd (c, a))) * Polynomial.X ^ c.val

/-- The image modulo `p` in terms of the sums over `ℤ/N`. -/
theorem residueHom_eq_sum (f : MonoidAlgebra ℤ (Values N)) (J : Finset ℤ)
    (hJ : ∀ g ∈ f.coeff.support, (Multiplicative.toAdd g).2 ∈ J) :
    residueHom N p f = ∑ a ∈ J, (fibreSum N f a : RatFunc (ZMod p)) * RatFunc.X ^ a := by
  classical
  conv_lhs => rw [← f.sum_coeff_single]
  rw [Finsupp.sum, map_sum]
  simp only [residueHom_single, fibreSum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun g _ _ => Multiplicative.toAdd g)
    (fun g hg _ => Finset.mem_product.2 ⟨Finset.mem_univ _, hJ g hg⟩)
    (fun _ _ _ _ _ _ h => Multiplicative.toAdd.injective h)
    (fun q _ hne => ⟨Multiplicative.ofAdd q, ?_, by simpa using hne, rfl⟩)
    (fun g _ _ => rfl)
  rw [Finsupp.mem_support_iff]
  intro h0
  exact hne (by simp [h0])

/-- The image modulo `p` of an element with sums congruent to a polynomial. -/
theorem residueHom_eq_of_fibreSum (f : MonoidAlgebra ℤ (Values N)) (P : ℤ[X]) (u : ℤ)
    (h : ∀ a : ℤ, (p : ℤ) ∣ fibreSum N f a - u * if 0 ≤ a then P.coeff a.toNat else 0) :
    residueHom N p f = (u : RatFunc (ZMod p)) *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (P.map (Int.castRingHom (ZMod p))) := by
  classical
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  set J := f.coeff.support.image (fun g => (Multiplicative.toAdd g).2) ∪
    (Finset.range (P.natDegree + 1)).map emb
  rw [residueHom_eq_sum N p f J fun g hg =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (fun g => (Multiplicative.toAdd g).2) hg)]
  have hcast : ∀ a, (fibreSum N f a : RatFunc (ZMod p)) =
      ((u * if 0 ≤ a then P.coeff a.toNat else 0 : ℤ) : RatFunc (ZMod p)) := fun a => by
    rw [← map_intCast (algebraMap (ZMod p) (RatFunc (ZMod p))),
      ← map_intCast (algebraMap (ZMod p) (RatFunc (ZMod p))),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2]
    rw [← dvd_neg, neg_sub]
    exact h a
  simp only [hcast, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  refine congrArg _ ?_
  rw [← Finset.sum_subset (Finset.subset_union_right
      (s₁ := f.coeff.support.image fun g => (Multiplicative.toAdd g).2)) fun a _ ha => ?_]
  · rw [Finset.sum_map, ← Polynomial.sum_C_mul_X_pow_eq (P.map (Int.castRingHom (ZMod p))),
      Polynomial.sum_over_range' _ (fun n => by simp) _
        ((Polynomial.natDegree_map_le).trans_lt (Nat.lt_succ_self _)), map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    show (((if (0 : ℤ) ≤ (n : ℤ) then P.coeff (n : ℤ).toNat else 0 : ℤ) : RatFunc (ZMod p)) *
      RatFunc.X ^ (n : ℤ)) = _
    rw [if_pos (Int.natCast_nonneg n), Int.toNat_natCast, zpow_natCast, map_mul, map_pow,
      RatFunc.algebraMap_X, Polynomial.coeff_map, eq_intCast,
      map_intCast (Polynomial.C : ZMod p →+* (ZMod p)[X]), map_intCast]
  · by_cases h0 : 0 ≤ a
    · rw [if_pos h0, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · by_contra hle
        exact ha (Finset.mem_map.2 ⟨a.toNat, Finset.mem_range.2 (by omega),
          Int.toNat_of_nonneg h0⟩)
    · simp [if_neg h0]

/-- **The determinant modulo `p`.**  If the sums over `ℤ/N` are a diagonal of units times one
polynomial, the determinant is not zero modulo `p`. -/
theorem residueHom_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι (MonoidAlgebra ℤ (Values N))) {P : ℤ[X]}
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) {u : ι → ℤ} (hu : ∀ i, ¬(p : ℤ) ∣ u i)
    (hd : ∀ i a, (p : ℤ) ∣ fibreSum N (F i i) a - u i * if 0 ≤ a then P.coeff a.toNat else 0)
    (ho : ∀ i j a, i ≠ j → (p : ℤ) ∣ fibreSum N (F i j) a) :
    residueHom N p F.det ≠ 0 := by
  rw [RingHom.map_det, show (residueHom N p).mapMatrix F = Matrix.diagonal fun i =>
      (u i : RatFunc (ZMod p)) *
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (P.map (Int.castRingHom (ZMod p))) from ?_,
    Matrix.det_diagonal]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero ?_ ?_
    · rw [← map_intCast (algebraMap (ZMod p) (RatFunc (ZMod p)))]
      exact fun h => hu i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((map_eq_zero _).1 h))
    · exact RatFunc.algebraMap_ne_zero hP
  · ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, residueHom_eq_of_fibreSum N p _ P (u i) (hd i)]
    · rw [Matrix.diagonal_apply_ne _ hij, residueHom_eq_of_fibreSum N p _ 0 0
        fun a => by simpa using ho i j a hij]
      simp

/-- A root of unity of prime power order is one modulo the prime. -/
theorem aeval_one_eq_zero_of_aeval_eq_zero {α : ℕ} {ξ : ℂ} (hξ : ξ ^ p ^ α = 1) {g : ℤ[X]}
    (h : Polynomial.aeval ξ g = 0) : Polynomial.aeval (1 : ZMod p) g = 0 := by
  obtain ⟨β, -, hβ⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (orderOf_dvd_of_pow_eq_one hξ)
  have hpos : 0 < p ^ β := pow_pos (Fact.out : p.Prime).pos β
  have hprim : IsPrimitiveRoot ξ (p ^ β) := hβ ▸ IsPrimitiveRoot.orderOf ξ
  obtain ⟨g', hg⟩ := (minpoly.isIntegrallyClosed_dvd_iff (hprim.isIntegral hpos) _).1 h
  rw [hg, map_mul, ← Polynomial.cyclotomic_eq_minpoly hprim hpos]
  cases β with
  | zero => simp [pow_zero, Polynomial.cyclotomic_one]
  | succ β =>
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic,
      Polynomial.eval_one_cyclotomic_prime_pow β, ZMod.natCast_self, zero_mul]

/-- The character of `ℤ/N × ℤ` with given values at the generators. -/
def valuesChar {R : Type*} [CommRing R] (ξ : R) (hξ : ξ ^ N = 1) (ω : Rˣ) : Values N →* R where
  toFun g := ξ ^ (Multiplicative.toAdd g).1.val * ((ω ^ (Multiplicative.toAdd g).2 : Rˣ) : R)
  map_one' := by simp
  map_mul' g h := by
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, ← pow_eq_pow_mod _ hξ, pow_add,
      zpow_add, Units.val_mul]
    ring

/-- **Almost all characters.**  What is not zero modulo `p` is not zero at `(ξ, ω)` for all `N`-th
roots of unity `ξ` and all `ω` off the zeros of one polynomial. -/
theorem exists_polynomial_lift_ne_zero {α : ℕ} (hN : N = p ^ α)
    {f : MonoidAlgebra ℤ (Values N)} (hf : residueHom N p f ≠ 0) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ (ξ : ℂ) (hξ : ξ ^ N = 1) (ω : ℂˣ), Q.eval (ω : ℂ) ≠ 0 →
      MonoidAlgebra.lift ℤ ℂ (Values N) (valuesChar N ξ hξ ω) f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, Polynomial.aeval (1 : ZMod p) (fibrePolynomial N f a) ≠ 0 := by
    by_contra! h
    refine hf ?_
    rw [residueHom_eq_sum N p f (f.coeff.support.image fun g => (Multiplicative.toAdd g).2)
      fun g hg => Finset.mem_image_of_mem (fun g => (Multiplicative.toAdd g).2) hg]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 := h a
    simp only [fibrePolynomial, map_sum, map_mul, map_pow, Polynomial.aeval_X,
      one_pow, mul_one, eq_intCast, map_intCast] at h1
    rw [← map_intCast (algebraMap (ZMod p) (RatFunc (ZMod p))), fibreSum, Int.cast_sum, h1,
      map_zero, zero_mul]
  let ξ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hξ₀ : IsPrimitiveRoot ξ₀ N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hpow : ∀ c : ℕ, (ξ₀ ^ c) ^ N = 1 := fun c => by
    rw [← pow_mul, mul_comm, pow_mul, hξ₀.pow_eq_one, one_pow]
  -- the Laurent polynomial of one root of unity
  let χ : ℕ → Values N →* ℂ[T;T⁻¹] := fun c =>
    { toFun := fun g => LaurentPolynomial.C ((ξ₀ ^ c) ^ (Multiplicative.toAdd g).1.val) *
        LaurentPolynomial.T (Multiplicative.toAdd g).2
      map_one' := by simp
      map_mul' := fun g h => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, ← pow_eq_pow_mod _ (hpow c),
          pow_add, map_mul, LaurentPolynomial.T_add]
        ring }
  let G : ℕ → ℂ[T;T⁻¹] := fun c => MonoidAlgebra.lift ℤ ℂ[T;T⁻¹] (Values N) (χ c) f
  have hcoeff : ∀ c, (G c).coeff a = Polynomial.aeval (ξ₀ ^ c) (fibrePolynomial N f a) :=
    fun c => by
    simp only [G]
    refine MonoidAlgebra.induction_linear (motive := fun f =>
      (MonoidAlgebra.lift ℤ ℂ[T;T⁻¹] (Values N) (χ c) f).coeff a =
        Polynomial.aeval (ξ₀ ^ c) (fibrePolynomial N f a)) f (by simp [fibrePolynomial]) ?_ ?_
    · intro f g hf hg
      simp only [fibrePolynomial] at hf hg ⊢
      simp [hf, hg, add_mul, Finset.sum_add_distrib]
    · intro g n
      obtain ⟨⟨x, i⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      rw [MonoidAlgebra.lift_single, show χ c (Multiplicative.ofAdd (x, i)) =
        AddMonoidAlgebra.single i ((ξ₀ ^ c) ^ x.val) from
          (LaurentPolynomial.single_eq_C_mul_T _ _).symm]
      simp only [fibrePolynomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, map_sum,
        map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      by_cases hij : i = a
      · subst hij
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
        simp
      · simp [hij]
  have hG : ∀ c, G c ≠ 0 := fun c h0 => ha <| aeval_one_eq_zero_of_aeval_eq_zero p
    (ξ := ξ₀ ^ c) (α := α) (by rw [← hN]; exact hpow c) (by rw [← hcoeff, h0]; rfl)
  choose n P hP using fun c => LaurentPolynomial.exists_T_pow (G c)
  refine ⟨∏ c ∈ Finset.range N, P c, Finset.prod_ne_zero_iff.2 fun c _ h0 => hG c ?_,
    fun ξ hξ ω hω h0 => ?_⟩
  · have h1 := hP c
    rw [h0, map_zero, zero_eq_mul] at h1
    exact h1.resolve_right (LaurentPolynomial.isUnit_T (R := ℂ) (n c : ℤ)).ne_zero
  · obtain ⟨c, hc, rfl⟩ := hξ₀.eq_pow_of_pow_eq_one hξ
    refine hω ?_
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 hc) ?_
    have heval : LaurentPolynomial.eval₂ (RingHom.id ℂ) ω (G c) =
        MonoidAlgebra.lift ℤ ℂ (Values N) (valuesChar N (ξ₀ ^ c) hξ ω) f := by
      simp only [G]
      refine MonoidAlgebra.induction_linear (motive := fun f =>
        LaurentPolynomial.eval₂ (RingHom.id ℂ) ω
            (MonoidAlgebra.lift ℤ ℂ[T;T⁻¹] (Values N) (χ c) f) =
          MonoidAlgebra.lift ℤ ℂ (Values N) (valuesChar N (ξ₀ ^ c) hξ ω) f) f (by simp)
        (fun f g hf hg => by simp only [map_add, hf, hg]) fun g n => ?_
      rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, map_zsmul]
      simp [χ, valuesChar]
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) ω) (hP c)
    rw [map_mul, heval, h0, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h1
    rw [← Polynomial.eval₂_id]
    exact h1

end FarTopology.CG
