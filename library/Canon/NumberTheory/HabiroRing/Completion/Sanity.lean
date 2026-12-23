/-
Tests for the evaluation map of the Habiro ring at all roots of unity and for its Taylor
expansions.
-/
import Canon.NumberTheory.HabiroRing.Completion
import Canon.HabiroRing.Taylor
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.Injective
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tests for `HabiroRing.evalRootsOfUnity` and `HabiroRing.taylorExpansion`

The ring `HabiroRing` is, as a subring of the product of the rings `ℤ[q]/((q)_n)`, the ring
`HabiroRingB`; `toB` is this identification.  Through it the evaluation map and the Taylor
expansions of this folder are the maps `HabiroRingB.eval` and `HabiroRingB.taylor`, and the
theorems about those (values on polynomials, injectivity, a series that is no expansion) are
carried over, next to values computed here.
-/

noncomputable section

open Polynomial HabiroRing

namespace HabiroRing.CompletionSanity

/-! ### The two Habiro rings -/

/-- The identification of `HabiroRing` with `HabiroRingB`: the two are the same subring of the
product of the rings `ℤ[q]/((q)_n)`, and the map is the identity on families of residues. -/
def toB : HabiroRing ≃+* HabiroRingB :=
  RingEquiv.subringCongr (rfl : cyclotomicCompletionSubring ℤ = HabiroRingB)

/-- `toB` does not change the residue modulo `(q)_n`. -/
theorem proj_toB (f : HabiroRing) (n : ℕ) : HabiroRingB.proj n (toB f) = f.1 n :=
  rfl

/-- `toB` is compatible with the maps from `ℤ[q]`. -/
theorem toB_toCyclotomicCompletion (p : ℤ[X]) :
    toB (toCyclotomicCompletion ℤ p) = HabiroRingB.ofPolynomial p :=
  rfl

/-- The element `∑ₙ (q)_n` of the Habiro ring, which is not a polynomial: its residue modulo
`(q)_n` is the class of `∑_{k < n} (q)_k`. -/
def sumQPochhammer : HabiroRing :=
  ⟨fun n => Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, qPochhammer ℤ k), fun m n h => by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_range_add_sum_Ico _ h,
      add_sub_cancel_left]
    exact sum_mem fun k hk => Ideal.mem_span_singleton.mpr <|
      Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.range_subset_range.2 (Finset.mem_Ico.mp hk).1)⟩

/-- `sumQPochhammer` is the element `∑ₙ 1 · (q)_n` of `HabiroRingB`. -/
theorem toB_sumQPochhammer : toB sumQPochhammer = HabiroRingB.ofSeries fun _ => 1 := by
  refine HabiroRingB.ext fun n => ?_
  rw [HabiroRingB.proj_ofSeries, proj_toB]
  simp only [one_mul]
  rfl

/-- The underlying complex number of a root of unity has finite order, equal to the order of
the root of unity. -/
theorem orderOf_val (ζ : CommGroup.torsion ℂˣ) :
    orderOf (((ζ : ℂˣ) : ℂ)) = orderOf (ζ : ℂˣ) :=
  orderOf_units

/-- The underlying complex number of a root of unity has finite order. -/
theorem isOfFinOrder_val (ζ : CommGroup.torsion ℂˣ) : IsOfFinOrder (((ζ : ℂˣ) : ℂ)) := by
  rw [← orderOf_pos_iff, orderOf_val]
  exact (ζ.2 : IsOfFinOrder (ζ : ℂˣ)).orderOf_pos

/-- The generator `ξ` of `ℤ[ξ]` has the order of the root of unity `ξ`. -/
theorem orderOf_rootOfUnityGen (ξ : CommGroup.torsion ℂˣ) :
    orderOf (rootOfUnityGen ξ) = orderOf (ξ : ℂˣ) := by
  rw [← orderOf_units (y := (ξ : ℂˣ)),
    ← orderOf_injective (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}).val.toRingHom.toMonoidHom
      Subtype.val_injective (rootOfUnityGen ξ)]
  rfl

/-- The generator `ξ` of `ℤ[ξ]` has finite order. -/
theorem isOfFinOrder_rootOfUnityGen (ξ : CommGroup.torsion ℂˣ) :
    IsOfFinOrder (rootOfUnityGen ξ) := by
  rw [← orderOf_pos_iff, orderOf_rootOfUnityGen]
  exact (ξ.2 : IsOfFinOrder (ξ : ℂˣ)).orderOf_pos

/-- The root of unity `-1`. -/
def minusOne : CommGroup.torsion ℂˣ :=
  ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩⟩

/-- The root of unity given by a complex number `z` of finite multiplicative order; its
underlying complex number is `z`. -/
def ofComplex (z : ℂ) (hz : IsOfFinOrder z) : CommGroup.torsion ℂˣ :=
  ⟨hz.isUnit.unit, by
    obtain ⟨n, hn, hzn⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨n, hn, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hzn]; rfl)⟩⟩

/-! ### The evaluation map `ev : ℤ[q]^ → ℂ^Z` -/

/-- The value of `ev(f)` at a root of unity `ζ` is `ev_ζ(f)`, an element of `ℤ[ζ]`, seen as a
complex number. -/
theorem evalRootsOfUnity_apply (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) :
    evalRootsOfUnity f ζ =
      ((evalRootOfUnity ζ f : Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) : ℂ) :=
  rfl

/-- `ev_ζ(f)` is computed from the residue of `f` modulo `(q)_n` for `n = ord ζ`: it is `p(ζ)`,
in `ℤ[ζ]`, for any polynomial `p` in that residue class. -/
theorem evalRootOfUnity_eq_aeval (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) (p : ℤ[X])
    (hp : f.1 (orderOf (ζ : ℂˣ)) = Ideal.Quotient.mk _ p) :
    evalRootOfUnity ζ f = aeval (rootOfUnityGen ζ) p := by
  unfold evalRootOfUnity
  rw [RingHom.comp_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype, hp,
    Ideal.Quotient.lift_mk]
  rfl

/-- The value of `ev(f)` at `ζ` is computed from the residue of `f` modulo `(q)_n` for
`n = ord ζ`: it is `p(ζ)` for any polynomial `p` in that residue class. -/
theorem evalRootsOfUnity_eq_aeval (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) (p : ℤ[X])
    (hp : f.1 (orderOf (ζ : ℂˣ)) = Ideal.Quotient.mk _ p) :
    evalRootsOfUnity f ζ = aeval ((ζ : ℂˣ) : ℂ) p := by
  show ((evalRootOfUnity ζ f : Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) : ℂ) = _
  rw [evalRootOfUnity_eq_aeval f ζ p hp, aeval_subalgebra_coe]
  rfl

/-- Link. Through the identification `toB`, the value of `ev(f)` at `ζ` is the evaluation
`HabiroRingB.eval` at the complex number `ζ`. -/
theorem evalRootsOfUnity_eq_eval (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) :
    evalRootsOfUnity f ζ =
      HabiroRingB.eval (((ζ : ℂˣ) : ℂ)) (isOfFinOrder_val ζ) (toB f) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (orderOf (ζ : ℂˣ)))
  rw [evalRootsOfUnity_eq_aeval f ζ p hp.symm,
    HabiroRingB.eval_eq_aeval (isOfFinOrder_val ζ) (n := orderOf (ζ : ℂˣ))
      (by rw [orderOf_val]) (x := toB f) (p := p) hp.symm]

/-- Value. On a polynomial `p`, `ev` gives the function `ζ ↦ p(ζ)`. -/
theorem evalRootsOfUnity_toCyclotomicCompletion (p : ℤ[X]) (ζ : CommGroup.torsion ℂˣ) :
    evalRootsOfUnity (toCyclotomicCompletion ℤ p) ζ = aeval ((ζ : ℂˣ) : ℂ) p :=
  evalRootsOfUnity_eq_aeval _ ζ p rfl

/-- Value. `ev(q)` takes the value `i` at the root of unity `i`, not its inverse `-i`. -/
theorem evalRootsOfUnity_X_of_val_eq_I : ∀ ζ : CommGroup.torsion ℂˣ,
    ((ζ : ℂˣ) : ℂ) = Complex.I →
    evalRootsOfUnity (toCyclotomicCompletion ℤ X) ζ = Complex.I ∧
      evalRootsOfUnity (toCyclotomicCompletion ℤ X) ζ ≠ -Complex.I := by
  intro ζ h
  rw [evalRootsOfUnity_toCyclotomicCompletion, aeval_X, h]
  refine ⟨rfl, fun h' => ?_⟩
  have := congrArg Complex.im h'
  norm_num at this

/-- Value. `ev((q)_n)` vanishes at every root of unity of order at most `n`, `n ≥ 1`. -/
theorem evalRootsOfUnity_qPochhammer_eq_zero (ζ : CommGroup.torsion ℂˣ) {n : ℕ}
    (hn : orderOf (ζ : ℂˣ) ≤ n) :
    evalRootsOfUnity (toCyclotomicCompletion ℤ (qPochhammer ℤ n)) ζ = 0 := by
  rw [evalRootsOfUnity_eq_eval, toB_toCyclotomicCompletion, HabiroRingB.eval_ofPolynomial]
  exact HabiroRingB.aeval_qPochhammer_eq_zero (orderOf_pos_iff.mpr (isOfFinOrder_val ζ))
    (by rw [orderOf_val]; exact hn) (pow_orderOf_eq_one _)

/-- Value on an element that is not a polynomial: `ev(∑ₙ (q)_n)` is
`∑_{n < ord ζ} (1 - ζ) ⋯ (1 - ζⁿ)` at `ζ`; only finitely many terms contribute. -/
theorem evalRootsOfUnity_sumQPochhammer (ζ : CommGroup.torsion ℂˣ) :
    evalRootsOfUnity sumQPochhammer ζ =
      ∑ n ∈ Finset.range (orderOf (ζ : ℂˣ)),
        ∏ k ∈ Finset.range n, (1 - ((ζ : ℂˣ) : ℂ) ^ (k + 1)) := by
  rw [evalRootsOfUnity_eq_aeval sumQPochhammer ζ _ rfl, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [qPochhammer, map_prod]

/-- Value. `ev(∑ₙ (q)_n)` is `3` at `-1`: `1 + (1 - (-1))`. -/
theorem evalRootsOfUnity_sumQPochhammer_minusOne :
    evalRootsOfUnity sumQPochhammer minusOne = 3 := by
  have h2 : orderOf ((minusOne : CommGroup.torsion ℂˣ) : ℂˣ) = 2 := by
    rw [← orderOf_val]
    show orderOf (-1 : ℂ) = 2
    rw [orderOf_neg_one, if_neg (by norm_num)]
  rw [evalRootsOfUnity_sumQPochhammer, h2]
  simp [Finset.sum_range_succ, minusOne]
  norm_num

/-- Value. `ev(∑ₙ (q)_n)` is `8 - 3i` at `i`. -/
theorem evalRootsOfUnity_sumQPochhammer_of_val_eq_I : ∀ ζ : CommGroup.torsion ℂˣ,
    ((ζ : ℂˣ) : ℂ) = Complex.I →
      evalRootsOfUnity sumQPochhammer ζ = 8 - 3 * Complex.I := by
  intro ζ h
  have h4 : orderOf (ζ : ℂˣ) = 4 := by
    rw [← orderOf_val, h]
    exact Complex.isPrimitiveRoot_I.eq_orderOf.symm
  rw [evalRootsOfUnity_sumQPochhammer, h4, h]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring,
    show Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 by ring,
    show Complex.I ^ 5 = Complex.I ^ 2 * Complex.I ^ 2 * Complex.I by ring,
    show Complex.I ^ 6 = Complex.I ^ 2 * Complex.I ^ 2 * Complex.I ^ 2 by ring, hI]
  ring

/-- Property. The value of `ev(f)` at `ζ` lies in the subring `ℤ[ζ]` of `ℂ`. -/
theorem evalRootsOfUnity_mem_adjoin (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) :
    evalRootsOfUnity f ζ ∈ Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)} :=
  (evalRootOfUnity ζ f).2

/-- Property (Habiro). The evaluation map `ev` is injective: an element of the Habiro ring is
determined by its values at the roots of unity. -/
theorem evalRootsOfUnity_injective : Function.Injective evalRootsOfUnity := by
  intro f g h
  refine toB.injective (HabiroRingB.eq_of_forall_eval_eq fun z hz => ?_)
  have h1 := congrFun h (ofComplex z hz)
  rw [evalRootsOfUnity_eq_eval, evalRootsOfUnity_eq_eval] at h1
  exact h1

/-- Non-example. No element of the Habiro ring takes the value `1` at the root of unity `1` and
the value `0` at all others: already the vanishing at the roots of unity of even order forces
the element to be zero. So `ev` is far from surjective. -/
theorem not_exists_evalRootsOfUnity_eq_ite :
    ¬ ∃ f : HabiroRing, ∀ ζ : CommGroup.torsion ℂˣ,
      evalRootsOfUnity f ζ = if ζ = 1 then 1 else 0 := by
  rintro ⟨f, hf⟩
  have h0 : toB f = 0 :=
    HabiroRingB.eq_zero_of_forall_eval_eq_zero_of_dvd two_pos fun z hz hd => by
      have h1 := hf (ofComplex z hz)
      rw [evalRootsOfUnity_eq_eval, if_neg] at h1
      · exact h1
      · intro h
        have hz1 : z = 1 := congrArg (fun ζ : CommGroup.torsion ℂˣ => ((ζ : ℂˣ) : ℂ)) h
        rw [hz1, orderOf_one] at hd
        omega
  have h1 := hf 1
  rw [evalRootsOfUnity_eq_eval, h0, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

/-- Property. The values of `ev(f)` at a root of unity and at its inverse are complex
conjugates. -/
theorem evalRootsOfUnity_inv (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) :
    evalRootsOfUnity f ζ⁻¹ = (starRingEnd ℂ) (evalRootsOfUnity f ζ) := by
  have hnorm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := by
    obtain ⟨n, hn, hzn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_val ζ)
    exact Complex.norm_eq_one_of_pow_eq_one hzn hn.ne'
  have hconj : (starRingEnd ℂ) (((ζ : ℂˣ) : ℂ)) =
      (((ζ⁻¹ : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ) := by
    rw [← Complex.inv_eq_conj hnorm]
    simp
  have hcongr : ∀ (a b : ℂ) (_ : a = b) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b),
      HabiroRingB.eval a ha (toB f) = HabiroRingB.eval b hb (toB f) := by
    rintro a b rfl ha hb
    rfl
  rw [evalRootsOfUnity_eq_eval, evalRootsOfUnity_eq_eval,
    HabiroRingB.map_eval (starRingEnd ℂ) (isOfFinOrder_val ζ)
      (hconj ▸ isOfFinOrder_val ζ⁻¹)]
  exact hcongr _ _ hconj.symm _ _

/-- Property. The values of `ev(f)` at `1` and at `-1` are integers of the same parity. -/
theorem evalRootsOfUnity_one_sub_minusOne (f : HabiroRing) :
    ∃ a b : ℤ, evalRootsOfUnity f 1 = a ∧ evalRootsOfUnity f minusOne = b ∧
      (2 : ℤ) ∣ a - b := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 2)
  have key : ∀ a : ℤ, aeval (a : ℂ) p = ((p.eval a : ℤ) : ℂ) := fun a => by
    simpa using Polynomial.aeval_algebraMap_apply ℂ a p
  have e1 : evalRootsOfUnity f 1 = aeval (1 : ℂ) p := by
    rw [evalRootsOfUnity_eq_eval]
    exact HabiroRingB.eval_eq_aeval _ (n := 2) (by simp) (x := toB f) hp.symm
  have e2 : evalRootsOfUnity f minusOne = aeval (-1 : ℂ) p := by
    rw [evalRootsOfUnity_eq_eval]
    refine HabiroRingB.eval_eq_aeval _ (n := 2) ?_ (x := toB f) hp.symm
    show orderOf (-1 : ℂ) ≤ 2
    rw [orderOf_neg_one, if_neg (by norm_num)]
  refine ⟨p.eval 1, p.eval (-1), ?_, ?_, ?_⟩
  · rw [e1, ← key 1, Int.cast_one]
  · rw [e2, ← key (-1), Int.cast_neg, Int.cast_one]
  · have := Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1) p
    norm_num at this
    exact this

/-! ### The Taylor expansion `T_ξ : ℤ[q]^ → ℤ[ξ][[q - ξ]]` -/

/-- The construction. Modulo `X^n`, the expansion `T_ξ(f)` is `p(X + ξ)` for any polynomial `p`
representing `f` modulo `(q)_m`, `m = n · ord ξ`: the variable `X` stands for `q - ξ`. -/
theorem mk_taylorExpansion (ξ : CommGroup.torsion ℂˣ) (n : ℕ) (f : HabiroRing) (p : ℤ[X])
    (hp : f.1 (n * orderOf (ξ : ℂˣ)) = Ideal.Quotient.mk _ p) :
    Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}))} ^ n)
        (taylorExpansion ξ f) =
      Ideal.Quotient.mk _ ((aeval (X + C (rootOfUnityGen ξ)) p :
        (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})[X]) :
          PowerSeries (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})) := by
  unfold taylorExpansion
  erw [AdicCompletion.mk_ofAlgEquiv_symm, AdicCompletion.evalₐ_liftRingHom]
  · simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype, hp,
      Ideal.Quotient.lift_mk]
    rfl
  · intro m n hle
    ext g
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g.1 (n * orderOf (ξ : ℂˣ)))
    have hm : g.1 (m * orderOf (ξ : ℂˣ)) = Ideal.Quotient.mk _ r := by
      rw [← g.2 _ (n * orderOf (ξ : ℂˣ)) (Nat.mul_le_mul_right _ hle), ← hr,
        Ideal.Quotient.factor_mk]
    simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype, hm, ← hr,
      Ideal.Quotient.lift_mk, Ideal.Quotient.factor_mk]

/-- The coefficient of `X^k` in `T_ξ(f)` is that of `p(X + ξ)` for any polynomial `p`
representing `f` modulo `(q)_m`, `m = n · ord ξ`, as soon as `k < n`. -/
theorem coeff_taylorExpansion (ξ : CommGroup.torsion ℂˣ) {k n : ℕ} (hk : k < n)
    (f : HabiroRing) (p : ℤ[X]) (hp : f.1 (n * orderOf (ξ : ℂˣ)) = Ideal.Quotient.mk _ p) :
    PowerSeries.coeff k (taylorExpansion ξ f) =
      (aeval (X + C (rootOfUnityGen ξ)) p :
        (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})[X]).coeff k := by
  have h := mk_taylorExpansion ξ n f p hp
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at h
  have h' := h k hk
  rw [map_sub, sub_eq_zero, Polynomial.coeff_coe] at h'
  exact h'

/-- Substituting `X + a` in an integer polynomial is its expansion at `a`. -/
theorem aeval_X_add_C {A : Type*} [CommRing A] (a : A) (p : ℤ[X]) :
    aeval (X + C a) p = Polynomial.taylor a (p.map (Int.castRingHom A)) := by
  rw [Polynomial.taylor_apply, Polynomial.comp, Polynomial.eval₂_map, aeval_def]
  congr 1

/-- Link. Through the identification `toB`, the expansion `T_ξ` is the map `HabiroRingB.taylor`
at the generator `ξ` of the ring `ℤ[ξ]`. -/
theorem taylorExpansion_eq_taylor (ξ : CommGroup.torsion ℂˣ) (f : HabiroRing) :
    taylorExpansion ξ f =
      HabiroRingB.taylor (rootOfUnityGen ξ) (isOfFinOrder_rootOfUnityGen ξ) (toB f) := by
  ext k
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 ((k + 1) * orderOf (ξ : ℂˣ)))
  rw [coeff_taylorExpansion ξ (Nat.lt_succ_self k) f p hp.symm,
    HabiroRingB.coeff_taylor_eq (isOfFinOrder_rootOfUnityGen ξ)
      (n := (k + 1) * orderOf (ξ : ℂˣ)) (by rw [orderOf_rootOfUnityGen]) (x := toB f) (p := p)
      hp.symm,
    aeval_X_add_C]

/-- Link. Including the coefficients `ℤ[ξ]` in `ℂ` turns `T_ξ` into the expansion
`HabiroRingB.taylor` at the complex number `ξ`. -/
theorem map_taylorExpansion (ξ : CommGroup.torsion ℂˣ) (f : HabiroRing) :
    (taylorExpansion ξ f).map (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}).val.toRingHom =
      HabiroRingB.taylor (((ξ : ℂˣ) : ℂ)) (isOfFinOrder_val ξ) (toB f) := by
  rw [taylorExpansion_eq_taylor]
  exact HabiroRingB.map_taylor _ (isOfFinOrder_rootOfUnityGen ξ) (isOfFinOrder_val ξ) (toB f)

/-- Value. On a polynomial `p`, the expansion `T_ξ` is `p(X + ξ)`. -/
theorem taylorExpansion_toCyclotomicCompletion (ξ : CommGroup.torsion ℂˣ) (p : ℤ[X]) :
    taylorExpansion ξ (toCyclotomicCompletion ℤ p) =
      ((aeval (X + C (rootOfUnityGen ξ)) p : (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})[X]) :
        PowerSeries (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})) := by
  ext k
  rw [coeff_taylorExpansion ξ (Nat.lt_succ_self k) _ p rfl, Polynomial.coeff_coe]

/-- Value. `T_ξ(q) = ξ + X`: the variable of the power series stands for `q - ξ`. -/
theorem taylorExpansion_X (ξ : CommGroup.torsion ℂˣ) :
    taylorExpansion ξ (toCyclotomicCompletion ℤ X) =
      PowerSeries.C (rootOfUnityGen ξ) + PowerSeries.X := by
  rw [taylorExpansion_toCyclotomicCompletion, aeval_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, add_comm]

/-- Value. The coefficient of `X^k` in `T_ξ(p)`, for a polynomial `p`, is the `k`-th divided
derivative of `p` at `ξ`. -/
theorem coeff_taylorExpansion_toCyclotomicCompletion (ξ : CommGroup.torsion ℂˣ) (p : ℤ[X])
    (k : ℕ) :
    PowerSeries.coeff k (taylorExpansion ξ (toCyclotomicCompletion ℤ p)) =
      aeval (rootOfUnityGen ξ) (hasseDeriv k p) := by
  rw [taylorExpansion_eq_taylor, toB_toCyclotomicCompletion]
  exact HabiroRingB.coeff_taylor_ofPolynomial _ p k

/-- Property. The constant term of `T_ξ(f)` is the value `ev_ξ(f)`. -/
theorem constantCoeff_taylorExpansion (ξ : CommGroup.torsion ℂˣ) (f : HabiroRing) :
    PowerSeries.constantCoeff (taylorExpansion ξ f) = evalRootOfUnity ξ f := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (orderOf (ξ : ℂˣ)))
  rw [taylorExpansion_eq_taylor, HabiroRingB.constantCoeff_taylor,
    evalRootOfUnity_eq_aeval f ξ p hp.symm,
    HabiroRingB.eval_eq_aeval (isOfFinOrder_rootOfUnityGen ξ) (n := orderOf (ξ : ℂˣ))
      (by rw [orderOf_rootOfUnityGen]) (x := toB f) (p := p) hp.symm]

/-- Property. `T_ξ((q)_n)` is divisible by `X^i`, that is `(q)_n` by `(q - ξ)^i`, as soon as
`n ≥ i · ord ξ`. -/
theorem X_pow_dvd_taylorExpansion_qPochhammer (ξ : CommGroup.torsion ℂˣ) {i n : ℕ}
    (h : i * orderOf (ξ : ℂˣ) ≤ n) :
    (PowerSeries.X : PowerSeries (Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)})) ^ i ∣
      taylorExpansion ξ (toCyclotomicCompletion ℤ (qPochhammer ℤ n)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [taylorExpansion_eq_taylor, toB_toCyclotomicCompletion, HabiroRingB.taylor_ofPolynomial,
    Polynomial.coeff_coe]
  exact HabiroRingB.coeff_taylor_eq_zero_of_mem_span_qPochhammer (isOfFinOrder_rootOfUnityGen ξ)
    (by rw [orderOf_rootOfUnityGen]; exact h) (Ideal.subset_span rfl) hj

/-- Property. `T_ξ` is injective: an element of the Habiro ring is determined by its expansion
at one root of unity. -/
theorem taylorExpansion_injective (ξ : CommGroup.torsion ℂˣ) :
    Function.Injective (taylorExpansion ξ) := by
  intro f g h
  rw [taylorExpansion_eq_taylor, taylorExpansion_eq_taylor] at h
  exact toB.injective (HabiroRingB.taylor_injective (isOfFinOrder_rootOfUnityGen ξ) h)

/-- At the root of unity `1` the coefficients of the expansion are integers: `T_1` is the
expansion `HabiroRingB.taylor` at `1` over `ℤ`, with values in `ℤ[[q - 1]]`. -/
theorem coeff_taylorExpansion_one (f : HabiroRing) (k : ℕ) :
    PowerSeries.coeff k (taylorExpansion 1 f) =
      algebraMap ℤ _
        (PowerSeries.coeff k (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one (toB f))) := by
  have h1 : rootOfUnityGen 1 =
      algebraMap ℤ (Algebra.adjoin ℤ {(((1 : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ)}) 1 :=
    Subtype.ext (by simp [rootOfUnityGen])
  have hfin : IsOfFinOrder
      (algebraMap ℤ (Algebra.adjoin ℤ {(((1 : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ)}) 1) :=
    h1 ▸ isOfFinOrder_rootOfUnityGen 1
  have hcongr : ∀ (a b : Algebra.adjoin ℤ {(((1 : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ)})
      (_ : a = b) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b),
      HabiroRingB.taylor a ha (toB f) = HabiroRingB.taylor b hb (toB f) := by
    rintro a b rfl ha hb
    rfl
  rw [taylorExpansion_eq_taylor, hcongr _ _ h1 _ hfin,
    ← HabiroRingB.map_taylor (algebraMap ℤ _) IsOfFinOrder.one hfin, PowerSeries.coeff_map]

/-- Value on an element that is not a polynomial: the expansion of `∑ₙ (q)_n` at `q = 1` begins
`1 - (q - 1) + 2 (q - 1)² - 5 (q - 1)³`. -/
theorem coeff_taylorExpansion_one_sumQPochhammer :
    (PowerSeries.coeff 0 (taylorExpansion 1 sumQPochhammer) = 1 ∧
      PowerSeries.coeff 1 (taylorExpansion 1 sumQPochhammer) = -1) ∧
      PowerSeries.coeff 2 (taylorExpansion 1 sumQPochhammer) = 2 ∧
      PowerSeries.coeff 3 (taylorExpansion 1 sumQPochhammer) = -5 := by
  have h : ∀ k : ℕ, k < 4 →
      PowerSeries.coeff k (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
        (HabiroRingB.ofSeries fun _ => 1)) =
        (1 - X + 2 * X ^ 2 - 5 * X ^ 3 - 9 * X ^ 4 - 5 * X ^ 5 - X ^ 6 : ℤ[X]).coeff k :=
    fun k hk => by
    rw [HabiroRingB.coeff_taylor_ofSeries IsOfFinOrder.one _ (N := 4)
      (by rw [orderOf_one]; omega)]
    congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, HabiroRingB.qPochhammer_succ,
      HabiroRingB.qPochhammer_zero, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_pow, map_X, map_add, Polynomial.taylor_mul, map_sub,
      Polynomial.taylor_one, Polynomial.taylor_pow, taylor_X, zero_add, one_mul, pow_one, C_1]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    rw [coeff_taylorExpansion_one, toB_sumQPochhammer, h _ (by norm_num)] <;>
    simp [coeff_X, coeff_one, coeff_X_pow]

/-- Non-example. The geometric series `∑ₖ (q - 1)ᵏ = 1/(2 - q)` is not the expansion at `1`
of an element of the Habiro ring, because `2 - q` takes the value `3` at `q = -1`.  So `T_1` is
not surjective. -/
theorem not_exists_taylorExpansion_one_eq_mk_one :
    ¬ ∃ f : HabiroRing, taylorExpansion 1 f = PowerSeries.mk 1 := by
  rintro ⟨f, hf⟩
  have hf' : HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one (toB f) = PowerSeries.mk 1 :=
    PowerSeries.ext fun k => FaithfulSMul.algebraMap_injective ℤ
      (Algebra.adjoin ℤ {(((1 : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ)}) (by
        rw [← coeff_taylorExpansion_one, hf, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        simp)
  have h1 : HabiroRingB.ofPolynomial (2 - X) * toB f = 1 := by
    apply HabiroRingB.taylor_injective (IsOfFinOrder.one (G := ℤ))
    rw [map_mul, hf', HabiroRingB.taylor_ofPolynomial, map_one]
    have hp : Polynomial.taylor (1 : ℤ) (((2 : ℤ[X]) - X).map (Int.castRingHom ℤ)) =
        1 - X := by
      rw [Polynomial.taylor_apply]
      simp
      ring
    have : ((Polynomial.taylor (1 : ℤ) (((2 : ℤ[X]) - X).map (Int.castRingHom ℤ)) : ℤ[X]) :
        PowerSeries ℤ) = 1 - PowerSeries.X := by
      rw [hp, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    rw [this, mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have hm : IsOfFinOrder (-1 : ℤ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩
  have h2 := congrArg (HabiroRingB.eval (-1 : ℤ) hm) h1
  rw [map_mul, HabiroRingB.eval_ofPolynomial, map_one] at h2
  have h3 : (aeval (-1 : ℤ)) ((2 : ℤ[X]) - X) = 3 := by simp
  rw [h3] at h2
  have := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h2)
  omega

end HabiroRing.CompletionSanity

end
