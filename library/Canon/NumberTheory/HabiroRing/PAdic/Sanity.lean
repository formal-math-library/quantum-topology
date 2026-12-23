import Canon.NumberTheory.HabiroRing.PAdic
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section

open Polynomial Filter Topology HabiroRing

namespace HabiroRing.PAdicSanity

/-- Degenerate case: `P_1` is the set of all primes. -/
theorem primesCoprimeTo_one : Nat.primesCoprimeTo 1 = {p | p.Prime} :=
  Set.ext fun p => and_iff_left (Nat.coprime_one_right p)

/-- Degenerate case: `P_0 = ∅`, since `gcd(p, 0) = p ≠ 1`. -/
theorem primesCoprimeTo_zero : Nat.primesCoprimeTo 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun p (hp : p.Prime ∧ p.Coprime 0) =>
    hp.1.ne_one ((Nat.coprime_zero_right p).1 hp.2)

/-- `5 ∈ P_6`, `2 ∉ P_6`, `3 ∉ P_6`. -/
theorem primesCoprimeTo_six : 5 ∈ Nat.primesCoprimeTo 6 ∧ 2 ∉ Nat.primesCoprimeTo 6 ∧
    3 ∉ Nat.primesCoprimeTo 6 :=
  ⟨(⟨Nat.prime_five, by decide⟩ : Nat.Prime 5 ∧ Nat.Coprime 5 6),
    fun h => absurd (h : Nat.Prime 2 ∧ Nat.Coprime 2 6).2 (by decide),
    fun h => absurd (h : Nat.Prime 3 ∧ Nat.Coprime 3 6).2 (by decide)⟩

/-- Non-instance: `1` (coprime to everything, but not prime) is never in `P_n`. -/
theorem one_notMem_primesCoprimeTo (n : ℕ) : 1 ∉ Nat.primesCoprimeTo n :=
  fun h => Nat.not_prime_one (h : Nat.Prime 1 ∧ Nat.Coprime 1 n).1

section Continuous

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [CompleteSpace S] [T2Space S]

/-- `ev_x f = a` as soon as `P_n(x) → a` for some lifts `P_n` of the components of `f`. -/
theorem continuousEval_eq_of_tendsto (x : S) (hx : Tendsto (fun n => (Ideal.span
    {aeval x (qPochhammer ℤ n)} : Set S)) atTop (𝓝 0).smallSets) (f : HabiroRing) (P : ℕ → ℤ[X])
    (hP : ∀ n, Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n}) (P n) = f.1 n) {a : S}
    (ha : Tendsto (fun n => aeval x (P n)) atTop (𝓝 a)) : continuousEval x hx f = a := by
  refine Tendsto.limUnder_eq ?_
  show Tendsto (fun n => aeval x (Ideal.Quotient.mk_surjective (f.1 n)).choose) atTop (𝓝 a)
  have h0 : Tendsto (fun n => aeval x (Ideal.Quotient.mk_surjective (f.1 n)).choose -
      aeval x (P n)) atTop (𝓝 0) := by
    refine tendsto_def.2 fun U hU => (tendsto_smallSets_iff.1 hx U hU).mono fun n hn => hn ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1
      ((Ideal.Quotient.mk_surjective (f.1 n)).choose_spec.trans (hP n).symm))
    exact Ideal.mem_span_singleton'.2 ⟨aeval x c, by rw [← map_mul, hc, map_sub]⟩
  simpa using h0.add ha

/-- Agreement: `ev_x` extends the evaluation of polynomials, `ev_x(P(q)) = P(x)`. -/
theorem continuousEval_toCyclotomicCompletion (x : S) (hx : Tendsto (fun n => (Ideal.span
    {aeval x (qPochhammer ℤ n)} : Set S)) atTop (𝓝 0).smallSets) (P : ℤ[X]) :
    continuousEval x hx (toCyclotomicCompletion ℤ P) = aeval x P :=
  continuousEval_eq_of_tendsto x hx _ (fun _ => P) (fun _ => rfl) tendsto_const_nhds

/-- Characterisation: if `(x)_N = 0`, then `ev_x f` is the level-`N` component of `f` at `x`. -/
theorem continuousEval_of_qPochhammer_eq_zero (x : S) (hx : Tendsto (fun n => (Ideal.span
    {aeval x (qPochhammer ℤ n)} : Set S)) atTop (𝓝 0).smallSets) {N : ℕ}
    (hN : aeval x (qPochhammer ℤ N) = 0) (f : HabiroRing) (P : ℤ[X])
    (hP : Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ N}) P = f.1 N) :
    continuousEval x hx f = aeval x P := by
  refine continuousEval_eq_of_tendsto x hx f
    (fun n => (Ideal.Quotient.mk_surjective (f.1 n)).choose)
    (fun n => (Ideal.Quotient.mk_surjective (f.1 n)).choose_spec) (tendsto_const_nhds.congr' ?_)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  show aeval x P = aeval x (Ideal.Quotient.mk_surjective (f.1 n)).choose
  have hQ := (Ideal.Quotient.mk_surjective (f.1 n)).choose_spec
  generalize (Ideal.Quotient.mk_surjective (f.1 n)).choose = Q at hQ ⊢
  have h : Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ N}) Q = Ideal.Quotient.mk _ P := by
    rw [hP, ← f.2 N n hn, ← hQ, Ideal.Quotient.factor_mk]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have := congrArg (aeval x) hc
  rw [map_mul, hN, mul_zero, map_sub] at this
  exact (sub_eq_zero.1 this.symm).symm

end Continuous

variable (p : ℕ) [Fact p.Prime]

/-- A complex root of unity lies in `Q̄ = algebraicClosure ℚ ℂ`. -/
theorem torsion_mem_algebraicClosure (ζ : CommGroup.torsion ℂˣ) :
    ((ζ : ℂˣ) : ℂ) ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((IsPrimitiveRoot.coe_units_iff.2
    (IsPrimitiveRoot.orderOf (ζ : ℂˣ))).isIntegral ζ.2.orderOf_pos).tower_top.isAlgebraic

/-- Agreement: the image of `ζ ∈ Z` in `ℂ_p` is `ι(ζ)`, for the chosen embedding `ι : Q̄ → Q̄_p`. -/
theorem torsionToUnits_coe (ι : algebraicClosure ℚ ℂ →ₐ[ℚ] PadicAlgCl p)
    (ζ : CommGroup.torsion ℂˣ) (x : algebraicClosure ℚ ℂ) (hx : ((ζ : ℂˣ) : ℂ) = x) :
    ((PadicComplexInt.torsionToUnits p ι ζ : 𝓞_ℂ_[p]) : ℂ_[p]) = ((ι x : PadicAlgCl p) : ℂ_[p]) :=
  congrArg (fun y => algebraMap (PadicAlgCl p) ℂ_[p] (ι y)) (Subtype.ext hx)

/-- Characterisation: `Z → U(O_p)` is injective (`Z` is a subset of `U(O_p)`). -/
theorem torsionToUnits_injective (ι : algebraicClosure ℚ ℂ →ₐ[ℚ] PadicAlgCl p) :
    Function.Injective (PadicComplexInt.torsionToUnits p ι) := fun ζ ξ h => by
  have h' := ((torsionToUnits_coe p ι ζ ⟨_, torsion_mem_algebraicClosure ζ⟩ rfl).symm.trans
    (congrArg (fun u : (𝓞_ℂ_[p])ˣ => ((u : 𝓞_ℂ_[p]) : ℂ_[p])) h)).trans
      (torsionToUnits_coe p ι ξ ⟨_, torsion_mem_algebraicClosure ξ⟩ rfl)
  exact Subtype.ext (Units.ext (congrArg Subtype.val
    (ι.injective ((algebraMap (PadicAlgCl p) ℂ_[p]).injective h'))))

/-- Characterisation: `Z → U(O_p)` preserves orders, so a primitive `n`-th root of unity goes to
a primitive `n`-th root of unity of `ℂ_p`. -/
theorem orderOf_torsionToUnits (ι : algebraicClosure ℚ ℂ →ₐ[ℚ] PadicAlgCl p)
    (ζ : CommGroup.torsion ℂˣ) :
    orderOf (PadicComplexInt.torsionToUnits p ι ζ) = orderOf (ζ : ℂˣ) :=
  (orderOf_injective _ (torsionToUnits_injective p ι) ζ).trans (Subgroup.orderOf_coe ζ).symm

/-- With the named default embedding `algebraicClosureEmbedding p`, `-1 ∈ Z` goes to
`-1`. -/
theorem torsionToUnits_algebraicClosureEmbedding_neg_one (ζ : CommGroup.torsion ℂˣ)
    (hζ : ((ζ : ℂˣ) : ℂ) = -1) :
    ((PadicComplexInt.torsionToUnits p (PadicComplexInt.algebraicClosureEmbedding p) ζ :
      𝓞_ℂ_[p]) : ℂ_[p]) = -1 := by
  rw [torsionToUnits_coe p _ ζ (-1) (by rw [hζ]; rfl), map_neg, map_one]
  exact (map_neg (algebraMap (PadicAlgCl p) ℂ_[p]) 1).trans (congrArg Neg.neg (map_one _))

/-- `ev_{U(O_p)}(q)` is the inclusion `x ↦ x` of `U(O_p)` in `O_p`. -/
theorem evalUnitCircle_q (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
    {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets) :
    evalUnitCircle p hU (toCyclotomicCompletion ℤ X) = fun x : (𝓞_ℂ_[p])ˣ => (x : 𝓞_ℂ_[p]) :=
  _root_.funext fun x => (continuousEval_toCyclotomicCompletion _ (hU x) X).trans (aeval_X _)

/-- Characterisation: at `x = 1`, `ev_1 f` is the level-`1` component of `f` evaluated at `1`. -/
theorem evalUnitCircle_one (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
    {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets)
    (f : HabiroRing) (P : ℤ[X]) (hP : Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ 1}) P = f.1 1) :
    evalUnitCircle p hU f 1 = aeval (1 : 𝓞_ℂ_[p]) P :=
  continuousEval_of_qPochhammer_eq_zero _ (hU 1) (by simp [qPochhammer]) f P hP

/-- `ev_V(q)` is the inclusion `V → O_p`. -/
theorem evalRestrict_q (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
    {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets)
    (V : Set (𝓞_ℂ_[p])ˣ) :
    evalRestrict p hU V (toCyclotomicCompletion ℤ X) =
      fun x : V => ((x : (𝓞_ℂ_[p])ˣ) : 𝓞_ℂ_[p]) :=
  _root_.funext fun x => (continuousEval_toCyclotomicCompletion _ (hU x) X).trans (aeval_X _)

/-- Characterisation: on `V = {1}`, `ev_V f` is the level-`1` component of `f` at `1`. -/
theorem evalRestrict_singleton_one (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
    {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets)
    (f : HabiroRing) (P : ℤ[X]) (hP : Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ 1}) P = f.1 1) :
    evalRestrict p hU {1} f ⟨1, rfl⟩ = aeval (1 : 𝓞_ℂ_[p]) P :=
  evalUnitCircle_one p hU f P hP

/-- Characterisation: the inclusion `L^× → L` is Galois-equivariant. -/
theorem val_mem_galoisEquivariantFun (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (fun x : Lˣ => (x : L)) ∈ galoisEquivariantFun K L :=
  fun _ _ _ hy => hy

/-- Non-instance: the constant function `i` on `ℂ^×` is not `Gal(ℂ/ℝ)`-equivariant. -/
theorem const_I_notMem_galoisEquivariantFun :
    (fun _ : ℂˣ => Complex.I) ∉ galoisEquivariantFun ℝ ℂ := fun h => by
  have := h Complex.conjAe 1 1 (by simp)
  norm_num [Complex.ext_iff, Complex.conjAe_coe] at this

/-- The image of `q` is the inclusion `x ↦ x` of `F̄_p^×` in `F̄_p`. -/
theorem evalAlgClosureUnits_q (R : Type*) [CommRing R] [Algebra R (ZMod p)]
    (x : (AlgebraicClosure (ZMod p))ˣ) :
    (evalAlgClosureUnits p R (toCyclotomicCompletion R X)).1 x = x :=
  (congrArg (aeval (x : AlgebraicClosure (ZMod p))) (Polynomial.map_X _)).trans (aeval_X _)

/-- The value of `evalAlgClosureUnits p R f` at `x` is a lift of the level-`ord x`
component of `f`, reduced to `𝔽_p[q]` and evaluated at `x`. -/
theorem evalAlgClosureUnits_apply_of_lift (R : Type*) [CommRing R] [Algebra R (ZMod p)]
    (f : CyclotomicCompletion R) (x : (AlgebraicClosure (ZMod p))ˣ) (P : R[X])
    (hP : Ideal.Quotient.mk _ P = f.1 (orderOf x)) :
    (evalAlgClosureUnits p R f).1 x
      = aeval (x : AlgebraicClosure (ZMod p)) (P.map (algebraMap R (ZMod p))) := by
  unfold Polynomial.evalAlgClosureUnits
  change (RingHom.pi (f := fun _ : (AlgebraicClosure (ZMod p))ˣ => AlgebraicClosure (ZMod p))
    ?g f) x = _
  simp only [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype]
  rw [← hP, Ideal.Quotient.lift_mk]
  rfl

/-- Degenerate case / non-instance: `p ≠ 0` in `Ẑ[q]` but `ev_{F̄_p^×}(p) = 0`, so `ev_{F̄_p^×}` is
not injective. -/
theorem evalAlgClosureUnits_int_not_injective :
    (p : HabiroRing) ≠ 0 ∧ evalAlgClosureUnits p ℤ (p : HabiroRing) = 0 ∧
      ¬ Function.Injective (evalAlgClosureUnits p ℤ) := by
  have hp : (p : HabiroRing) ≠ 0 := fun h => by
    have h1 := congrArg (fun g : HabiroRing => g.1 1) h
    change ((p : ℤ[X]) : ℤ[X] ⧸ Ideal.span {qPochhammer ℤ 1}) = 0 at h1
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    have h2 := Polynomial.eval_dvd (x := (1 : ℤ)) h1
    simp only [qPochhammer, Finset.range_one, Finset.prod_singleton, zero_add, pow_one,
      eval_sub, eval_one, eval_X, sub_self, zero_dvd_iff, eval_natCast, Nat.cast_eq_zero] at h2
    exact (Fact.out : p.Prime).ne_zero h2
  have hz : evalAlgClosureUnits p ℤ (p : HabiroRing) = 0 := by
    rw [map_natCast]
    exact Subtype.ext (_root_.funext fun _ => CharP.cast_eq_zero (AlgebraicClosure (ZMod p)) p)
  exact ⟨hp, hz, fun hinj => hp (hinj (hz.trans (map_zero _).symm))⟩

/-- Characterisation (polynomial case of §13.4): `ev_{F̄_p^×} = s'_{F̄_p} ∘ (reduction mod p)`. -/
theorem evalAlgClosureUnits_reduce (P : ℤ[X]) :
    evalAlgClosureUnits p (ZMod p) (cyclotomicCompletionMap (algebraMap ℤ (ZMod p))
      (toCyclotomicCompletion ℤ P)) = evalAlgClosureUnits p ℤ (toCyclotomicCompletion ℤ P) :=
  Subtype.ext <| _root_.funext fun x => congrArg (aeval (x : AlgebraicClosure (ZMod p)))
    (Polynomial.map_id (p := P.map (algebraMap ℤ (ZMod p))))

/-- Agreement: on polynomials the coefficient change is `Polynomial.map φ`. -/
theorem cyclotomicCompletionMap_toCyclotomicCompletion {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (P : R[X]) :
    cyclotomicCompletionMap φ (toCyclotomicCompletion R P) = toCyclotomicCompletion R' (P.map φ) :=
  rfl

/-- The coefficient change acts levelwise on lifts. -/
theorem cyclotomicCompletionMap_lift {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (f : CyclotomicCompletion R) (m : ℕ) (Q : R[X]) (hQ : Ideal.Quotient.mk _ Q = f.1 m) :
    Ideal.Quotient.mk _ (Q.map φ) = (cyclotomicCompletionMap φ f).1 m := by
  have H : Ideal.span {qPochhammer R m} ≤ Ideal.comap (mapRingHom φ)
      (Ideal.span {qPochhammer R' m}) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    convert Ideal.mem_span_singleton_self (qPochhammer R' m)
    simp only [qPochhammer, map_prod, map_sub, map_one, map_pow, coe_mapRingHom, map_X]
  change _ = Ideal.quotientMap (Ideal.span {qPochhammer R' m}) (mapRingHom φ) H (f.1 m)
  rw [← hQ]
  rfl

/-- Degenerate case: the coefficient change along the identity is the identity. -/
theorem cyclotomicCompletionMap_id (R : Type*) [CommRing R] :
    cyclotomicCompletionMap (RingHom.id R) = RingHom.id (CyclotomicCompletion R) := by
  ext f n
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (f.1 n)
  rw [← cyclotomicCompletionMap_lift _ f n Q hQ, Polynomial.map_id, hQ]
  rfl

/-- Characterisation (§13.4): `ev_{F̄_p^×} = s'_{F̄_p} ∘ (reduction Ẑ[q] → F̂_p[q])` on all of
`Ẑ[q]`. -/
theorem evalAlgClosureUnits_factors :
    evalAlgClosureUnits p ℤ = (evalAlgClosureUnits p (ZMod p)).comp
      (cyclotomicCompletionMap (algebraMap ℤ (ZMod p))) := by
  ext f x
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (f.1 (orderOf x))
  rw [RingHom.comp_apply, evalAlgClosureUnits_apply_of_lift p ℤ f x Q hQ,
    evalAlgClosureUnits_apply_of_lift p (ZMod p)
      (cyclotomicCompletionMap (algebraMap ℤ (ZMod p)) f) x (Q.map (algebraMap ℤ (ZMod p)))
      (cyclotomicCompletionMap_lift _ f _ Q hQ), Algebra.algebraMap_self, Polynomial.map_id]

end HabiroRing.PAdicSanity
