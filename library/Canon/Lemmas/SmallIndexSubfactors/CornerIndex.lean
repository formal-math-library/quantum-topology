import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.IndexRestriction
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.CornerIdeal
import Mathlib.RingTheory.Idempotents

/-!
# The local index at a projection of the relative commutant

Let `N ≤ M` carry a trace `τ`, a trace-preserving expectation `E` with a quasi-basis `b`, and let
`p` be a nonzero projection of `N' ∩ M` with `E p = t • 1` and `∑ i, b i * p * star (b i) = s • 1`.
The corner `p M p` over `N p` is then a finite-index datum of index `t * s`, so Jones' restriction
applies to `t * s`, and the corner is `N p` when `t * s = 1`.

## Main results

* `SmallIndexSubfactors.restriction_corner`
* `SmallIndexSubfactors.exists_mem_eq_mul_of_corner`
-/

namespace SmallIndexSubfactors

section Corner

variable {A : Type*} [Ring A] [StarRing A] {p : A}

/-- The corner `p A p` at a projection `p`, a star-algebra with unit `p`. -/
def StarCorner (hp : IsStarProjection p) : Type _ := hp.isIdempotentElem.Corner

namespace StarCorner

variable {hp : IsStarProjection p}

/-- An element of the corner, as an element of `A`. -/
def val (x : StarCorner hp) : A := Subtype.val x

/-- An element of the corner is determined by its value. -/
theorem val_injective : Function.Injective (val (hp := hp)) := Subtype.val_injective

/-- The value of an element of the corner is fixed by `p` on both sides. -/
theorem mul_val_mul (x : StarCorner hp) : p * val x = val x ∧ val x * p = val x :=
  (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mp x.2

/-- The element of the corner with a given value. -/
def mk (hp : IsStarProjection p) (a : A) (h : p * a = a ∧ a * p = a) : StarCorner hp :=
  ⟨a, (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr h⟩

@[simp] theorem val_mk (a : A) (h) : val (mk hp a h) = a := rfl

noncomputable instance : Ring (StarCorner hp) :=
  inferInstanceAs (Ring hp.isIdempotentElem.Corner)

@[simp] theorem val_one : val (1 : StarCorner hp) = p := rfl
@[simp] theorem val_zero : val (0 : StarCorner hp) = 0 := rfl
@[simp] theorem val_add (x y : StarCorner hp) : val (x + y) = val x + val y := rfl
@[simp] theorem val_mul (x y : StarCorner hp) : val (x * y) = val x * val y := rfl

/-- The value as a homomorphism of additive groups. -/
def valHom (hp : IsStarProjection p) : StarCorner hp →+ A where
  toFun := val
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → StarCorner hp) :
    val (∑ i ∈ s, f i) = ∑ i ∈ s, val (f i) :=
  map_sum (valHom hp) f s

variable [Algebra ℂ A]

noncomputable instance : SMul ℂ (StarCorner hp) where
  smul c x := mk hp (c • val x) ⟨by rw [mul_smul_comm, (mul_val_mul x).1],
    by rw [smul_mul_assoc, (mul_val_mul x).2]⟩

@[simp] theorem val_smul (c : ℂ) (x : StarCorner hp) : val (c • x) = c • val x := rfl

noncomputable instance : Module ℂ (StarCorner hp) :=
  Function.Injective.module ℂ (valHom hp) val_injective val_smul

noncomputable instance : Algebra ℂ (StarCorner hp) :=
  Algebra.ofModule (fun c x y => val_injective (by simp)) (fun c x y => val_injective (by simp))

noncomputable instance : StarRing (StarCorner hp) where
  star x := mk hp (star (val x))
    ⟨by have := congrArg star (mul_val_mul x).2; rwa [star_mul, hp.isSelfAdjoint.star_eq] at this,
     by have := congrArg star (mul_val_mul x).1; rwa [star_mul, hp.isSelfAdjoint.star_eq] at this⟩
  star_involutive x := val_injective (star_star (val x))
  star_mul x y := val_injective (star_mul (val x) (val y))
  star_add x y := val_injective (star_add (val x) (val y))

omit [Algebra ℂ A] in
@[simp] theorem val_star (x : StarCorner hp) : val (star x) = star (val x) := rfl

noncomputable instance [StarModule ℂ A] : StarModule ℂ (StarCorner hp) :=
  ⟨fun c x => val_injective (by simp)⟩

end StarCorner

end Corner

open VonNeumannAlgebra Subfactor

/-- The expectation of a finite-index datum of index `1` with a faithful trace fixes every
element. -/
theorem expectation_eq_self_of_tau_eq_one {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {ι : Type*} [Fintype ι] (D : AlgebraicTower.Datum A ι) (h1 : D.τ = 1)
    (hfaith : ∀ y, (D.tr (star y * y)).re = 0 → y = 0) (x : A) : D.E x = x := by
  have hu : ∀ (y : A) (i : ι), D.E (star (D.u i) * y) = star (D.u i) * y := by
    intro y
    have hidx : ∑ i, D.u i * star (D.u i) = 1 := by rw [D.index, h1]; simp
    have e1 : ∑ i, star (D.E (star (D.u i) * y)) * D.E (star (D.u i) * y) =
        D.E (star y * y) := by
      calc ∑ i, star (D.E (star (D.u i) * y)) * D.E (star (D.u i) * y)
          = D.E (∑ i, star y * (D.u i * D.E (star (D.u i) * y))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← D.E_star, star_mul, star_star, ← mul_assoc, D.E_mul_right]
        _ = D.E (star y * y) := by rw [← Finset.mul_sum, D.basis]
    have e2 : ∑ i, star (D.E (star (D.u i) * y)) * (star (D.u i) * y) = star y * y := by
      calc ∑ i, star (D.E (star (D.u i) * y)) * (star (D.u i) * y)
          = (∑ i, D.E (star y * D.u i) * star (D.u i)) * y := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← D.E_star, star_mul, star_star, mul_assoc]
        _ = star y * y := by rw [D.basis']
    have e3 : ∑ i, star (star (D.u i) * y) * D.E (star (D.u i) * y) = star y * y := by
      calc ∑ i, star (star (D.u i) * y) * D.E (star (D.u i) * y)
          = star y * ∑ i, D.u i * D.E (star (D.u i) * y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [star_mul, star_star, mul_assoc]
        _ = star y * y := by rw [D.basis]
    have e4 : ∑ i, star (star (D.u i) * y) * (star (D.u i) * y) = star y * y := by
      calc ∑ i, star (star (D.u i) * y) * (star (D.u i) * y)
          = star y * (∑ i, D.u i * star (D.u i)) * y := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [star_mul, star_star]
            simp only [mul_assoc]
        _ = star y * y := by rw [hidx, mul_one]
    have e5 : ∑ i, D.tr (star (D.E (star (D.u i) * y) - star (D.u i) * y) *
        (D.E (star (D.u i) * y) - star (D.u i) * y)) = 0 := by
      simp only [star_sub, sub_mul, mul_sub, map_sub, Finset.sum_sub_distrib, ← map_sum]
      rw [e1, e2, e3, e4, D.tr_E]
      ring
    intro i
    have h0 : (D.tr (star (D.E (star (D.u i) * y) - star (D.u i) * y) *
        (D.E (star (D.u i) * y) - star (D.u i) * y))).re = 0 := by
      have h := congrArg Complex.re e5
      rw [Complex.re_sum, Complex.zero_re] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => D.tr_pos _).1 h i (Finset.mem_univ i)
    exact sub_eq_zero.1 (hfaith _ h0)
  have hu1 : ∀ i, D.E (star (D.u i)) = star (D.u i) := fun i => by simpa using hu 1 i
  have hu2 : ∀ i, D.E (D.u i) = D.u i := fun i => by
    have h := congrArg star (hu1 i)
    rwa [← D.E_star, star_star] at h
  calc D.E x = D.E (∑ i, D.u i * D.E (star (D.u i) * x)) := by rw [D.basis]
    _ = ∑ i, D.u i * D.E (star (D.u i) * x) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.E_mul_right, hu2]
    _ = x := D.basis x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} {p : H →L[ℂ] H}

/-- A trace-preserving expectation commutes past an operator of `N' ∩ M`. -/
theorem expectation_mul_comm (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) (hpM : p ∈ M) (hpN : ∀ a ∈ N, a * p = p * a)
    {y : H →L[ℂ] H} (hy : y ∈ M) : E (p * y) = E (y * p) := by
  rw [hτ.eq_traceExpectation hE hτE (mul_mem hpM hy),
    hτ.eq_traceExpectation hE hτE (mul_mem hy hpM)]
  refine hτ.traceExpectation_eq hE.le (mul_mem hpM hy)
    (hτ.traceExpectation_mem hE.le (mul_mem hy hpM)) fun a ha => ?_
  rw [hτ.traceExpectation_mul hE.le (mul_mem hy hpM) ha, mul_assoc y, ← hpN a ha, ← mul_assoc y,
    hτ.mul_comm (mul_mem hy (hE.le ha)) hpM, mul_assoc p]

/-- A trace-preserving expectation maps an operator of `N' ∩ M` to its trace, `N` being a
factor. -/
theorem expectation_eq_trace_smul_one (hN : N.IsFactorB) (hτ : M.IsTrace τ)
    (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x) (hpM : p ∈ M)
    (hpN : ∀ a ∈ N, a * p = p * a) : E p = τ p • (1 : H →L[ℂ] H) := by
  obtain ⟨z, hz⟩ := hN (E p) (hE.map_mem hpM) (by
    rw [mem_commutant_iff]
    intro a ha
    rw [← hE.map_mul_left ha hpM, ← hE.map_mul_right hpM ha, hpN a ha])
  have h : τ p = z := by
    rw [← hτE p hpM, hz, hτ.map_smul z (one_mem M), hτ.map_one, mul_one]
  rw [hz, h]

/-- For a quasi-basis, `∑ i, b i * x * star (b i)` commutes with `M` when `x` commutes with
`N`. -/
theorem sum_mul_mul_star_comm (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x : H →L[ℂ] H} (hx : ∀ a ∈ N, a * x = x * a) {m : H →L[ℂ] H} (hm : m ∈ M) :
    m * ∑ i, b i * x * star (b i) = (∑ i, b i * x * star (b i)) * m := by
  have hN : ∀ k i, E (star (b k) * (m * b i)) * x = x * E (star (b k) * (m * b i)) := fun k i =>
    hx _ (hE.map_mem (mul_mem (star_mem (hb.mem k)) (mul_mem hm (hb.mem i))))
  calc m * ∑ i, b i * x * star (b i)
      = ∑ i, (∑ k, b k * E (star (b k) * (m * b i))) * x * star (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb.expansion (mul_mem hm (hb.mem i)), ← mul_assoc, ← mul_assoc]
    _ = ∑ k, b k * x * ∑ i, E (star (b k) * m * b i) * star (b i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc (b _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hN k i]
        simp only [mul_assoc]
    _ = ∑ k, b k * x * (star (b k) * m) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb.expansion_right hE (mul_mem (star_mem (hb.mem k)) hm)]
    _ = (∑ i, b i * x * star (b i)) * m := by
        simp_rw [Finset.sum_mul, mul_assoc]

variable (hτ : M.IsTrace τ) (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x)
  (hb : IsQuasiBasis M E b) (hpM : p ∈ M) (hp : IsStarProjection p)
  (hpN : ∀ a ∈ N, a * p = p * a) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
  (htp : E p = (t : ℂ) • (1 : H →L[ℂ] H))
  (hsp : ∑ i, b i * p * star (b i) = (s : ℂ) • (1 : H →L[ℂ] H))

include hpM hp in
/-- The projection is one of the star subalgebra `M`. -/
theorem isStarProjection_coe : IsStarProjection (⟨p, hpM⟩ : M.toStarSubalgebra) :=
  ⟨Subtype.ext hp.isIdempotentElem, Subtype.ext hp.isSelfAdjoint⟩

include hpN hp in
/-- For `a` in `N`, the product `a * p` is fixed by `p` on both sides. -/
theorem mul_mul_self {a : H →L[ℂ] H} (ha : a ∈ N) : p * (a * p) = a * p ∧ a * p * p = a * p := by
  rw [← mul_assoc, ← hpN a ha, mul_assoc, hp.isIdempotentElem.eq]
  exact ⟨rfl, rfl⟩

include hE hpN hp in
/-- The expectation of the corner is a left module map over its range. -/
theorem expectation_corner_mul_left {z : ℂ} {a a' : H →L[ℂ] H} (ha : a ∈ M) (ha' : a' ∈ M)
    (hpa' : p * a' = a') : z • (E (z • (E a * p) * a') * p) =
      z • (E a * p) * (z • (E a' * p)) := by
  have hx := hE.map_mem ha
  have hy := hE.map_mem ha'
  rw [smul_mul_assoc z _ a', mul_assoc (E a) p a', hpa',
    hE.map_smul _ (mul_mem (hE.le hx) ha'), hE.map_mul_left hx ha']
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_assoc (E a) p (E a' * p), (mul_mul_self hp hpN hy).1, mul_assoc]

include hE hpN hp in
/-- The expectation of the corner is a right module map over its range. -/
theorem expectation_corner_mul_right {z : ℂ} {a a' : H →L[ℂ] H} (ha : a ∈ M) (ha' : a' ∈ M)
    (hap : a * p = a) : z • (E (a * (z • (E a' * p))) * p) =
      z • (E a * p) * (z • (E a' * p)) := by
  have hx := hE.map_mem ha
  have hy := hE.map_mem ha'
  rw [mul_smul_comm z a, hpN _ hy, ← mul_assoc a p, hap,
    hE.map_smul _ (mul_mem ha (hE.le hy)), hE.map_mul_right ha hy]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← hpN _ hy, mul_assoc (E a) p (E a' * p), (mul_mul_self hp hpN hy).1, mul_assoc]

include hE hpM hτ hτE ht htp in
/-- The expectation of the corner preserves the normalised trace. -/
theorem trace_expectation_corner {a : H →L[ℂ] H} (ha : a ∈ M) :
    (t⁻¹ : ℂ) * τ ((t⁻¹ : ℂ) • (E a * p)) = (t⁻¹ : ℂ) * τ a := by
  have hx := hE.map_mem ha
  rw [hτ.map_smul _ (mul_mem (hE.le hx) hpM), ← hτE _ (mul_mem (hE.le hx) hpM),
    hE.map_mul_left hx hpM, htp, mul_smul_comm, mul_one, hτ.map_smul _ (hE.le hx),
    hτE _ ha, ← mul_assoc (t⁻¹ : ℂ) (t : ℂ), inv_mul_cancel₀ (by simp [ht.ne']), one_mul]

include hτ hE hτE hb hpM hp hpN ht in
/-- The quasi-basis of the corner. -/
theorem sum_corner_expansion {a : H →L[ℂ] H} (ha : a ∈ M) (hpa : p * a = a) (hap : a * p = a) :
    ∑ i, (Real.sqrt t : ℂ) • (p * b i * p) *
      ((t⁻¹ : ℂ) • (E (star ((Real.sqrt t : ℂ) • (p * b i * p)) * a) * p)) = a := by
  have key : ∀ i, star ((Real.sqrt t : ℂ) • (p * b i * p)) * a =
      (Real.sqrt t : ℂ) • (p * (star (b i) * a)) := by
    intro i
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc]
    simp only [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, hpa]
  have hterm : ∀ i, (Real.sqrt t : ℂ) • (p * b i * p) *
      ((t⁻¹ : ℂ) • (E (star ((Real.sqrt t : ℂ) • (p * b i * p)) * a) * p)) =
      p * (b i * E (star (b i) * a)) * p := by
    intro i
    have hy : star (b i) * a ∈ M := mul_mem (star_mem (hb.mem i)) ha
    rw [key i, hE.map_smul _ (mul_mem hpM hy), expectation_mul_comm hτ hE hτE hpM hpN hy,
      mul_assoc (star (b i)), hap]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h2 : (t⁻¹ : ℂ) * (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = 1 := by
      rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le,
        inv_mul_cancel₀ (by simp [ht.ne'])]
    rw [show (p * b i * p) * (E (star (b i) * a) * p) = p * (b i * E (star (b i) * a)) * p by
      rw [mul_assoc (p * b i), (mul_mul_self hp hpN (hE.map_mem hy)).1]
      simp only [mul_assoc]]
    convert one_smul ℂ (p * (b i * E (star (b i) * a)) * p) using 2
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← Finset.mul_sum,
    hb.expansion ha, hpa, hap]

include hp ht hsp in
/-- The index of the quasi-basis of the corner. -/
theorem sum_corner_index :
    ∑ i, (Real.sqrt t : ℂ) • (p * b i * p) * star ((Real.sqrt t : ℂ) • (p * b i * p)) =
      ((t * s : ℝ) : ℂ) • p := by
  have hterm : ∀ i, (Real.sqrt t : ℂ) • (p * b i * p) * star ((Real.sqrt t : ℂ) • (p * b i * p)) =
      (t : ℂ) • (p * (b i * p * star (b i)) * p) := by
    intro i
    have hsq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
    simp only [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
      smul_smul, hsq, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc p p (star (b i) * p), hp.isIdempotentElem.eq]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, hsp, mul_smul_comm, mul_one, smul_mul_assoc, hp.isIdempotentElem.eq,
    smul_smul, Complex.ofReal_mul]

/-- The element of the corner with a given operator value. -/
noncomputable def cornerMk (hpM : p ∈ M) (hp : IsStarProjection p) (a : H →L[ℂ] H) (ha : a ∈ M)
    (h : p * a = a ∧ a * p = a) : StarCorner (isStarProjection_coe hpM hp) :=
  StarCorner.mk _ ⟨a, ha⟩ ⟨Subtype.ext h.1, Subtype.ext h.2⟩

@[simp] theorem val_cornerMk (hpM : p ∈ M) (hp : IsStarProjection p) (a : H →L[ℂ] H) (ha h) :
    ((StarCorner.val (cornerMk hpM hp a ha h) : M.toStarSubalgebra) : H →L[ℂ] H) = a := rfl

/-- Elements of the corner with the same operator value are equal. -/
theorem corner_ext (hpM : p ∈ M) (hp : IsStarProjection p)
    {x y : StarCorner (isStarProjection_coe hpM hp)}
    (h : ((StarCorner.val x : M.toStarSubalgebra) : H →L[ℂ] H) = (StarCorner.val y).1) : x = y :=
  StarCorner.val_injective (Subtype.ext h)

/-- An element of the corner is fixed by `p` on both sides. -/
theorem mul_val_mul_coe (hpM : p ∈ M) (hp : IsStarProjection p)
    (x : StarCorner (isStarProjection_coe hpM hp)) :
    p * (StarCorner.val x).1 = (StarCorner.val x).1 ∧
      (StarCorner.val x).1 * p = (StarCorner.val x).1 :=
  ⟨congrArg Subtype.val (StarCorner.mul_val_mul x).1,
    congrArg Subtype.val (StarCorner.mul_val_mul x).2⟩

/-- The finite-index datum of the corner `p M p` over `N p`, of index `t * s`. -/
noncomputable def cornerDatum :
    AlgebraicTower.Datum (StarCorner (isStarProjection_coe hpM hp)) ι where
  E :=
    { toFun := fun x => (t⁻¹ : ℂ) • cornerMk hpM hp (E (StarCorner.val x).1 * p)
        (mul_mem (hE.map_mem' (StarCorner.val x).2) hpM)
        (mul_mul_self hp hpN (hE.map_mem (StarCorner.val x).2))
      map_add' := fun x y => StarCorner.val_injective (Subtype.ext (by
        simp [hE.map_add (StarCorner.val x).2 (StarCorner.val y).2, add_mul, smul_add]))
      map_smul' := fun a x => StarCorner.val_injective (Subtype.ext (by
        simp [hE.map_smul a (StarCorner.val x).2, smul_comm a])) }
  tr :=
    { toFun := fun x => (t⁻¹ : ℂ) * τ (StarCorner.val x).1
      map_add' := fun x y => by
        simp [hτ.map_add (StarCorner.val x).2 (StarCorner.val y).2, mul_add]
      map_smul' := fun a x => by
        simp [hτ.map_smul a (StarCorner.val x).2, mul_left_comm] }
  u := fun i => ((Real.sqrt t : ℝ) : ℂ) • cornerMk hpM hp (p * b i * p)
    (mul_mem (mul_mem hpM (hb.mem i)) hpM)
    ⟨by simp only [← mul_assoc, hp.isIdempotentElem.eq],
     by rw [mul_assoc (p * b i), hp.isIdempotentElem.eq]⟩
  τ := (t * s)⁻¹
  τ_pos := inv_pos.2 (mul_pos ht hs)
  E_one := corner_ext hpM hp (by
    change (t⁻¹ : ℂ) • (E p * p) = p
    rw [htp, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (by simp [ht.ne']), one_smul])
  E_mul_left := fun x y => corner_ext hpM hp (expectation_corner_mul_left hE hp hpN
    (StarCorner.val x).2 (StarCorner.val y).2 (mul_val_mul_coe hpM hp y).1)
  E_mul_right := fun x y => corner_ext hpM hp (expectation_corner_mul_right hE hp hpN
    (StarCorner.val x).2 (StarCorner.val y).2 (mul_val_mul_coe hpM hp x).2)
  E_star := fun x => corner_ext hpM hp (by
    change (t⁻¹ : ℂ) • (E (star (StarCorner.val x).1) * p) =
      star ((t⁻¹ : ℂ) • (E (StarCorner.val x).1 * p))
    rw [hE.map_star (StarCorner.val x).2, star_smul, star_mul, hp.isSelfAdjoint.star_eq,
      hpN _ (star_mem (hE.map_mem (StarCorner.val x).2))]
    simp)
  tr_comm := fun x y =>
    congrArg ((t⁻¹ : ℂ) * ·) (hτ.mul_comm (StarCorner.val x).2 (StarCorner.val y).2)
  tr_one := by
    change (t⁻¹ : ℂ) * τ p = 1
    rw [← hτE p hpM, htp, hτ.map_smul _ (one_mem M), hτ.map_one, mul_one,
      inv_mul_cancel₀ (by simp [ht.ne'])]
  tr_pos := fun x => by
    change 0 ≤ ((t⁻¹ : ℂ) * τ (star (StarCorner.val x).1 * (StarCorner.val x).1)).re
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le)
      (Complex.nonneg_iff.mp (hτ.star_mul_self_nonneg (StarCorner.val x).2)).1
  tr_E := fun x => trace_expectation_corner hτ hE hτE hpM ht htp (StarCorner.val x).2
  basis := fun x => corner_ext hpM hp (by
    rw [StarCorner.val_sum, AddSubmonoidClass.coe_finsetSum]
    exact sum_corner_expansion hτ hE hτE hb hpM hp hpN ht (StarCorner.val x).2
      (mul_val_mul_coe hpM hp x).1 (mul_val_mul_coe hpM hp x).2)
  index := corner_ext hpM hp (by
    rw [StarCorner.val_sum, AddSubmonoidClass.coe_finsetSum, inv_inv]
    exact sum_corner_index hp ht hsp)

include hτ hE hτE hb hpM hp hpN ht hs htp hsp in
/-- **Jones' restriction for a corner**: the local index `t * s` is `4 cos² (π/n)` or at least
`4`. -/
theorem restriction_corner :
    4 ≤ t * s ∨ ∃ n : ℕ, 3 ≤ n ∧ t * s = 4 * Real.cos (Real.pi / n) ^ 2 := by
  have hpos : 0 < t * s := mul_pos ht hs
  rcases (cornerDatum hτ hE hτE hb hpM hp hpN ht hs htp hsp).restriction with h | ⟨n, hn, h⟩
  · left
    have h' : (t * s)⁻¹ ≤ 1 / 4 := h
    rw [inv_le_comm₀ hpos (by norm_num)] at h'
    linarith
  · exact Or.inr ⟨n, hn, by rwa [show (cornerDatum hτ hE hτE hb hpM hp hpN ht hs htp hsp).τ⁻¹ =
      t * s from inv_inv _] at h⟩

include hτ hE hτE hb hpM hp hpN ht hs htp hsp in
/-- A corner of local index `1` is trivial: `p M p = N p`. -/
theorem exists_mem_eq_mul_of_corner (h1 : t * s = 1) {x : H →L[ℂ] H} (hx : x ∈ M)
    (hpx : p * x = x) (hxp : x * p = x) : ∃ a ∈ N, x = a * p := by
  set D := cornerDatum hτ hE hτE hb hpM hp hpN ht hs htp hsp with hD
  have hfaith : ∀ y, (D.tr (star y * y)).re = 0 → y = 0 := fun y hy => corner_ext hpM hp (by
    refine hτ.eq_zero_of_star_mul_self (StarCorner.val y).2 ?_
    have h : ((t⁻¹ : ℂ) * τ (star (StarCorner.val y).1 * (StarCorner.val y).1)).re = 0 := hy
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at h
    exact Complex.ext ((mul_eq_zero.1 h).resolve_left (inv_ne_zero ht.ne'))
      (Complex.nonneg_iff.mp (hτ.star_mul_self_nonneg (StarCorner.val y).2)).2.symm)
  have hfix : ∀ y, D.E y = y :=
    expectation_eq_self_of_tau_eq_one D (show (t * s)⁻¹ = 1 by rw [h1, inv_one]) hfaith
  have h := hfix (cornerMk hpM hp x hx ⟨hpx, hxp⟩)
  refine ⟨(t⁻¹ : ℂ) • E x, N.smul_mem _ (hE.map_mem hx), ?_⟩
  rw [smul_mul_assoc]
  exact (congrArg (fun z => (StarCorner.val z).1) h).symm

end SmallIndexSubfactors
