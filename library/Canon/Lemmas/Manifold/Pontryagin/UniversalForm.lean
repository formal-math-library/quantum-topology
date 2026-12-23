/-
The universal Pontryagin form on the idempotents of an algebra with a trace.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# The universal Pontryagin form on idempotents

Let `A` be a finite-dimensional algebra with a linear form `T` such that `T (xy) = T (yx)`.  The
four-form `(a; h) ↦ Σ sign σ • T (a h_{σ0} h_{σ1} h_{σ2} h_{σ3})` restricts to a closed form on
the set of idempotents: for a smooth family of projections `Π` it is the trace of `Π (dΠ)⁴`.
Along a segment of idempotents its two end values differ by the exterior derivative of a form
which is evaluated by a quadrature of order five.

## Main definitions

* `Manifold.idemForm T`: the four-form, linear in the point.
* `Manifold.transgression T`: the three-form on pairs.

## Main results

* `Manifold.extDeriv_idemForm_eq_zero`: closedness on idempotents.
* `Manifold.extDeriv_transgression`: the difference of the values at the ends of a segment.
* `Manifold.idemForm_eq_of_map`: passage to a compression which is multiplicative.
-/

open scoped ContDiff
open Finset

noncomputable section

namespace Manifold

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (T : A →L[ℝ] ℝ)

/-- The multilinear form `(x₀, …, x₄) ↦ T (x₀ x₁ x₂ x₃ x₄)`. -/
def powerTrace : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => A) ℝ :=
  T.compContinuousMultilinearMap (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 5 A)

/-- The value of the multilinear form. -/
theorem powerTrace_apply (x : Fin 5 → A) :
    powerTrace T x = T (x 0 * x 1 * x 2 * x 3 * x 4) := by
  simp [powerTrace, List.ofFn_succ, mul_assoc]

section Idempotents

omit [NormedAlgebra ℝ A] in
/-- An element anticommuting with the symmetry of an idempotent is carried by it to the
complement. -/
theorem mul_eq_mul_one_sub {a h : A} (hh : a * h + h * a = h) : a * h = h * (1 - a) := by
  rw [mul_sub, mul_one]
  exact eq_sub_of_add_eq hh

/-- The trace of a product of five elements which anticommute with the symmetry of one idempotent
is zero. -/
theorem trace_mul_five_eq_zero (hT : ∀ x y, T (x * y) = T (y * x)) {a : A} (ha : a * a = a)
    {h : Fin 5 → A} (hh : ∀ i, a * h i + h i * a = h i) :
    T (h 0 * h 1 * h 2 * h 3 * h 4) = 0 := by
  have h1 : ∀ i, a * h i = h i * (1 - a) := fun i => mul_eq_mul_one_sub (hh i)
  have h2 : ∀ i, (1 - a) * h i = h i * a := fun i => by
    rw [sub_mul, one_mul, h1, mul_sub, mul_one, sub_sub_cancel]
  have hx : a * (h 0 * h 1 * h 2 * h 3 * h 4) = h 0 * h 1 * h 2 * h 3 * h 4 * (1 - a) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, mul_assoc (h 0), h2,
      ← mul_assoc (h 0), mul_assoc (h 0 * h 1), h1, ← mul_assoc (h 0 * h 1),
      mul_assoc (h 0 * h 1 * h 2), h2, ← mul_assoc (h 0 * h 1 * h 2),
      mul_assoc (h 0 * h 1 * h 2 * h 3), h1, ← mul_assoc (h 0 * h 1 * h 2 * h 3)]
  have hy : (1 - a) * (h 0 * h 1 * h 2 * h 3 * h 4) = h 0 * h 1 * h 2 * h 3 * h 4 * a := by
    rw [sub_mul, one_mul, hx, mul_sub, mul_one, sub_sub_cancel]
  set x := h 0 * h 1 * h 2 * h 3 * h 4
  have e1 : T (a * x) = 0 := by
    have : T (a * x) = T (a * x * a) := by
      conv_lhs => rw [← ha, mul_assoc, hT]
    rw [this, hx, mul_assoc, sub_mul, one_mul, ha, sub_self, mul_zero, map_zero]
  have e2 : T ((1 - a) * x) = 0 := by
    have : T ((1 - a) * x) = T ((1 - a) * x * (1 - a)) := by
      conv_lhs => rw [← (IsIdempotentElem.one_sub (a := a) ha).eq, mul_assoc, hT]
    rw [this, hy, mul_assoc, mul_sub, mul_one, ha, sub_self, mul_zero, map_zero]
  rw [sub_mul, one_mul, map_sub, e1, sub_zero] at e2
  exact e2

end Idempotents

variable [FiniteDimensional ℝ A]

/-- **The universal form**: at `a`, the alternation of `h ↦ T (a h₀ h₁ h₂ h₃)`.  It is linear in
the point. -/
def idemForm : A →L[ℝ] A [⋀^Fin 4]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ContinuousMultilinearMap.alternatization ((powerTrace T).curryLeft a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        ext v
        simp only [map_smul, ContinuousMultilinearMap.alternatization_apply_apply,
          ContinuousAlternatingMap.smul_apply, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _ }

/-- The value of the universal form. -/
theorem idemForm_apply (a : A) (h : Fin 4 → A) :
    idemForm T a h = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      T (a * h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) := by
  show ContinuousMultilinearMap.alternatization ((powerTrace T).curryLeft a) h = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (powerTrace T).curryLeft a (h ∘ σ) =
      T (a * h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) := by
    rw [ContinuousMultilinearMap.curryLeft_apply, powerTrace_apply]
    rfl
  rw [h1, Units.smul_def, zsmul_eq_mul]

/-- The universal form vanishes on five vectors tangent to the idempotents at one point. -/
theorem idemForm_eq_zero_of_tangent (hT : ∀ x y, T (x * y) = T (y * x)) {a : A} (ha : a * a = a)
    {u : A} (hu : a * u + u * a = u) {h : Fin 4 → A} (hh : ∀ i, a * h i + h i * a = h i) :
    idemForm T u h = 0 := by
  rw [idemForm_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hk : ∀ i, a * (Matrix.vecCons u (h ∘ σ)) i + (Matrix.vecCons u (h ∘ σ)) i * a =
      (Matrix.vecCons u (h ∘ σ)) i := Fin.cases hu fun i => hh _
  have := trace_mul_five_eq_zero T hT ha hk
  rw [show T (u * h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) = 0 from this, mul_zero]

/-- The exterior derivative of a form which is linear in the point. -/
theorem extDeriv_linear {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) (x : E)
    (v : Fin (k + 1) → E) :
    _root_.extDeriv (fun y => L y) x v = ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) • L (v i) (i.removeNth v) := by
  simp only [_root_.extDeriv, ContinuousLinearMap.fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- **The universal form is closed on the idempotents.** -/
theorem extDeriv_idemForm_eq_zero (hT : ∀ x y, T (x * y) = T (y * x)) {a : A} (ha : a * a = a)
    {v : Fin 5 → A} (hv : ∀ i, a * v i + v i * a = v i) :
    _root_.extDeriv (fun y => idemForm T y) a v = 0 := by
  rw [extDeriv_linear]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [idemForm_eq_zero_of_tangent T hT ha (hv i) (h := i.removeNth v) fun j => hv _, smul_zero]

/-- A compression which is multiplicative on a set closed under products and compatible with the
traces carries one universal form to the other. -/
theorem idemForm_eq_of_map {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
    (T' : B →L[ℝ] ℝ) (φ : A → B) (P : A → Prop) (hP : ∀ x y, P x → P y → P (x * y))
    (hφ : ∀ x y, P x → P y → φ (x * y) = φ x * φ y) (hφT : ∀ x, P x → T x = T' (φ x))
    {a : A} (ha : P a) {h : Fin 4 → A} (hh : ∀ i, P (h i)) :
    idemForm T a h = idemForm T' (φ a) (φ ∘ h) := by
  rw [idemForm_apply, idemForm_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 := hP _ _ ha (hh (σ 0))
  have h2 := hP _ _ h1 (hh (σ 1))
  have h3 := hP _ _ h2 (hh (σ 2))
  rw [hφT _ (hP _ _ h3 (hh (σ 3))), hφ _ _ h3 (hh _), hφ _ _ h2 (hh _), hφ _ _ h1 (hh _),
    hφ _ _ ha (hh _)]
  rfl

/-! ### Segments of idempotents -/

/-- The point of parameter `s` of the segment from the first to the second entry of a pair. -/
def segmentAt (s : ℝ) : A × A →L[ℝ] A :=
  ContinuousLinearMap.fst ℝ A A + s • (ContinuousLinearMap.snd ℝ A A - ContinuousLinearMap.fst ℝ A A)

omit [FiniteDimensional ℝ A] in
/-- The point of a segment. -/
@[simp]
theorem segmentAt_apply (s : ℝ) (p : A × A) : segmentAt s p = p.1 + s • (p.2 - p.1) :=
  rfl

/-- The difference of the entries of a pair. -/
def pairDiff : A × A →L[ℝ] A :=
  ContinuousLinearMap.snd ℝ A A - ContinuousLinearMap.fst ℝ A A

omit [FiniteDimensional ℝ A] in
/-- The difference of a pair. -/
@[simp]
theorem pairDiff_apply (p : A × A) : pairDiff p = p.2 - p.1 :=
  rfl

/-- The three-form on pairs given at parameter `s` by inserting the difference into the universal
form at the point of the segment. -/
def segmentForm (s : ℝ) (p : A × A) : (A × A) [⋀^Fin 3]→L[ℝ] ℝ :=
  ((idemForm T (segmentAt s p)).curryLeft (pairDiff p)).compContinuousLinearMap (segmentAt s)

/-- The value of the three-form at a parameter. -/
theorem segmentForm_apply (s : ℝ) (p : A × A) (v : Fin 3 → A × A) :
    segmentForm T s p v =
      idemForm T (segmentAt s p) (Matrix.vecCons (pairDiff p) fun i => segmentAt s (v i)) :=
  rfl

/-- The nodes of the quadrature of order five on the unit interval. -/
def quadNode (k : Fin 5) : ℝ := (k : ℕ) / 4

/-- The weights of the quadrature of order five on the unit interval. -/
def quadWeight : Fin 5 → ℝ := ![7 / 90, 32 / 90, 12 / 90, 32 / 90, 7 / 90]

/-- The quadrature integrates the derivatives of the monomials of degree at most five exactly. -/
theorem sum_quadWeight_mul {n : ℕ} (hn : n ≤ 5) :
    ∑ k, quadWeight k * ((n : ℝ) * quadNode k ^ (n - 1)) = 1 ^ n - 0 ^ n := by
  interval_cases n <;> norm_num [Fin.sum_univ_succ, quadWeight, quadNode]

/-- **Quadrature along a line**: the weighted sum of the derivatives of a multilinear form in
five variables along a segment is the difference of its values at the ends. -/
theorem sum_quadWeight_mul_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => E) ℝ) (x y : Fin 5 → E) :
    ∑ k, quadWeight k * ∑ i, F (Function.update (x + quadNode k • y) i (y i)) =
      F (x + y) - F x := by
  classical
  have hexp : ∀ t : ℝ, F (x + t • y) =
      ∑ s : Finset (Fin 5), t ^ sᶜ.card * F (s.piecewise x y) := fun t => by
    rw [F.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := F.map_piecewise_smul (fun _ => t) (s.piecewise x y) sᶜ
    rw [Finset.prod_const, smul_eq_mul] at h
    rw [← h]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  have hd : ∀ t : ℝ, ∑ i, F (Function.update (x + t • y) i (y i)) =
      ∑ s : Finset (Fin 5), (sᶜ.card : ℝ) * t ^ (sᶜ.card - 1) * F (s.piecewise x y) := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => F (x + u • y)) (F.linearDeriv (x + t • y) y) t :=
      (F.hasFDerivAt (x + t • y)).comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const y).const_add x)
    have h2 : HasDerivAt (fun u : ℝ => F (x + u • y))
        (∑ s : Finset (Fin 5), (sᶜ.card : ℝ) * t ^ (sᶜ.card - 1) * F (s.piecewise x y)) t := by
      simp only [hexp]
      exact HasDerivAt.fun_sum fun s _ => (hasDerivAt_pow _ t).mul_const _
    have h := h1.unique h2
    rwa [ContinuousMultilinearMap.linearDeriv_apply] at h
  have h0 : F x = F (x + (0 : ℝ) • y) := by simp
  have h1 : F (x + y) = F (x + (1 : ℝ) • y) := by simp
  rw [h0, h1, hexp, hexp, ← Finset.sum_sub_distrib]
  simp only [hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sub_mul, ← sum_quadWeight_mul (card_le_univ sᶜ |>.trans (by simp)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The derivative of a weighted sum of functions. -/
theorem fderiv_weighted_sum {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    (c : ι → ℝ) {f : ι → X → ℝ} {x : X} (hf : ∀ k, DifferentiableAt ℝ (f k) x) (u : X) :
    fderiv ℝ (fun q => ∑ k, c k * f k q) x u = ∑ k, c k * fderiv ℝ (f k) x u := by
  rw [fderiv_fun_sum fun k _ => (hf k).const_mul _]
  simp [fderiv_const_mul (hf _)]

/-- **The transgression**: the quadrature of the three-forms over the segment. -/
def transgression (p : A × A) : (A × A) [⋀^Fin 3]→L[ℝ] ℝ :=
  ∑ k, quadWeight k • segmentForm T (quadNode k) p

/-- The three-form at a parameter is smooth. -/
theorem contDiff_segmentForm (s : ℝ) : ContDiff ℝ ∞ (segmentForm T s) := by
  have h1 : ContDiff ℝ ∞ fun p : A × A => (idemForm T (segmentAt s p)).curryLeft (pairDiff p) :=
    (((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := A) (F := ℝ) (n := 3)
      ).toContinuousLinearMap.contDiff.comp ((idemForm T).comp (segmentAt s)).contDiff).clm_apply
        pairDiff.contDiff)
  exact contDiff_alternating_compContinuousLinearMap.comp (h1.prodMk contDiff_const)

/-- The transgression is smooth. -/
theorem contDiff_transgression : ContDiff ℝ ∞ (transgression T) :=
  ContDiff.sum fun k _ => (contDiff_segmentForm T _).const_smul (quadWeight k)

/-- A pair all of whose segment consists of idempotents. -/
def IsIdemSegment (p : A × A) : Prop :=
  ∀ s : ℝ, segmentAt s p * segmentAt s p = segmentAt s p

omit [FiniteDimensional ℝ A] in
/-- The difference of the ends of a segment of idempotents is tangent to them along it. -/
theorem IsIdemSegment.tangent_pairDiff {p : A × A} (hp : IsIdemSegment p) (s : ℝ) :
    segmentAt s p * pairDiff p + pairDiff p * segmentAt s p = pairDiff p := by
  simp only [segmentAt_apply, pairDiff_apply]
  have e : ∀ t : ℝ, t • (p.1 * (p.2 - p.1) + (p.2 - p.1) * p.1 - (p.2 - p.1)) +
      t ^ 2 • ((p.2 - p.1) * (p.2 - p.1)) = 0 := fun t => by
    have h0 : p.1 * p.1 = p.1 := by simpa using hp 0
    have h := sub_eq_zero.2 (hp t)
    simp only [segmentAt_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h0] at h
    rw [← h]
    module
  have e1 := e 1
  have e2 := e (-1)
  simp only [one_smul, one_pow, neg_one_sq, neg_one_smul] at e1 e2
  have hcc : (p.2 - p.1) * (p.2 - p.1) = 0 := by
    have h := congrArg₂ (· + ·) e1 e2
    simp only [add_zero] at h
    have h2 : (2 : ℝ) • ((p.2 - p.1) * (p.2 - p.1)) = 0 := by
      rw [← h]
      module
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hcc, add_zero] at e1
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, smul_zero, add_zero, add_zero]
  exact sub_eq_zero.1 e1

/-- The derivative of the form at a parameter, evaluated on fixed vectors. -/
theorem fderiv_segmentForm_apply (s : ℝ) (p u : A × A) (w : Fin 3 → A × A) :
    fderiv ℝ (fun q => segmentForm T s q w) p u =
      idemForm T (segmentAt s u) (Matrix.vecCons (pairDiff p) fun i => segmentAt s (w i)) +
      idemForm T (segmentAt s p) (Matrix.vecCons (pairDiff u) fun i => segmentAt s (w i)) := by
  let B : A →L[ℝ] A →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ A (A [⋀^Fin 3]→L[ℝ] ℝ) ℝ
      (ContinuousAlternatingMap.apply ℝ A ℝ fun i => segmentAt s (w i))).comp
      ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := A) (F := ℝ) (n := 3)
        ).toContinuousLinearMap.comp (idemForm T))
  have h := B.hasFDerivAt_of_bilinear ((segmentAt s (A := A)).hasFDerivAt (x := p))
    (pairDiff.hasFDerivAt (x := p))
  have hf : (fun q => segmentForm T s q w) = fun q => B (segmentAt s q) (pairDiff q) := rfl
  rw [hf, h.fderiv]
  exact add_comm _ _

/-- The universal form as a multilinear form in the point and the four vectors. -/
def idemFormUncurry : ContinuousMultilinearMap ℝ (fun _ : Fin 5 => A) ℝ :=
  ((ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := A) (F := ℝ)
    (ι := Fin 4)).toContinuousLinearMap.comp (idemForm T)).uncurryLeft

/-- The value of the multilinear form. -/
theorem idemFormUncurry_apply (x : Fin 5 → A) :
    idemFormUncurry T x = idemForm T (x 0) (Fin.tail x) :=
  rfl

/-- A vector put in front of the others in an alternating form, moved to its place. -/
theorem map_update_eq_zsmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (f : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (h : Fin (n + 1) → E) (d : E) (i : Fin (n + 1)) :
    f (Function.update h i d) = (-1) ^ (i : ℕ) • f (Matrix.vecCons d (i.removeNth h)) := by
  rw [show Function.update h i d = i.insertNth d (i.removeNth h) from
    (Fin.insertNth_removeNth i d h).symm]
  exact f.toAlternatingMap.map_insertNth i d _

/-- The derivative of the universal form along a line, as an alternated sum. -/
theorem sum_update_eq {a c : A} {h d : Fin 4 → A}
    (hcl : ∑ i : Fin 5, (-1) ^ (i : ℕ) •
      idemForm T (Matrix.vecCons c h i) (i.removeNth (Matrix.vecCons c h)) = 0) :
    ∑ i : Fin 5, idemFormUncurry T
      (Function.update (Matrix.vecCons a h) i (Matrix.vecCons c d i)) =
    ∑ i : Fin 4, (-1) ^ (i : ℕ) • (idemForm T (h i) (Matrix.vecCons c (i.removeNth h)) +
      idemForm T a (Matrix.vecCons (d i) (i.removeNth h))) := by
  rw [Fin.sum_univ_succ] at hcl ⊢
  have e0 : (0 : Fin 5).removeNth (Matrix.vecCons c h) = h := funext fun j => rfl
  have es : ∀ i : Fin 4, (Fin.succ i).removeNth (Matrix.vecCons c h) =
      Matrix.vecCons c (i.removeNth h) := fun i => funext (Fin.cases
        (by simp [Fin.removeNth]) fun j => by simp [Fin.removeNth])
  simp only [e0, es, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_succ, pow_succ', neg_one_mul, neg_smul, Finset.sum_neg_distrib] at hcl
  rw [← sub_eq_add_neg, sub_eq_zero] at hcl
  simp only [idemFormUncurry_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, smul_add,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · have e1 : Fin.tail (Function.update (Matrix.vecCons a h) 0 c) = h := funext fun j => by
      simp [Fin.tail]
    rw [e1, Function.update_self, hcl]
  · have e2 : Fin.tail (Function.update (Matrix.vecCons a h) i.succ (d i)) =
        Function.update h i (d i) := funext fun j => by
      simp [Fin.tail, Function.update_apply]
    rw [e2, Function.update_of_ne (Fin.succ_ne_zero i).symm, Matrix.cons_val_zero,
      map_update_eq_zsmul]

/-- The exterior derivative of the transgression as a weighted sum of alternated sums. -/
theorem extDeriv_transgression_eq_sum (p : A × A) (v : Fin 4 → A × A) :
    _root_.extDeriv (transgression T) p v = ∑ k, quadWeight k * ∑ i : Fin 4,
      (-1) ^ (i : ℕ) • (idemForm T (segmentAt (quadNode k) (v i))
          (Matrix.vecCons (pairDiff p) (i.removeNth fun j => segmentAt (quadNode k) (v j))) +
        idemForm T (segmentAt (quadNode k) p) (Matrix.vecCons (pairDiff (v i))
          (i.removeNth fun j => segmentAt (quadNode k) (v j)))) := by
  have hd : DifferentiableAt ℝ (transgression T) p :=
    (contDiff_transgression T).differentiable (by simp) p
  have hsd : ∀ (s : ℝ) (w : Fin 3 → A × A),
      DifferentiableAt ℝ (fun q => segmentForm T s q w) p := fun s w =>
    (DifferentiableAt.comp (g := fun f : (A × A) [⋀^Fin 3]→L[ℝ] ℝ => f w) (f := segmentForm T s) p
      (ContinuousAlternatingMap.apply ℝ (A × A) ℝ w).differentiableAt
      ((contDiff_segmentForm T s).differentiable (by simp) p) :)
  have hfd : ∀ (w : Fin 3 → A × A) (u : A × A),
      fderiv ℝ (fun q => transgression T q w) p u =
        ∑ k, quadWeight k * fderiv ℝ (fun q => segmentForm T (quadNode k) q w) p u := fun w u => by
    have : (fun q => transgression T q w) =
        fun q => ∑ k, quadWeight k * segmentForm T (quadNode k) q w := funext fun q => by
      simp only [transgression, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [this]
    exact fderiv_weighted_sum quadWeight (fun k => hsd _ w) u
  rw [_root_.extDeriv_apply hd]
  simp only [hfd, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_segmentForm_apply, mul_smul_comm]
  rfl

/-- **The transgression identity.** -/
theorem extDeriv_transgression (hT : ∀ x y, T (x * y) = T (y * x)) {p : A × A}
    (hp : IsIdemSegment p) {v : Fin 4 → A × A}
    (hv : ∀ s i, segmentAt s p * segmentAt s (v i) + segmentAt s (v i) * segmentAt s p =
      segmentAt s (v i)) :
    _root_.extDeriv (transgression T) p v =
      idemForm T p.2 (fun i => (v i).2) - idemForm T p.1 (fun i => (v i).1) := by
  set x : Fin 5 → A := Matrix.vecCons p.1 fun i => (v i).1
  set y : Fin 5 → A := Matrix.vecCons (pairDiff p) fun i => pairDiff (v i)
  have hline : ∀ s : ℝ, x + s • y = Matrix.vecCons (segmentAt s p) fun i => segmentAt s (v i) :=
    fun s => funext (Fin.cases rfl fun i => rfl)
  have hq := sum_quadWeight_mul_deriv (idemFormUncurry T) x y
  have hxy : x + y = Matrix.vecCons p.2 fun i => (v i).2 :=
    funext (Fin.cases (add_sub_cancel _ _) fun i => add_sub_cancel _ _)
  rw [hxy, idemFormUncurry_apply, idemFormUncurry_apply] at hq
  refine Eq.trans ?_ hq
  rw [extDeriv_transgression_eq_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg (quadWeight k * ·) ?_
  rw [hline]
  have hcl := extDeriv_idemForm_eq_zero T hT (hp (quadNode k))
    (v := Matrix.vecCons (pairDiff p) fun i => segmentAt (quadNode k) (v i))
    (Fin.cases (hp.tangent_pairDiff _) fun i => hv _ i)
  rw [extDeriv_linear] at hcl
  exact (sum_update_eq T hcl).symm

end Manifold

end
