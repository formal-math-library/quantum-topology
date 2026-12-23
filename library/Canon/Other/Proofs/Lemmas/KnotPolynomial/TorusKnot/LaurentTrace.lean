import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.ColourMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.WeightTrace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableBracket
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The traces of the torus braid in one weight, as Laurent polynomials

The `(n + 1)`th power of the positive braid that moves one of `n + 1` strands across all others is
a scalar on the highest weight vectors of each weight. So for `q` prime to `n + 1` the difference
of the traces of its `q`th power in the weights `μ` and `μ + 2` is, after the substitution
`A = B ^ (n + 1)`, a monomial in `B`, whose coefficient is found at `B = 1`, where the braid
permutes the labels cyclically.

## Main results

* `Canon.TorusKnotJones.fiberTrace_neg`, `Canon.TorusKnotJones.powerSubst_fiberTrace_sub`
-/

noncomputable section

open Finset LaurentPolynomial Canon.QHolonomicity Canon.QHolonomicity.WeightModule

namespace Canon.TorusKnotJones

/-- Sums over the fibres of a weight, less those two above, as one sum over the points. -/
theorem sum_mul_fiber_sub {ι R : Type*} [Fintype ι] [CommRing R] (wt : ι → ℤ) {S : Finset ℤ}
    (h₀ : ∀ i, wt i ∈ S) (h₂ : ∀ i, wt i - 2 ∈ S) (g : ℤ → R) (x : ι → R) :
    ∑ μ ∈ S, g μ * (∑ i with wt i = μ, x i - ∑ i with wt i = μ + 2, x i) =
      ∑ i, (g (wt i) - g (wt i - 2)) * x i := by
  simp only [mul_sub, sum_sub_distrib, sub_mul, mul_sum]
  congr 1
  · rw [← sum_fiberwise_of_maps_to (fun i _ => h₀ i) fun i => g (wt i) * x i]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  · rw [← sum_fiberwise_of_maps_to (fun i _ => h₂ i) fun i => g (wt i - 2) * x i]
    refine sum_congr rfl fun μ _ => ?_
    refine sum_congr (filter_congr fun i _ => by omega) fun i hi => ?_
    rw [(mem_filter.1 hi).2]

variable (N n q : ℕ)

/-- The weight of a labelling of `n + 1` strands of colour `N`. -/
def labelWeight (w : Fin (n + 1) → Fin N) : ℤ := ∑ i, ((N : ℤ) - 1 - 2 * ((w i : ℕ) : ℤ))

/-- The weight of a labelling is its weight in the tensor power of the irreducible module. -/
theorem wt_power_irreducible {K : Type*} [Field K] (A : Kˣ) (w : Fin (n + 1) → Fin N) :
    ((irreducible A N).power A (n + 1)).wt w = labelWeight N n w :=
  wt_power (A := A) (irreducible A N) w

/-- The weight of a constant labelling. -/
theorem labelWeight_const (j : Fin N) :
    labelWeight N n (fun _ => j) = ((n : ℤ) + 1) * ((N : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) := by
  simp [labelWeight]
  ring

/-- The sum of the diagonal of the `q`th power of the torus braid over one weight, in labels from
the lowest weight and without the framing factor. -/
def fiberTrace (μ : ℤ) : ℤ[T;T⁻¹] :=
  ∑ w with labelWeight N n w = μ, (colourProd laurentVariable N n ^ q) w w

/-- The value of an integral Laurent polynomial at one. -/
def atOne : ℤ[T;T⁻¹] →+* ℤ := eval₂ (RingHom.id ℤ) 1

/-- Extension of scalars to `ℂ` after the substitution `T ↦ T ^ p`. -/
def powerSubst (p : ℕ) : ℤ[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ)).comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (p : ℤ)))

@[simp]
theorem powerSubst_T (p : ℕ) (k : ℤ) : powerSubst p (T k) = T ((p : ℤ) * k) := by
  change AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ)
      (AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (p : ℤ))
        (AddMonoidAlgebra.single k (1 : ℤ))) = AddMonoidAlgebra.single ((p : ℤ) * k) (1 : ℂ)
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- A substitution by a positive power is injective. -/
theorem powerSubst_injective {p : ℕ} (hp : p ≠ 0) : Function.Injective (powerSubst p) := by
  intro f g h
  refine AddMonoidAlgebra.mapDomain_injective
    (fun a b h => mul_left_cancel₀ (Int.natCast_ne_zero.2 hp) h) ?_
  exact AddMonoidAlgebra.map_injective _ (RingHom.injective_int (Int.castRingHom ℂ)) h

/-- Laurent polynomials over `ℂ` as rational functions. -/
def complexLaurentToRatFunc : ℂ[T;T⁻¹] →+* RatFunc ℂ :=
  eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- Laurent polynomials over `ℂ` embed in the rational functions. -/
theorem complexLaurentToRatFunc_injective : Function.Injective complexLaurentToRatFunc := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨m, g, hg⟩ := f.exists_T_pow
  have h : ∀ g : Polynomial ℂ, complexLaurentToRatFunc (Polynomial.toLaurent g) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) g :=
    RingHom.congr_fun (f := complexLaurentToRatFunc.comp Polynomial.toLaurent)
      (Polynomial.ringHom_ext (fun a => by simp [complexLaurentToRatFunc])
        (by simp [complexLaurentToRatFunc]))
  have h0 := h g
  rw [hg, map_mul, hf, zero_mul, eq_comm, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
    at h0
  rw [h0, map_zero, eq_comm] at hg
  exact (mul_eq_zero.1 hg).resolve_right (isUnit_T _).ne_zero

/-- At one only the constant labellings contribute to the trace in one weight. -/
theorem atOne_fiberTrace (hq : Nat.Coprime q (n + 1)) (μ : ℤ) :
    atOne (fiberTrace N n q μ) =
      ∑ j : Fin N with labelWeight N n (fun _ => j) = μ, (1 : ℤ) := by
  have hu : Units.map atOne.toMonoidHom laurentVariable = 1 := Units.ext <| by
    change atOne (laurentVariable : ℤ[T;T⁻¹]) = 1
    simp [atOne, laurentVariable]
  have hmap : ∀ w, atOne ((colourProd laurentVariable N n ^ q) w w) =
      (colourProd (1 : ℤˣ) N n ^ q) w w := fun w => by
    rw [← hu, ← colourProd_map, ← map_pow]
    rfl
  have h := sum_colourProd_one_diag N n hq
    fun w => if labelWeight N n w = μ then (1 : ℤ) else 0
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter] at h
  simp only [fiberTrace, map_sum, hmap, h]

variable {N n q}

/-- The difference of the traces in two adjacent weights is a monomial after the substitution
`A = B ^ (n + 1)`, for a weight at least `-1`. -/
theorem powerSubst_fiberTrace_sub_of_pos (b : ℕ) {μ : ℤ} (hμ : 0 < μ + 2) :
    powerSubst (n + 1) (T ((((b + 1 : ℕ) : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)) *
        (fiberTrace (b + 1) n q μ - fiberTrace (b + 1) n q (μ + 2))) =
      C ((atOne (fiberTrace (b + 1) n q μ - fiberTrace (b + 1) n q (μ + 2)) : ℤ) : ℂ) *
        T ((μ * (μ + 2) - ((n : ℤ) + 1) * (((b + 1 : ℕ) : ℤ) ^ 2 - 1)) * q) := by
  set ψ := powerSubst (n + 1)
  set φ : ℤ[T;T⁻¹] →+* RatFunc ℂ := complexLaurentToRatFunc.comp ψ
  set B : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hφ : Function.Injective φ :=
    complexLaurentToRatFunc_injective.comp (powerSubst_injective n.succ_ne_zero)
  set A : (RatFunc ℂ)ˣ := Units.map φ.toMonoidHom laurentVariable with hA'
  have hTB : ∀ k : ℤ, complexLaurentToRatFunc (T k) = ((B ^ k : (RatFunc ℂ)ˣ) : RatFunc ℂ) :=
    fun k => eval₂_T RatFunc.C B k
  have hAT : ∀ k : ℤ, φ (T k) = ((A ^ k : (RatFunc ℂ)ˣ) : RatFunc ℂ) := fun k => by
    rw [hA', ← map_zpow]
    exact congrArg φ (val_laurentVariable_zpow k).symm
  have hAB : ∀ k : ℤ, A ^ k = B ^ (((n : ℤ) + 1) * k) := fun k => Units.ext <| by
    rw [← hAT, ← hTB]
    simp [φ, ψ]
  have hA : ∀ k : ℤ, A ^ k = 1 → k = 0 := fun k hk => by
    have h : (T k : ℤ[T;T⁻¹]) = T 0 := hφ ((hAT k).trans (by simp [hk]))
    by_contra hk0
    have h2 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff k) h
    simp only [T_apply, if_neg (Ne.symm hk0)] at h2
    exact one_ne_zero h2
  have hA₀ := forall_pow_ne_one hA
  set M := (irreducible A (b + 1)).power A (n + 1)
  set X := torusMatrix A (b + 1) n
  have hX := preservesWeight_torusMatrix_pow (A := A) (N := b + 1) (n := n)
  have hwt : ∀ ν, M.weightTrace (X ^ q) ν =
      φ (T ((((b + 1 : ℕ) : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)) * fiberTrace (b + 1) n q ν) := by
    intro ν
    rw [map_mul, hAT, weightTrace, fiberTrace, map_sum, mul_sum, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
    refine sum_congr (filter_congr fun w _ => by rw [wt_power_irreducible]) fun w _ => ?_
    rw [torusMatrix_pow_diag _ _ hA, hA', ← colourProd_map, ← map_pow]
    rfl
  have hmem : ∀ k, ∀ x ∈ M.highest μ, (X ^ k).mulVec x ∈ M.highest μ := fun k x hx =>
    mulVec_mem_highest (hX k) (torusMatrix_pow_commute_raise hA₀ k) hx
  have htr := weightTrace_sub_eq_trace_highest hA₀
    (hasCommutatorRelation_power (hasCommutatorRelation_irreducible A (b + 1)) (n + 1)) (hX q)
    (torusMatrix_pow_commute_lower hA₀ q) (torusMatrix_pow_commute_raise hA₀ q) hμ
  set U : Module.End (RatFunc ℂ) (M.highest μ) :=
    X.mulVecLin.restrict fun x hx => by simpa using hmem 1 x hx
  have hpow : ∀ (k : ℕ) (x : M.highest μ), ((U ^ k) x).1 = (X ^ k).mulVec x.1 := fun k => by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      rfl
  have hUq : U ^ q = (X ^ q).mulVecLin.restrict (hmem q) :=
    LinearMap.ext fun x => Subtype.ext (hpow q x)
  set E : ℤ := μ * (μ + 2) - ((n : ℤ) + 1) * (((b + 1 : ℕ) : ℤ) ^ 2 - 1)
  set r : RatFunc ℂ := ((B ^ E : (RatFunc ℂ)ˣ) : RatFunc ℂ)
  have hU : U ^ (n + 1) = r ^ (n + 1) • 1 := LinearMap.ext fun x => Subtype.ext <| by
    rw [hpow, ascProd_pow_mulVec_highest hA₀ b x.2, hAB]
    simp only [r, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul]
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (B ^ E), ← zpow_mul]
    congr 3
    simp only [E]
    push_cast
    ring
  obtain ⟨c, hc⟩ := trace_pow_eq_algebraMap_mul
    (Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero) n.succ_ne_zero (Units.ne_zero _) hU q
  rw [hwt, hwt, ← map_sub, ← mul_sub, ← hUq, hc] at htr
  have key : ψ (T ((((b + 1 : ℕ) : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)) *
      (fiberTrace (b + 1) n q μ - fiberTrace (b + 1) n q (μ + 2))) = C c * T (E * q) := by
    refine complexLaurentToRatFunc_injective (htr.trans ?_)
    rw [map_mul, hTB, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      complexLaurentToRatFunc, eval₂_C, RatFunc.algebraMap_eq_C]
  set ev : ℂ[T;T⁻¹] →+* ℂ := eval₂ (RingHom.id ℂ) 1
  have hev : ∀ f, ev (ψ f) = (atOne f : ℂ) := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | C_mul_T k a => simp [ev, ψ, atOne]
  have h1 := congrArg ev key
  rw [hev] at h1
  simp [ev, atOne] at h1
  rw [key, ← h1]
  simp [atOne]

/-- Opposite weights have the same sum of diagonal entries. -/
theorem fiberTrace_neg (N n q : ℕ) (ν : ℤ) : fiberTrace N n q (-ν) = fiberTrace N n q ν := by
  have hA := forall_pow_ne_one QHolonomicity.bracketUnit_zpow_inj
  set A := QHolonomicity.bracketUnit
  have key := weightTrace_neg hA
    (hasCommutatorRelation_power (hasCommutatorRelation_irreducible A N) (n + 1))
    (preservesWeight_torusMatrix_pow (A := A) q) (torusMatrix_pow_commute_lower hA q) ν
  have hwt : ∀ ν, ((irreducible A N).power A (n + 1)).weightTrace
      (torusMatrix A N n ^ q) ν =
      ((A ^ ((N : ℤ) ^ 2 - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (n * q) *
        intLaurentToRatFunc (fiberTrace N n q ν) := by
    intro ν
    rw [weightTrace, fiberTrace, map_sum, mul_sum]
    refine sum_congr (filter_congr fun w _ => by rw [wt_power_irreducible]) fun w _ => ?_
    rw [torusMatrix_pow_diag _ _ (A := A) QHolonomicity.bracketUnit_zpow_inj,
      show A = Units.map intLaurentToRatFunc.toMonoidHom laurentVariable from
        map_laurentVariable.symm,
      ← colourProd_map, ← map_pow]
    rfl
  rw [hwt, hwt] at key
  exact intLaurentToRatFunc_injective
    (mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) key)

/-- The difference of the traces in two adjacent weights is a monomial after the substitution
`A = B ^ (n + 1)`. -/
theorem powerSubst_fiberTrace_sub (μ : ℤ) :
    powerSubst (n + 1) (T (((N : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)) *
        (fiberTrace N n q μ - fiberTrace N n q (μ + 2))) =
      C ((atOne (fiberTrace N n q μ - fiberTrace N n q (μ + 2)) : ℤ) : ℂ) *
        T ((μ * (μ + 2) - ((n : ℤ) + 1) * ((N : ℤ) ^ 2 - 1)) * q) := by
  cases N with
  | zero => simp [fiberTrace]
  | succ b =>
    rcases lt_or_ge 0 (μ + 2) with h | h
    · exact powerSubst_fiberTrace_sub_of_pos b h
    have hneg := fiberTrace_neg (b + 1) n q
    have h' := powerSubst_fiberTrace_sub_of_pos (n := n) (q := q) b
      (μ := -μ - 2) (by omega)
    rw [show -μ - 2 + 2 = -μ by ring, hneg μ, show -μ - 2 = -(μ + 2) by ring, hneg (μ + 2),
      show -(μ + 2) * -μ = μ * (μ + 2) by ring,
      ← neg_sub (fiberTrace (b + 1) n q μ) (fiberTrace (b + 1) n q (μ + 2))] at h'
    simp only [mul_neg, map_neg, Int.cast_neg, neg_mul] at h'
    exact neg_injective h'

end Canon.TorusKnotJones

end
