/-
The derivative of a polynomial map along a line.
-/
import Canon.Lemmas.StatementNotions.Transporter.Value

/-!
# The derivative along a line

The derivative along `K` of a polynomial function on `K × V` is the derivative of the polynomials
that are its restrictions to the lines `K × {v}`.

## Main results

* `StatementNotions.exists_forall_eval_eq`: the restriction to a line.
* `StatementNotions.valueAt_derive_congr`: the derivative depends on the restriction only.
* `StatementNotions.exists_pullback`: the derivative of a pull-back.
* `StatementNotions.exists_eq_sum_pow`: the coefficients of the restrictions are polynomial maps.
-/

noncomputable section

open Module TensorProduct

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

variable {K V L : Type*} [Field K] [AddCommGroup V] [Module K V] [Infinite K]
  [FiniteDimensional K V]

/-- The restriction of a polynomial function to a line is a polynomial, with the derivative along
the line as its derivative. -/
theorem exists_forall_eval_eq (p : FunctionRing K (K × V)) : ∃ q : Polynomial (FunctionRing K V),
    ∀ s v, (q.map (evalAt (K := K) v).toRingHom).eval s = evalAt (s, v) p ∧
      ((Polynomial.derivative q).map (evalAt (K := K) v).toRingHom).eval s =
        evalAt (s, v) (timeDerivation K V p) := by
  induction (FunctionRing.adjoin_range_linear (K := K) (V := K × V) ▸ Algebra.mem_top :
    p ∈ Algebra.adjoin K (Set.range (FunctionRing.linear K (K × V)))) using
    Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨l, rfl⟩ := hp
    refine ⟨.C (FunctionRing.linear K V (l ∘ₗ LinearMap.inr K K V)) +
      .C (algebraMap K _ (l (1, 0))) * .X, fun s v ↦ ⟨?_, ?_⟩⟩
    · have h : l (s, v) = l (0, v) + l (1, 0) * s := by
        rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
        simp
      simp [h]
    · simp [timeDerivation]
  | algebraMap r => exact ⟨.C (algebraMap K _ r), fun s v ↦ by simp⟩
  | add p p' _ _ h h' =>
    obtain ⟨q, hq⟩ := h
    obtain ⟨q', hq'⟩ := h'
    refine ⟨q + q', fun s v ↦ ?_⟩
    simp [← (hq s v).1, ← (hq s v).2, ← (hq' s v).1, ← (hq' s v).2]
  | mul p p' _ _ h h' =>
    obtain ⟨q, hq⟩ := h
    obtain ⟨q', hq'⟩ := h'
    refine ⟨q * q', fun s v ↦ ⟨?_, ?_⟩⟩
    · rw [Polynomial.map_mul, Polynomial.eval_mul, (hq s v).1, (hq' s v).1, map_mul]
    · rw [Polynomial.derivative_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, (hq s v).1, (hq' s v).1,
        (hq s v).2, (hq' s v).2, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul,
        map_mul, add_comm, mul_comm (evalAt (s, v) p')]

/-- The derivative along a line depends on the restriction to the line only. -/
theorem evalAt_timeDerivation_congr {T : Type*} [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] {p : FunctionRing K (K × V)} {p' : FunctionRing K (K × T)} {v : V}
    {x : T} (h : ∀ s, evalAt (s, v) p = evalAt (s, x) p') (s : K) :
    evalAt (s, v) (timeDerivation K V p) = evalAt (s, x) (timeDerivation K T p') := by
  obtain ⟨q, hq⟩ := exists_forall_eval_eq p
  obtain ⟨q', hq'⟩ := exists_forall_eval_eq p'
  rw [← (hq s v).2, ← (hq' s x).2, ← Polynomial.derivative_map, ← Polynomial.derivative_map,
    Polynomial.funext fun s ↦ (hq s v).1.trans ((h s).trans (hq' s x).1.symm)]

section Module

variable [AddCommGroup L] [Module K L] [FiniteDimensional K L]

omit [Infinite K] [FiniteDimensional K V] [FiniteDimensional K L] in
/-- The coordinates of a derivative are the derivatives of the coordinates. -/
theorem repr_derive {R : Type*} [CommRing R] [Algebra K R] {n : Type*} (b : Basis n K L)
    (D : Derivation K R R) (m : R ⊗[K] L) (i : n) :
    (b.baseChange R).repr (derive L D m) i = D ((b.baseChange R).repr m i) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => simp only [map_add, Finsupp.add_apply, h, h']
  | tmul q x => simp

/-- The derivative of a polynomial map along a line depends on the restriction to the line only. -/
theorem valueAt_derive_congr {T : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    {m : FunctionRing K (K × V) ⊗[K] L} {m' : FunctionRing K (K × T) ⊗[K] L} {v : V} {x : T}
    (h : ∀ s, valueAt (s, v) m = valueAt (s, x) m') (s : K) :
    valueAt (s, v) (derive L (timeDerivation K V) m) =
      valueAt (s, x) (derive L (timeDerivation K T) m') :=
  (finBasis K L).ext_elem fun i ↦ by
    rw [repr_valueAt, repr_valueAt, repr_derive, repr_derive]
    exact evalAt_timeDerivation_congr (fun s ↦ by rw [← repr_valueAt, ← repr_valueAt, h]) s

/-- The pull-back of a polynomial map on `K × V` along a polynomial map to `V`. -/
theorem exists_pullback {T : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    {τ : T → V} (hτ : IsPolynomialMap K τ) (m : FunctionRing K (K × V) ⊗[K] L) :
    ∃ m' : FunctionRing K (K × T) ⊗[K] L, (∀ s x, valueAt (s, x) m' = valueAt (s, τ x) m) ∧
      ∀ s x, valueAt (s, x) (derive L (timeDerivation K T) m') =
        valueAt (s, τ x) (derive L (timeDerivation K V) m) := by
  have h : IsPolynomialMap K fun p : K × T ↦ (p.1, τ p.2) := fun l ↦ by
    have h1 := isPolynomialMap_linear (LinearMap.fst K K T) (l ∘ₗ LinearMap.inl K K V)
    have h2 := hτ.comp (isPolynomialMap_linear (LinearMap.snd K K T)) (l ∘ₗ LinearMap.inr K K V)
    convert add_mem h1 h2 using 1
    ext p
    simp [← map_add]
  obtain ⟨m', hm'⟩ := exists_valueAt_eq ((isPolynomialMap_valueAt m).comp h)
  have h1 : ∀ s x, valueAt (s, x) m' = valueAt (s, τ x) m := fun s x ↦ hm' (s, x)
  exact ⟨m', h1, fun s x ↦ valueAt_derive_congr (fun s ↦ h1 s x) s⟩

/-- The coefficients of the restrictions of a polynomial map to the lines are polynomial maps. -/
theorem exists_eq_sum_pow {τ : K × V → L} (hτ : IsPolynomialMap K τ) :
    ∃ (N : ℕ) (c : ℕ → V → L), (∀ n, IsPolynomialMap K (c n)) ∧
      ∀ s v, τ (s, v) = ∑ n ∈ Finset.range N, s ^ n • c n v := by
  let b := finBasis K L
  choose q hq using fun i ↦ exists_forall_eval_eq (K := K) (V := V) ⟨_, hτ (b.coord i)⟩
  refine ⟨Finset.univ.sup fun i ↦ (q i).natDegree + 1, fun n v ↦ ∑ i, evalAt v ((q i).coeff n) • b i,
    fun n ↦ ?_, fun s v ↦ b.ext_elem fun i ↦ ?_⟩
  · refine .sum _ fun i _ l ↦ ?_
    convert (polynomialFunctions K V).smul_mem ((q i).coeff n).2 (l (b i)) using 1
    exact funext fun v ↦ (map_smul l _ _).trans (mul_comm _ _)
  · have h := (hq i s v).1
    rw [Polynomial.eval_eq_sum_range' (n := Finset.univ.sup fun i ↦ (q i).natDegree + 1)
      ((Polynomial.natDegree_map_le).trans_lt (Nat.lt_of_succ_le
        (Finset.le_sup (f := fun i ↦ (q i).natDegree + 1) (Finset.mem_univ i))))] at h
    refine h.symm.trans ?_
    simp [Finsupp.single_apply, mul_comm]

end Module

end StatementNotions
