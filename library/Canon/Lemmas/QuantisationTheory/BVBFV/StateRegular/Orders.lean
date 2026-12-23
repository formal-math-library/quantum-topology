/-
The orders of the state from those of the sum over graphs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# The orders of the state

A factor that sees residual variables only splits off from composite fields, and at each order in
`ħ` boundedly many vertex numbers contribute, so the orders of the state are finite combinations
of the orders of the sum over graphs.

The lemmas are for any space of functionals that is closed under linear combinations.

## Main results

* `QuantisationTheory.BVBFV.mul_residualOnly_mem`
* `QuantisationTheory.BVBFV.orderCoefficient_state_mem`

This file contains lemmas only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N} {k : ℕ}
  {c : Fin k → WordKind ι} {oN : Manifold.Orientation (𝓡 n) N}

omit [T2Space N] [CompactSpace N] in
/-- A fixed Laurent polynomial times orders in `S` has orders in `S`. -/
theorem coeff_mul_mem (S : Submodule ℂ (FieldFunction n N aPart c)) (a : LaurentPolynomial ℂ)
    {Φ : ∀ q : Fin k → ℕ, (∀ i, KindForms n N aPart ((c i).inDegree (q i))) →
      LaurentPolynomial ℂ}
    (hΦ : ∀ e, (fun q β => (Φ q β).coeff e) ∈ S) (e : ℤ) :
    (fun q β => (a * Φ q β).coeff e) ∈ S := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    convert S.add_mem ha hb using 3 with q β
    simp [add_mul]
  | C_mul_T u z =>
    convert S.smul_mem z (hΦ (e - u)) using 3 with q β
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := e - u) fun _ _ =>
      ⟨fun h => by omega, fun h => by omega⟩

/-- The regular functionals of the fields. -/
def logSums (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι) :
    Submodule ℂ (FieldFunction n N aPart c) where
  carrier := {Φ | IsLogSum oN c Φ}
  add_mem' := .add
  zero_mem' := isLogSum_zero oN c
  smul_mem' z _ h := h.const_mul z

/-- A fixed Laurent polynomial times regular orders has regular orders. -/
theorem isLogSum_coeff_mul (a : LaurentPolynomial ℂ)
    {Φ : ∀ q : Fin k → ℕ, (∀ i, KindForms n N aPart ((c i).inDegree (q i))) →
      LaurentPolynomial ℂ}
    (hΦ : ∀ e, IsLogSum oN c fun q β => (Φ q β).coeff e) (e : ℤ) :
    IsLogSum oN c fun q β => (a * Φ q β).coeff e :=
  coeff_mul_mem (logSums oN c) a hΦ e

section Residual

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {G : GaugeData n M N} {c : Fin k → WordKind ι}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **A factor of residual variables keeps the orders in `S`.** -/
theorem mul_residualOnly_mem (S : Submodule ℂ (FieldFunction n N G.aPart c))
    (r : List ((Bool × ι × G.Res) × ℝ))
    {E F : List (G.variables ι).Point → StateRing} (hE : IsResidualOnly G E)
    (hF : ∀ (K : ℕ) (e : ℤ) (r : List ((Bool × ι × G.Res) × ℝ)), (fun q β =>
      (PowerSeries.coeff K (F (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e) ∈ S)
    (K : ℕ) (e : ℤ) :
    (fun q β => (PowerSeries.coeff K
      (mul E F (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e) ∈ S := by
  induction r generalizing E F K e with
  | nil =>
    have h : ∀ (q : Fin k → ℕ) β, mul E F
        (variableList (deg := G.deg) [] (fun a => (c a).inDegree (q a)) β) =
          E [] * F (variableList (deg := G.deg) [] (fun a => (c a).inDegree (q a)) β) := by
      intro q β
      refine ProductValue.mul_append (W := G.variables ι) (l₁ := []) (fun m ⟨x, hx, hx'⟩ =>
        hE m ⟨x, hx, ?_⟩) fun m ⟨x, _, hx'⟩ => absurd hx' List.not_mem_nil
      simp only [List.mem_ofFn] at hx'
      obtain ⟨a, rfl⟩ := hx'
      simp [CompositeIndex.block?]
    simp only [h, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    convert S.sum_mem fun (p : ℕ × ℕ) (_ : p ∈ Finset.HasAntidiagonal.antidiagonal K) =>
      coeff_mul_mem S (PowerSeries.coeff p.1 (E [])) (fun e => hF p.2 e []) e using 3 with q β
    simp only [Finset.sum_apply]
  | cons x r ih =>
    have hins : IsResidualOnly G (insertion (residualVariable x) E) :=
      fun l ⟨y, hy, hy'⟩ => hE _ ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    have htw : IsResidualOnly G
        (twist ((G.variables ι).degree
          (residualVariable (deg := G.deg) (aPart := G.aPart) x).1) E) :=
      fun l hl => by simp [twist, hE l hl]
    convert S.add_mem (ih hins hF K e)
      (ih htw (F := insertion (residualVariable x) F) (fun K e r => hF K e (x :: r)) K e)
      using 3 with q β
    rw [variableList, List.map_cons, List.cons_append, mul_cons, map_add]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A factor of residual variables keeps regular orders. -/
theorem isLogSum_mul_residualOnly (r : List ((Bool × ι × G.Res) × ℝ))
    {E F : List (G.variables ι).Point → StateRing} (hE : IsResidualOnly G E)
    (hF : ∀ (K : ℕ) (e : ℤ) (r : List ((Bool × ι × G.Res) × ℝ)), IsLogSum oN c
      fun q β =>
        (PowerSeries.coeff K (F (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e)
    (K : ℕ) (e : ℤ) :
    IsLogSum oN c fun q β => (PowerSeries.coeff K
      (mul E F (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e :=
  mul_residualOnly_mem (logSums oN c) r hE hF K e

end Residual

variable {P : PolarisedManifold n} [Fintype ι] [DecidableEq ι]

/-- **The orders of the value at one of the state lie in `S` if those of the graphs do.** -/
theorem orderCoefficient_state_mem (V : Interaction n P.M ι)
    (hV : ∀ t, 3 ≤ V.arity t) (W : ResidualSpace P) {c : Fin k → WordKind ι}
    (S : Submodule ℂ (FieldFunction n P.N P.aPart c))
    (hgraph : ∀ (K : ℕ) (e : ℤ) (r : List ((Bool × ι × W.Res) × ℝ)),
      (fun q β => (PowerSeries.coeff K
        (feynmanState V W.gaugeData P.orientation P.boundaryOrientation
          (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e) ∈ S)
    {f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (W.state V) f) (r : List ((Bool × ι × W.Res) × ℝ)) (e : ℤ) :
    orderCoefficient f r c e ∈ S := by
  obtain ⟨B, -, hK, -⟩ := exists_lower_of_hasWeightBound (G := W.gaugeData)
    (hasWeightBound_state V hV W) hf (Set.finite_singleton (List.replicate r.length none ++
      List.ofFn fun a => some ((c a).1, (c a).2.1)))
  have heq : orderCoefficient f r c e = ∑ K ∈ Finset.range ((2 * e + B).toNat + 1), fun q β =>
      (PowerSeries.coeff K
        (W.state V (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e := by
    funext q β
    simp only [Finset.sum_apply]
    refine (hf _ e).2.trans (finsum_eq_sum_of_support_subset _ fun K hne => ?_)
    have h := hK (variableList r (fun a => (c a).inDegree (q a)) β)
      (by simp [wordShape, variableList, Function.comp_def, residualVariable,
        CompositeIndex.block?, List.map_const']) K e hne
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [heq]
  exact S.sum_mem fun K _ => mul_residualOnly_mem (G := W.gaugeData) S r
    (isResidualOnly_exp_residualAction W) hgraph K e

end QuantisationTheory.BVBFV

end
