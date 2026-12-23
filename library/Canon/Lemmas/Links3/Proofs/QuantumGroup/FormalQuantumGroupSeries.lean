import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Published3.QuantumGroup.UhPresentation

/-!
# The series in the relations of the quantum group over formal power series

The relations of `Canon.FormalQuantumGroup` are written in the ring `A⟦ℏ⟧` of series over a
`k`-algebra `A`, with an element `h` of `A` in the place of the Cartan generator `H_i`.  This ring
is an algebra over `k⟦ℏ⟧`, separated and complete for the `ℏ`-adic topology, and there the series
`K_i` and `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` are the official ones at `h`.

## Main results

* `q_eq_q`, `kSeries_eq_exp`, `kRatio_eq_cartanQuotient`, `equiv_H_eq_H`
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

variable (k A) in
/-- Series over a `k`-algebra as an algebra over series of scalars. -/
@[reducible]
def seriesAlgebra : Algebra k⟦X⟧ A⟦X⟧ :=
  (scalarSeries (k := k) (A := A)).toAlgebra' Hadic.map_algebraMap_mul_comm

attribute [local instance] seriesAlgebra

variable (k A) in
/-- The ring of series over a `k`-algebra is separated and complete. -/
theorem isAdicComplete_series : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A⟦X⟧ := by
  refine Hadic.isAdicComplete_of_surjective (X : k⟦X⟧) (∅ : Set A⟦X⟧) (RingHom.id A⟦X⟧)
    Function.surjective_id ?_ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [Algebra.smul_def, mul_one]
    exact (PowerSeries.map_X _).symm
  · rw [RingHom.id_apply] at hp
    rw [hp]
    exact zero_mem _
  · rw [RingHom.id_apply]
    ext m
    obtain ⟨s, hs, u, rfl⟩ :=
      Hadic.mem_sup_span_X_pow.1 ((TwoSidedIdeal.mem_iInf _).1 hp (m + 1))
    have hle : TwoSidedIdeal.span (∅ : Set A⟦X⟧) ≤ ⊥ :=
      TwoSidedIdeal.span_le.2 (Set.empty_subset _)
    rw [(TwoSidedIdeal.mem_bot _).1 (hle hs), zero_add, coeff_X_pow_mul', if_neg (by omega),
      map_zero]

attribute [local instance] isAdicComplete_series

/-- The official value of a series of polynomials at a constant `h` is the series of the values of
the polynomials at `h`. -/
theorem cartanEval_C (h : A) (P : (Polynomial k)⟦X⟧) :
    UhB.cartanEval k (PowerSeries.C h : A⟦X⟧) P = mapAlgHom (Polynomial.aeval h) P := by
  refine DFunLike.congr_fun (f := UhB.cartanEval k (PowerSeries.C h : A⟦X⟧))
    (g := (mapAlgHom (Polynomial.aeval (R := k) h)).toRingHom)
    (Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ (Hadic.seriesEval_X _ _) ?_
      fun p => ?_) P
  · rw [Algebra.smul_def, mul_one]
    exact (PowerSeries.map_X _).trans (PowerSeries.map_X _).symm
  · rw [UhB.cartanEval, Hadic.seriesEval_C]
    refine Eq.trans ?_ (PowerSeries.map_C _ _).symm
    refine DFunLike.congr_fun (g := (PowerSeries.C : A →+* A⟦X⟧).comp
      (Polynomial.aeval (R := k) h).toRingHom) (Polynomial.ringHom_ext (fun c => ?_) ?_) p
    · rw [UhB.polyHom_C]
      refine (PowerSeries.map_C _ _).trans ?_
      simp
    · simp

variable [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}

/-- **The parameters `q_i`.** -/
theorem q_eq_q (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    q d i = DrinfeldJimbo.q k C (halfParameter k) i :=
  q_eq hd i

/-- **The series `K_i`.**  With `h` in the place of `H_i` it is the official exponential of
`ℏ d_i h / 2`. -/
theorem kSeries_eq_exp (d : I → kˣ) (i : I) (h : A) :
    kSeries d i h =
      Hadic.exp k ((X * PowerSeries.C (half d i) : k⟦X⟧) • (PowerSeries.C h : A⟦X⟧)) := by
  rw [← UhB.cartanEval_exp_eq_exp, exp_subst_cartanArg, cartanEval_C, mapAlgHom_expSeries_apply,
    map_smul, Polynomial.aeval_X]
  rfl

/-- **The series `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`.** -/
theorem kRatio_eq_cartanQuotient (hd : ∀ i, (d i : k) = C.d i) (i : I) (h : A) :
    kRatio d i h =
      DrinfeldJimbo.cartanQuotient k C (halfParameter k) i (PowerSeries.C h : A⟦X⟧) := by
  rw [DrinfeldJimbo.cartanQuotient, cartanSeries_eq hd, cartanEval_C, mapAlgHom_kRatio,
    Polynomial.aeval_X]

/-- **The Cartan generators.** -/
theorem equiv_H_eq_H (hd : ∀ i, (d i : k) = C.d i) (i : I) :
    equiv C d hd (H C.toOther.a d i) = DrinfeldJimbo.H k C (halfParameter k) i :=
  equiv_H hd i

end Published3.Links.FormalQuantumGroup
