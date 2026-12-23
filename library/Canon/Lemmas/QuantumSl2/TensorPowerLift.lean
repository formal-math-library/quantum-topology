/-
The universal property of the completed tensor powers of `U_h(sl₂)`.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.Lemmas.Hadic.PowerSeries

/-!
# The universal property of `U_h(sl₂)^{⊗̂ n}`

The algebra `QuantumSl2.TensorPower n` is the quotient of the ring `B_n⟦h⟧` of power series over
the free algebra `B_n` on the letters `H_i`, `E_i`, `F_i` by the `h`-adic closure of the
two-sided ideal of the relations.  It is therefore separated and complete for the `h`-adic
topology, and it is universal among the separated and complete `ℚ⟦h⟧`-algebras with elements
on which the relations vanish.

## Main definitions

* `QuantumSl2.TensorPower.wordHom b`: the ring homomorphism `B_n → B` with the values `b` on the
  letters.
* `QuantumSl2.TensorPower.evalSeries b`: evaluation of `B_n⟦h⟧` in a complete algebra `B`.
* `QuantumSl2.TensorPower.lift b hb`: the algebra homomorphism `U_h^{⊗̂ n} → B` with the values
  `b` on the generators, for values on which the evaluation of every relation vanishes.

## Main statements

* `QuantumSl2.TensorPower.instIsAdicComplete`: `U_h^{⊗̂ n}` is separated and complete.
* `QuantumSl2.TensorPower.hom_ext`: algebra homomorphisms to a separated algebra are determined
  by the generators.
* `QuantumSl2.TensorPower.algHom_mk`: an algebra homomorphism to a complete algebra is the
  evaluation at the images of the generators.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2

namespace TensorPower

variable {n : ℕ}

/-- The quotient map from the power series over the free algebra onto `U_h^{⊗̂ n}`, as a ring
homomorphism. -/
def mk (n : ℕ) : (Words n)⟦X⟧ →+* TensorPower n :=
  (RingQuot.mkAlgHom ℚ⟦X⟧ _ : (Words n)⟦X⟧ →ₐ[ℚ⟦X⟧] TensorPower n)

theorem mk_apply (p : (Words n)⟦X⟧) : mk n p = RingQuot.mkAlgHom ℚ⟦X⟧ _ p := rfl

theorem mk_surjective : Function.Surjective (mk n) :=
  RingQuot.mkAlgHom_surjective ℚ⟦X⟧ _

/-- The class of a series of `B_n⟦h⟧` vanishes exactly when the series lies in the `h`-adic
closure of the ideal of the relations. -/
theorem mk_eq_zero_iff {p : (Words n)⟦X⟧} : mk n p = 0 ↔ p ∈ relationIdeal n := by
  constructor
  · intro hp
    let q : TensorPower n →+* (relationIdeal n).ringCon.Quotient :=
      RingQuot.lift ⟨(relationIdeal n).ringCon.mk', fun x y hxy =>
        (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 hxy)⟩
    have e : mk n p = RingQuot.mkRingHom _ p := by
      rw [← RingQuot.mkAlgHom_coe ℚ⟦X⟧]
      rfl
    have hq : q (mk n p) = (relationIdeal n).ringCon.mk' p := by
      rw [e]
      exact RingQuot.lift_mkRingHom_apply _ _ _
    rw [hp, map_zero] at hq
    exact (Hadic.mk'_eq_zero_iff _).1 hq.symm
  · intro hp
    rw [← map_zero (mk n), mk_apply, mk_apply]
    exact RingQuot.mkAlgHom_rel ℚ⟦X⟧ (by rwa [sub_zero])

/-- The scalar `h` is the class of the variable of `B_n⟦h⟧`. -/
theorem mk_X : mk n (X : (Words n)⟦X⟧) = (X : ℚ⟦X⟧) • (1 : TensorPower n) := by
  rw [Algebra.smul_def, mul_one, mk_apply, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
  congr 1
  ext k
  simp only [RingHom.algebraMap_toAlgebra', map_X, coeff_X]

/-- The defining relations vanish in `U_h^{⊗̂ n}`. -/
theorem mk_eq_zero_of_mem_relations {r : (Words n)⟦X⟧} (hr : r ∈ relations n) : mk n r = 0 :=
  mk_eq_zero_iff.2 ((TwoSidedIdeal.mem_iInf _).2 fun _ =>
    TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hr))

/-- The algebra `U_h^{⊗̂ n}` is separated and complete for the `h`-adic topology. -/
instance instIsAdicComplete : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) (TensorPower n) :=
  Hadic.isAdicComplete_of_surjective (X : ℚ⟦X⟧) (relations n) (mk n) mk_surjective mk_X
    fun _ => mk_eq_zero_iff

section Eval

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]

/-- The ring homomorphism from the free algebra `B_n` to a `ℚ⟦X⟧`-algebra `B` with the values
`b` on the letters; a rational number goes to the constant power series. -/
def wordHom (b : Fin n × Generator → B) : Words n →+* B :=
  (FreeAlgebra.lift ℚ⟦X⟧ b).toRingHom.comp
    (FreeAlgebra.lift ℚ
      (FreeAlgebra.ι ℚ⟦X⟧ : Fin n × Generator → FreeAlgebra ℚ⟦X⟧ (Fin n × Generator))).toRingHom

@[simp]
theorem wordHom_ι (b : Fin n × Generator → B) (x : Fin n × Generator) :
    wordHom b (FreeAlgebra.ι ℚ x) = b x := by
  simp [wordHom]

theorem wordHom_algebraMap (b : Fin n × Generator → B) (c : ℚ) :
    wordHom b (algebraMap ℚ (Words n) c) = algebraMap ℚ⟦X⟧ B (C c) := by
  simp only [wordHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply ℚ ℚ⟦X⟧ (FreeAlgebra ℚ⟦X⟧ (Fin n × Generator)),
    AlgHom.commutes]
  rfl

variable [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- Evaluation of the ring `B_n⟦h⟧` in a complete `ℚ⟦X⟧`-algebra `B` at the values `b` of the
letters: a power series `∑ wₖ hᵏ` goes to the sum of the series `∑ hᵏ • wₖ(b)`. -/
def evalSeries (b : Fin n × Generator → B) : (Words n)⟦X⟧ →+* B :=
  Hadic.seriesEval (X : ℚ⟦X⟧) (wordHom b)

@[simp]
theorem evalSeries_C (b : Fin n × Generator → B) (w : Words n) :
    evalSeries b (C w) = wordHom b w :=
  Hadic.seriesEval_C _ _ _

@[simp]
theorem evalSeries_wordGen (b : Fin n × Generator → B) (i : Fin n) (g : Generator) :
    evalSeries b (wordGen i g) = b (i, g) := by
  rw [wordGen, evalSeries_C, wordHom_ι]

@[simp]
theorem evalSeries_X (b : Fin n × Generator → B) :
    evalSeries b (X : (Words n)⟦X⟧) = (X : ℚ⟦X⟧) • (1 : B) :=
  Hadic.seriesEval_X _ _

@[simp]
theorem evalSeries_algebraMap (b : Fin n × Generator → B) (r : ℚ⟦X⟧) :
    evalSeries b (algebraMap ℚ⟦X⟧ (Words n)⟦X⟧ r) = algebraMap ℚ⟦X⟧ B r :=
  Hadic.seriesEval_map_algebraMap _ (wordHom_algebraMap b) r

/-- The universal property of `U_h^{⊗̂ n}`: values `b` of the generators in a separated and
complete `ℚ⟦X⟧`-algebra `B` on which the evaluation of every defining relation vanishes
determine an algebra homomorphism `U_h^{⊗̂ n} → B`. -/
def lift (b : Fin n × Generator → B) (hb : ∀ r ∈ relations n, evalSeries b r = 0) :
    TensorPower n →ₐ[ℚ⟦X⟧] B :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨{ evalSeries b with commutes' := evalSeries_algebraMap b },
    fun x y hxy => by
      change evalSeries b x = evalSeries b y
      rw [← sub_eq_zero, ← map_sub]
      exact Hadic.eq_zero_of_mem_iInf_span_sup (X : ℚ⟦X⟧) (relations n) _ (evalSeries_X b) hb _
        hxy⟩

@[simp]
theorem lift_mk (b : Fin n × Generator → B) (hb : ∀ r ∈ relations n, evalSeries b r = 0)
    (p : (Words n)⟦X⟧) : lift b hb (mk n p) = evalSeries b p :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

@[simp]
theorem lift_gen (b : Fin n × Generator → B) (hb : ∀ r ∈ relations n, evalSeries b r = 0)
    (i : Fin n) (g : Generator) : lift b hb (gen i g) = b (i, g) := by
  rw [gen, ← mk_apply, lift_mk, evalSeries_wordGen]

end Eval

/-- Two algebra homomorphisms from `U_h^{⊗̂ n}` to a separated `ℚ⟦X⟧`-algebra that agree on the
generators are equal. -/
theorem hom_ext {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsHausdorff (Ideal.span {(X : ℚ⟦X⟧)}) B]
    {φ ψ : TensorPower n →ₐ[ℚ⟦X⟧] B} (h : ∀ i g, φ (gen i g) = ψ (gen i g)) : φ = ψ := by
  have hX : ∀ χ : TensorPower n →ₐ[ℚ⟦X⟧] B,
      ((χ : TensorPower n →+* B).comp (mk n)) (X : (Words n)⟦X⟧) = (X : ℚ⟦X⟧) • (1 : B) :=
    fun χ => by rw [RingHom.comp_apply, mk_X, RingHom.coe_coe, map_smul, map_one]
  have hS : ∀ (χ : TensorPower n →ₐ[ℚ⟦X⟧] B) (c : ℚ),
      χ (mk n (C (algebraMap ℚ (Words n) c))) = algebraMap ℚ⟦X⟧ B (C c) := fun χ c => by
    have h1 : mk n (C (algebraMap ℚ (Words n) c)) = algebraMap ℚ⟦X⟧ (TensorPower n) (C c) := by
      rw [mk_apply, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
      congr 1
      rw [RingHom.algebraMap_toAlgebra', map_C]
    rw [h1, AlgHom.commutes]
  have key : (φ : TensorPower n →+* B).comp (mk n) = (ψ : TensorPower n →+* B).comp (mk n) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : ℚ⟦X⟧) _ _ (hX φ) (hX ψ) fun a => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    induction a using FreeAlgebra.induction with
    | grade0 c => rw [hS, hS]
    | grade1 x => exact h x.1 x.2
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := mk_surjective x
  exact congrArg (fun g : (Words n)⟦X⟧ →+* B => g p) key

/-- An algebra homomorphism from `U_h^{⊗̂ n}` to a separated and complete algebra is the
evaluation of `B_n⟦h⟧` at the images of the generators. -/
theorem algHom_mk {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] (φ : TensorPower n →ₐ[ℚ⟦X⟧] B)
    (p : (Words n)⟦X⟧) : φ (mk n p) = evalSeries (fun x => φ (gen x.1 x.2)) p := by
  have key : (φ : TensorPower n →+* B).comp (mk n) = evalSeries fun x => φ (gen x.1 x.2) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : ℚ⟦X⟧) _ _ ?_ (evalSeries_X _) fun a => ?_
    · rw [RingHom.comp_apply, mk_X, RingHom.coe_coe, map_smul, map_one]
    · rw [evalSeries_C]
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      induction a using FreeAlgebra.induction with
      | grade0 c =>
        have h1 : mk n (C (algebraMap ℚ (Words n) c)) =
            algebraMap ℚ⟦X⟧ (TensorPower n) (C c) := by
          rw [mk_apply, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ⟦X⟧ _)]
          congr 1
          rw [RingHom.algebraMap_toAlgebra', map_C]
        rw [h1, AlgHom.commutes, wordHom_algebraMap]
      | grade1 x => rw [wordHom_ι]; rfl
      | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  exact congrArg (fun g : (Words n)⟦X⟧ →+* B => g p) key

/-- The evaluation of every defining relation vanishes at the images of the generators under an
algebra homomorphism from `U_h^{⊗̂ n}` to a separated and complete algebra. -/
theorem evalSeries_algHom_eq_zero {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] (φ : TensorPower n →ₐ[ℚ⟦X⟧] B) :
    ∀ r ∈ relations n, evalSeries (fun x => φ (gen x.1 x.2)) r = 0 := fun r hr => by
  rw [← algHom_mk, mk_eq_zero_of_mem_relations hr, map_zero]

end TensorPower

end QuantumSl2

end
