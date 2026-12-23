import Canon.Lemmas.WFoam.Translate.Vertex
import Canon.Lemmas.WFoam.Structure.NormalFormUnique

/-!
# Unitary group-like series and their tangential automorphisms

Lemma 4.28 of Bar-Natan and Dancso II says that a group-like series of arrows on `n` strands is
determined by its tangential automorphism and by its product with its adjoint. Here a series is
said to give the automorphism `T` when it is group-like and unitary, has no arrows from a strand
to itself in degree one and acts on the arrows to a further strand by `T`. Such series can be
multiplied, and two of them are equal exactly when their automorphisms are.

## Main definitions

* `WFoamB.StrandWords.IsTanAutSeries`: the series gives the tangential automorphism.

## Main results

* `WFoamB.StrandWords.IsTanAutSeries.mul`: products go to composites.
* `WFoamB.StrandWords.isTanAutSeries_exp_wheelSum_mul_exp_treeSeries`: unitary `e^b e^{uD}`.
* `WFoamB.StrandWords.IsTanAutSeries.eq_iff`: Lemma 4.28.
-/

open GradedCompletion (component exp log)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The series `X` is group-like and unitary, has no arrow from a strand to itself in degree one,
and acts on the arrows to a further strand by the operator `T`. -/
structure IsTanAutSeries (X : ArrowAlgebra.Series K n) (T : Module.End K (Ass K (Fin n))) :
    Prop where
  /-- The constant term is one. -/
  component_zero : component (ArrowAlgebra.degreePart K n) 0 X = 1
  /-- The series is group-like. -/
  isGroupLike : IsGroupLike X
  /-- The series is unitary. -/
  unitary : X * adjointSeries K X = 1
  /-- The term of degree one is that of a tangential derivation. -/
  component_one : ∃ D : tder K n, component (ArrowAlgebra.degreePart K n) 1 X =
    component (ArrowAlgebra.degreePart K n) 1 (treeSeries (D : Fin n → Ass K (Fin n)))
  /-- The series acts on the arrows to a further strand by `T`. -/
  intertwines : ∀ g, ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) X *
      Ass.evalGen (arrowsTo K) g = Ass.evalGen (arrowsTo K) (T g) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) X
  /-- The operator keeps constant terms. -/
  coeff_nil : ∀ g, coeff [] (T g) = coeff [] g

omit [CharZero K] in
/-- The term of degree one of a product of series with constant term one. -/
theorem component_one_mul {X Y : ArrowAlgebra.Series K n}
    (hX : component (ArrowAlgebra.degreePart K n) 0 X = 1)
    (hY : component (ArrowAlgebra.degreePart K n) 0 Y = 1) :
    component (ArrowAlgebra.degreePart K n) 1 (X * Y) =
      component (ArrowAlgebra.degreePart K n) 1 X +
        component (ArrowAlgebra.degreePart K n) 1 Y := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hX, one_mul, hY, mul_one, add_comm]

/-- The term of degree one of an exponential. -/
theorem component_one_exp (Y : ArrowAlgebra.Series K n) :
    component (ArrowAlgebra.degreePart K n) 1 (exp Y) =
      component (ArrowAlgebra.degreePart K n) 1 Y := by
  rw [GradedCompletion.component_exp, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The term of degree one of `e^b e^{uD}`. -/
theorem component_one_exp_wheelSum_mul_exp_treeSeries (a : Fin n → Ass K (Fin n))
    (b : tr K (Fin n)) :
    component (ArrowAlgebra.degreePart K n) 1
      (exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a)) =
      component (ArrowAlgebra.degreePart K n) 1 (treeSeries a) := by
  obtain ⟨f, rfl⟩ := tr.mk_surjective b
  rw [component_one_mul (GradedCompletion.component_zero_exp _)
      (GradedCompletion.component_zero_exp _),
    component_one_exp, component_one_exp,
    ArrowAlgebra.component_wheelSum_mk_eq_zero f 1 fun h => absurd h (by omega), zero_add]

omit [CharZero K] in
/-- The tangential automorphism does not see the terms `α_j x_j`. -/
theorem tanExp_add_smul_gen (a : Fin n → Ass K (Fin n)) (α : Fin n → K) :
    tanExp (fun j => a j + α j • Ass.gen j) = tanExp a := by
  have h0 : tupleDer (fun j => α j • (Ass.gen j : Ass K (Fin n))) = 0 := by
    rw [← tupleDer_zero (K := K) (n := n), tupleDer, tupleDer]
    refine congrArg Ass.der (funext fun j => ?_)
    simp
  have h : tupleDer (fun j => a j + α j • Ass.gen j) = tupleDer a := by
    rw [show (fun j => a j + α j • Ass.gen j) = a + fun j => α j • Ass.gen j from rfl,
      tupleDer_add, h0, add_zero]
  unfold tanExp
  rw [h]

omit [CharZero K] in
/-- The tangential automorphism keeps constant terms. -/
theorem coeff_nil_tanExp (a : Fin n → Ass K (Fin n)) (g : Ass K (Fin n)) :
    coeff [] (tanExp a g) = coeff [] g := by
  rw [coeff_tanExp]
  simp

namespace IsTanAutSeries

variable {X Y : ArrowAlgebra.Series K n} {T S : Module.End K (Ass K (Fin n))}

omit [CharZero K] in
theorem isUnit_placeSeries (h : IsTanAutSeries X T) :
    IsUnit (ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) X) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (by
    rw [ArrowAlgebra.component_placeSeries, h.component_zero, map_one])

omit [CharZero K] in
/-- The operator of a series is unique. -/
theorem eq_of_intertwines (h : IsTanAutSeries X T)
    (hS : ∀ g, ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) X *
      Ass.evalGen (arrowsTo K) g = Ass.evalGen (arrowsTo K) (S g) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) X)
    (h0 : ∀ g, coeff [] (S g) = coeff [] g) : T = S :=
  LinearMap.ext fun g => eq_of_evalGen_arrowsTo_eq ((h.coeff_nil g).trans (h0 g).symm)
    (h.isUnit_placeSeries.mul_left_inj.1 ((h.intertwines g).symm.trans (hS g)))

omit [CharZero K] in
/-- **Products.** -/
theorem mul (hX : IsTanAutSeries X T) (hY : IsTanAutSeries Y S) :
    IsTanAutSeries (X * Y) (T * S) where
  component_zero := by
    rw [GradedCompletion.component_zero_mul, hX.component_zero, hY.component_zero, one_mul]
  isGroupLike := hX.isGroupLike.mul hY.isGroupLike
  unitary := by
    rw [adjointSeries_mul, mul_assoc, ← mul_assoc Y, hY.unitary, one_mul, hX.unitary]
  component_one := by
    obtain ⟨D, hD⟩ := hX.component_one
    obtain ⟨E, hE⟩ := hY.component_one
    refine ⟨D + E, ?_⟩
    rw [component_one_mul hX.component_zero hY.component_zero, hD, hE, ← map_add, ← map_add]
    rfl
  intertwines g := by
    rw [map_mul, mul_assoc, hY.intertwines, ← mul_assoc, hX.intertwines, mul_assoc,
      Module.End.mul_apply]
  coeff_nil g := by rw [Module.End.mul_apply, hX.coeff_nil, hY.coeff_nil]

/-- The normal form. -/
theorem exists_eq_exp_mul_exp (h : IsTanAutSeries X T) :
    ∃ (D : tder K n) (b : tr K (Fin n)),
      X = exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries (D : Fin n → Ass K (Fin n))) ∧
        T = tanExp (D : Fin n → Ass K (Fin n)) := by
  obtain ⟨D, α, b, hX⟩ :=
    (isGroupLike_iff_exists_exp_wheelSum_mul_exp_upper h.component_zero).1 h.isGroupLike
  set a : Fin n → Ass K (Fin n) := fun j => (D : Fin n → Ass K (Fin n)) j + α j • Ass.gen j
    with ha'
  have ha : ∀ k, a k ∈ lie K (Fin n) := upper_series_mem_lie D α
  have hX' : X = exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a) := by
    rw [hX, ← treeSeries_eq_upper]
  have hT : T = tanExp (D : Fin n → Ass K (Fin n)) := by
    rw [← tanExp_add_smul_gen _ α]
    refine h.eq_of_intertwines (fun g => ?_) (coeff_nil_tanExp _)
    rw [hX']
    exact placeSeries_vertex_mul_evalGen ha b g
  obtain ⟨E, hE⟩ := h.component_one
  rw [hX', component_one_exp_wheelSum_mul_exp_treeSeries a, component_treeSeries,
    component_treeSeries, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hE
  simp only [← map_sub] at hE
  have hα : α = 0 := funext fun j => by
    have hj := ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero (f := 0)
      (a := fun k => component (gradedPart K (Fin n)) 1 (a k) -
        component (gradedPart K (Fin n)) 1 ((E : Fin n → Ass K (Fin n)) k))
      (fun k => by
        rw [← map_sub]
        exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem 1 _) (by simp))
      (by rw [map_zero, Finsupp.zero_apply]) (by rw [map_zero, add_zero]; exact hE) j
    have e : coeff [j] (a j - (E : Fin n → Ass K (Fin n)) j) = 0 := by
      rw [coeff_eq_repr_component, List.length_singleton, map_sub, hj, map_zero,
        Finsupp.zero_apply]
    rw [ha', map_sub, map_add, map_smul, (mem_tder_iff.1 D.2 j).2, (mem_tder_iff.1 E.2 j).2,
      zero_add, sub_zero, Ass.coeff_gen, if_pos rfl, smul_eq_mul, mul_one] at e
    exact e
  refine ⟨D, b, ?_, hT⟩
  rw [hX', ha', hα]
  simp

/-- **Lemma 4.28.** Two such series are equal exactly when their operators are. -/
theorem eq_iff (hX : IsTanAutSeries X T) (hY : IsTanAutSeries Y S) : X = Y ↔ T = S := by
  constructor
  · rintro rfl
    exact hX.eq_of_intertwines hY.intertwines hY.coeff_nil
  · rintro rfl
    obtain ⟨D, b, rfl, hD⟩ := hX.exists_eq_exp_mul_exp
    obtain ⟨D', b', rfl, hD'⟩ := hY.exists_eq_exp_mul_exp
    obtain rfl : D = D' := Subtype.ext (tanExp_injOn_tder D.2 D'.2 (hD.symm.trans hD'))
    have hl : ∀ k, (D : Fin n → Ass K (Fin n)) k ∈ lie K (Fin n) :=
      fun k => (mem_tder_iff.1 D.2 k).1
    have e := (ArrowAlgebra.mul_adjoint_eq_one_iff hl b).1 hX.unitary
    have e' := (ArrowAlgebra.mul_adjoint_eq_one_iff hl b').1 hY.unitary
    rw [map_sub, map_smul, sub_eq_zero] at e e'
    rw [smul_right_injective _ (two_ne_zero : (2 : K) ≠ 0) (e.trans e'.symm)]

end IsTanAutSeries

/-- A unitary `e^b e^{uD}` gives `e^D`. -/
theorem isTanAutSeries_exp_wheelSum_mul_exp_treeSeries {a : Fin n → Ass K (Fin n)}
    (ha : a ∈ tder K n) (b : tr K (Fin n))
    (hb : ArrowAlgebra.wheelsOfTr ((2 : K) • b - jac a) = 0) :
    IsTanAutSeries (exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a)) (tanExp a) where
  component_zero := by
    rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_exp,
      GradedCompletion.component_zero_exp, one_mul]
  isGroupLike := by
    rw [treeSeries_coe ⟨a, ha⟩]
    exact (isGroupLike_exp_wheelSum b).mul (isGroupLike_exp_upper _ 0)
  unitary := (ArrowAlgebra.mul_adjoint_eq_one_iff (fun k => (mem_tder_iff.1 ha k).1) b).2 hb
  component_one := ⟨⟨a, ha⟩,
    component_one_exp_wheelSum_mul_exp_treeSeries a b⟩
  intertwines := placeSeries_vertex_mul_evalGen (fun k => (mem_tder_iff.1 ha k).1) b
  coeff_nil := coeff_nil_tanExp a

/-- A series of trees without divergence gives its exponential. -/
theorem isTanAutSeries_exp_treeSeries {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (hj : jac a = 0) : IsTanAutSeries (exp (treeSeries a)) (tanExp a) := by
  simpa [GradedCompletion.exp_zero] using isTanAutSeries_exp_wheelSum_mul_exp_treeSeries ha 0
    (by rw [smul_zero, hj, sub_zero, map_zero])

end StrandWords

end WFoamB
