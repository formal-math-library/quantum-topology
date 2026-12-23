/-
Products of two-forms on coordinates as top coefficients in the exterior algebra.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamCluster.TopFunctional

/-!
# Round two-forms and top coefficients

A product of covectors has as value the determinant.  So on a frame of coordinates a product of
sums of products of two covectors is the top coefficient of the same expression in the exterior
algebra, also after coordinate vectors of further coordinates are put in front of it, as the
parameters of a seam cluster are.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.covectorPair`: the product of two covectors.
* `QuantisationTheory.BVBFV.ClusterLimit.pairSumForm`: a sum of such products.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.wedgeValue_pairSums`: the bridge.
* `QuantisationTheory.BVBFV.ClusterLimit.topFunctional_front`: with the parameters in front.

This file contains lemmas and auxiliary definitions only.
-/

open Matrix ExteriorAlgebra BVBFV Module
open QuantisationTheory.BVBFV.SeamCluster

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A covector as a factor. -/
def covectorHom (a : V →L[ℝ] ℝ) : HomForm V :=
  ⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a⟩

/-- The product of covectors is the determinant of their values. -/
theorem wedgeValue_covectorHom : ∀ {M : ℕ} (a : Fin M → V →L[ℝ] ℝ) (v : Fin M → V),
    wedgeValue (List.ofFn fun i => covectorHom (a i)) v =
      Matrix.det (Matrix.of fun i j => a i (v j))
  | 0, a, v => by
    rw [List.ofFn_zero, wedgeValue_nil, Matrix.det_isEmpty]
    rfl
  | M + 1, a, v => by
    have hd : degreeSum (List.ofFn fun i : Fin M =>
        (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a i.succ)⟩ :
          HomForm V)) = M := by
      rw [List.ofFn_eq_map]
      exact (degreeSum_map (List.finRange M) (fun _ => 1) _).trans (by simp)
    show wedgeValue (List.ofFn fun i =>
      (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a i)⟩ : HomForm V)) v = _
    rw [List.ofFn_succ, wedgeValue_cons_wedgeForm _ _ hd (Nat.add_comm 1 M),
      ← alternatizeUncurryFin_smulRight, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      wedgeForm_apply, smul_eq_mul,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Matrix.of_apply]
    have ih := wedgeValue_covectorHom (fun i => a i.succ) (j.removeNth v)
    simp only [covectorHom] at ih
    rw [ih, mul_assoc]
    rfl

/-- The product of two covectors. -/
def covectorPair (a b : V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeForm 2 [covectorHom a, covectorHom b]

theorem covectorPair_apply (a b : V →L[ℝ] ℝ) (u : Fin 2 → V) :
    covectorPair a b u = a (u 0) * b (u 1) - a (u 1) * b (u 0) := by
  rw [covectorPair, wedgeForm_apply,
    show [covectorHom a, covectorHom b] = List.ofFn fun i => covectorHom (![a, b] i) from rfl,
    wedgeValue_covectorHom, Matrix.det_fin_two]
  rfl

variable {K : Type*} [Fintype K]

/-- A vector of coordinates as the covector it pairs with. -/
def coordCovector (a : K → ℝ) : (K → ℝ) →L[ℝ] ℝ :=
  ∑ k, a k • ContinuousLinearMap.proj k

theorem coordCovector_apply (a x : K → ℝ) : coordCovector a x = a ⬝ᵥ x := by
  simp [coordCovector, dotProduct]

theorem coordCovector_single [DecidableEq K] (a : K → ℝ) (k : K) :
    coordCovector a (Pi.single k 1) = a k := by
  simp [coordCovector_apply]

variable [DecidableEq K] {d : ℕ} (q : Fin d ≃ K)

/-- Products of covectors on the coordinate frame are top coefficients. -/
theorem wedgeValue_covectors (A : List (K → ℝ)) :
    wedgeValue (A.map fun a => covectorHom (coordCovector a)) (fun i => Pi.single (q i) 1) =
      topFunctional q (A.map (ExteriorAlgebra.ι ℝ)).prod := by
  by_cases hA : A.length = d
  · subst hA
    have hget : ∀ {W : Type _} (g : (K → ℝ) → W), A.map g = List.ofFn fun i => g (A.get i) :=
      fun g => by
      rw [show (fun i => g (A.get i)) = g ∘ A.get from rfl, ← List.map_ofFn, List.ofFn_get]
    rw [hget (ExteriorAlgebra.ι ℝ), hget fun a => covectorHom (coordCovector a),
      wedgeValue_covectorHom]
    refine Eq.trans ?_ (topFunctional_prod q A.get).symm
    rw [← Matrix.det_transpose]
    simp [Matrix.transpose, coordCovector_single]
  · rw [wedgeValue_of_degreeSum_ne]
    · conv_rhs => rw [← List.ofFn_get A, List.map_ofFn]
      show (0 : ℝ) = topFunctional q (List.ofFn fun i => ExteriorAlgebra.ι ℝ (A.get i)).prod
      rw [← ιMulti_apply, topFunctional, liftAlternating_apply_ιMulti, dif_neg (Ne.symm hA)]
      rfl
    · intro h
      have h2 : (A.map fun _ => 1).sum = d :=
        (degreeSum_map A (fun _ => 1) fun a : K → ℝ => (covectorHom (coordCovector a)).2).symm.trans
          h
      exact hA (by simpa using h2)

/-- The sum of products of two covectors as a form. -/
def pairSumForm {J : Type*} [Fintype J] (p : J → ℝ × (K → ℝ) × (K → ℝ)) :
    (K → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ j, (p j).1 • covectorPair (coordCovector (p j).2.1) (coordCovector (p j).2.2)

/-- The same expression in the exterior algebra. -/
def pairSumElt {J : Type*} [Fintype J] (p : J → ℝ × (K → ℝ) × (K → ℝ)) :
    ExteriorAlgebra ℝ (K → ℝ) :=
  ∑ j, (p j).1 • (ExteriorAlgebra.ι ℝ (p j).2.1 * ExteriorAlgebra.ι ℝ (p j).2.2)

/-- **A product of sums of products of two covectors on the coordinate frame.** -/
theorem wedgeValue_pairSums {J I : Type*} [Fintype J] (p : I → J → ℝ × (K → ℝ) × (K → ℝ)) :
    ∀ (L : List I) (pre : List (K → ℝ)),
      wedgeValue ((pre.map fun a => covectorHom (coordCovector a)) ++
          L.map fun i => (⟨2, pairSumForm (p i)⟩ : HomForm (K → ℝ))) (fun i => Pi.single (q i) 1) =
        topFunctional q ((pre.map (ExteriorAlgebra.ι ℝ)).prod *
          (L.map fun i => pairSumElt (p i)).prod)
  | [], pre => by simpa using wedgeValue_covectors q pre
  | i :: L, pre => by
    rw [List.map_cons, List.map_cons, List.prod_cons, pairSumForm, wedgeValue_sum, pairSumElt,
      Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wedgeValue_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    refine congrArg _ ?_
    have h := wedgeValue_pairSums p L (pre ++ [(p i j).2.1, (p i j).2.2])
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, List.append_assoc, List.cons_append, List.nil_append,
      mul_assoc] at h ⊢
    rw [← h]
    exact (wedgeValue_merge _ _ (covectorHom (coordCovector (p i j).2.1))
      (covectorHom (coordCovector (p i j).2.2)) rfl _).symm

section Parameters

variable {P J : Type*} [Fintype J] [DecidableEq J] {ℓ : ℕ} (qP : Fin ℓ ≃ P)
  (sum : K ⊕ P ≃ J)

/-- The coordinates extended by zero on further ones. -/
def extendCoords : (K → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun a := fun j => Sum.elim a 0 (sum.symm j)
  map_add' a b := funext fun j => by rcases h : sum.symm j with k | k <;> simp [h]
  map_smul' r a := funext fun j => by rcases h : sum.symm j with k | k <;> simp [h]

/-- The order with the further coordinates first. -/
def frontOrder : Fin (ℓ + d) ≃ J :=
  finSumFinEquiv.symm.trans (((Equiv.sumCongr qP q).trans (Equiv.sumComm P K)).trans sum)

/-- **The further coordinate vectors in front leave the top coefficient.** -/
theorem topFunctional_front (x : ExteriorAlgebra ℝ (K → ℝ)) :
    topFunctional (frontOrder q qP sum)
        ((List.ofFn fun i =>
            ExteriorAlgebra.ι ℝ (Pi.single (sum (Sum.inr (qP i))) 1 : J → ℝ)).prod *
          ExteriorAlgebra.map (extendCoords sum) x) = topFunctional q x := by
  suffices h : (topFunctional (frontOrder q qP sum) ∘ₗ LinearMap.mulLeft ℝ
      (List.ofFn fun i => ExteriorAlgebra.ι ℝ (Pi.single (sum (Sum.inr (qP i))) 1 : J → ℝ)).prod) ∘ₗ
        (ExteriorAlgebra.map (extendCoords sum)).toLinearMap = topFunctional q from
    LinearMap.congr_fun h x
  refine lhom_ext fun i => AlternatingMap.ext fun v => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_apply_ιMulti, LinearMap.mulLeft_apply]
  have hprod : ∀ w : Fin i → K → ℝ, (List.ofFn fun i => ExteriorAlgebra.ι ℝ
      (Pi.single (sum (Sum.inr (qP i))) 1 : J → ℝ)).prod * ιMulti ℝ i (extendCoords sum ∘ w) =
      ιMulti ℝ (ℓ + i) (Fin.append (fun i => (Pi.single (sum (Sum.inr (qP i))) 1 : J → ℝ))
        fun j => extendCoords sum (w j)) := fun w => by
    rw [ιMulti_apply, ιMulti_apply, ← List.prod_append, ← List.ofFn_fin_append]
    refine congrArg _ (congrArg List.ofFn (funext fun k => ?_))
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;> simp
  rw [hprod]
  simp only [topFunctional, liftAlternating_apply_ιMulti]
  by_cases h : d = i
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    let f : (K → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ :=
      ((topFunctional (frontOrder q qP sum) ∘ₗ LinearMap.mulLeft ℝ (List.ofFn fun i =>
        ExteriorAlgebra.ι ℝ (Pi.single (sum (Sum.inr (qP i))) 1 : J → ℝ)).prod) ∘ₗ
          (ExteriorAlgebra.map (extendCoords sum)).toLinearMap).compAlternatingMap
        (ιMulti ℝ d)
    have hf : ∀ w, f w = ((Pi.basisFun ℝ J).reindex (frontOrder q qP sum).symm).det
        (Fin.append (fun i => (Pi.single (sum (Sum.inr (qP i))) 1 : J → ℝ))
          fun j => extendCoords sum (w j)) := fun w => by
      simp only [f, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_apply_ιMulti, LinearMap.mulLeft_apply]
      rw [hprod, topFunctional, liftAlternating_apply_ιMulti, dif_pos rfl]
    rw [← hf v, f.eq_smul_basis_det ((Pi.basisFun ℝ K).reindex q.symm), AlternatingMap.smul_apply,
      hf, smul_eq_mul]
    refine (mul_left_eq_self₀).2 (Or.inl ?_)
    refine Eq.trans (congrArg _ (funext fun k => ?_))
      (Basis.det_self ((Pi.basisFun ℝ J).reindex (frontOrder q qP sum).symm))
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simp [frontOrder]
    · ext j
      obtain ⟨(k | k), rfl⟩ := sum.surjective j <;> simp [frontOrder, extendCoords, Pi.single_apply]
  · rw [dif_neg h, dif_neg (fun e => h (Nat.add_left_cancel e))]
    rfl

end Parameters

end QuantisationTheory.BVBFV.ClusterLimit

end
