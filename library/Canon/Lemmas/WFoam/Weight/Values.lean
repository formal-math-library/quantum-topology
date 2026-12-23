import Canon.Lemmas.WFoam.Structure.Components
import Canon.Lemmas.WFoam.Weight.Trees
import Canon.Lemmas.WFoam.Weight.Polynomial

/-!
# Values of the weights of trees and wheels at the constant `1`

In the polynomial weight system of a unimodular Lie algebra with the representation `ρ` on the
strand `r`, the trees of a polynomial `p` with heads on strand `j` send the constant matrix `1`
to `p(ρ ξ₀, …, ρ ξ_{n-1})` when `r = j` and to zero otherwise, and the wheels of `p` send it to
the trace of `p(ad ξ₀, …, ad ξ_{n-1})`.

## Main results

* `WFoamB.WeightSystem.weight_treeMap_apply_one`: the value of trees.
* `WFoamB.WeightSystem.weight_wheelMap_apply_one`: the value of wheels.
* `WFoamB.WeightSystem.weight_of_apply_one_eq_zero`: the relation CP.
-/

namespace WFoamB

namespace WeightSystem

open MvPolynomial StrandDiagram StrandWords

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {K : Type*} [Field K] {g : Type*} [LieRing g] [LieAlgebra K g]
  {κ : Type*} [Fintype κ] (bg : Module.Basis κ K g) {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
theorem constMatrix_one {σ : Type*} :
    (constMatrix (1 : Matrix m m K) : Matrix m m (MvPolynomial σ K)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The value of a word at the generic matrices, expanded in the colourings. -/
theorem lift_genericMatrix_basis (ρ : g →ₗ[K] Matrix m m K) (w : List (Fin n)) :
    FreeAlgebra.lift K (genericMatrix bg ρ)
        (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList w)) =
      ∑ φ : Fin w.length → κ, (∏ p : Fin w.length, X (w[(p : ℕ)], φ p) :
        MvPolynomial (Fin n × κ) K) • constMatrix (List.ofFn fun p => ρ (bg (φ p))).prod := by
  induction w with
  | nil => simp [FreeAlgebra.basisFreeMonoid_apply, constMatrix_one]
  | cons i w ih =>
    rw [FreeMonoid.ofList_cons, ← FreeAlgebra.basisFreeMonoid_mul, map_mul, ih,
      sum_cons_length, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply,
      genericMatrix, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, smul_mul_smul_comm, constMatrix_mul]

/-- A product of head operators at the constant matrix `1`. -/
theorem prod_headOp_apply_one (ρ : g →ₗ[K] Matrix m m K) (r : Option (Fin n)) (j : Fin n)
    (l : List κ) :
    (l.map (headOp bg ρ r j)).prod (1 : Matrix m m (MvPolynomial (Fin n × κ) K)) =
      if r = some j then constMatrix (l.map fun c => ρ (bg c)).prod
      else if l = [] then 1 else 0 := by
  induction l with
  | nil => simp [constMatrix_one]
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, headOp, LinearMap.add_apply]
    by_cases h : r = some j
    · rw [if_pos h, if_pos h, if_pos h, LinearMap.mulLeft_apply, mapMatrix_derivation_constMatrix,
        zero_add, List.map_cons, List.prod_cons, constMatrix_mul]
    · rw [if_neg h, if_neg h, if_neg h, LinearMap.zero_apply, add_zero,
        if_neg (List.cons_ne_nil c l)]
      by_cases hl : l = []
      · rw [if_pos hl, ← constMatrix_one, mapMatrix_derivation_constMatrix]
      · rw [if_neg hl, map_zero]

/-- The adjoint matrices of a Lie algebra in a basis. -/
noncomputable def adRep [DecidableEq κ] : g →ₗ[K] Matrix κ κ K :=
  (LinearMap.toMatrix bg bg).toLinearMap ∘ₗ (LieAlgebra.ad K g).toLinearMap

/-- The generic matrices of the adjoint representation. -/
theorem genericMatrix_adRep [DecidableEq κ] (i : Fin n) :
    genericMatrix bg (adRep bg) i = Matrix.of fun b a =>
      ∑ c, (X (i, c) : MvPolynomial (Fin n × κ) K) * C (bg.repr ⁅bg c, bg a⁆ b) := by
  ext b a
  simp [genericMatrix, constMatrix, Matrix.sum_apply, adRep, LinearMap.toMatrix_apply]

variable {ρ : g →ₗ[K] Matrix m m K} (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
  (hg : ∀ x : g, LinearMap.trace K g (LieAlgebra.ad K g x) = 0) (r : Option (Fin n))

/-- The trees of a polynomial without constant term send `1` to its value at the generic
matrices when their heads are on the strand of the representation, and to zero otherwise. -/
theorem weight_treeMap_apply_one (j : Fin n) {p : FreeAlgebra K (Fin n)}
    (hp : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr p 1 = 0) :
    weight (isRep_polynomial bg hρ hg r) (treeMap K j p) 1 =
      if r = some j then FreeAlgebra.lift K (genericMatrix bg ρ) p else 0 := by
  have key : ∀ w : List (Fin n), w ≠ [] →
      weight (isRep_polynomial bg hρ hg r) (treeMap K j
        (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList w))) 1 =
      if r = some j then FreeAlgebra.lift K (genericMatrix bg ρ)
        (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList w)) else 0 := by
    intro w hw
    rw [treeMap_basis, weight_of, diagramWeight_tree (isRep_polynomial bg hρ hg r),
      lift_genericMatrix_basis, LinearMap.sum_apply]
    have hφ : ∀ φ : Fin w.length → κ, (Algebra.lsmul K K (Matrix m m (MvPolynomial (Fin n × κ) K))
          (∏ p : Fin w.length, X (w[(p : ℕ)], φ p) : MvPolynomial (Fin n × κ) K) *
        (List.ofFn fun p => headOp bg ρ r j (φ p)).prod)
          (1 : Matrix m m (MvPolynomial (Fin n × κ) K)) =
        (∏ p : Fin w.length, X (w[(p : ℕ)], φ p) : MvPolynomial (Fin n × κ) K) •
          if r = some j then constMatrix (List.ofFn fun p => ρ (bg (φ p))).prod else 0 := by
      intro φ
      rw [Module.End.mul_apply, show (List.ofFn fun p => headOp bg ρ r j (φ p)) =
        (List.ofFn φ).map (headOp bg ρ r j) by rw [List.map_ofFn]; rfl, prod_headOp_apply_one,
        List.map_ofFn, if_neg (show List.ofFn φ ≠ [] by simpa using hw)]
      rfl
    rw [Finset.sum_congr rfl fun φ _ => hφ φ]
    split_ifs
    · rfl
    · simp
  rw [← (FreeAlgebra.basisFreeMonoid K (Fin n)).linearCombination_repr p]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  trans ∑ v ∈ ((FreeAlgebra.basisFreeMonoid K (Fin n)).repr p).support,
    ((FreeAlgebra.basisFreeMonoid K (Fin n)).repr p) v • if r = some j then
      FreeAlgebra.lift K (genericMatrix bg ρ) (FreeAlgebra.basisFreeMonoid K (Fin n) v) else 0
  · refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective v
    rw [key w]
    rintro rfl
    exact (Finsupp.mem_support_iff.1 hv) hp
  · split_ifs <;> simp

/-- The wheels of a polynomial without constant term send `1` to the trace of its value at
the generic adjoint matrices. -/
theorem weight_wheelMap_apply_one [DecidableEq κ] {p : FreeAlgebra K (Fin n)}
    (hp : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr p 1 = 0) :
    weight (isRep_polynomial bg hρ hg r) (wheelMap K p) 1 =
      Matrix.trace (FreeAlgebra.lift K (genericMatrix bg (adRep bg)) p) •
        (1 : Matrix m m (MvPolynomial (Fin n × κ) K)) := by
  rw [← (FreeAlgebra.basisFreeMonoid K (Fin n)).linearCombination_repr p]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul, Finset.sum_smul, smul_assoc]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective v
  rcases List.eq_nil_or_concat w with rfl | ⟨u, l, rfl⟩
  · rw [show FreeMonoid.ofList ([] : List (Fin n)) = 1 from rfl, hp, zero_smul, zero_smul]
  congr 1
  rw [List.concat_eq_append, wheelMap_basis, wheelClass, map_list_sum, List.map_map]
  have e : ((wheelTerms (u ++ [l])).map
        (weight (isRep_polynomial bg hρ hg r) ∘ fun t => (t.1 : K) • ArrowAlgebra.of K t.2)).sum =
      ((wheelTerms (u ++ [l])).map fun t =>
        (t.1 : Module.End K (Matrix m m (MvPolynomial (Fin n × κ) K))) *
          diagramWeight _ (headOp bg ρ r) t.2).sum :=
    congrArg List.sum (List.map_congr_left fun t _ => by
      rw [Function.comp_apply, map_smul, weight_of, Algebra.smul_def, map_intCast])
  rw [e, sum_diagramWeight_wheelTerms bg (isRep_polynomial bg hρ hg r), Algebra.lsmul_coe]
  simp only [← genericMatrix_adRep]
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod, List.map_map,
    FreeMonoid.toList_ofList]
  simp only [Function.comp_def, FreeAlgebra.lift_ι_apply, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
  rw [Matrix.trace_mul_comm]

/-- A diagram with a head at the top of a strand other than the selected one sends `1` to
zero, as the relation CP of a capped strand asks. -/
theorem weight_of_apply_one_eq_zero_of_ne {D : StrandDiagram n} {j : Fin n}
    (hr : r ≠ some j) {u : List (ℕ ⊕ ℕ)} {a : ℕ} (h : D.1 j = u ++ [Sum.inr a]) :
    weight (isRep_polynomial bg hρ hg r) (ArrowAlgebra.of K D) 1 = 0 := by
  have ha : a < D.degree := (ArrowWord.IsValid.mem_ends D.2 (Sum.inr a)).1
    (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [h]⟩)
  have hw : D.1 = fun k => (if k = j then u else D.1 k) ++ wordsOn j [Sum.inr a] k := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [wordsOn, h]
    · simp [wordsOn, hk]
  rw [weight_of, diagramWeight, wordWeight, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [hw, wordsProd_append _ _ _ fun i k hik =>
      commute_letterOp (isRep_polynomial bg hρ hg r) φ hik,
    Module.End.mul_apply, wordsProd_wordsOn, List.map_singleton, List.prod_singleton,
    letterOp_inr _ _ φ j ⟨a, ha⟩]
  have e := prod_headOp_apply_one bg ρ r j [φ ⟨a, ha⟩]
  rw [List.map_singleton, List.prod_singleton, if_neg hr] at e
  simp [e]

/-- Without a selected strand, a diagram with a head at the top of one of its strands sends
`1` to zero. -/
theorem weight_of_apply_one_eq_zero {D : StrandDiagram n} {j : Fin n} {u : List (ℕ ⊕ ℕ)} {a : ℕ}
    (h : D.1 j = u ++ [Sum.inr a]) :
    weight (isRep_polynomial bg hρ hg none) (ArrowAlgebra.of K D) 1 = 0 :=
  weight_of_apply_one_eq_zero_of_ne bg hρ hg none (by simp) h

end WeightSystem

end WFoamB
