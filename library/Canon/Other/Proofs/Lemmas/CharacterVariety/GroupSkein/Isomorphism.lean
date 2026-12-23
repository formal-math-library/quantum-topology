import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Expectation
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.FirstFundamental
import Canon.Other.Proofs.Lemmas.CharacterVariety.UniversalProperty
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset

/-!
# The skein algebra of a group is its universal character ring

For every group `G` the homomorphism `[g] ↦ trace (ρ g)`, `ρ` the universal representation, from
the skein algebra of `G` to the universal character ring is bijective.

A monomial in the matrix entries is a matrix unit on a tensor power, whose expectation defines a
linear map back to the skein algebra. It vanishes on the defining relations and is a left inverse,
so the homomorphism is injective. It is surjective by the first fundamental theorem: an invariant
element is the evaluation of a family of matrices that may be taken in the spans of the
permutations.
-/

open Matrix Equiv
open scoped MatrixGroups

namespace Canon.CharacterVariety.GroupSkein

open GroupSkeinAlgebra MvPolynomial

variable {G : Type*} [Group G] {n : ℕ}

/-- The value at a product of matrix entries: the expectation of the matrix unit that it reads. -/
noncomputable def entriesValue (v : Fin n → G × Fin 2 × Fin 2) : GroupSkeinAlgebra ℂ G :=
  expectation (fun i => (v i).1) (Matrix.single (fun i => (v i).2.2) (fun i => (v i).2.1) 1)

theorem entriesValue_comp_perm (v : Fin n → G × Fin 2 × Fin 2) (τ : Perm (Fin n)) :
    entriesValue (v ∘ τ) = entriesValue v := by
  unfold entriesValue
  rw [← expectation_comp_perm (fun i => (v i).1) τ, permMatrix_conj_single]
  rfl

/-- Products of entries that agree up to order have equal values. -/
theorem entriesValue_congr {m : ℕ} {v : Fin n → G × Fin 2 × Fin 2}
    {w : Fin m → G × Fin 2 × Fin 2}
    (h : (Finset.univ.val.map v : Multiset (G × Fin 2 × Fin 2)) = Finset.univ.val.map w) :
    entriesValue v = entriesValue w := by
  classical
  have hnm : n = m := by simpa using congrArg Multiset.card h
  subst hnm
  have hcard : ∀ (u : Fin n → G × Fin 2 × Fin 2) c,
      Fintype.card {i // u i = c} = Multiset.count c (Finset.univ.val.map u) := fun u c => by
    rw [Multiset.count_map, Fintype.card_subtype]
    simp [Finset.card_def, eq_comm]
  let e : Perm (Fin n) := Equiv.ofFiberEquiv (f := w) (g := v) fun c =>
    Fintype.equivOfCardEq (by rw [hcard, hcard, h])
  have he : v ∘ e = w := funext fun i => Equiv.ofFiberEquiv_map _ i
  rw [← he, entriesValue_comp_perm]

theorem entriesValue_cons (a : G × Fin 2 × Fin 2) (v : Fin n → G × Fin 2 × Fin 2) :
    entriesValue (Fin.cons a v) =
      expectation (Fin.cons a.1 fun i => (v i).1)
        (Matrix.single (Fin.cons a.2.2 fun i => (v i).2.2) (Fin.cons a.2.1 fun i => (v i).2.1)
          1) := by
  unfold entriesValue
  congr 2 <;> (try funext i) <;> (try induction i using Fin.cases) <;> simp

theorem entriesValue_cons_cons (a b : G × Fin 2 × Fin 2) (v : Fin n → G × Fin 2 × Fin 2) :
    entriesValue (Fin.cons a (Fin.cons b v)) =
      expectation (Fin.cons a.1 (Fin.cons b.1 fun i => (v i).1))
        (Matrix.single (Fin.cons a.2.2 (Fin.cons b.2.2 fun i => (v i).2.2))
          (Fin.cons a.2.1 (Fin.cons b.2.1 fun i => (v i).2.1)) 1) := by
  rw [entriesValue_cons]
  congr 2 <;> funext i <;> induction i using Fin.cases <;> simp
  all_goals
    rename_i i
    induction i using Fin.cases <;> simp

theorem entriesValue_cons_one (i j : Fin 2) (v : Fin n → G × Fin 2 × Fin 2) :
    entriesValue (Fin.cons ((1 : G), i, j) v) = (if i = j then 1 else 0 : ℂ) • entriesValue v := by
  rw [entriesValue_cons, ← expectation_partialTrace, partialTrace_single]
  rcases eq_or_ne i j with rfl | h
  · simp [entriesValue]
  · simp [h, Ne.symm h]

theorem entriesValue_cons_mul (g h : G) (i j : Fin 2) (v : Fin n → G × Fin 2 × Fin 2) :
    entriesValue (Fin.cons (g * h, i, j) v) =
      ∑ k, entriesValue (Fin.cons (g, i, k) (Fin.cons (h, k, j) v)) := by
  rw [entriesValue_cons, ← expectation_merge, extendFirst_single_mul_swap, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [entriesValue_cons_cons]

theorem entriesValue_det (g : G) (v : Fin n → G × Fin 2 × Fin 2) :
    entriesValue (Fin.cons (g, 0, 0) (Fin.cons (g, 1, 1) v)) -
      entriesValue (Fin.cons (g, 0, 1) (Fin.cons (g, 1, 0) v)) = entriesValue v := by
  have hswap : ∀ a b : G × Fin 2 × Fin 2, entriesValue (Fin.cons a (Fin.cons b v)) =
      entriesValue (Fin.cons b (Fin.cons a v)) := fun a b => entriesValue_congr (by
    simp [Fin.univ_val_map, List.ofFn_succ, List.Perm.swap])
  have key := expectation_det (fun i => (v i).1) g
    (Matrix.single (fun i => (v i).2.2) (fun i => (v i).2.1) 1)
  rw [extendFirst_extendFirst_single_mul, map_sub, map_sub, map_add] at key
  have hval : ∀ a b c d : Fin 2, expectation (Fin.cons g (Fin.cons g fun i => (v i).1))
      (Matrix.single (Fin.cons a (Fin.cons b fun i => (v i).2.2))
        (Fin.cons c (Fin.cons d fun i => (v i).2.1)) 1) =
      entriesValue (Fin.cons (g, c, a) (Fin.cons (g, d, b) v)) := fun a b c d => by
    rw [entriesValue_cons_cons]
  rw [hval, hval, hval, hval, hswap (g, 1, 1) (g, 0, 0), hswap (g, 1, 0) (g, 0, 1)] at key
  refine smul_right_injective (GroupSkeinAlgebra ℂ G) (two_ne_zero : (2 : ℂ) ≠ 0) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • entriesValue v
  rw [show (2 : ℂ) • entriesValue v = _ from key.symm, smul_sub, two_smul, two_smul]
  abel

/-- The linear map on polynomials in the matrix entries that takes a monomial to the value at its
list of variables. -/
noncomputable def polynomialExpectation :
    MvPolynomial (G × Fin 2 × Fin 2) ℂ →ₗ[ℂ] GroupSkeinAlgebra ℂ G :=
  (MvPolynomial.basisMonomials (G × Fin 2 × Fin 2) ℂ).constr ℂ fun s =>
    entriesValue fun i : Fin s.toMultiset.toList.length => s.toMultiset.toList.get i

theorem prod_X_eq_monomial {σ : Type*} [DecidableEq σ] (v : Fin n → σ) :
    ∏ i, (X (v i) : MvPolynomial σ ℂ) =
      monomial (Multiset.toFinsupp (Finset.univ.val.map v)) 1 := by
  have h : Finset.univ.val.map v = ∑ i, ({v i} : Multiset σ) := by
    rw [Finset.sum]
    exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)
  rw [h, map_sum, monomial_sum_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Multiset.toFinsupp_singleton]
  rfl

theorem exists_monomial_eq_prod {σ : Type*} (s : σ →₀ ℕ) :
    ∃ (n : ℕ) (v : Fin n → σ), monomial s (1 : ℂ) = ∏ i, X (v i) := by
  classical
  refine ⟨_, fun i : Fin s.toMultiset.toList.length => s.toMultiset.toList.get i, ?_⟩
  rw [prod_X_eq_monomial, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList,
    Finsupp.toMultiset_toFinsupp]

theorem polynomialExpectation_prod_X (v : Fin n → G × Fin 2 × Fin 2) :
    polynomialExpectation (∏ i, X (v i)) = entriesValue v := by
  classical
  rw [prod_X_eq_monomial, ← congrFun (MvPolynomial.coe_basisMonomials (G × Fin 2 × Fin 2) ℂ),
    polynomialExpectation,
    Module.Basis.constr_basis]
  refine entriesValue_congr ?_
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]

theorem polynomialExpectation_mul_prod_X (a : G × Fin 2 × Fin 2) (v : Fin n → G × Fin 2 × Fin 2) :
    polynomialExpectation (X a * ∏ i, X (v i)) = entriesValue (Fin.cons a v) := by
  rw [← polynomialExpectation_prod_X, Fin.prod_univ_succ]
  simp

theorem polynomialExpectation_relation_mul {r : MvPolynomial (G × Fin 2 × Fin 2) ℂ}
    (hr : r ∈ representationRelations G) (v : Fin n → G × Fin 2 × Fin 2) :
    polynomialExpectation (r * ∏ i, X (v i)) = 0 := by
  have hmul : ∀ a b, polynomialExpectation (X a * X b * ∏ i, X (v i)) =
      entriesValue (Fin.cons a (Fin.cons b v)) := fun a b => by
    rw [← polynomialExpectation_mul_prod_X, Fin.prod_univ_succ, mul_assoc]
    simp
  rcases hr with (⟨i, j, rfl⟩ | ⟨g, h, i, j, rfl⟩) | ⟨g, rfl⟩
  · rw [sub_mul, map_sub, genericMatrix, of_apply, polynomialExpectation_mul_prod_X,
      entriesValue_cons_one, Matrix.one_apply]
    split_ifs <;> simp [polynomialExpectation_prod_X]
  · simp only [genericMatrix, of_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul, map_sub,
      map_sum, polynomialExpectation_mul_prod_X, entriesValue_cons_mul, hmul, sub_self]
  · simp only [genericMatrix, Matrix.det_fin_two, of_apply, sub_mul, one_mul, map_sub,
      polynomialExpectation_prod_X, hmul, entriesValue_det, sub_self]

theorem polynomialExpectation_eq_zero_of_mem {p : MvPolynomial (G × Fin 2 × Fin 2) ℂ}
    (hp : p ∈ Ideal.span (representationRelations G)) : polynomialExpectation p = 0 := by
  suffices ∀ r ∈ representationRelations G, ∀ q, polynomialExpectation (q * r) = 0 by
    refine (fun q => ?_ : ∀ q, polynomialExpectation (q * p) = 0) 1 |> fun h => by simpa using h
    revert q
    induction hp using Submodule.span_induction with
    | mem x hx => exact this x hx
    | zero => simp
    | add x y _ _ hx hy => intro q; rw [mul_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => intro q; rw [smul_eq_mul, ← mul_assoc, hx]
  intro r hr q
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    obtain ⟨n, v, hv⟩ := exists_monomial_eq_prod s
    rw [show monomial s a = a • monomial s (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
      smul_mul_assoc, map_smul, hv, mul_comm, polynomialExpectation_relation_mul hr, smul_zero]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem polynomialExpectation_eq_of_mk_eq {p q : MvPolynomial (G × Fin 2 × Fin 2) ℂ}
    (h : Ideal.Quotient.mk (Ideal.span (representationRelations G)) p = Ideal.Quotient.mk _ q) :
    polynomialExpectation p = polynomialExpectation q := by
  rw [← sub_eq_zero, ← map_sub]
  exact polynomialExpectation_eq_zero_of_mem (Ideal.Quotient.eq.1 h)

/-- The linear left inverse of the trace map, defined on the whole representation algebra. -/
noncomputable def representationExpectation :
    representationRing G →ₗ[ℂ] GroupSkeinAlgebra ℂ G where
  toFun x := polynomialExpectation (Function.surjInv Ideal.Quotient.mk_surjective x)
  map_add' x y := by
    rw [← map_add]
    refine polynomialExpectation_eq_of_mk_eq ?_
    simp only [map_add, Function.surjInv_eq Ideal.Quotient.mk_surjective]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    refine polynomialExpectation_eq_of_mk_eq ?_
    refine (Function.surjInv_eq Ideal.Quotient.mk_surjective _).trans ?_
    exact ((map_smul (Ideal.Quotient.mkₐ ℂ (Ideal.span (representationRelations G))) c _).trans
      (congrArg (c • ·) (Function.surjInv_eq Ideal.Quotient.mk_surjective x))).symm

theorem representationExpectation_mk (p : MvPolynomial (G × Fin 2 × Fin 2) ℂ) :
    representationExpectation (Ideal.Quotient.mk _ p) = polynomialExpectation p :=
  polynomialExpectation_eq_of_mk_eq (Function.surjInv_eq _ _)

/-- The evaluation of a matrix on the tensor power at a tuple of universal matrices: the trace of
their tensor product times the matrix. -/
noncomputable def tensorEvaluation (g : Fin n → G) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] representationRing G where
  toFun Z := ∑ y, ∑ x, Z y x • ∏ i, universalMatrix G (g i) (x i) (y i)
  map_add' Z W := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c Z := by simp [mul_smul, Finset.smul_sum]

theorem tensorEvaluation_apply (g : Fin n → G) (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    tensorEvaluation g Z = ∑ y, ∑ x, Z y x • ∏ i, universalMatrix G (g i) (x i) (y i) :=
  rfl

theorem tensorEvaluation_single (g : Fin n → G) (y x : Fin n → Fin 2) :
    tensorEvaluation g (Matrix.single y x 1) = ∏ i, universalMatrix G (g i) (x i) (y i) := by
  show ∑ a, ∑ b, Matrix.single y x (1 : ℂ) a b • _ = _
  rw [Finset.sum_eq_single y (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha])
    (by simp), Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem representationExpectation_tensorEvaluation (g : Fin n → G)
    (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    representationExpectation (tensorEvaluation g Z) = expectation g Z := by
  suffices representationExpectation.comp (tensorEvaluation g) = expectation g from
    LinearMap.congr_fun this Z
  refine Matrix.ext_linearMap ℂ fun y x => LinearMap.ext_ring ?_
  change representationExpectation (tensorEvaluation g (Matrix.single y x 1)) =
    expectation g (Matrix.single y x 1)
  rw [tensorEvaluation_single]
  simp only [universalMatrix_apply]
  rw [← map_prod, representationExpectation_mk, polynomialExpectation_prod_X]
  rfl

theorem tensorEvaluation_permMatrix (g : Fin n → G) (σ : Perm (Fin n)) :
    tensorEvaluation g (permMatrix σ) =
      (toCharacterRing G (cycleProd (gen ℂ) g σ) : representationRing G) := by
  have h : (toCharacterRing G (cycleProd (gen ℂ) g σ) : representationRing G) =
      cycleProd Matrix.trace ((universalMatrix G) ∘ g) σ := by
    rw [show (toCharacterRing G (cycleProd (gen ℂ) g σ) : representationRing G) =
        ((characterRing G).val.toMonoidHom.comp (toCharacterRing G).toMonoidHom)
          (cycleProd (gen ℂ) g σ) from rfl, map_cycleProd]
    let u : G →* Matrix (Fin 2) (Fin 2) (representationRing G) :=
      { toFun := universalMatrix G
        map_one' := congrArg Subtype.val (map_one (universalRepresentation G))
        map_mul' := fun a b => congrArg Subtype.val (map_mul (universalRepresentation G) a b) }
    rw [show ((universalMatrix G) ∘ g) = u ∘ g from rfl, ← cycleProd_comp]
    congr 1
    funext a
    simp [traceElement]
    rfl
  rw [h, cycleProd_trace]
  show ∑ y, ∑ x, permMatrix σ y x • _ = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [permMatrix_apply, ite_smul, Function.comp_def]

theorem tensorEvaluation_eq_of_mem (g : Fin n → G) {Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hZ : Z ∈ permSpan n) :
    tensorEvaluation g Z = (toCharacterRing G (expectation g Z) : representationRing G) := by
  have h : (tensorEvaluation g).comp (permSpan n).subtype =
      ((characterRing G).val.toLinearMap.comp (toCharacterRing G).toLinearMap).comp
        (cycleLinearMap g) :=
    linearMap_ext_permSpan fun σ => by
      simp [tensorEvaluation_permMatrix, cycleLinearMap_permMatrix]
  rw [expectation_apply, projection_apply_of_mem ⟨Z, hZ⟩]
  exact LinearMap.congr_fun h ⟨Z, hZ⟩

set_option backward.isDefEq.respectTransparency false in
theorem representationExpectation_toCharacterRing (s : GroupSkeinAlgebra ℂ G) :
    representationExpectation (toCharacterRing G s : representationRing G) = s := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span (groupSkeinRelations ℂ G)) s
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    obtain ⟨n, v, hv⟩ := exists_monomial_eq_prod s
    rw [show monomial s a = a • monomial s (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one]]
    show representationExpectation
      (toCharacterRing G (a • (Ideal.Quotient.mk _ (monomial s (1 : ℂ)) : GroupSkeinAlgebra ℂ G)) :
        representationRing G) =
      a • (Ideal.Quotient.mk _ (monomial s (1 : ℂ)) : GroupSkeinAlgebra ℂ G)
    have hgen : (Ideal.Quotient.mk _ (monomial s (1 : ℂ)) : GroupSkeinAlgebra ℂ G) =
        expectation v 1 := by
      rw [expectation_one, hv, map_prod]
      rfl
    rw [hgen, map_smul, Subalgebra.coe_smul, map_smul, ← tensorEvaluation_eq_of_mem,
      representationExpectation_tensorEvaluation]
    rw [← permMatrix_one]
    exact permMatrix_mem_permSpan 1
  | add p q hp hq =>
    rw [map_add]
    refine Eq.trans ?_ (congrArg₂ (· + ·) hp hq)
    exact ((congrArg
      (fun z : characterRing G => representationExpectation (z : representationRing G))
      (map_add (toCharacterRing G) _ _)).trans (map_add representationExpectation _ _))

theorem conjugationAction_universalMatrix (a : SL(2, ℂ)) (h : G) (i j : Fin 2) :
    conjugationAction G a⁻¹ (universalMatrix G h i j) =
      ∑ k, ∑ l, ((a⁻¹ : SL(2, ℂ)).1 i k * a.1 l j) • universalMatrix G h k l := by
  rw [conjugationAction, evalRepresentation_universalMatrix, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv, inv_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_mul,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact (mul_right_comm _ _ _).trans
    ((congrArg (· * universalMatrix G h k l) (map_mul (algebraMap ℂ (representationRing G))
      ((a⁻¹ : SL(2, ℂ)).1 i k) (a.1 l j)).symm).trans (Algebra.smul_def _ _).symm)

theorem conjugationAction_tensorEvaluation (a : SL(2, ℂ)) (g : Fin n → G)
    (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    conjugationAction G a⁻¹ (tensorEvaluation g Z) =
      tensorEvaluation g (tensorPower n a.1 * Z * tensorPower n (a⁻¹ : SL(2, ℂ)).1) := by
  suffices (conjugationAction G a⁻¹).toLinearMap.comp (tensorEvaluation g) =
      (tensorEvaluation g).comp ((LinearMap.mulRight ℂ (tensorPower n (a⁻¹ : SL(2, ℂ)).1)).comp
        (LinearMap.mulLeft ℂ (tensorPower n a.1))) from LinearMap.congr_fun this Z
  refine Matrix.ext_linearMap ℂ fun y x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Matrix.singleLinearMap_apply]
  rw [tensorEvaluation_single, map_prod, tensorEvaluation_apply]
  simp only [conjugationAction_universalMatrix, Fintype.prod_sum]
  have hentry : ∀ q p : Fin n → Fin 2,
      (tensorPower n a.1 * Matrix.single y x (1 : ℂ) * tensorPower n (a⁻¹ : SL(2, ℂ)).1) q p =
        tensorPower n a.1 q y * tensorPower n (a⁻¹ : SL(2, ℂ)).1 x p := fun q p => by
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hz => by
      rw [Matrix.mul_single_apply_of_ne (hbj := hz), zero_mul]) (by simp),
      Matrix.mul_single_apply_same, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [hentry, tensorPower_apply, tensorPower_apply, Finset.prod_smul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => mul_comm _ _

theorem toCharacterRing_surjective : Function.Surjective (toCharacterRing G) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective f
  classical
  choose n v hv using fun s : (G × Fin 2 × Fin 2) →₀ ℕ => exists_monomial_eq_prod s
  let κ := ↥p.support
  let g : ∀ k : κ, Fin (n k.1) → G := fun k i => (v k.1 i).1
  let ν : (∀ k : κ, Matrix (Fin (n k.1) → Fin 2) (Fin (n k.1) → Fin 2) ℂ) →ₗ[ℂ]
      representationRing G :=
    ∑ k : κ, (tensorEvaluation (g k)).comp (LinearMap.proj k)
  let Z : ∀ k : κ, Matrix (Fin (n k.1) → Fin 2) (Fin (n k.1) → Fin 2) ℂ := fun k =>
    p.coeff k.1 • Matrix.single (fun i => (v k.1 i).2.2) (fun i => (v k.1 i).2.1) 1
  have hν : ∀ W, ν W = ∑ k : κ, tensorEvaluation (g k) (W k) := fun W => by simp [ν]
  have hνZ : ν Z = f := by
    rw [hν, ← hp]
    conv_rhs => rw [p.as_sum, map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, tensorEvaluation_single,
      show monomial k.1 (p.coeff k.1) = p.coeff k.1 • monomial k.1 (1 : ℂ) by
        rw [smul_monomial, smul_eq_mul, mul_one],
      hv, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul, map_prod]
    rfl
  have hact : ∀ (a : SL(2, ℂ)) W, ν (fun k => tensorPower (n k.1) a.1 * W k *
      tensorPower (n k.1) (a⁻¹ : SL(2, ℂ)).1) = conjugationAction G a⁻¹ (ν W) := fun a W => by
    rw [hν, hν, map_sum]
    exact Finset.sum_congr rfl fun k _ => (conjugationAction_tensorEvaluation a _ _).symm
  obtain ⟨W, hW, hspan⟩ := exists_sub_mem_forall_mem_permSpan (fun k : κ => n k.1)
    (LinearMap.ker ν) (fun a Y hY => by
      rw [LinearMap.mem_ker] at hY ⊢
      rw [hact, hY, map_zero]) Z fun a => by
      rw [LinearMap.mem_ker, map_sub, hact, hνZ, (mem_characterRing G).1 hf, sub_self]
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hνZ] at hW
  refine ⟨∑ k : κ, expectation (g k) (W k), Subtype.ext ?_⟩
  show _ = f
  rw [hW, hν, map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ => (tensorEvaluation_eq_of_mem (g k) (hspan k)).symm

/-- Przytycki–Sikora, Theorem 7.1: for every group the trace map from the skein algebra to the
universal character ring is bijective. -/
theorem toCharacterRing_bijective : Function.Bijective (toCharacterRing G) :=
  ⟨fun a b h => by
    rw [← representationExpectation_toCharacterRing a, h,
      representationExpectation_toCharacterRing],
    toCharacterRing_surjective⟩

variable (G) in
/-- The skein algebra of a group is isomorphic to its universal character ring by `[g] ↦` the
trace at `g`. -/
noncomputable def equivCharacterRing : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] characterRing G :=
  AlgEquiv.ofBijective (toCharacterRing G) toCharacterRing_bijective

@[simp]
theorem equivCharacterRing_gen (g : G) : equivCharacterRing G (gen ℂ g) = traceElement G g :=
  toCharacterRing_gen g

end Canon.CharacterVariety.GroupSkein
