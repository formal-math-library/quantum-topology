/-
Lemmas on the grading of the nil affine Hecke algebra.
-/
import Canon.RingTheory.NilAffineHecke.Grading
import Canon.Lemmas.NilAffineHecke.Faithful
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The grading of the nil affine Hecke algebra: lemmas

For the homogeneous components `NilAffineHeckeRing.grading n d` of the nil affine Hecke algebra
`⁰H_{n+1}` this file proves:

* the unit has degree `0`, the generators `X_i` and `T_j` have degrees `2` and `-2`, and degrees
  add under multiplication (`one_mem_grading`, `X_mem_grading`, `T_mem_grading`,
  `mul_mem_grading`);
* a description through the basis `P T_w`: an element `∑_w P_w T_w` has degree `d` exactly when
  each `P_w` is homogeneous of degree `d + 2 ℓ(w)`, the variables having degree `2`
  (`mem_grading_iff`);
* the algebra is the direct sum of the components (`isInternal_grading`);
* the polynomial representation is graded (`polynomialRep_isWeightedHomogeneous`);
* the form `t` of the source (`frobeniusForm`), with `t(P T_w) = ∂_{w₀}(P)` for the longest
  permutation `w = w₀` and `0` otherwise, preserves degrees, takes symmetric values and is
  linear over the symmetric polynomials.
-/

noncomputable section

open MvPolynomial Equiv Garside.Perm

namespace NilAffineHeckeRing

variable {n : ℕ}

/-! ### The components form a graded monoid -/

/-- A product of generators lies in the component of its degree. -/
theorem prod_map_gen_mem_grading (l : List (Fin (n + 1) ⊕ Fin n)) :
    (l.map gen).prod ∈ grading n (l.map symDegree).sum :=
  AddSubgroup.subset_closure ⟨l, rfl, rfl⟩

/-- The unit of the nil affine Hecke algebra has degree `0`. -/
theorem one_mem_grading : (1 : NilAffineHeckeRing n) ∈ grading n 0 := by
  simpa using prod_map_gen_mem_grading (n := n) []

/-- The generator `X_i` has degree `2`. -/
theorem X_mem_grading (i : Fin (n + 1)) : X i ∈ grading n 2 := by
  simpa [gen, symDegree] using prod_map_gen_mem_grading (n := n) [Sum.inl i]

/-- The generator `T_j` has degree `-2`. -/
theorem T_mem_grading (j : Fin n) : T j ∈ grading n (-2) := by
  simpa [gen, symDegree] using prod_map_gen_mem_grading (n := n) [Sum.inr j]

/-- Degrees add under multiplication. -/
theorem mul_mem_grading {d e : ℤ} {a b : NilAffineHeckeRing n} (ha : a ∈ grading n d)
    (hb : b ∈ grading n e) : a * b ∈ grading n (d + e) := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction hb using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨l', rfl, rfl⟩ := hy
      have h := prod_map_gen_mem_grading (l ++ l')
      simp only [List.map_append, List.prod_append, List.sum_append] at h
      exact h
    | zero =>
      rw [mul_zero]
      exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx =>
      have h := AddSubgroup.neg_mem _ hx
      convert h using 1
      exact mul_neg (List.map gen l).prod x
  | zero =>
    rw [zero_mul]
    exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx =>
    have h := AddSubgroup.neg_mem _ hx
    convert h using 1
    exact neg_mul x b

/-- The components of the nil affine Hecke algebra form a graded monoid. -/
theorem gradedMonoid_grading : SetLike.GradedMonoid (grading n) :=
  { one_mem := one_mem_grading
    mul_mem := fun _ _ _ _ ha hb => mul_mem_grading ha hb }

/-- A power of the generator `X_i` has twice the exponent as degree. -/
theorem X_pow_mem_grading (i : Fin (n + 1)) (k : ℕ) : X i ^ k ∈ grading n (2 * k) := by
  induction k with
  | zero => simpa using one_mem_grading (n := n)
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_grading ih (X_mem_grading i)
    rwa [show (2 : ℤ) * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-- The product of the `T_j` along a word has degree minus twice the length of the word. -/
theorem wordElement_mem_grading (u : List (Fin n)) :
    wordElement u ∈ grading n (-(2 * (u.length : ℤ))) := by
  induction u with
  | nil => simpa using one_mem_grading (n := n)
  | cons j u ih =>
    rw [wordElement_cons]
    have h := mul_mem_grading (T_mem_grading j) ih
    rwa [show (-2 : ℤ) + -(2 * (u.length : ℤ)) = -(2 * (((j :: u).length : ℕ) : ℤ)) by
      rw [List.length_cons]; push_cast; ring] at h

/-- The element `T_w` has degree minus twice the length of `w`. -/
theorem permElement_mem_grading (w : Perm (Fin (n + 1))) :
    permElement w ∈ grading n (-(2 * (invCount w : ℤ))) := by
  have hc := (exists_isReduced w).choose_spec
  have h := wordElement_mem_grading (exists_isReduced w).choose
  have h2 := hc.2
  rw [Garside.Perm.IsReduced, hc.1] at h2
  rwa [← h2] at h

/-! ### Homogeneous polynomials -/

/-- Permuting the variables preserves the degree of a homogeneous polynomial, the variables
having degree `2`. -/
theorem isWeightedHomogeneous_rename {σ : Perm (Fin (n + 1))} {p : MvPolynomial (Fin (n + 1)) ℤ}
    {e : ℤ} (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (rename σ p) e := by
  intro m hm
  obtain ⟨v, rfl, hv⟩ := coeff_rename_ne_zero _ p m hm
  rw [← hp hv]
  exact Finsupp.linearCombination_mapDomain ℕ (v' := fun _ : Fin (n + 1) => (2 : ℤ)) σ v

/-- The divided difference operator `∂_j` lowers the degree of a homogeneous polynomial by `2`,
the variables having degree `2`. -/
theorem demazure_isWeightedHomogeneous (j : Fin n) {p : MvPolynomial (Fin (n + 1)) ℤ} {e : ℤ}
    (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (demazure j p) (e - 2) := by
  classical
  let _ := weightedGradedAlgebra ℤ (fun _ : Fin (n + 1) => (2 : ℤ))
  set 𝒜 := weightedHomogeneousSubmodule ℤ (fun _ : Fin (n + 1) => (2 : ℤ)) with h𝒜
  have ha : (MvPolynomial.X j.succ - MvPolynomial.X j.castSucc :
      MvPolynomial (Fin (n + 1)) ℤ) ∈ 𝒜 2 :=
    Submodule.sub_mem _ (isWeightedHomogeneous_X ℤ _ _) (isWeightedHomogeneous_X ℤ _ _)
  have hm : (MvPolynomial.X j.succ - MvPolynomial.X j.castSucc) * demazure j p ∈ 𝒜 e := by
    rw [demazure, Soergel.demazure_spec]
    exact Submodule.sub_mem _ hp (isWeightedHomogeneous_rename hp)
  have hzero : ∀ e' : ℤ, e' ≠ e - 2 →
      (DirectSum.decompose 𝒜 (demazure j p) e' : MvPolynomial (Fin (n + 1)) ℤ) = 0 := by
    intro e' he'
    have h₁ := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (j := e') (b := demazure j p) ha
    rw [DirectSum.decompose_of_mem_ne _ hm (by omega)] at h₁
    exact (Soergel.isRegular_X_sub_X Fin.castSucc_lt_succ.ne').left
      (h₁.symm.trans (mul_zero _).symm)
  rw [← DirectSum.sum_support_decompose 𝒜 (demazure j p)]
  refine Submodule.sum_mem (𝒜 (e - 2)) fun e' _ => ?_
  by_cases he : e' = e - 2
  · subst he
    exact SetLike.coe_mem _
  · rw [hzero e' he]
    exact Submodule.zero_mem _

/-- The operator of a word lowers the degree of a homogeneous polynomial by twice the length of
the word. -/
theorem wordOp_isWeightedHomogeneous (u : List (Fin n)) {p : MvPolynomial (Fin (n + 1)) ℤ}
    {e : ℤ} (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (wordOp u p)
      (e - 2 * (u.length : ℤ)) := by
  induction u with
  | nil => simpa using hp
  | cons j u ih =>
    rw [wordOp_cons, Module.End.mul_apply]
    have h := demazure_isWeightedHomogeneous j ih
    rwa [show e - 2 * (u.length : ℤ) - 2 = e - 2 * (((j :: u).length : ℕ) : ℤ) by
      rw [List.length_cons]; push_cast; ring] at h

/-- A homogeneous polynomial of degree `e`, the variables having degree `2`, lies in the
component of degree `e` of the nil affine Hecke algebra. -/
theorem ofPoly_mem_grading {p : MvPolynomial (Fin (n + 1)) ℤ} {e : ℤ}
    (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e) :
    ofPoly p ∈ grading n e := by
  have hmon : ∀ (s : Fin (n + 1) →₀ ℕ) (a : ℤ),
      ofPoly (monomial s a) ∈ grading n (Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) s) := by
    intro s a
    induction s using Finsupp.induction with
    | zero =>
      rw [map_zero, ← C_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, eq_intCast,
        ← zsmul_one]
      exact AddSubgroup.zsmul_mem _ one_mem_grading a
    | single_add i k f _ _ ih =>
      have h1 : monomial (Finsupp.single i k + f) a =
          (MvPolynomial.X i ^ k : MvPolynomial (Fin (n + 1)) ℤ) * monomial f a := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul]
      rw [h1, map_mul, map_pow, ofPoly_X, map_add, Finsupp.weight_single]
      have h2 := mul_mem_grading (X_pow_mem_grading i k) ih
      rwa [show (2 : ℤ) * (k : ℤ) = k • (2 : ℤ) by rw [nsmul_eq_mul]; ring] at h2
  rw [← support_sum_monomial_coeff p, map_sum]
  refine AddSubgroup.sum_mem _ fun m hm => ?_
  have h3 := hmon m (coeff m p)
  rwa [hp (mem_support_iff.1 hm)] at h3

/-! ### Coordinates in the basis `T_w` over the polynomial ring -/

/-- The coordinates of an element of the nil affine Hecke algebra in the basis `T_w` over the
polynomial ring: the inverse of `b ↦ ∑_w b_w T_w`. -/
def coords : NilAffineHeckeRing n ≃+ (Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ) :=
  (AddEquiv.ofBijective polyPermSum bijective_polyPermSum).symm

/-- An element is the sum `∑_w P_w T_w` over its coordinates. -/
theorem polyPermSum_coords (h : NilAffineHeckeRing n) : polyPermSum (coords h) = h :=
  (AddEquiv.ofBijective polyPermSum bijective_polyPermSum).apply_symm_apply h

/-- The coordinates of the sum `∑_w b_w T_w` are the polynomials `b_w`. -/
theorem coords_polyPermSum (b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ) :
    coords (polyPermSum b) = b :=
  (AddEquiv.ofBijective polyPermSum bijective_polyPermSum).symm_apply_apply b

/-- The coordinates of `P T_w`: the polynomial `P` at `w` and `0` elsewhere. -/
theorem coords_ofPoly_mul_permElement (p : MvPolynomial (Fin (n + 1)) ℤ)
    (w : Perm (Fin (n + 1))) : coords (ofPoly p * permElement w) = Pi.single w p := by
  rw [← polyPermSum_single, coords_polyPermSum]

/-- Multiplying on the left by a polynomial multiplies every coordinate by it. -/
theorem coords_ofPoly_mul (q : MvPolynomial (Fin (n + 1)) ℤ) (h : NilAffineHeckeRing n) :
    coords (ofPoly q * h) = fun w => q * coords h w := by
  conv_lhs => rw [← polyPermSum_coords h]
  rw [← coords_polyPermSum fun w => q * coords h w]
  congr 1
  rw [polyPermSum_apply, polyPermSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, mul_assoc]

/-- If `P` is homogeneous of degree `d + 2 ℓ(w)`, the variables having degree `2`, then `P T_w`
has degree `d`. -/
theorem ofPoly_mul_permElement_mem_grading {p : MvPolynomial (Fin (n + 1)) ℤ}
    {w : Perm (Fin (n + 1))} {d : ℤ}
    (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p (d + 2 * (invCount w : ℤ))) :
    ofPoly p * permElement w ∈ grading n d := by
  have h := mul_mem_grading (ofPoly_mem_grading hp) (permElement_mem_grading w)
  rwa [show d + 2 * (invCount w : ℤ) + -(2 * (invCount w : ℤ)) = d by ring] at h

/-- The coordinates of `P T_w` are homogeneous of the degrees of an element of degree `d` when
`P` is homogeneous of degree `d + 2 ℓ(w)`. -/
theorem coords_ofPoly_mul_permElement_isWeightedHomogeneous {p : MvPolynomial (Fin (n + 1)) ℤ}
    {w : Perm (Fin (n + 1))} {d : ℤ}
    (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p (d + 2 * (invCount w : ℤ)))
    (v : Perm (Fin (n + 1))) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ))
      (coords (ofPoly p * permElement w) v) (d + 2 * (invCount v : ℤ)) := by
  rw [coords_ofPoly_mul_permElement]
  by_cases hv : v = w
  · subst hv
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hv]
    exact isWeightedHomogeneous_zero ℤ _ _

/-- Multiplication by `X_i` on the left raises the degrees of the coordinates by `2`. -/
theorem coords_X_mul_isWeightedHomogeneous (i : Fin (n + 1)) {h : NilAffineHeckeRing n} {d : ℤ}
    (hh : ∀ w, IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (coords h w)
      (d + 2 * (invCount w : ℤ))) (v : Perm (Fin (n + 1))) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (coords (X i * h) v)
      (2 + d + 2 * (invCount v : ℤ)) := by
  rw [← ofPoly_X, coords_ofPoly_mul, add_assoc]
  exact (isWeightedHomogeneous_X ℤ _ i).mul (hh v)

/-- Multiplication by `T_j` on the left lowers the degrees of the coordinates by `2`. -/
theorem coords_T_mul_isWeightedHomogeneous (j : Fin n) {h : NilAffineHeckeRing n} {d : ℤ}
    (hh : ∀ w, IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (coords h w)
      (d + 2 * (invCount w : ℤ))) (v : Perm (Fin (n + 1))) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (coords (T j * h) v)
      (-2 + d + 2 * (invCount v : ℤ)) := by
  have key : ∀ (w : Perm (Fin (n + 1))) (p : MvPolynomial (Fin (n + 1)) ℤ),
      IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p (d + 2 * (invCount w : ℤ)) →
      IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ))
        (coords (T j * (ofPoly p * permElement w)) v) (-2 + d + 2 * (invCount v : ℤ)) := by
    intro w p hp
    rw [← mul_assoc, T_mul_ofPoly, add_mul, mul_assoc, map_add, Pi.add_apply]
    refine IsWeightedHomogeneous.add ?_ ?_
    · rcases lt_trichotomy (w⁻¹ j.castSucc) (w⁻¹ j.succ) with hlt | heq | hgt
      · rw [T_mul_permElement_of_lt hlt]
        refine coords_ofPoly_mul_permElement_isWeightedHomogeneous ?_ v
        rw [invCount_adjSwap_mul_of_lt hlt]
        have h2 := isWeightedHomogeneous_rename (σ := swap j.succ j.castSucc) hp
        rwa [show d + 2 * (invCount w : ℤ) = -2 + d + 2 * ((invCount w + 1 : ℕ) : ℤ) by
          push_cast; ring] at h2
      · simp [Fin.ext_iff] at heq
      · rw [T_mul_permElement_of_gt hgt, mul_zero, map_zero]
        exact isWeightedHomogeneous_zero ℤ _ _
    · refine coords_ofPoly_mul_permElement_isWeightedHomogeneous ?_ v
      have h2 := demazure_isWeightedHomogeneous j hp
      rwa [show d + 2 * (invCount w : ℤ) - 2 = -2 + d + 2 * (invCount w : ℤ) by ring] at h2
  conv_lhs => rw [← polyPermSum_coords h]
  rw [polyPermSum_apply, Finset.mul_sum, map_sum, Finset.sum_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun w _ => key w _ (hh w)

/-- The coordinates of a product of generators are homogeneous: the coordinate at `w` has the
degree of the product plus `2 ℓ(w)`. -/
theorem coords_prod_map_gen_isWeightedHomogeneous (l : List (Fin (n + 1) ⊕ Fin n))
    (v : Perm (Fin (n + 1))) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (coords (l.map gen).prod v)
      ((l.map symDegree).sum + 2 * (invCount v : ℤ)) := by
  induction l generalizing v with
  | nil =>
    have h := coords_ofPoly_mul_permElement_isWeightedHomogeneous (n := n) (p := 1) (w := 1)
      (d := 0) (by simpa using isWeightedHomogeneous_one ℤ _) v
    simpa [permElement_one] using h
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    rcases a with i | j
    · exact coords_X_mul_isWeightedHomogeneous i ih v
    · exact coords_T_mul_isWeightedHomogeneous j ih v

/-- **The components through the basis.** An element `∑_w P_w T_w` of the nil affine Hecke
algebra has degree `d` exactly when every `P_w` is homogeneous of degree `d + 2 ℓ(w)`, the
variables having degree `2`. -/
theorem mem_grading_iff {h : NilAffineHeckeRing n} {d : ℤ} :
    h ∈ grading n d ↔ ∀ w, IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (coords h w)
      (d + 2 * (invCount w : ℤ)) := by
  constructor
  · intro hh
    induction hh using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l, rfl, rfl⟩ := hx
      exact coords_prod_map_gen_isWeightedHomogeneous l
    | zero =>
      intro w
      rw [map_zero]
      exact isWeightedHomogeneous_zero ℤ _ _
    | add x y _ _ hx hy =>
      intro w
      rw [map_add]
      exact (hx w).add (hy w)
    | neg x _ hx =>
      intro w
      rw [map_neg]
      exact (hx w).neg
  · intro hh
    rw [← polyPermSum_coords h, polyPermSum_apply]
    exact AddSubgroup.sum_mem _ fun w _ => ofPoly_mul_permElement_mem_grading (hh w)

/-! ### The direct sum decomposition -/

/-- The projection of the nil affine Hecke algebra onto its component of degree `d`: each
coordinate `P_w` of `∑_w P_w T_w` is replaced by its homogeneous component of degree
`d + 2 ℓ(w)`, the variables having degree `2`. -/
def gradingProj (d : ℤ) : NilAffineHeckeRing n →+ NilAffineHeckeRing n where
  toFun h := polyPermSum fun w => weightedHomogeneousComponent (fun _ : Fin (n + 1) => (2 : ℤ))
    (d + 2 * (invCount w : ℤ)) (coords h w)
  map_zero' := by
    rw [← map_zero (polyPermSum (n := n))]
    congr 1
    funext w
    simp
  map_add' a b := by
    rw [← map_add]
    congr 1
    funext w
    simp

/-- The projection onto the component of degree `d` fixes the elements of degree `d` and kills
those of any other degree. -/
theorem gradingProj_of_mem {h : NilAffineHeckeRing n} {d e : ℤ} (hh : h ∈ grading n e) :
    gradingProj d h = if d = e then h else 0 := by
  classical
  have h1 : ∀ w, weightedHomogeneousComponent (fun _ : Fin (n + 1) => (2 : ℤ))
      (d + 2 * (invCount w : ℤ)) (coords h w) = if d = e then coords h w else 0 := by
    intro w
    rw [weightedHomogeneousComponent_of_mem (mem_grading_iff.1 hh w)]
    simp only [add_left_inj]
  change polyPermSum (fun w => weightedHomogeneousComponent (fun _ : Fin (n + 1) => (2 : ℤ))
    (d + 2 * (invCount w : ℤ)) (coords h w)) = _
  simp only [h1]
  split_ifs
  · exact polyPermSum_coords h
  · exact map_zero _

open scoped DirectSum in
/-- The projection onto the component of degree `d` recovers the entry of degree `d` of a
formal sum of homogeneous elements. -/
theorem gradingProj_coeAddMonoidHom (d : ℤ) (x : ⨁ e, grading n e) :
    gradingProj d (DirectSum.coeAddMonoidHom (grading n) x) = x d := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of e y =>
    rw [DirectSum.coeAddMonoidHom_of, gradingProj_of_mem y.2]
    by_cases hde : d = e
    · subst hde
      rw [if_pos rfl, DirectSum.of_eq_same]
    · rw [if_neg hde, DirectSum.of_eq_of_ne _ _ _ hde, ZeroMemClass.coe_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, DirectSum.add_apply, AddSubgroup.coe_add]

/-- Every element of the nil affine Hecke algebra is a sum of homogeneous elements. -/
theorem exists_coeAddMonoidHom_eq (h : NilAffineHeckeRing n) :
    ∃ x, DirectSum.coeAddMonoidHom (grading n) x = h := by
  classical
  refine ⟨∑ w, ∑ m ∈ (coords h w).support, DirectSum.of (fun e => grading n e)
    (Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) m - 2 * (invCount w : ℤ))
    ⟨ofPoly (monomial m (coeff m (coords h w))) * permElement w,
      ofPoly_mul_permElement_mem_grading (isWeightedHomogeneous_monomial _ _ _ (by ring))⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← polyPermSum_coords h, polyPermSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum]
  simp only [DirectSum.coeAddMonoidHom_of]
  rw [← Finset.sum_mul, ← map_sum, support_sum_monomial_coeff]

/-- **The nil affine Hecke algebra is the direct sum of its homogeneous components.** -/
theorem isInternal_grading : DirectSum.IsInternal (grading n) := by
  refine ⟨fun x y hxy => ?_, exists_coeAddMonoidHom_eq⟩
  refine DFinsupp.ext fun d => Subtype.ext ?_
  rw [← gradingProj_coeAddMonoidHom, hxy, gradingProj_coeAddMonoidHom]

/-- A non-zero element of the nil affine Hecke algebra is homogeneous of at most one degree. -/
theorem eq_of_mem_grading_of_mem_grading {h : NilAffineHeckeRing n} {d e : ℤ} (h0 : h ≠ 0)
    (hd : h ∈ grading n d) (he : h ∈ grading n e) : d = e := by
  by_contra hde
  have h1 := gradingProj_of_mem (d := d) hd
  have h2 := gradingProj_of_mem (d := d) he
  rw [if_pos rfl] at h1
  rw [if_neg hde] at h2
  exact h0 (h1.symm.trans h2)

/-! ### The polynomial representation is graded -/

/-- An element of degree `d` of the nil affine Hecke algebra sends a homogeneous polynomial of
degree `e`, the variables having degree `2`, to a homogeneous polynomial of degree `e + d`. -/
theorem polynomialRep_isWeightedHomogeneous {h : NilAffineHeckeRing n} {d e : ℤ}
    {p : MvPolynomial (Fin (n + 1)) ℤ} (hh : h ∈ grading n d)
    (hp : IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (polynomialRep n h p) (e + d) := by
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil => simpa using hp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, map_mul,
        Module.End.mul_apply]
      rcases a with i | j
      · change IsWeightedHomogeneous _ (polynomialRep n (X i) _) (e + (2 + _))
        rw [polynomialRep_X, LinearMap.mulLeft_apply]
        have h2 := (isWeightedHomogeneous_X ℤ (fun _ : Fin (n + 1) => (2 : ℤ)) i).mul ih
        rwa [show (2 : ℤ) + (e + (l.map symDegree).sum) = e + (2 + (l.map symDegree).sum) by
          ring] at h2
      · change IsWeightedHomogeneous _ (polynomialRep n (T j) _) (e + (-2 + _))
        rw [polynomialRep_T]
        have h2 := demazure_isWeightedHomogeneous j ih
        rwa [show e + (l.map symDegree).sum - 2 = e + (-2 + (l.map symDegree).sum) by
          ring] at h2
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact isWeightedHomogeneous_zero ℤ _ _
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact hx.add hy
  | neg x _ hx =>
    rw [map_neg, LinearMap.neg_apply]
    exact hx.neg

/-! ### The form `t` -/

/-- The inverse of the order-reversing permutation puts `j + 1` before `j`. -/
theorem revPerm_inv_succ_lt (j : Fin n) :
    (Fin.revPerm : Perm (Fin (n + 1)))⁻¹ j.succ <
      (Fin.revPerm : Perm (Fin (n + 1)))⁻¹ j.castSucc := by
  rw [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  exact Fin.castSucc_lt_succ

/-- The order-reversing permutation is the longest one: no permutation has more inversions. -/
theorem invCount_le_invCount_revPerm (w : Perm (Fin (n + 1))) :
    invCount w ≤ invCount (Fin.revPerm : Perm (Fin (n + 1))) := by
  refine Finset.card_le_card fun p hp => ?_
  rw [mem_inversions] at hp ⊢
  exact ⟨hp.1, by rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]; exact hp.1⟩

/-- For the longest permutation `w₀`, the products `T_j T_{w₀}` vanish. -/
theorem T_mul_permElement_revPerm (j : Fin n) :
    T j * permElement (Fin.revPerm : Perm (Fin (n + 1))) = 0 :=
  T_mul_permElement_of_gt (revPerm_inv_succ_lt j)

/-- The element `T_w` acts in the polynomial representation as the composite of the divided
differences along any reduced word of `w`. -/
theorem polynomialRep_permElement_wordPerm {u : List (Fin n)} (hu : Garside.Perm.IsReduced u) :
    polynomialRep n (permElement (wordPerm u)) = wordOp u := by
  rw [← wordElement_eq_permElement hu, polynomialRep_wordElement]

/-- The form `t` on the nil affine Hecke algebra `⁰H_{n+1}`, with values in the polynomial ring:
it sends `∑_w P_w T_w` to `∂_{w₀}(P_{w₀})`, where `w₀` is the longest permutation, the one
reversing the order, and `∂_{w₀}` is the action of `T_{w₀}` in the polynomial representation,
the composite of the divided differences along a reduced word of `w₀`. -/
def frobeniusForm (n : ℕ) : NilAffineHeckeRing n →+ MvPolynomial (Fin (n + 1)) ℤ :=
  ((polynomialRep n (permElement Fin.revPerm)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom _ Fin.revPerm)).comp (coords (n := n)).toAddMonoidHom

/-- The form `t` applies `∂_{w₀}` to the coordinate at the longest permutation `w₀`. -/
theorem frobeniusForm_apply (h : NilAffineHeckeRing n) :
    frobeniusForm n h = polynomialRep n (permElement Fin.revPerm) (coords h Fin.revPerm) :=
  rfl

/-- The values of the form `t` on the basis: `t(P T_w) = ∂_{w₀}(P)` if `w` is the longest
permutation `w₀`, and `t(P T_w) = 0` otherwise. -/
theorem frobeniusForm_ofPoly_mul_permElement (p : MvPolynomial (Fin (n + 1)) ℤ)
    (w : Perm (Fin (n + 1))) :
    frobeniusForm n (ofPoly p * permElement w) =
      if w = Fin.revPerm then polynomialRep n (permElement Fin.revPerm) p else 0 := by
  rw [frobeniusForm_apply, coords_ofPoly_mul_permElement]
  split_ifs with hw
  · subst hw
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Ne.symm hw), map_zero]

/-- The divided differences kill the values of the form `t`. -/
theorem demazure_frobeniusForm (j : Fin n) (h : NilAffineHeckeRing n) :
    demazure j (frobeniusForm n h) = 0 := by
  rw [frobeniusForm_apply, ← polynomialRep_T, ← Module.End.mul_apply, ← map_mul,
    T_mul_permElement_revPerm, map_zero, LinearMap.zero_apply]

/-- A polynomial killed by all the divided differences `∂_j` is symmetric. -/
theorem isSymmetric_of_demazure_eq_zero {f : MvPolynomial (Fin (n + 1)) ℤ}
    (hf : ∀ j : Fin n, demazure j f = 0) : IsSymmetric f := by
  have h1 : ∀ j : Fin n, rename (adjSwap j) f = f := by
    intro j
    have h2 := Soergel.demazure_spec j.succ j.castSucc f
    rw [show Soergel.demazure j.succ j.castSucc f = 0 from hf j, mul_zero,
      swap_succ_castSucc] at h2
    exact (sub_eq_zero.1 h2.symm).symm
  have h3 : ∀ u : List (Fin n), rename (wordPerm u) f = f := by
    intro u
    induction u with
    | nil => simp
    | cons j u ih =>
      rw [wordPerm_cons, Perm.coe_mul, ← rename_rename, ih, h1]
  intro e
  have hc := (exists_isReduced e).choose_spec
  rw [← hc.1]
  exact h3 _

/-- The values of the form `t` are symmetric polynomials. -/
theorem frobeniusForm_isSymmetric (h : NilAffineHeckeRing n) : IsSymmetric (frobeniusForm n h) :=
  isSymmetric_of_demazure_eq_zero fun j => demazure_frobeniusForm j h

/-- The operator of a word is linear over the symmetric polynomials. -/
theorem wordOp_mul_of_isSymmetric (u : List (Fin n)) {q : MvPolynomial (Fin (n + 1)) ℤ}
    (hq : IsSymmetric q) (p : MvPolynomial (Fin (n + 1)) ℤ) :
    wordOp u (q * p) = q * wordOp u p := by
  induction u with
  | nil => simp
  | cons j u ih =>
    rw [wordOp_cons, Module.End.mul_apply, Module.End.mul_apply, ih]
    exact Soergel.demazure_invariant_mul Fin.castSucc_lt_succ.ne' (hq _) _

/-- The form `t` is linear over the symmetric polynomials. -/
theorem frobeniusForm_ofPoly_mul {q : MvPolynomial (Fin (n + 1)) ℤ} (hq : IsSymmetric q)
    (h : NilAffineHeckeRing n) : frobeniusForm n (ofPoly q * h) = q * frobeniusForm n h := by
  rw [frobeniusForm_apply, frobeniusForm_apply, coords_ofPoly_mul]
  have hc := (exists_isReduced (Fin.revPerm : Perm (Fin (n + 1)))).choose_spec
  rw [← hc.1, polynomialRep_permElement_wordPerm hc.2]
  exact wordOp_mul_of_isSymmetric _ hq _

/-- The symmetric polynomials are central in the nil affine Hecke algebra. -/
theorem ofPoly_mul_comm {q : MvPolynomial (Fin (n + 1)) ℤ} (hq : IsSymmetric q)
    (h : NilAffineHeckeRing n) : ofPoly q * h = h * ofPoly q := by
  induction h using induction_on with
  | int a => exact (Algebra.commutes a (ofPoly q)).symm
  | hX i => rw [← ofPoly_X, ← map_mul, ← map_mul, mul_comm]
  | hT j =>
    rw [T_mul_ofPoly, hq, demazure, Soergel.demazure_of_invariant Fin.castSucc_lt_succ.ne' (hq _),
      map_zero, add_zero]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

/-- **The form `t` is homogeneous of degree `0`**: it sends an element of degree `d` of the nil
affine Hecke algebra to a homogeneous polynomial of degree `d`, the variables having
degree `2`. -/
theorem frobeniusForm_isWeightedHomogeneous {h : NilAffineHeckeRing n} {d : ℤ}
    (hh : h ∈ grading n d) :
    IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (frobeniusForm n h) d := by
  have h1 := polynomialRep_isWeightedHomogeneous (permElement_mem_grading Fin.revPerm)
    (mem_grading_iff.1 hh Fin.revPerm)
  rwa [show d + 2 * (invCount (Fin.revPerm : Perm (Fin (n + 1))) : ℤ) +
    -(2 * (invCount (Fin.revPerm : Perm (Fin (n + 1))) : ℤ)) = d by ring] at h1

/-! ### Characterisation of the grading -/

/-- The components are the smallest possible: if a family of additive subgroups indexed by the
integers has the unit in degree `0`, adds degrees under multiplication, and has every `X_i` in
degree `2` and every `T_j` in degree `-2`, then its member of index `d` contains the component
of degree `d`. -/
theorem grading_le_of_gradedMonoid {A : ℤ → AddSubgroup (NilAffineHeckeRing n)}
    [SetLike.GradedMonoid A] (hX : ∀ i, X i ∈ A 2) (hT : ∀ j, T j ∈ A (-2)) (d : ℤ) :
    grading n d ≤ A d := by
  rw [grading, AddSubgroup.closure_le]
  rintro _ ⟨l, rfl, rfl⟩
  induction l with
  | nil => exact SetLike.one_mem_graded A
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    refine SetLike.mul_mem_graded ?_ ih
    rcases a with i | j
    · exact hX i
    · exact hT j

open scoped DirectSum in
/-- **Uniqueness of the grading.** A grading of the nil affine Hecke algebra by the integers in
which every `X_i` is homogeneous of degree `2` and every `T_j` is homogeneous of degree `-2`
has the subgroups `grading n d` as its homogeneous components. Here a grading is a family of
additive subgroups with the unit in degree `0`, degrees adding under multiplication, and the
algebra the direct sum of the family. -/
theorem eq_grading_of_isInternal {A : ℤ → AddSubgroup (NilAffineHeckeRing n)}
    [SetLike.GradedMonoid A] (hA : DirectSum.IsInternal A) (hX : ∀ i, X i ∈ A 2)
    (hT : ∀ j, T j ∈ A (-2)) : A = grading n := by
  classical
  have hle := grading_le_of_gradedMonoid (A := A) hX hT
  have hy1 : ∀ x : ⨁ e, grading n e, DirectSum.coeAddMonoidHom A
      (DirectSum.map (fun e => AddSubgroup.inclusion (hle e)) x) =
      DirectSum.coeAddMonoidHom (grading n) x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of e z => simp [DirectSum.coeAddMonoidHom_of]
    | add a b ha hb => simp only [map_add, ha, hb]
  funext d
  refine le_antisymm (fun h hh => ?_) (hle d)
  obtain ⟨x, rfl⟩ := exists_coeAddMonoidHom_eq h
  have hy2 : DirectSum.map (fun e => AddSubgroup.inclusion (hle e)) x =
      DirectSum.of (fun e => A e) d ⟨_, hh⟩ :=
    hA.injective (by rw [hy1, DirectSum.coeAddMonoidHom_of])
  have hx : ∀ e, e ≠ d → x e = 0 := by
    intro e he
    have h3 := congrArg (fun z : ⨁ e, A e => (z e : NilAffineHeckeRing n)) hy2
    simp only [DirectSum.map_apply, DirectSum.of_eq_of_ne _ _ _ he, ZeroMemClass.coe_zero,
      AddSubgroup.coe_inclusion] at h3
    exact Subtype.ext h3
  have hx2 : x = DirectSum.of (fun e => grading n e) d (x d) := by
    refine DFinsupp.ext fun e => ?_
    by_cases he : e = d
    · subst he
      rw [DirectSum.of_eq_same]
    · rw [hx e he, DirectSum.of_eq_of_ne _ _ _ he]
  rw [hx2, DirectSum.coeAddMonoidHom_of]
  exact (x d).2

/-! ### Degrees of the generators, and the odd degrees -/

/-- The generator `X_i` is not zero. -/
theorem X_ne_zero (i : Fin (n + 1)) : (X i : NilAffineHeckeRing n) ≠ 0 := by
  intro h
  have h1 := congrArg (fun a => polynomialRep n a 1) h
  simp only [polynomialRep_X, LinearMap.mulLeft_apply, mul_one, map_zero,
    LinearMap.zero_apply] at h1
  exact MvPolynomial.X_ne_zero i h1

/-- The generator `T_j` is not zero. -/
theorem T_ne_zero (j : Fin n) : (T j : NilAffineHeckeRing n) ≠ 0 := by
  intro h
  have h1 := congrArg (fun a => polynomialRep n a (MvPolynomial.X j.succ)) h
  simp only [polynomialRep_T, map_zero, LinearMap.zero_apply, demazure] at h1
  rw [Soergel.demazure_X_left Fin.castSucc_lt_succ.ne'] at h1
  exact one_ne_zero h1

/-- The nil affine Hecke algebra is not the zero ring. -/
theorem one_ne_zero' : (1 : NilAffineHeckeRing n) ≠ 0 := by
  intro h
  have h1 := congrArg (fun a => polynomialRep n a 1) h
  simp only [map_one, Module.End.one_apply, map_zero, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- The generator `X_i` is homogeneous of degree `2` only. -/
theorem X_mem_grading_iff (i : Fin (n + 1)) (d : ℤ) : X i ∈ grading n d ↔ d = 2 :=
  ⟨fun h => eq_of_mem_grading_of_mem_grading (X_ne_zero i) h (X_mem_grading i),
    fun h => h ▸ X_mem_grading i⟩

/-- The generator `T_j` is homogeneous of degree `-2` only. -/
theorem T_mem_grading_iff (j : Fin n) (d : ℤ) : T j ∈ grading n d ↔ d = -2 :=
  ⟨fun h => eq_of_mem_grading_of_mem_grading (T_ne_zero j) h (T_mem_grading j),
    fun h => h ▸ T_mem_grading j⟩

/-- The unit is homogeneous of degree `0` only. -/
theorem one_mem_grading_iff (d : ℤ) : (1 : NilAffineHeckeRing n) ∈ grading n d ↔ d = 0 :=
  ⟨fun h => eq_of_mem_grading_of_mem_grading one_ne_zero' h one_mem_grading,
    fun h => h ▸ one_mem_grading⟩

/-- The components of odd degree of the nil affine Hecke algebra vanish. -/
theorem grading_eq_bot_of_odd {d : ℤ} (hd : Odd d) : grading n d = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun h hh => ?_
  have h0 : coords h = 0 := by
    funext w
    refine (mem_grading_iff.1 hh w).eq_zero_of_no_monomials fun m hm => ?_
    have heven : Even (Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) m) := by
      rw [Finsupp.weight_apply]
      refine Finset.even_sum _ fun i _ => ?_
      change Even (m i • (2 : ℤ))
      rw [nsmul_eq_mul]
      exact even_two.mul_left _
    rw [hm] at heven
    have h2 : Even (2 * (invCount w : ℤ)) := even_two_mul _
    exact (Int.not_even_iff_odd.2 hd) ((Int.even_add.1 heven).2 h2)
  rw [← polyPermSum_coords h, h0, map_zero]

/-- The sum `∑_w P_w T_w` has degree `d` exactly when every `P_w` is homogeneous of degree
`d + 2 ℓ(w)`, the variables having degree `2`. -/
theorem polyPermSum_mem_grading_iff {b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ}
    {d : ℤ} : polyPermSum b ∈ grading n d ↔
      ∀ w, IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) (b w)
        (d + 2 * (invCount w : ℤ)) := by
  rw [mem_grading_iff, coords_polyPermSum]

/-- A polynomial has degree `e` in the nil affine Hecke algebra exactly when it is homogeneous
of degree `e`, the variables having degree `2`. -/
theorem ofPoly_mem_grading_iff {p : MvPolynomial (Fin (n + 1)) ℤ} {e : ℤ} :
    ofPoly p ∈ grading n e ↔ IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ)) p e := by
  refine ⟨fun h => ?_, ofPoly_mem_grading⟩
  have h1 := mem_grading_iff.1 h 1
  rw [← mul_one (ofPoly p), ← permElement_one, coords_ofPoly_mul_permElement, Pi.single_eq_same,
    invCount_one] at h1
  simpa using h1

/-- The element `T_w` is not zero. -/
theorem permElement_ne_zero (w : Perm (Fin (n + 1))) : permElement w ≠ 0 := by
  intro h
  have h1 := coords_ofPoly_mul_permElement (n := n) 1 w
  rw [map_one, one_mul, h, map_zero] at h1
  have h2 := congrFun h1 w
  rw [Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2.symm

/-- The element `T_w` of an adjacent transposition `w = s_j` is the generator `T_j`. -/
theorem permElement_adjSwap (j : Fin n) : permElement (adjSwap j) = T j := by
  have h := T_mul_permElement_of_lt (j := j) (w := 1) (by simp)
  rw [permElement_one, mul_one, mul_one] at h
  exact h.symm

/-- The nil affine Hecke algebra has no non-zero element of degree less than `-2 ℓ(w₀)`, where
`w₀` is the longest permutation. -/
theorem grading_eq_bot_of_lt {d : ℤ}
    (hd : d < -(2 * (invCount (Fin.revPerm : Perm (Fin (n + 1))) : ℤ))) : grading n d = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun h hh => ?_
  have h0 : coords h = 0 := by
    funext w
    refine (mem_grading_iff.1 hh w).eq_zero_of_no_monomials fun m hm => ?_
    have hnonneg : 0 ≤ Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) m := by
      rw [Finsupp.weight_apply]
      exact Finset.sum_nonneg fun i _ => smul_nonneg (Nat.zero_le _) zero_le_two
    have hle : (invCount w : ℤ) ≤ invCount (Fin.revPerm : Perm (Fin (n + 1))) := by
      exact_mod_cast invCount_le_invCount_revPerm w
    omega
  rw [← polyPermSum_coords h, h0, map_zero]

/-- The form `t` is linear over the symmetric polynomials, on the right as on the left. -/
theorem frobeniusForm_mul_ofPoly {q : MvPolynomial (Fin (n + 1)) ℤ} (hq : IsSymmetric q)
    (h : NilAffineHeckeRing n) : frobeniusForm n (h * ofPoly q) = q * frobeniusForm n h := by
  rw [← ofPoly_mul_comm hq, frobeniusForm_ofPoly_mul hq]

end NilAffineHeckeRing
