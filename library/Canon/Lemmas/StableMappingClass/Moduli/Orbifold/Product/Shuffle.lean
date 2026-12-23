/-
Ordered simplices given by lists of vertices, and their shuffle product.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Shuffle products of vertex lists

A list of vertices is an ordered simplex, possibly degenerate; the empty list is the simplex of
dimension `-1`.  The augmented boundary `listBoundary` is given by the recursion
`∂ (a :: l) = l - a :: ∂ l`, so that putting a vertex in front is a contraction.  The shuffle
product of two lists is defined by the recursion that cones off the first vertices,
`shuffle (a :: a') (b :: b') = (a, b) :: (shuffle a' (b :: b') ± shuffle (a :: a') b')`.  With
this form the boundary formula, naturality and the symmetry under exchange of the factors are
inductions of a few lines.

## Main results

* `listBoundary_shuffle`: the boundary of a shuffle product;
* `mapList_swap_shuffle`: exchanging the factors;
* `mapList_shuffle`: naturality.
-/

noncomputable section

namespace StableMappingClass.Moduli.VertexList

open Finsupp

variable (R : Type*) [CommRing R] {A B A' B' : Type*}

/-- Putting a vertex in front of every list of a chain. -/
def consChain (a : A) : (List A →₀ R) →ₗ[R] (List A →₀ R) :=
  lmapDomain R R (List.cons a)

/-- The map of chains of lists induced by a map of vertices. -/
def mapList (f : A → B) : (List A →₀ R) →ₗ[R] (List B →₀ R) :=
  lmapDomain R R (List.map f)

/-- The augmented boundary of one list. -/
def boundaryOfList : List A → (List A →₀ R)
  | [] => 0
  | a :: l => single l 1 - consChain R a (boundaryOfList l)

/-- The augmented boundary of a chain of lists. -/
def listBoundary : (List A →₀ R) →ₗ[R] (List A →₀ R) :=
  linearCombination R (boundaryOfList R)

variable {R}

/-- Putting a vertex in front of one list. -/
theorem consChain_single (a : A) (l : List A) (r : R) :
    consChain R a (single l r) = single (a :: l) r :=
  mapDomain_single

/-- The image of one list. -/
theorem mapList_single (f : A → B) (l : List A) (r : R) :
    mapList R f (single l r) = single (l.map f) r :=
  mapDomain_single

/-- The boundary of one list. -/
theorem listBoundary_single (l : List A) (r : R) :
    listBoundary R (single l r) = r • boundaryOfList R l :=
  linearCombination_single R r l

/-- Putting a vertex in front contracts the augmented complex. -/
theorem listBoundary_consChain (a : A) (x : List A →₀ R) :
    listBoundary R (consChain R a x) = x - consChain R a (listBoundary R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single l r =>
    rw [consChain_single, listBoundary_single, listBoundary_single, boundaryOfList, map_smul,
      smul_sub, smul_single_one]

/-- The boundary of a boundary vanishes. -/
theorem listBoundary_listBoundary (x : List A →₀ R) : listBoundary R (listBoundary R x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single l r =>
    rw [listBoundary_single, map_smul]
    suffices h : listBoundary R (boundaryOfList R l) = 0 by rw [h, smul_zero]
    induction l with
    | nil => rw [boundaryOfList, map_zero]
    | cons a l ih =>
      rw [boundaryOfList, map_sub, listBoundary_consChain, ih, map_zero, sub_zero,
        listBoundary_single, one_smul, sub_self]

/-- A map of vertices commutes with putting a vertex in front. -/
theorem mapList_consChain (f : A → B) (a : A) (x : List A →₀ R) :
    mapList R f (consChain R a x) = consChain R (f a) (mapList R f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l r => rw [consChain_single, mapList_single, mapList_single, consChain_single,
      List.map_cons]

/-- A map of vertices commutes with the boundary. -/
theorem listBoundary_mapList (f : A → B) (x : List A →₀ R) :
    listBoundary R (mapList R f x) = mapList R f (listBoundary R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l r =>
    rw [mapList_single, listBoundary_single, listBoundary_single, map_smul]
    congr 1
    induction l with
    | nil => rw [List.map_nil, boundaryOfList, boundaryOfList, map_zero]
    | cons a l ih =>
      rw [List.map_cons, boundaryOfList, boundaryOfList, map_sub, mapList_consChain, ← ih,
        mapList_single]

/-- The faces in the boundary of a list: omit one vertex at a time. -/
theorem boundaryOfList_eq_sum (l : List A) :
    boundaryOfList R l =
      ∑ i ∈ Finset.range l.length, (-1 : R) ^ i • single (l.eraseIdx i) 1 := by
  induction l with
  | nil => simp [boundaryOfList]
  | cons a l ih =>
    rw [boundaryOfList, ih, List.length_cons, Finset.sum_range_succ', map_sum]
    simp only [map_smul, consChain_single, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero,
      pow_zero, one_smul, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    abel

/-! ### The shuffle product -/

/-- The correction at two single vertices: the empty list. -/
def pointTerm : List A → List B → (List (A × B) →₀ ℤ)
  | [_], [_] => single [] 1
  | _, _ => 0

/-- **The shuffle product** of two lists of vertices. -/
def shuffle : List A → List B → (List (A × B) →₀ ℤ)
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: a', b :: b' => consChain ℤ (a, b)
      (pointTerm (a :: a') (b :: b') + shuffle a' (b :: b') +
        (-1 : ℤ) ^ a'.length • shuffle (a :: a') b')
  termination_by a b => a.length + b.length

/-- The shuffle product with the empty list vanishes. -/
@[simp]
theorem shuffle_nil_left (b : List B) : shuffle ([] : List A) b = 0 := by
  rw [shuffle]

/-- The shuffle product with the empty list vanishes. -/
@[simp]
theorem shuffle_nil_right (a : List A) : shuffle a ([] : List B) = 0 := by
  cases a with
  | nil => rw [shuffle]
  | cons x a => rw [shuffle]

/-- A list times one vertex. -/
theorem shuffle_singleton_right (a : A) (a' : List A) (b : B) :
    shuffle (a :: a') [b] = single ((a :: a').map (·, b)) 1 := by
  induction a' generalizing a with
  | nil => simp [shuffle, pointTerm, consChain_single]
  | cons x a' ih => simp [shuffle, pointTerm, ih x, consChain_single]

/-- Naturality in both factors. -/
theorem mapList_shuffle (f : A → A') (g : B → B') (a : List A) (b : List B) :
    mapList ℤ (Prod.map f g) (shuffle a b) = shuffle (a.map f) (b.map g) := by
  suffices h : ∀ n, ∀ (a : List A) (b : List B), a.length + b.length = n →
      mapList ℤ (Prod.map f g) (shuffle a b) = shuffle (a.map f) (b.map g) from h _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    match a, b with
    | [], b => simp
    | x :: a', [] => simp
    | x :: a', y :: b' =>
      rw [shuffle, List.map_cons, List.map_cons, shuffle, mapList_consChain]
      simp only [List.length_cons] at hab
      have h₁ := ih (a'.length + (y :: b').length) (by simp; omega) a' (y :: b') rfl
      have h₂ := ih ((x :: a').length + b'.length) (by simp; omega) (x :: a') b' rfl
      have h₀ : mapList ℤ (Prod.map f g) (pointTerm (x :: a') (y :: b')) =
          pointTerm (f x :: a'.map f) (g y :: b'.map g) := by
        cases a' <;> cases b' <;> simp [pointTerm, mapList_single]
      simp only [map_add, map_zsmul, h₀, h₁, h₂, List.length_map, List.map_cons, Prod.map_apply]

/-- Exchanging the factors costs the sign of the product of the dimensions. -/
theorem mapList_swap_shuffle (a : List A) (b : List B) :
    mapList ℤ Prod.swap (shuffle a b) =
      (-1 : ℤ) ^ ((a.length - 1) * (b.length - 1)) • shuffle b a := by
  suffices h : ∀ n, ∀ (a : List A) (b : List B), a.length + b.length = n →
      mapList ℤ Prod.swap (shuffle a b) =
        (-1 : ℤ) ^ ((a.length - 1) * (b.length - 1)) • shuffle b a from h _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    match a, b with
    | [], b => simp
    | x :: a', [] => simp
    | x :: a', y :: b' =>
      rw [shuffle, shuffle, mapList_consChain]
      simp only [List.length_cons] at hab
      have h₁ := ih (a'.length + (y :: b').length) (by simp; omega) a' (y :: b') rfl
      have h₂ := ih ((x :: a').length + b'.length) (by simp; omega) (x :: a') b' rfl
      have h₀ : mapList ℤ Prod.swap (pointTerm (x :: a') (y :: b')) =
          (-1 : ℤ) ^ (a'.length * b'.length) • pointTerm (y :: b') (x :: a') := by
        cases a' <;> cases b' <;> simp [pointTerm, mapList_single]
      simp only [List.length_cons, Nat.add_sub_cancel] at h₁ h₂ ⊢
      simp only [map_add, map_zsmul, h₀, h₁, h₂, Prod.swap_prod_mk, smul_add, smul_smul]
      have e₁ : (-1 : ℤ) ^ ((a'.length - 1) * b'.length) • shuffle (y :: b') a' =
          ((-1 : ℤ) ^ (a'.length * b'.length) * (-1) ^ b'.length) • shuffle (y :: b') a' := by
        rcases a' with _ | ⟨u, a''⟩
        · simp
        · rw [← pow_add, List.length_cons, Nat.add_sub_cancel]
          congr 1
          refine neg_one_pow_congr ?_
          simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false]
          tauto
      have e₂ : ((-1 : ℤ) ^ a'.length * (-1) ^ (a'.length * (b'.length - 1))) •
          shuffle b' (x :: a') =
          ((-1 : ℤ) ^ (a'.length * b'.length)) • shuffle b' (x :: a') := by
        rcases b' with _ | ⟨u, b''⟩
        · simp
        · rw [← pow_add, List.length_cons, Nat.add_sub_cancel, mul_add, mul_one, add_comm]
      have f₁ := congrArg (consChain ℤ (y, x)) e₁
      have f₂ := congrArg (consChain ℤ (y, x)) e₂
      rw [map_zsmul, map_zsmul] at f₁ f₂
      rw [f₂, f₁]
      abel

/-- The correction at two single vertices, linear in the faces. -/
theorem linearCombination_pointTerm_left (x : A) (a' : List A) (y : B) (b' : List B) :
    linearCombination ℤ (fun l => pointTerm (x :: l) (y :: b')) (boundaryOfList ℤ a') =
      pointTerm a' (y :: b') := by
  rcases a' with _ | ⟨u, _ | ⟨v, l⟩⟩
  · simp [boundaryOfList, pointTerm]
  · simp only [boundaryOfList, map_zero, sub_zero, linearCombination_single, one_smul]
    cases b' <;> simp [pointTerm]
  · rw [boundaryOfList, map_sub, boundaryOfList, map_sub, map_sub, consChain_single]
    have h0 : ∀ z : List A →₀ ℤ, linearCombination ℤ (fun l => pointTerm (x :: l) (y :: b'))
        (consChain ℤ u z) = 0 := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | single p r => simp [consChain_single, pointTerm]
    simp only [h0, linearCombination_single]
    simp [pointTerm]

/-- The correction at two single vertices, linear in the faces of the second factor. -/
theorem linearCombination_pointTerm_right (x : A) (a' : List A) (y : B) (b' : List B) :
    linearCombination ℤ (fun l => pointTerm (x :: a') (y :: l)) (boundaryOfList ℤ b') =
      pointTerm (x :: a') b' := by
  rcases b' with _ | ⟨u, _ | ⟨v, l⟩⟩
  · simp [boundaryOfList, pointTerm]
  · simp only [boundaryOfList, map_zero, sub_zero, linearCombination_single, one_smul]
    cases a' <;> simp [pointTerm]
  · rw [boundaryOfList, map_sub, boundaryOfList, map_sub, map_sub, consChain_single]
    have h0 : ∀ z : List B →₀ ℤ, linearCombination ℤ (fun l => pointTerm (x :: a') (y :: l))
        (consChain ℤ u z) = 0 := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | single p r => simp [consChain_single, pointTerm]
    simp only [h0, linearCombination_single]
    simp [pointTerm]

/-- The recursion for the shuffles of the faces of a list with a vertex put in front. -/
theorem linearCombination_shuffle_cons_left (x : A) (a' : List A) (y : B) (b' : List B) :
    linearCombination ℤ (fun l => shuffle l (y :: b')) (consChain ℤ x (boundaryOfList ℤ a')) =
      consChain ℤ (x, y) (pointTerm a' (y :: b') +
        linearCombination ℤ (fun l => shuffle l (y :: b')) (boundaryOfList ℤ a') +
        (-1 : ℤ) ^ (a'.length + 1) • (linearCombination ℤ (fun l => shuffle l b')
          (consChain ℤ x (boundaryOfList ℤ a')))) := by
  classical
  have hlen : ∀ l ∈ (boundaryOfList ℤ a').support, l.length + 1 = a'.length := by
    intro l hl
    rw [boundaryOfList_eq_sum] at hl
    obtain ⟨i, hi, hli⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hl)
    obtain rfl := Finset.mem_singleton.1 (support_single_subset (support_smul hli))
    rw [List.length_eraseIdx_add_one (Finset.mem_range.1 hi)]
  rw [← linearCombination_pointTerm_left x a' y b']
  simp only [linearCombination_apply, consChain, lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp only [Finsupp.sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [shuffle, consChain, lmapDomain_apply, ← mapDomain_smul, smul_add, smul_add,
    smul_comm ((-1 : ℤ) ^ (a'.length + 1)), ← hlen l hl, show l.length + 1 + 1 = l.length + 2
    from rfl, pow_add, neg_one_sq, mul_one]

/-- The recursion for the shuffles with the faces of a list with a vertex put in front. -/
theorem linearCombination_shuffle_cons_right (x : A) (a' : List A) (y : B) (b' : List B) :
    linearCombination ℤ (fun l => shuffle (x :: a') l) (consChain ℤ y (boundaryOfList ℤ b')) =
      consChain ℤ (x, y) (pointTerm (x :: a') b' +
        linearCombination ℤ (fun l => shuffle a' l) (consChain ℤ y (boundaryOfList ℤ b')) +
        (-1 : ℤ) ^ a'.length • linearCombination ℤ (fun l => shuffle (x :: a') l)
          (boundaryOfList ℤ b')) := by
  rw [← linearCombination_pointTerm_right x a' y b']
  simp only [linearCombination_apply, consChain, lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp only [Finsupp.sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [shuffle, consChain, lmapDomain_apply, ← mapDomain_smul, smul_add, smul_add,
    smul_comm ((-1 : ℤ) ^ a'.length)]

/-- **The boundary of a shuffle product.** -/
theorem listBoundary_shuffle (a : List A) (b : List B) :
    listBoundary ℤ (shuffle a b) = pointTerm a b +
      linearCombination ℤ (fun l => shuffle l b) (boundaryOfList ℤ a) +
      (-1 : ℤ) ^ (a.length + 1) •
        linearCombination ℤ (fun l => shuffle a l) (boundaryOfList ℤ b) := by
  suffices h : ∀ n, ∀ (a : List A) (b : List B), a.length + b.length = n →
      listBoundary ℤ (shuffle a b) = pointTerm a b +
        linearCombination ℤ (fun l => shuffle l b) (boundaryOfList ℤ a) +
        (-1 : ℤ) ^ (a.length + 1) •
          linearCombination ℤ (fun l => shuffle a l) (boundaryOfList ℤ b) from h _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    match a, b with
    | [], b => simp [boundaryOfList, pointTerm, Finsupp.linearCombination_apply]
    | x :: a', [] =>
      cases a' <;> simp [boundaryOfList, pointTerm, Finsupp.linearCombination_apply]
    | x :: a', y :: b' =>
      simp only [List.length_cons] at hab
      have h₁ := ih (a'.length + (y :: b').length) (by simp; omega) a' (y :: b') rfl
      have h₂ := ih ((x :: a').length + b'.length) (by simp; omega) (x :: a') b' rfl
      set m := a'.length with hm
      -- the shuffles with the first vertices put back in front of a face
      set P := linearCombination ℤ (fun l => shuffle l (y :: b'))
        (consChain ℤ x (boundaryOfList ℤ a')) with hP
      set Q := linearCombination ℤ (fun l => shuffle (x :: a') l)
        (consChain ℤ y (boundaryOfList ℤ b')) with hQ
      have hsign : (-1 : ℤ) ^ (m + 1 + 1) = (-1) ^ m := by
        rw [pow_succ, pow_succ]; ring
      have hsq : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by
        rw [← pow_add]; exact Even.neg_one_pow ⟨m, rfl⟩
      have hdA : boundaryOfList ℤ (x :: a') = single a' 1 - consChain ℤ x (boundaryOfList ℤ a') :=
        rfl
      have hdB : boundaryOfList ℤ (y :: b') = single b' 1 - consChain ℤ y (boundaryOfList ℤ b') :=
        rfl
      rw [hdB, map_sub, linearCombination_single, one_smul] at h₁
      rw [hdA, map_sub, linearCombination_single, one_smul] at h₂
      have hP' := linearCombination_shuffle_cons_left x a' y b'
      have hQ' := linearCombination_shuffle_cons_right x a' y b'
      rw [← hP, ← hm] at hP'
      rw [← hQ, ← hm] at hQ'
      have h0 : listBoundary ℤ (pointTerm (x :: a') (y :: b')) = 0 := by
        cases a' <;> cases b' <;> simp [pointTerm, listBoundary_single, boundaryOfList]
      rw [shuffle, listBoundary_consChain]
      simp only [map_add, map_zsmul, h0, h₁, h₂]
      rw [hdA, hdB]
      simp only [map_sub, linearCombination_single, one_smul, ← hP, ← hQ]
      rw [hP', hQ']
      simp only [List.length_cons, ← hm, hsign, map_add, map_zsmul, map_zero, map_neg, pow_succ,
        mul_neg, mul_one, neg_smul]
      -- the identity no longer depends on what the terms are
      generalize pointTerm (x :: a') (y :: b') = t₀
      generalize shuffle a' (y :: b') = t₁
      generalize shuffle (x :: a') b' = t₂
      generalize pointTerm a' (y :: b') = t₃
      generalize pointTerm (x :: a') b' = t₄
      generalize shuffle a' b' = t₅
      generalize linearCombination ℤ (fun l => shuffle l (y :: b')) (boundaryOfList ℤ a') = t₆
      generalize linearCombination ℤ (fun l => shuffle (x :: a') l) (boundaryOfList ℤ b') = t₇
      generalize linearCombination ℤ (fun l => shuffle a' l)
        (consChain ℤ y (boundaryOfList ℤ b')) = t₈
      generalize linearCombination ℤ (fun l => shuffle l b')
        (consChain ℤ x (boundaryOfList ℤ a')) = t₉
      generalize consChain ℤ (x, y) = c
      generalize (-1 : ℤ) ^ m = e at hsq ⊢
      simp only [smul_add, smul_sub, smul_smul, hsq, one_smul]
      abel

end StableMappingClass.Moduli.VertexList
