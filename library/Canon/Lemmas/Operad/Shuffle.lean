/-
The shuffle product of integral chains on chaotic simplicial sets.
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Chains on lists and their shuffle product

For a type `α` the simplices of the chaotic simplicial set on `α` are the non-empty lists in `α`,
a list of length `p + 1` being a `p`-simplex. The chains are the finitely supported functions on
lists, the empty list spanning the augmentation. This file gives the augmented boundary, the
shuffle product of a chain on `α` and a chain on `β`, a chain on `α × β`, and proves the Leibniz
rule, associativity, graded commutativity and naturality.

## Main definitions

* `ShuffleChains.boundary`: the augmented boundary, deleting the entries with alternating signs.
* `ShuffleChains.reducedBoundary`: the boundary without its augmentation part.
* `ShuffleChains.shuffle`: the shuffle product.
-/

namespace ShuffleChains

open Finsupp

variable {α β γ α' β' : Type*}

/-- Integral chains: finite formal sums of lists. -/
abbrev Chain (α : Type*) : Type _ := List α →₀ ℤ

/-- Prepend a vertex to every simplex. -/
noncomputable def consL (a : α) : Chain α →ₗ[ℤ] Chain α := lmapDomain ℤ ℤ (List.cons a)

/-- The map of chains induced by a map of vertices. -/
noncomputable def mapL (f : α → β) : Chain α →ₗ[ℤ] Chain β := lmapDomain ℤ ℤ (List.map f)

/-- The sign `(-1)` to the number of vertices, on each simplex. -/
noncomputable def sgn : Chain α →ₗ[ℤ] Chain α :=
  linearCombination ℤ fun l => single l ((-1 : ℤ) ^ l.length)

/-- The coefficient of the empty list. -/
noncomputable def eps : Chain α →ₗ[ℤ] ℤ := lapply []

/-- The alternating sum of the lists with one entry deleted. -/
noncomputable def boundaryList : List α → Chain α
  | [] => 0
  | a :: as => single as 1 - consL a (boundaryList as)

/-- The augmented boundary. -/
noncomputable def boundary : Chain α →ₗ[ℤ] Chain α := linearCombination ℤ boundaryList

/-- The boundary with its augmentation part removed. -/
noncomputable def reducedBoundary : Chain α →ₗ[ℤ] Chain α :=
  boundary - (eps ∘ₗ boundary).smulRight (single [] 1)

open scoped Classical in
/-- The shuffle product of two simplices, by recursion on the first step of a lattice path. -/
noncomputable def shuffleList : List α → List β → Chain (α × β)
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs =>
    consL (a, b) (shuffleList as (b :: bs) + (-1 : ℤ) ^ as.length • shuffleList (a :: as) bs +
      if as = [] ∧ bs = [] then single [] 1 else 0)

/-- The shuffle product of chains. -/
noncomputable def shuffle : Chain α →ₗ[ℤ] Chain β →ₗ[ℤ] Chain (α × β) :=
  linearCombination ℤ fun l => linearCombination ℤ (shuffleList l)

@[simp] theorem consL_single (a : α) (l : List α) (z : ℤ) :
    consL a (single l z) = single (a :: l) z := by simp [consL]

@[simp] theorem mapL_single (f : α → β) (l : List α) (z : ℤ) :
    mapL f (single l z) = single (l.map f) z := by simp [mapL]

@[simp] theorem sgn_single (l : List α) (z : ℤ) :
    sgn (single l z) = single l ((-1 : ℤ) ^ l.length * z) := by
  simp [sgn, mul_comm]

theorem sgn_single_one (l : List α) :
    sgn (single l 1) = ((-1 : ℤ) ^ l.length) • single l 1 := by simp

@[simp] theorem eps_single_nil (z : ℤ) : eps (single ([] : List α) z) = z := by simp [eps]

@[simp] theorem eps_single_cons (a : α) (l : List α) (z : ℤ) : eps (single (a :: l) z) = 0 := by
  simp [eps]

@[simp] theorem boundary_single (l : List α) (z : ℤ) :
    boundary (single l z) = z • boundaryList l := by simp [boundary]

@[simp] theorem shuffle_single (l : List α) (m : List β) (y z : ℤ) :
    shuffle (single l y) (single m z) = (y * z) • shuffleList l m := by
  simp [shuffle, smul_smul]

/-- Linear maps on chains agree when they agree on simplices. -/
theorem lext {M : Type*} [AddCommGroup M] [Module ℤ M] {f g : Chain α →ₗ[ℤ] M}
    (h : ∀ l, f (single l 1) = g (single l 1)) (u : Chain α) : f u = g u :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simpa using h l)) u

/-- Bilinear maps on chains agree when they agree on simplices. -/
theorem lext₂ {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : Chain α →ₗ[ℤ] Chain β →ₗ[ℤ] M}
    (h : ∀ l m, f (single l 1) (single m 1) = g (single l 1) (single m 1)) (u : Chain α)
    (v : Chain β) : f u v = g u v :=
  LinearMap.congr_fun (lext (M := Chain β →ₗ[ℤ] M) (fun l => LinearMap.ext (lext (h l))) u) v

@[simp] theorem eps_consL (a : α) (u : Chain α) : eps (consL a u) = 0 :=
  lext (f := eps ∘ₗ consL a) (g := 0) (fun l => by simp) u

@[simp] theorem eps_sgn (u : Chain α) : eps (sgn u) = eps u :=
  lext (f := eps ∘ₗ sgn) (g := eps) (fun l => by cases l <;> simp) u

@[simp] theorem eps_mapL (f : α → β) (u : Chain α) : eps (mapL f u) = eps u :=
  lext (f := eps ∘ₗ mapL f) (g := eps) (fun l => by cases l <;> simp) u

@[simp] theorem sgn_sgn (u : Chain α) : sgn (sgn u) = u :=
  lext (f := sgn ∘ₗ sgn) (g := LinearMap.id) (fun l => by simp [← pow_add, ← two_mul]) u

@[simp] theorem sgn_consL (a : α) (u : Chain α) : sgn (consL a u) = -consL a (sgn u) :=
  lext (f := sgn ∘ₗ consL a) (g := -(consL a ∘ₗ sgn)) (fun l => by simp [pow_succ]) u

@[simp] theorem boundary_consL (a : α) (u : Chain α) :
    boundary (consL a u) = u - consL a (boundary u) :=
  lext (f := boundary ∘ₗ consL a) (g := LinearMap.id - consL a ∘ₗ boundary)
    (fun l => by simp [boundaryList]) u

theorem mapL_mapL (f : α → β) (g : β → γ) (u : Chain α) :
    mapL g (mapL f u) = mapL (g ∘ f) u :=
  lext (f := mapL g ∘ₗ mapL f) (g := mapL (g ∘ f)) (fun l => by simp) u

@[simp] theorem mapL_id (u : Chain α) : mapL (fun a => a) u = u :=
  lext (f := mapL fun a => a) (g := LinearMap.id) (fun l => by simp) u

@[simp] theorem mapL_consL (f : α → β) (a : α) (u : Chain α) :
    mapL f (consL a u) = consL (f a) (mapL f u) :=
  lext (f := mapL f ∘ₗ consL a) (g := consL (f a) ∘ₗ mapL f) (fun l => by simp) u

theorem boundary_sgn (u : Chain α) : boundary (sgn u) = -sgn (boundary u) := by
  refine lext (f := boundary ∘ₗ sgn) (g := -(sgn ∘ₗ boundary)) (fun l => ?_) u
  induction l with
  | nil => simp [boundaryList]
  | cons a l ih =>
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at ih ⊢
    rw [← consL_single, sgn_consL, map_neg, boundary_consL, ih, boundary_consL, map_sub,
      sgn_consL, map_neg]

theorem boundary_boundary (u : Chain α) : boundary (boundary u) = 0 := by
  refine lext (f := boundary ∘ₗ boundary) (g := 0) (fun l => ?_) u
  induction l with
  | nil => simp [boundaryList]
  | cons a l ih =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ih ⊢
    rw [← consL_single, boundary_consL, map_sub, boundary_consL, ih, map_zero]
    module

theorem boundary_mapL (f : α → β) (u : Chain α) : boundary (mapL f u) = mapL f (boundary u) := by
  refine lext (f := boundary ∘ₗ mapL f) (g := mapL f ∘ₗ boundary) (fun l => ?_) u
  induction l with
  | nil => simp [boundaryList]
  | cons a l ih =>
    simp only [LinearMap.comp_apply] at ih ⊢
    rw [← consL_single, mapL_consL, boundary_consL, ih, boundary_consL, map_sub, mapL_consL]

@[simp] theorem shuffle_nil_left (v : Chain β) : shuffle (single ([] : List α) 1) v = 0 :=
  lext (f := shuffle (single ([] : List α) 1)) (g := 0) (fun m => by simp [shuffleList]) v

@[simp] theorem shuffle_nil_right (u : Chain α) : shuffle u (single ([] : List β) 1) = 0 :=
  lext (f := shuffle.flip (single ([] : List β) 1)) (g := 0)
    (fun l => by cases l <;> simp [shuffleList]) u

/-- The recursion of the shuffle product, for chains. -/
theorem shuffle_consL_consL (a : α) (b : β) (u : Chain α) (v : Chain β) :
    shuffle (consL a u) (consL b v) =
      consL (a, b) (shuffle u (consL b v) + shuffle (consL a (sgn u)) v +
        (eps u * eps v) • single [] 1) := by
  refine lext₂ (f := (shuffle ∘ₗ consL a).compl₂ (consL b))
    (g := (shuffle.compl₂ (consL b) + shuffle ∘ₗ (consL a ∘ₗ sgn) +
      eps.smulRight (eps.smulRight (single ([] : List (α × β)) 1))).compr₂ (consL (a, b)))
    (fun l m => ?_) u v |>.trans (by simp)
  cases l <;> cases m <;> simp [shuffleList]

theorem eps_shuffle (u : Chain α) (v : Chain β) : eps (shuffle u v) = 0 :=
  lext₂ (f := shuffle.compr₂ eps) (g := 0)
    (fun l m => by cases l <;> cases m <;> simp [shuffleList]) u v

theorem sgn_shuffle (u : Chain α) (v : Chain β) :
    sgn (shuffle u v) = -shuffle (sgn u) (sgn v) := by
  refine lext₂ (f := shuffle.compr₂ sgn) (g := -((shuffle ∘ₗ sgn).compl₂ sgn)) (fun l m => ?_) u v
  simp only [LinearMap.compr₂_apply, LinearMap.neg_apply, LinearMap.compl₂_apply,
    LinearMap.comp_apply]
  induction l generalizing m with
  | nil => simp [shuffleList]
  | cons a l ihl =>
    induction m with
    | nil => simp
    | cons b m ihm =>
      rw [← consL_single a l] at ihm ⊢
      rw [← consL_single b m]
      have h₂ : sgn (shuffle (consL a (sgn (single l 1))) (single m 1)) =
          -shuffle (sgn (consL a (sgn (single l 1)))) (sgn (single m 1)) := by
        rw [sgn_single_one]
        simp only [map_smul, LinearMap.smul_apply, smul_neg, ihm]
      have h₁ : sgn (shuffle (single l 1) (consL b (single m 1))) =
          -shuffle (sgn (single l 1)) (sgn (consL b (single m 1))) := by
        rw [consL_single]; exact ihl (b :: m)
      rw [shuffle_consL_consL, sgn_consL]
      simp only [map_add, h₁, h₂]
      simp only [sgn_consL, sgn_sgn, map_neg, LinearMap.neg_apply, neg_neg, shuffle_consL_consL,
        eps_sgn, map_zsmul, sgn_single [], pow_zero, mul_one, List.length_nil, map_add]

/-- The Leibniz rule, with the augmentation term. -/
theorem boundary_shuffle (u : Chain α) (v : Chain β) :
    boundary (shuffle u v) = shuffle (boundary u) v - shuffle (sgn u) (boundary v) +
      (eps (boundary u) * eps (boundary v)) • single [] 1 := by
  refine lext₂ (f := shuffle.compr₂ boundary)
    (g := shuffle ∘ₗ boundary - (shuffle ∘ₗ sgn).compl₂ boundary +
      (eps ∘ₗ boundary).smulRight ((eps ∘ₗ boundary).smulRight (single ([] : List (α × β)) 1)))
    (fun l m => ?_) u v |>.trans (by simp)
  simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_smul]
  induction l generalizing m with
  | nil => simp [shuffleList, boundaryList]
  | cons a l ihl =>
    induction m with
    | nil => simp [boundaryList]
    | cons b m ihm =>
      rw [← consL_single a l] at ihm ⊢
      rw [← consL_single b m]
      have h₂ : boundary (shuffle (consL a (sgn (single l 1))) (single m 1)) =
          shuffle (boundary (consL a (sgn (single l 1)))) (single m 1) -
            shuffle (sgn (consL a (sgn (single l 1)))) (boundary (single m 1)) +
          (eps (boundary (consL a (sgn (single l 1)))) * eps (boundary (single m 1))) •
            single [] 1 := by
        rw [sgn_single_one]
        simp only [map_smul, LinearMap.smul_apply, ihm, smul_eq_mul]
        module
      have h₁ : boundary (shuffle (single l 1) (consL b (single m 1))) =
          shuffle (boundary (single l 1)) (consL b (single m 1)) -
            shuffle (sgn (single l 1)) (boundary (consL b (single m 1))) +
          (eps (boundary (single l 1)) * eps (boundary (consL b (single m 1)))) •
            single [] 1 := by
        rw [consL_single]; exact ihl (b :: m)
      rw [shuffle_consL_consL, boundary_consL]
      simp only [map_add, h₁, h₂]
      simp only [boundary_consL, sgn_consL, sgn_sgn, boundary_sgn, map_add, map_sub, map_neg,
        map_zsmul, LinearMap.sub_apply, LinearMap.neg_apply, eps_consL,
        eps_sgn, shuffle_consL_consL, sub_zero, neg_zero, boundary_single [],
        boundaryList, smul_zero, map_zero]
      module

/-- Associativity of the shuffle product. -/
theorem shuffle_assoc (u : Chain α) (v : Chain β) (w : Chain γ) :
    mapL (Equiv.prodAssoc α β γ) (shuffle (shuffle u v) w) = shuffle u (shuffle v w) := by
  refine lext (f := mapL (Equiv.prodAssoc α β γ) ∘ₗ shuffle (shuffle u v))
    (g := shuffle u ∘ₗ shuffle v) (fun n => ?_) w
  refine lext₂
    (f := shuffle.compr₂ (mapL (Equiv.prodAssoc α β γ) ∘ₗ shuffle.flip (single n 1)))
    (g := shuffle.compl₂ (shuffle.flip (single n 1))) (fun l m => ?_) u v
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.flip_apply]
  induction l generalizing m n with
  | nil => simp only [shuffle_nil_left, map_zero, LinearMap.zero_apply]
  | cons a l ihl =>
    induction m generalizing n with
    | nil => simp only [shuffle_nil_left, shuffle_nil_right, map_zero, LinearMap.zero_apply]
    | cons b m ihm =>
      induction n with
      | nil => simp
      | cons c n ihn =>
        rw [← consL_single a l] at ihm ihn ⊢
        rw [← consL_single b m] at ihn ⊢
        rw [← consL_single c n]
        have h₂ : mapL (Equiv.prodAssoc α β γ)
            (shuffle (shuffle (consL a (sgn (single l 1))) (single m 1)) (consL c (single n 1))) =
            shuffle (consL a (sgn (single l 1))) (shuffle (single m 1) (consL c (single n 1))) := by
          rw [sgn_single_one, consL_single c n]
          simp only [map_smul, LinearMap.smul_apply, ihm (c :: n)]
        have h₃ : mapL (Equiv.prodAssoc α β γ) (shuffle (shuffle (consL a (sgn (single l 1)))
            (consL b (sgn (single m 1)))) (single n 1)) =
            shuffle (consL a (sgn (single l 1)))
              (shuffle (consL b (sgn (single m 1))) (single n 1)) := by
          rw [sgn_single_one, sgn_single_one]
          simp only [map_smul, LinearMap.smul_apply, ihn]
        have h₁ : mapL (Equiv.prodAssoc α β γ)
            (shuffle (shuffle (single l 1) (consL b (single m 1))) (consL c (single n 1))) =
            shuffle (single l 1) (shuffle (consL b (single m 1)) (consL c (single n 1))) := by
          rw [consL_single b m, consL_single c n]; exact ihl (c :: n) (b :: m)
        have hs : consL (a, b) (sgn (shuffle (single l 1) (consL b (single m 1)) +
              shuffle (consL a (sgn (single l 1))) (single m 1) +
              (eps (single l 1) * eps (single m 1)) • single [] 1)) =
            shuffle (consL a (sgn (single l 1))) (consL b (sgn (single m 1))) := by
          simp only [map_add, sgn_shuffle, sgn_consL, sgn_sgn, map_neg, map_zsmul, neg_neg,
            shuffle_consL_consL, eps_sgn, sgn_single [], List.length_nil, pow_zero, mul_one,
            LinearMap.neg_apply]
        rw [shuffle_consL_consL a b, shuffle_consL_consL (a, b) c, hs, shuffle_consL_consL b c,
          shuffle_consL_consL a (b, c), ← shuffle_consL_consL b c]
        simp only [mapL_consL, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
          shuffle_nil_left, shuffle_nil_right, eps_shuffle, h₁, h₂, h₃, smul_zero,
          mapL_single _ [], List.map_nil, eps_single_nil, smul_eq_mul, mul_one,
          Equiv.prodAssoc_apply, zero_add, add_zero, mul_assoc]
        module

open scoped Classical in
theorem shuffleList_swap (l : List α) (m : List β) :
    shuffleList m l = (-1 : ℤ) ^ ((l.length + 1) * (m.length + 1)) •
      mapL Prod.swap (shuffleList l m) := by
  induction l generalizing m with
  | nil => cases m <;> simp [shuffleList]
  | cons a l ihl =>
    induction m with
    | nil => simp [shuffleList]
    | cons b m ihm =>
      rw [shuffleList, shuffleList, ihm, ihl (b :: m)]
      simp only [mapL_consL, map_add, map_zsmul, smul_add, List.length_cons, Prod.swap_prod_mk]
      rw [apply_ite (mapL Prod.swap)]
      simp only [mapL_single, map_zero, List.map_nil, smul_smul, and_comm (a := m = [])]
      rcases eq_or_ne l [] with rfl | hl <;> rcases eq_or_ne m [] with rfl | hm <;>
        simp_all [pow_succ, pow_mul, mul_add, add_mul, pow_add, ← mul_pow] <;> match_scalars <;>
        simp <;>
        rcases neg_one_pow_eq_or ℤ l.length with h | h <;>
        rcases neg_one_pow_eq_or ℤ m.length with h' | h' <;> simp [h, h']

theorem shuffle_single_left (e : α) (v : Chain β) :
    shuffle (single [e] 1) v = mapL (Prod.mk e) v - eps v • single [] 1 := by
  refine lext (f := shuffle (single [e] 1))
    (g := mapL (Prod.mk e) - eps.smulRight (single [] 1)) (fun m => ?_) v
  simp only [shuffle_single, one_mul, one_smul, LinearMap.sub_apply, LinearMap.smulRight_apply,
    mapL_single]
  induction m with
  | nil => simp [shuffleList]
  | cons b m ih => cases m <;> simp_all [shuffleList]

theorem shuffle_single_right (e : β) (u : Chain α) :
    shuffle u (single [e] 1) = mapL (·, e) u - eps u • single [] 1 := by
  refine lext (f := shuffle.flip (single [e] 1))
    (g := mapL (·, e) - eps.smulRight (single [] 1)) (fun l => ?_) u
  simp only [LinearMap.flip_apply, shuffle_single, one_mul, one_smul, LinearMap.sub_apply,
    LinearMap.smulRight_apply, mapL_single]
  induction l with
  | nil => simp [shuffleList]
  | cons a l ih => cases l <;> simp_all [shuffleList]

theorem shuffle_mapL (f : α → α') (g : β → β') (u : Chain α) (v : Chain β) :
    shuffle (mapL f u) (mapL g v) = mapL (Prod.map f g) (shuffle u v) := by
  refine lext₂ (f := (shuffle ∘ₗ mapL f).compl₂ (mapL g))
    (g := shuffle.compr₂ (mapL (Prod.map f g))) (fun l m => ?_) u v
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, mapL_single,
    shuffle_single, one_mul, one_smul]
  induction l generalizing m with
  | nil => simp [shuffleList]
  | cons a l ihl =>
    induction m with
    | nil => simp [shuffleList]
    | cons b m ihm =>
      simp only [List.map_cons] at ihm ihl ⊢
      rw [shuffleList, shuffleList, mapL_consL, map_add, map_add, map_zsmul]
      simp [← ihl (b :: m), ihm, apply_ite (mapL (Prod.map f g))]

/-- The boundary lowers the number of vertices by one. -/
theorem boundaryList_mem (l : List α) :
    boundaryList l ∈ supported ℤ ℤ {k | k.length + 1 = l.length} := by
  induction l with
  | nil => simp [boundaryList]
  | cons a l ih =>
    refine sub_mem (single_mem_supported ℤ _ (by simp)) ?_
    rw [consL, lmapDomain_apply, mem_supported]
    intro k hk
    classical
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 (mapDomain_support hk)
    simpa using ih hk'

/-- The shuffle product of a `p`-simplex and a `q`-simplex consists of `(p + q)`-simplices. -/
theorem shuffleList_mem (l : List α) (m : List β) :
    shuffleList l m ∈ supported ℤ ℤ {k | k ≠ [] ∧ k.length + 1 = l.length + m.length} := by
  induction l generalizing m with
  | nil => simp [shuffleList]
  | cons a l ihl =>
    induction m with
    | nil => simp [shuffleList]
    | cons b m ihm =>
      classical
      rw [shuffleList, consL, lmapDomain_apply, mem_supported]
      intro k hk
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 (mapDomain_support hk)
      have h : k' ∈ ({k | k.length + 2 = (a :: l).length + (b :: m).length} : Set (List (α × β))) :=
        (mem_supported ℤ _).1 (add_mem (add_mem (supported_mono (fun x hx => by
            simp only [Set.mem_ofPred_eq, List.length_cons] at hx ⊢; omega) (ihl (b :: m)))
          (Submodule.smul_mem _ _ (supported_mono (fun x hx => by
            simp only [Set.mem_ofPred_eq, List.length_cons] at hx ⊢; omega) ihm)))
          (by split_ifs with h
              · exact single_mem_supported ℤ _ (by simp [h.1, h.2])
              · exact zero_mem _)) hk'
      simp only [Set.mem_ofPred_eq, List.length_cons, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and] at h ⊢
      omega

/-- A linear map sends chains supported on `S` into `P` when it does so with the simplices
in `S`. -/
theorem apply_mem_of_supported {M : Type*} [AddCommGroup M] [Module ℤ M] (f : Chain α →ₗ[ℤ] M)
    {S : Set (List α)} {P : Submodule ℤ M} (h : ∀ l ∈ S, f (single l 1) ∈ P) {u : Chain α}
    (hu : u ∈ supported ℤ ℤ S) : f u ∈ P := by
  rw [supported_eq_span_single] at hu
  exact (Submodule.map_span_le f _ P).2 (Set.forall_mem_image.2 h) (Submodule.mem_map_of_mem hu)

/-- A bilinear map sends chains supported on `S` and `T` into `P` when it does so with the
simplices in `S` and `T`. -/
theorem apply₂_mem_of_supported {M : Type*} [AddCommGroup M]
    (f : Chain α →ₗ[ℤ] Chain β →ₗ[ℤ] M) {S : Set (List α)} {T : Set (List β)}
    {P : Submodule ℤ M} (h : ∀ l ∈ S, ∀ m ∈ T, f (single l 1) (single m 1) ∈ P) {u : Chain α}
    {v : Chain β} (hu : u ∈ supported ℤ ℤ S) (hv : v ∈ supported ℤ ℤ T) : f u v ∈ P :=
  apply_mem_of_supported
    ({ toFun := fun u => f u v, map_add' := by simp, map_smul' := by simp } : Chain α →ₗ[ℤ] M)
    (fun l hl => apply_mem_of_supported (f (single l 1)) (h l hl) hv) hu

end ShuffleChains
