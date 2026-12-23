/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Merge
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Forms carried along a map of their generators

A map `e` of the indices of the odd generators, not assumed injective or increasing, and a map of
points carry forms to forms: a monomial goes to the product of the images of its generators in
their order.  This is the homomorphism of graded algebras that generalises the pullback along an
increasing embedding and the merging of two copies of the unipotent radical.

## Main definitions

* `MatrixFactorization.Forms.reindex e π`: the map of forms.

## Main results

* `MatrixFactorization.Forms.reindex_mul`: it is multiplicative.
* `MatrixFactorization.Forms.reindex_reindex`: it is functorial.
* `MatrixFactorization.Forms.reindex_apply`: its values, with coefficients supported on images.
-/

noncomputable section

namespace MatrixFactorization.Forms

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] {Z Z' Z'' : Type*}
  {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']

/-- The product of the images of the generators of a monomial, in their order, with a form. -/
def monomialImage (e : I → J) (A : Finset I) (x : Finset J → Z → V) : Finset J → Z → V :=
  (A.sort (· ≤ ·)).foldr (fun a y => ext (e a) y) x

variable (e : I → J)

@[simp]
theorem monomialImage_empty (x : Finset J → Z → V) : monomialImage e ∅ x = x := by
  simp [monomialImage]

theorem monomialImage_insert {a : I} {A : Finset I} (h : ∀ b ∈ A, a < b)
    (x : Finset J → Z → V) :
    monomialImage e (insert a A) x = ext (e a) (monomialImage e A x) := by
  rw [monomialImage, Finset.sort_insert (r := (· ≤ ·)) (fun b hb => (h b hb).le)
    fun ha => lt_irrefl a (h a ha)]
  rfl

theorem monomialImage_add (A : Finset I) (x y : Finset J → Z → V) :
    monomialImage e A (x + y) = monomialImage e A x + monomialImage e A y := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert a A h ih => rw [monomialImage_insert e h, monomialImage_insert e h,
      monomialImage_insert e h, ih, ext_add]

theorem monomialImage_smul (A : Finset I) (c : ℂ) (x : Finset J → Z → V) :
    monomialImage e A (c • x) = c • monomialImage e A x := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert a A h ih => rw [monomialImage_insert e h, monomialImage_insert e h, ih, ext_smul]

theorem ext_zero (a : J) : ext a (0 : Finset J → Z → V) = 0 :=
  mul_zero _ _ _

omit [Module ℂ V] in
theorem single_add (A : Finset J) (f g : Z → V) :
    single A (f + g) = single A f + single A g := by
  funext T
  by_cases h : T = A
  · subst h; simp [single_apply_self]
  · simp [single_apply_ne h]

theorem single_smul (A : Finset J) (c : ℂ) (f : Z → V) :
    single A (c • f) = c • single A f := by
  funext T
  by_cases h : T = A
  · subst h; simp [single_apply_self]
  · simp [single_apply_ne h]

/-- A generator times itself vanishes. -/
theorem ext_ext_self [Fintype J] (a : J) (x : Finset J → Z → V) : ext a (ext a x) = 0 := by
  have h := ext_ext a a x
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- A generator times the image of a monomial. -/
theorem ext_monomialImage [Fintype J] (b : I) (A : Finset I) (x : Finset J → Z → V) :
    ext (e b) (monomialImage e A x) =
      if b ∈ A then 0 else shuffle {b} A • monomialImage e (insert b A) x := by
  induction A using Finset.induction_on_min generalizing b with
  | empty =>
    rw [if_neg (Finset.notMem_empty b), show shuffle {b} (∅ : Finset I) = 1 by simp [shuffle],
      one_smul, monomialImage_insert e (by simp)]
  | insert a A h ih =>
    rw [monomialImage_insert e h]
    have haA : a ∉ A := fun ha => lt_irrefl a (h a ha)
    rcases lt_trichotomy b a with hba | rfl | hba
    · have hlt : ∀ c ∈ insert a A, b < c := by
        intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hba
        · exact hba.trans (h c hc)
      rw [if_neg fun hb => lt_irrefl b (hlt b hb), monomialImage_insert e hlt,
        monomialImage_insert e h, shuffle_of_forall_lt (fun u hu => by
          rw [Finset.mem_singleton.1 hu]; exact hlt), one_smul]
    · rw [if_pos (Finset.mem_insert_self b A), ext_ext_self]
    · rw [ext_ext, ih b]
      by_cases hb : b ∈ A
      · rw [if_pos hb, if_pos (Finset.mem_insert_of_mem hb), ext_zero, neg_zero]
      · have hne : b ≠ a := hba.ne'
        have hlt : ∀ c ∈ insert b A, a < c := by
          intro c hc
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact hba
          · exact h c hc
        rw [if_neg hb, if_neg (by simp [hne, hb]), ext_smul, Finset.insert_comm b a A,
          monomialImage_insert e hlt, ← neg_smul]
        congr 1
        rw [Finset.insert_eq a A, shuffle_union_right _ (Finset.disjoint_singleton_left.2 haA),
          show shuffle {b} ({a} : Finset I) = -1 by
            simp [shuffle, Finset.filter_singleton, hba],
          neg_one_mul]

theorem single_insert {a : I} {A : Finset I} (ha : a ∉ A) (f : Z → V) :
    single (insert a A) f = ext a (single A (shuffle {a} A • f)) := by
  rw [ext_single, if_neg ha, smul_smul, shuffle_mul_self, one_smul, ← Finset.insert_eq]

/-- The support of the image of a monomial. -/
theorem monomialImage_single_apply_eq (A : Finset I) (T : Finset J)
    (h : T ≠ A.image e ∨ T.card ≠ A.card) (f : Z → V) :
    monomialImage e A (single ∅ f) T = 0 := by
  induction A using Finset.induction_on_min generalizing T with
  | empty =>
    rw [monomialImage_empty, single_apply_ne]
    rintro rfl
    simp at h
  | insert a A ha ih =>
    funext z
    rw [monomialImage_insert e ha, ext_apply]
    split_ifs with hT
    · rw [ih (T.erase (e a)), Pi.zero_apply, smul_zero]
      by_contra hc
      push Not at hc
      have hTe : T = (insert a A).image e := by
        rw [Finset.image_insert, ← hc.1, Finset.insert_erase hT]
      refine h.elim (fun h => h hTe) fun h => h ?_
      rw [← Finset.card_erase_add_one hT, hc.2,
        Finset.card_insert_of_notMem fun h => lt_irrefl a (ha a h)]
    · rfl

/-- The coefficient of `ξ^T` in the image of the monomial `ξ^A`. -/
def reindexCoeff (A : Finset I) (T : Finset J) : ℂ :=
  monomialImage e A (single ∅ fun _ : Unit => (1 : ℂ)) T ()

theorem reindexCoeff_eq_zero {A : Finset I} {T : Finset J}
    (h : T ≠ A.image e ∨ T.card ≠ A.card) : reindexCoeff e A T = 0 :=
  congrFun (monomialImage_single_apply_eq e A T h fun _ : Unit => (1 : ℂ)) ()

theorem eq_image_of_reindexCoeff_ne_zero {A : Finset I} {T : Finset J}
    (h : reindexCoeff e A T ≠ 0) : T = A.image e ∧ T.card = A.card := by
  by_contra hc
  exact h (reindexCoeff_eq_zero e (not_and_or.1 hc))

/-- The values of the image of a monomial. -/
theorem monomialImage_single_apply (A : Finset I) (f : Z → V) (T : Finset J) (z : Z) :
    monomialImage e A (single ∅ f) T z = reindexCoeff e A T • f z := by
  induction A using Finset.induction_on_min generalizing T with
  | empty =>
    by_cases hT : T = ∅
    · subst hT; simp [reindexCoeff, single_apply_self]
    · simp [reindexCoeff, single_apply_ne hT]
  | insert a A ha ih =>
    rw [reindexCoeff, monomialImage_insert e ha, monomialImage_insert e ha, ext_apply, ext_apply]
    split_ifs with hT
    · rw [ih, reindexCoeff, smul_smul]
      rfl
    · rw [zero_smul]

variable [Fintype I] (π : Z' → Z)

/-- Forms carried along a map of generators and a map of points. -/
def reindex : (Finset I → Z → V) →ₗ[ℂ] Finset J → Z' → V where
  toFun m := ∑ A, monomialImage e A (single ∅ fun z => m A (π z))
  map_add' m m' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← monomialImage_add, ← single_add]
    rfl
  map_smul' c m := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← monomialImage_smul, RingHom.id_apply, ← single_smul]
    rfl

/-- The values of a form carried along a map of generators. -/
theorem reindex_apply (m : Finset I → Z → V) (T : Finset J) (z : Z') :
    reindex e π m T z = ∑ A, reindexCoeff e A T • m A (π z) := by
  simp only [reindex, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    monomialImage_single_apply]

theorem reindex_single (A : Finset I) (f : Z → V) :
    reindex e π (single A f) = monomialImage e A (single ∅ fun z => f (π z)) := by
  funext T z
  rw [reindex_apply, Finset.sum_eq_single A (fun B _ h => by simp [single_apply_ne h])
    (fun h => absurd (Finset.mem_univ A) h), single_apply_self, monomialImage_single_apply]

theorem reindex_single_empty (f : Z → V) :
    reindex e π (single ∅ f) = single ∅ fun z => f (π z) := by
  rw [reindex_single, monomialImage_empty]

variable [Fintype J]

theorem reindex_ext (b : I) (m : Finset I → Z → V) :
    reindex e π (ext b m) = ext (e b) (reindex e π m) := by
  refine eq_of_single (fun m => reindex e π (ext b m)) (fun m => ext (e b) (reindex e π m))
    (fun _ _ => by rw [ext_add, map_add]) (fun _ _ => by rw [map_add, ext_add]) (fun A f => ?_) m
  rw [ext_single, reindex_single, ext_monomialImage]
  split_ifs with h
  · exact map_zero _
  · rw [reindex_single, ← Finset.insert_eq,
      show (fun z => (shuffle {b} A • f) (π z)) = shuffle {b} A • fun z => f (π z) from rfl,
      single_smul, monomialImage_smul]

omit [LinearOrder I] [Fintype I] [Fintype J] in
/-- A scalar of degree zero passes a generator with its sign. -/
theorem single_empty_mul_ext [LinearOrder I] [Fintype I] (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'')
    (σ : V →ₗ[ℂ] V) (a : I) (f : Z → V) (y : Finset I → Z → V') :
    mul B σ (single ∅ f) (ext a y) = ext a (mul B σ (single ∅ fun z => σ (f z)) y) := by
  rw [single_empty_mul, single_empty_mul]
  funext T z
  simp only [ext_apply]
  split_ifs with h
  · rw [map_smul, ← Finset.card_erase_add_one h, pow_succ, Module.End.mul_apply]
  · rw [map_zero]

/-- Carrying forms along a map of generators is multiplicative. -/
theorem reindex_mul (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V)
    (x : Finset I → Z → V) (y : Finset I → Z → V') :
    reindex e π (mul B σ x y) = mul B σ (reindex e π x) (reindex e π y) := by
  refine eq_of_single (fun x => reindex e π (mul B σ x y))
    (fun x => mul B σ (reindex e π x) (reindex e π y))
    (fun _ _ => by rw [add_mul, map_add]) (fun _ _ => by rw [map_add, add_mul]) (fun A f => ?_) x
  induction A using Finset.induction generalizing f with
  | empty =>
    refine eq_of_single (fun y => reindex e π (mul B σ (single ∅ f) y))
      (fun y => mul B σ (reindex e π (single ∅ f)) (reindex e π y))
      (fun _ _ => by rw [mul_add, map_add]) (fun _ _ => by rw [map_add, mul_add])
      (fun C g => ?_) y
    induction C using Finset.induction generalizing f g with
    | empty =>
      rw [mul_single, if_pos (Finset.disjoint_empty_right _), Finset.union_empty,
        reindex_single_empty, reindex_single_empty, reindex_single_empty, mul_single,
        if_pos (Finset.disjoint_empty_right _), Finset.union_empty]
      simp [shuffle]
    | insert a s ha ih =>
      rw [single_insert ha g, single_empty_mul_ext, reindex_ext, ih, reindex_ext,
        reindex_single_empty, reindex_single_empty, single_empty_mul_ext]
  | insert a s ha ih =>
    rw [single_insert ha f, ← ext_mul, reindex_ext, ih, reindex_ext, ext_mul]

/-- Two such maps compose. -/
theorem reindex_reindex [Fintype K] (e' : J → K) (π' : Z'' → Z') (m : Finset I → Z → V) :
    reindex e' π' (reindex e π m) = reindex (e' ∘ e) (π ∘ π') m := by
  refine eq_of_single (fun m => reindex e' π' (reindex e π m))
    (fun m => reindex (e' ∘ e) (π ∘ π') m)
    (fun _ _ => by rw [map_add, map_add]) (fun _ _ => by rw [map_add]) (fun A f => ?_) m
  rw [reindex_single, reindex_single]
  induction A using Finset.induction_on_min with
  | empty => simp [reindex_single_empty, Function.comp_def]
  | insert a A h ih =>
    rw [monomialImage_insert e h, reindex_ext, ih, monomialImage_insert (e' ∘ e) h]
    rfl

omit [Fintype J] in
theorem reindex_id (m : Finset I → Z → V) : reindex id id m = m := by
  refine eq_of_single (fun m => reindex (id : I → I) id m) (fun m => m)
    (fun _ _ => by rw [map_add]) (fun _ _ => rfl) (fun A f => ?_) m
  rw [reindex_single]
  induction A using Finset.induction_on_min generalizing f with
  | empty => simp
  | insert a A h ih =>
    have ha : a ∉ A := fun ha => lt_irrefl a (h a ha)
    rw [monomialImage_insert _ h, ih, id_eq, ext_single, if_neg ha, Finset.insert_eq,
      shuffle_of_forall_lt (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact h), one_smul]

omit [Fintype J] in
/-- Pulling back along an increasing embedding is such a map. -/
theorem comap_eq_reindex (e : I ↪ J) (he : StrictMono e) (m : Finset I → Z → V) :
    comap e π m = reindex e π m := by
  refine eq_of_single (comap e π) (fun m => reindex e π m) (comap_add π)
    (fun _ _ => by rw [map_add]) (fun A f => ?_) m
  rw [comap_single, reindex_single]
  induction A using Finset.induction_on_min generalizing f with
  | empty => simp
  | insert a A h ih =>
    have ha : a ∉ A := fun ha => lt_irrefl a (h a ha)
    rw [monomialImage_insert _ h, ← ih, ext_single, if_neg (by simpa using ha), Finset.map_insert,
      Finset.insert_eq, shuffle_of_forall_lt, one_smul]
    intro u hu v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hv
    rw [Finset.mem_singleton.1 hu]
    exact he (h c hc)

end MatrixFactorization.Forms

namespace MatrixFactorization

open Forms

variable {n : ℕ} {Z Z' V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Merging the forms of two copies is such a map. -/
theorem mergeForms_eq_reindex (π : Z' → Z) (M : Finset (Root n 2) → Z → V) :
    mergeForms π M = reindex (fun b : Root n 2 => b.moveTo (0 : Fin 1)) π M := by
  refine eq_of_single (fun M => mergeForms π M)
    (fun M => reindex (fun b : Root n 2 => b.moveTo (0 : Fin 1)) π M)
    (fun _ _ => by rw [map_add]) (fun _ _ => by rw [map_add]) (fun A f => ?_) M
  induction A using Finset.induction generalizing f with
  | empty => rw [mergeForms_single_empty, reindex_single_empty]
  | insert a s ha ih =>
    rw [single_insert ha, mergeForms_ext, ih, reindex_ext]

end MatrixFactorization
