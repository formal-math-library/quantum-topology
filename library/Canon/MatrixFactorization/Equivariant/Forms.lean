import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Forms with values in a vector space, regular maps, derivatives of polynomial curves

The differential graded algebra in the definition of a weakly equivariant matrix factorization
consists of forms `ξ^S ⊗ f`, with `S` a finite set of indices of odd generators and `f` a regular
function on a space.  A form with values in a vector space `V` is stored as a function
`Finset I → Z → V`.

## Main definitions

* `MatrixFactorization.Forms.mul`: the product of forms along a bilinear map, with the sign of
  the exchange of an odd generator with an odd value.
* `MatrixFactorization.regularMaps`: the maps to a vector space that are finite sums `∑ f_i v_i`,
  with `f_i` regular functions and `v_i` vectors.
* `MatrixFactorization.curveDeriv`: the derivative at `0` of a polynomial curve in a vector space.
-/

noncomputable section

open scoped BigOperators

namespace MatrixFactorization

namespace Forms

variable {I : Type*} [LinearOrder I]

/-- The sign of the shuffle of `S` and `T`: `ξ^S ξ^T = shuffle S T • ξ^(S ∪ T)` for disjoint `S`
and `T`, each monomial being written in increasing order. -/
def shuffle (S T : Finset I) : ℂ :=
  (-1) ^ ((S ×ˢ T).filter fun p => p.2 < p.1).card

@[simp] theorem shuffle_empty_left (T : Finset I) : shuffle ∅ T = 1 := by simp [shuffle]

@[simp] theorem shuffle_empty_right (S : Finset I) : shuffle S ∅ = 1 := by simp [shuffle]

@[simp] theorem shuffle_mul_self (S T : Finset I) : shuffle S T * shuffle S T = 1 := by
  simp [shuffle, ← mul_pow]

theorem shuffle_union_left {A B : Finset I} (h : Disjoint A B) (C : Finset I) :
    shuffle (A ∪ B) C = shuffle A C * shuffle B C := by
  rw [shuffle, shuffle, shuffle, Finset.union_product, Finset.filter_union,
    Finset.card_union_of_disjoint, pow_add]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_product]
  exact Or.inl h

theorem shuffle_union_right (A : Finset I) {B C : Finset I} (h : Disjoint B C) :
    shuffle A (B ∪ C) = shuffle A B * shuffle A C := by
  rw [shuffle, shuffle, shuffle, Finset.product_union, Finset.filter_union,
    Finset.card_union_of_disjoint, pow_add]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_product]
  exact Or.inr h

/-- Exchanging two disjoint monomials costs the product of their degrees. -/
theorem shuffle_comm {A B : Finset I} (h : Disjoint A B) :
    shuffle B A = (-1) ^ (A.card * B.card) * shuffle A B := by
  have hc : ((B ×ˢ A).filter fun p => p.2 < p.1).card =
      ((A ×ˢ B).filter fun p => ¬ p.2 < p.1).card := by
    refine Finset.card_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, not_lt.2 hp.2.le⟩
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, lt_of_le_of_ne (not_lt.1 hp.2)
        fun e => Finset.disjoint_left.1 h hp.1.1 (e ▸ hp.1.2)⟩
    · intro p _; rfl
    · intro p _; rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := A ×ˢ B) fun p => p.2 < p.1
  rw [← hc, Finset.card_product] at hsum
  rw [← hsum, pow_add, shuffle, shuffle, mul_comm, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

variable {Z : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- The product of forms along the bilinear map `B`: on monomials it is
`(ξ^T v) (ξ^U v') = ξ^T ξ^U B (σ^|U| v) v'`, where `σ` is the sign of the parity of `v`. -/
def mul (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V) (m : Finset I → Z → V)
    (m' : Finset I → Z → V') : Finset I → Z → V'' :=
  fun S z => ∑ T ∈ S.powerset,
    shuffle T (S \ T) • B ((σ ^ (S \ T).card) (m T z)) (m' (S \ T) z)

/-- The form `ξ^A f`. -/
def single (A : Finset I) (f : Z → V) : Finset I → Z → V :=
  fun S => if S = A then f else 0

omit [Module ℂ V] in
theorem single_apply_self (A : Finset I) (f : Z → V) : single A f A = f := if_pos rfl

omit [Module ℂ V] in
theorem single_apply_ne {A S : Finset I} (h : S ≠ A) (f : Z → V) : single A f S = 0 := if_neg h

omit [Module ℂ V] in
theorem sum_single [Fintype I] (m : Finset I → Z → V) : ∑ S, single S (m S) = m := by
  funext T
  rw [Finset.sum_apply, Finset.sum_eq_single T (fun S _ h => single_apply_ne (Ne.symm h) _)
    (fun h => absurd (Finset.mem_univ T) h), single_apply_self]

variable (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V)

theorem mul_add (m : Finset I → Z → V) (x y : Finset I → Z → V') :
    mul B σ m (x + y) = mul B σ m x + mul B σ m y := by
  funext S z
  simp [mul, Finset.sum_add_distrib]

theorem add_mul (x y : Finset I → Z → V) (m : Finset I → Z → V') :
    mul B σ (x + y) m = mul B σ x m + mul B σ y m := by
  funext S z
  simp [mul, Finset.sum_add_distrib]

theorem mul_smul_const (c : ℂ) (m : Finset I → Z → V) (x : Finset I → Z → V') :
    mul B σ m (c • x) = c • mul B σ m x := by
  funext S z
  simp [mul, Finset.smul_sum, smul_comm c]

theorem smul_const_mul (c : ℂ) (m : Finset I → Z → V) (x : Finset I → Z → V') :
    mul B σ (c • m) x = c • mul B σ m x := by
  funext S z
  simp [mul, Finset.smul_sum, smul_comm c]

@[simp] theorem mul_zero (m : Finset I → Z → V) : mul B σ m (0 : Finset I → Z → V') = 0 := by
  funext S z
  simp [mul]

@[simp] theorem zero_mul (m : Finset I → Z → V') : mul B σ (0 : Finset I → Z → V) m = 0 := by
  funext S z
  simp [mul]

theorem mul_neg (m : Finset I → Z → V) (x : Finset I → Z → V') :
    mul B σ m (-x) = -mul B σ m x := by
  funext S z
  simp [mul]

theorem neg_mul (m : Finset I → Z → V) (x : Finset I → Z → V') :
    mul B σ (-m) x = -mul B σ m x := by
  funext S z
  simp [mul]

theorem mul_sub (m : Finset I → Z → V) (x y : Finset I → Z → V') :
    mul B σ m (x - y) = mul B σ m x - mul B σ m y := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y : Finset I → Z → V) (m : Finset I → Z → V') :
    mul B σ (x - y) m = mul B σ x m - mul B σ y m := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem mul_sum {α : Type*} (s : Finset α) (m : Finset I → Z → V)
    (x : α → Finset I → Z → V') : mul B σ m (∑ a ∈ s, x a) = ∑ a ∈ s, mul B σ m (x a) :=
  map_sum (AddMonoidHom.mk' (mul B σ m) (mul_add B σ m)) x s

theorem sum_mul {α : Type*} (s : Finset α) (m : α → Finset I → Z → V)
    (x : Finset I → Z → V') : mul B σ (∑ a ∈ s, m a) x = ∑ a ∈ s, mul B σ (m a) x :=
  map_sum (AddMonoidHom.mk' (fun m => mul B σ m x) (fun a b => add_mul B σ a b x)) m s

theorem mul_single (A C : Finset I) (f : Z → V) (g : Z → V') :
    mul B σ (single A f) (single C g) =
      if Disjoint A C then
        single (A ∪ C) fun z => shuffle A C • B ((σ ^ C.card) (f z)) (g z)
      else 0 := by
  funext S z
  by_cases hA : A ⊆ S
  · have hsum : mul B σ (single A f) (single C g) S z =
        shuffle A (S \ A) • B ((σ ^ (S \ A).card) (f z)) (single C g (S \ A) z) := by
      unfold mul
      rw [Finset.sum_eq_single A (fun T _ h => ?_) (fun h => absurd (Finset.mem_powerset.2 hA) h)]
      · rw [single_apply_self]
      · simp [single_apply_ne h]
    rw [hsum]
    by_cases hC : S \ A = C
    · have hd : Disjoint A C := hC ▸ Finset.disjoint_sdiff
      have hS : S = A ∪ C := by rw [← hC, Finset.union_sdiff_of_subset hA]
      rw [if_pos hd, hC, single_apply_self, hS, single_apply_self]
    · rw [single_apply_ne hC]
      simp only [Pi.zero_apply, map_zero, smul_zero]
      split_ifs with hd
      · rw [single_apply_ne, Pi.zero_apply]
        rintro rfl
        exact hC (Finset.union_sdiff_cancel_left hd)
      · rfl
  · have hsum : mul B σ (single A f) (single C g) S z = 0 := by
      unfold mul
      refine Finset.sum_eq_zero fun T hT => ?_
      have : T ≠ A := fun e => hA (e ▸ Finset.mem_powerset.1 hT)
      simp [single_apply_ne this]
    rw [hsum]
    split_ifs with hd
    · rw [single_apply_ne, Pi.zero_apply]
      rintro rfl
      exact hA Finset.subset_union_left
    · rfl

/-- The unit: a form of degree zero acts through the bilinear map. -/
theorem single_empty_mul (f : Z → V) (m : Finset I → Z → V') :
    mul B σ (single ∅ f) m = fun S z => B ((σ ^ S.card) (f z)) (m S z) := by
  funext S z
  unfold mul
  rw [Finset.sum_eq_single ∅ (fun T _ h => by simp [single_apply_ne h])
    (fun h => absurd (Finset.empty_mem_powerset S) h), single_apply_self]
  simp

theorem mul_single_empty (m : Finset I → Z → V) (g : Z → V') :
    mul B σ m (single ∅ g) = fun S z => B (m S z) (g z) := by
  funext S z
  unfold mul
  rw [Finset.sum_eq_single S (fun T hT h => ?_)
    (fun h => absurd (Finset.mem_powerset_self S) h)]
  · simp [single_apply_self]
  · have : S \ T ≠ ∅ := by
      rw [Ne, Finset.sdiff_eq_empty_iff_subset]
      exact fun hST => h ((Finset.mem_powerset.1 hT).antisymm hST)
    simp [single_apply_ne this]

section Assoc

variable {V₁ V₂ V₃ V₁₂ V₂₃ V₄ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
  [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₁₂] [Module ℂ V₁₂]
  [AddCommGroup V₂₃] [Module ℂ V₂₃] [AddCommGroup V₄] [Module ℂ V₄] [Fintype I]

/-- The product of forms is associative when the bilinear maps are and the signs multiply. -/
theorem mul_assoc' (B₁ : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₁₂) (B₂ : V₁₂ →ₗ[ℂ] V₃ →ₗ[ℂ] V₄)
    (B₃ : V₂ →ₗ[ℂ] V₃ →ₗ[ℂ] V₂₃) (B₄ : V₁ →ₗ[ℂ] V₂₃ →ₗ[ℂ] V₄) (σ₁ : V₁ →ₗ[ℂ] V₁)
    (σ₂ : V₂ →ₗ[ℂ] V₂) (σ₁₂ : V₁₂ →ₗ[ℂ] V₁₂) (hB : ∀ a b c, B₂ (B₁ a b) c = B₄ a (B₃ b c))
    (hσ : ∀ a b, σ₁₂ (B₁ a b) = B₁ (σ₁ a) (σ₂ b)) (x : Finset I → Z → V₁)
    (y : Finset I → Z → V₂) (w : Finset I → Z → V₃) :
    mul B₂ σ₁₂ (mul B₁ σ₁ x y) w = mul B₄ σ₁ x (mul B₃ σ₂ y w) := by
  have hpow : ∀ (k : ℕ) a b, (σ₁₂ ^ k) (B₁ a b) = B₁ ((σ₁ ^ k) a) ((σ₂ ^ k) b) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro a b; simp [pow_succ', ih, hσ]
  conv_lhs => rw [← sum_single x, ← sum_single y, ← sum_single w]
  conv_rhs => rw [← sum_single x, ← sum_single y, ← sum_single w]
  simp only [sum_mul, mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun A _ => Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_congr rfl fun A _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ =>
    Finset.sum_congr rfl fun D _ => ?_
  simp only [mul_single]
  by_cases h₁ : Disjoint C A <;> by_cases h₂ : Disjoint A D
  · rw [if_pos h₁, if_pos h₂, mul_single, mul_single]
    by_cases h₃ : Disjoint C D
    · rw [if_pos (Finset.disjoint_union_left.2 ⟨h₃, h₂⟩),
        if_pos (Finset.disjoint_union_right.2 ⟨h₁, h₃⟩), Finset.union_assoc]
      congr 1
      funext z
      rw [shuffle_union_left h₁, shuffle_union_right _ h₂, Finset.card_union_of_disjoint h₂,
        add_comm A.card, pow_add]
      simp only [map_smul, LinearMap.smul_apply, hpow, hB, Module.End.mul_apply, smul_smul]
      congr 1
      ring
    · rw [if_neg fun h => h₃ (Finset.disjoint_union_left.1 h).1,
        if_neg fun h => h₃ (Finset.disjoint_union_right.1 h).2]
  · rw [if_pos h₁, if_neg h₂, mul_single, mul_zero,
      if_neg fun h => h₂ (Finset.disjoint_union_left.1 h).2]
  · rw [if_neg h₁, if_pos h₂, zero_mul, mul_single,
      if_neg fun h => h₁ (Finset.disjoint_union_right.1 h).1]
  · rw [if_neg h₁, if_neg h₂, zero_mul, mul_zero]

end Assoc

section Unit

variable [Fintype I]

/-- The sign of the total degree: the parity `σ` of the values times the parity of the monomial. -/
def totalSign (σ : V →ₗ[ℂ] V) (m : Finset I → Z → V) : Finset I → Z → V :=
  fun S z => (-1 : ℂ) ^ S.card • σ (m S z)

omit [Module ℂ V] in
/-- Two additive expressions in forms agree if they agree on monomials. -/
theorem eq_of_single {W : Type*} [AddCommGroup W] (P Q : (Finset I → Z → V) → W)
    (hP : ∀ a b, P (a + b) = P a + P b) (hQ : ∀ a b, Q (a + b) = Q a + Q b)
    (h : ∀ A f, P (single A f) = Q (single A f)) (m : Finset I → Z → V) : P m = Q m := by
  rw [← sum_single m]
  exact (map_sum (AddMonoidHom.mk' P hP) _ _).trans
    ((Finset.sum_congr rfl fun A _ => h A (m A)).trans (map_sum (AddMonoidHom.mk' Q hQ) _ _).symm)

end Unit

end Forms

/-! ### Regular maps to a vector space -/

variable {Z Z' Y : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup V''] [Module ℂ V''] {R : Subalgebra ℂ (Z → ℂ)}

/-- The maps `Z → V` that are finite sums `∑ f_i v_i`, with `f_i` in the algebra `R` of functions
and `v_i` in `V`: the image of `R ⊗ V`. -/
def regularMaps (R : Subalgebra ℂ (Z → ℂ)) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (Z → V) :=
  Submodule.span ℂ {f | ∃ a ∈ R, ∃ v : V, f = fun z => a z • v}

theorem smul_vec_mem_regularMaps {a : Z → ℂ} (ha : a ∈ R) (v : V) :
    (fun z => a z • v) ∈ regularMaps R V :=
  Submodule.subset_span ⟨a, ha, v, rfl⟩

theorem const_mem_regularMaps (v : V) : (fun _ : Z => v) ∈ regularMaps R V := by
  simpa using smul_vec_mem_regularMaps (R.one_mem) v

/-- Induction on regular maps. -/
theorem regularMaps_induction {P : (Z → V) → Prop} {f : Z → V} (hf : f ∈ regularMaps R V)
    (smul_vec : ∀ a ∈ R, ∀ v, P fun z => a z • v) (add : ∀ f g, P f → P g → P (f + g)) : P f := by
  have h0 : P 0 := by
    have := smul_vec 0 R.zero_mem (0 : V)
    simpa [Pi.zero_def] using this
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, v, rfl⟩ := hx; exact smul_vec a ha v
  | zero => exact h0
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x hx ihx =>
    clear ihx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, v, rfl⟩ := hx
      have := smul_vec a ha (c • v)
      convert this using 1
      funext z
      exact smul_comm c (a z) v
    | zero => rwa [smul_zero]
    | add x y _ _ hx hy => rw [smul_add]; exact add _ _ hx hy
    | smul d x hx ih =>
      clear ih
      rw [smul_smul]
      generalize c * d = e
      induction hx using Submodule.span_induction generalizing e with
      | mem x hx =>
        obtain ⟨a, ha, v, rfl⟩ := hx
        have := smul_vec a ha (e • v)
        convert this using 1
        funext z
        exact smul_comm e (a z) v
      | zero => rwa [smul_zero]
      | add x y _ _ hx hy => rw [smul_add]; exact add _ _ (hx e) (hy e)
      | smul d x _ ih => rw [smul_smul]; exact ih _

/-- A regular map followed by a linear map is regular. -/
theorem linearMap_comp_mem_regularMaps (L : V →ₗ[ℂ] V') {f : Z → V}
    (hf : f ∈ regularMaps R V) : (fun z => L (f z)) ∈ regularMaps R V' := by
  refine regularMaps_induction (P := fun f => (fun z => L (f z)) ∈ regularMaps R V') hf
    (fun a ha v => ?_) (fun f g hf hg => ?_)
  · simpa using smul_vec_mem_regularMaps ha (L v)
  · simpa [Pi.add_def] using add_mem hf hg

/-- A regular map with values in a subspace is a regular map to the subspace. -/
theorem codRestrict_mem_regularMaps {U : Submodule ℂ V} {f : Z → V} (hf : f ∈ regularMaps R V)
    (hU : ∀ z, f z ∈ U) : (fun z => (⟨f z, hU z⟩ : U)) ∈ regularMaps R U := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have : (fun z => (⟨f z, hU z⟩ : U)) = fun z => p (f z) :=
    funext fun z => (LinearMap.congr_fun hp ⟨f z, hU z⟩).symm
  rw [this]
  exact linearMap_comp_mem_regularMaps p hf

/-- Products of regular maps along a bilinear map are regular. -/
theorem bilinear_mem_regularMaps (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') {f : Z → V} {g : Z → V'}
    (hf : f ∈ regularMaps R V) (hg : g ∈ regularMaps R V') :
    (fun z => B (f z) (g z)) ∈ regularMaps R V'' := by
  refine regularMaps_induction (P := fun f => (fun z => B (f z) (g z)) ∈ regularMaps R V'') hf
    (fun a ha v => ?_) (fun f₁ f₂ h₁ h₂ => ?_)
  · refine regularMaps_induction
      (P := fun g => (fun z => B (a z • v) (g z)) ∈ regularMaps R V'') hg
      (fun b hb w => ?_) (fun g₁ g₂ h₁ h₂ => ?_)
    · have := smul_vec_mem_regularMaps (R := R) (R.mul_mem ha hb) (B v w)
      convert this using 2 with z
      simp [smul_smul, mul_comm]
    · simpa [Pi.add_def] using add_mem h₁ h₂
  · simpa [Pi.add_def] using add_mem h₁ h₂

/-- A scalar function times a regular map is regular. -/
theorem smul_mem_regularMaps {a : Z → ℂ} (ha : a ∈ R) {f : Z → V} (hf : f ∈ regularMaps R V) :
    (fun z => a z • f z) ∈ regularMaps R V := by
  refine regularMaps_induction (P := fun f => (fun z => a z • f z) ∈ regularMaps R V) hf
    (fun b hb v => ?_) (fun f g hf hg => ?_)
  · have := smul_vec_mem_regularMaps (R := R) (R.mul_mem ha hb) v
    simpa [smul_smul] using this
  · simpa [Pi.add_def] using add_mem hf hg

/-- A regular map composed with a map along which regular functions pull back is regular. -/
theorem comp_mem_regularMaps {R' : Subalgebra ℂ (Z' → ℂ)} (φ : Z' → Z)
    (hφ : ∀ a ∈ R, (fun z => a (φ z)) ∈ R') {f : Z → V} (hf : f ∈ regularMaps R V) :
    (fun z => f (φ z)) ∈ regularMaps R' V := by
  refine regularMaps_induction (P := fun f => (fun z => f (φ z)) ∈ regularMaps R' V) hf
    (fun a ha v => smul_vec_mem_regularMaps (hφ a ha) v) (fun f g hf hg => ?_)
  simpa [Pi.add_def] using add_mem hf hg

/-- Values of scalar regular maps are regular functions. -/
theorem regularMaps_complex {f : Z → ℂ} : f ∈ regularMaps R ℂ ↔ f ∈ R := by
  refine ⟨fun hf => ?_, fun hf => by simpa using smul_vec_mem_regularMaps hf (1 : ℂ)⟩
  refine regularMaps_induction (P := fun f => f ∈ R) hf (fun a ha v => ?_)
    (fun f g hf hg => R.add_mem hf hg)
  convert R.smul_mem ha v using 1
  funext z
  simp [mul_comm]

/-- The regular functions on a product: the algebra generated by the two pullbacks. -/
def prodRing (R : Subalgebra ℂ (Z → ℂ)) (R' : Subalgebra ℂ (Y → ℂ)) :
    Subalgebra ℂ (Z × Y → ℂ) :=
  Algebra.adjoin ℂ ((fun a p => a p.1) '' (R : Set (Z → ℂ)) ∪
    (fun b p => b p.2) '' (R' : Set (Y → ℂ)))

theorem fst_mem_prodRing {R' : Subalgebra ℂ (Y → ℂ)} {a : Z → ℂ} (ha : a ∈ R) :
    (fun p : Z × Y => a p.1) ∈ prodRing R R' :=
  Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem snd_mem_prodRing {R' : Subalgebra ℂ (Y → ℂ)} {b : Y → ℂ} (hb : b ∈ R') :
    (fun p : Z × Y => b p.2) ∈ prodRing R R' :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

/-- A regular function on a product, as a regular map to the functions on the second factor. -/
theorem curry_mem_regularMaps {R' : Subalgebra ℂ (Y → ℂ)} {f : Z × Y → ℂ}
    (hf : f ∈ prodRing R R') :
    (fun z y => f (z, y)) ∈ regularMaps R (Y → ℂ) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
    · convert smul_vec_mem_regularMaps (V := Y → ℂ) ha (1 : Y → ℂ) using 2 with z
      funext y
      simp
    · exact const_mem_regularMaps b
  | algebraMap c => exact const_mem_regularMaps (V := Y → ℂ) fun _ => c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact bilinear_mem_regularMaps (LinearMap.mul ℂ (Y → ℂ)) hx hy

/-- The sections of a regular function on a product are regular. -/
theorem section_mem_of_mem_prodRing {R' : Subalgebra ℂ (Y → ℂ)} {f : Z × Y → ℂ}
    (hf : f ∈ prodRing R R') (z : Z) : (fun y => f (z, y)) ∈ R' := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | ⟨b, hb, rfl⟩
    · exact R'.algebraMap_mem (a z)
    · exact hb
  | algebraMap c => exact R'.algebraMap_mem c
  | add x y _ _ hx hy => exact R'.add_mem hx hy
  | mul x y _ _ hx hy => exact R'.mul_mem hx hy

/-- A regular map on a product, as a regular map to the regular maps on the second factor. -/
theorem curry_vec_mem_regularMaps {R' : Subalgebra ℂ (Y → ℂ)} {f : Z × Y → V}
    (hf : f ∈ regularMaps (prodRing R R') V) :
    (fun z y => f (z, y)) ∈ regularMaps R (Y → V) := by
  refine regularMaps_induction (P := fun f => (fun z y => f (z, y)) ∈ regularMaps R (Y → V)) hf
    (fun a ha v => ?_) (fun f g hf hg => add_mem hf hg)
  exact linearMap_comp_mem_regularMaps
    (LinearMap.pi fun y => (LinearMap.proj y : (Y → ℂ) →ₗ[ℂ] ℂ).smulRight v)
    (curry_mem_regularMaps ha)

theorem section_vec_mem_regularMaps {R' : Subalgebra ℂ (Y → ℂ)} {f : Z × Y → V}
    (hf : f ∈ regularMaps (prodRing R R') V) (z : Z) :
    (fun y => f (z, y)) ∈ regularMaps R' V := by
  refine regularMaps_induction (P := fun f => (fun y => f (z, y)) ∈ regularMaps R' V) hf
    (fun a ha v => smul_vec_mem_regularMaps (section_mem_of_mem_prodRing ha z) v)
    (fun f g hf hg => add_mem hf hg)

/-! ### Derivatives of polynomial curves -/

/-- The polynomial functions of one complex variable. -/
def polyRing : Subalgebra ℂ (ℂ → ℂ) :=
  Algebra.adjoin ℂ {fun t => t}

theorem id_mem_polyRing : (fun t : ℂ => t) ∈ polyRing :=
  Algebra.subset_adjoin rfl

theorem exists_hasDerivAt_of_mem_polyRing {a : ℂ → ℂ} (ha : a ∈ polyRing) (t : ℂ) :
    ∃ a', HasDerivAt a a' t := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨1, hasDerivAt_id t⟩
  | algebraMap c => exact ⟨0, hasDerivAt_const t c⟩
  | add x y _ _ hx hy => exact ⟨_, HasDerivAt.add hx.choose_spec hy.choose_spec⟩
  | mul x y _ _ hx hy => exact ⟨_, HasDerivAt.mul hx.choose_spec hy.choose_spec⟩

/-- The derivative at `0` of a curve in a vector space, tested on linear forms; it is the
coefficient of `t` if the curve is polynomial, and an arbitrary vector if there is none. -/
def curveDeriv (c : ℂ → V) : V :=
  Classical.epsilon fun w => ∀ φ : Module.Dual ℂ V, HasDerivAt (fun t => φ (c t)) (φ w) 0

theorem curveDeriv_eq {c : ℂ → V} {w : V}
    (h : ∀ φ : Module.Dual ℂ V, HasDerivAt (fun t => φ (c t)) (φ w) 0) : curveDeriv c = w := by
  have hd := Classical.epsilon_spec (p := fun w : V =>
    ∀ φ : Module.Dual ℂ V, HasDerivAt (fun t => φ (c t)) (φ w) 0) ⟨w, h⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact (hd φ).unique (h φ)

theorem hasDerivAt_curveDeriv {c : ℂ → V} (hc : c ∈ regularMaps polyRing V)
    (φ : Module.Dual ℂ V) : HasDerivAt (fun t => φ (c t)) (φ (curveDeriv c)) 0 := by
  suffices h : ∃ w, ∀ φ : Module.Dual ℂ V, HasDerivAt (fun t => φ (c t)) (φ w) 0 from
    Classical.epsilon_spec h φ
  refine regularMaps_induction
    (P := fun c => ∃ w, ∀ φ : Module.Dual ℂ V, HasDerivAt (fun t => φ (c t)) (φ w) 0) hc
    (fun a ha v => ?_) (fun f g hf hg => ?_)
  · obtain ⟨a', ha'⟩ := exists_hasDerivAt_of_mem_polyRing ha 0
    exact ⟨a' • v, fun φ => by simpa using ha'.mul_const (φ v)⟩
  · obtain ⟨u, hu⟩ := hf
    obtain ⟨w, hw⟩ := hg
    exact ⟨u + w, fun φ => by simpa using HasDerivAt.fun_add (hu φ) (hw φ)⟩

theorem curveDeriv_add {c d : ℂ → V} (hc : c ∈ regularMaps polyRing V)
    (hd : d ∈ regularMaps polyRing V) : curveDeriv (c + d) = curveDeriv c + curveDeriv d :=
  curveDeriv_eq fun φ => by
    simpa using HasDerivAt.fun_add (hasDerivAt_curveDeriv hc φ) (hasDerivAt_curveDeriv hd φ)

theorem curveDeriv_smul (a : ℂ) {c : ℂ → V} (hc : c ∈ regularMaps polyRing V) :
    curveDeriv (a • c) = a • curveDeriv c :=
  curveDeriv_eq fun φ => by simpa using (hasDerivAt_curveDeriv hc φ).const_mul a

@[simp] theorem curveDeriv_const (v : V) : curveDeriv (fun _ : ℂ => v) = 0 :=
  curveDeriv_eq fun φ => by simpa using hasDerivAt_const (0 : ℂ) (φ v)

theorem curveDeriv_linearMap (L : V →ₗ[ℂ] V') {c : ℂ → V} (hc : c ∈ regularMaps polyRing V) :
    curveDeriv (fun t => L (c t)) = L (curveDeriv c) :=
  curveDeriv_eq fun φ => hasDerivAt_curveDeriv hc (φ.comp L)

theorem curveDeriv_smul_vec {a : ℂ → ℂ} {a' : ℂ} (ha : HasDerivAt a a' 0) (v : V) :
    curveDeriv (fun t => a t • v) = a' • v :=
  curveDeriv_eq fun φ => by simpa using ha.mul_const (φ v)

theorem curveDeriv_scale (k : ℂ) {c : ℂ → V} (hc : c ∈ regularMaps polyRing V) :
    curveDeriv (fun t => c (k * t)) = k • curveDeriv c :=
  curveDeriv_eq fun φ => by
    have h₁ : HasDerivAt (fun t : ℂ => k * t) k 0 := by simpa using (hasDerivAt_id 0).const_mul k
    have h₂ : HasDerivAt (fun t => φ (c t)) (φ (curveDeriv c)) (k * 0) := by
      simpa using hasDerivAt_curveDeriv hc φ
    simpa [mul_comm, Function.comp_def] using h₂.comp (0 : ℂ) h₁

/-- The product rule. -/
theorem curveDeriv_bilinear (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') {c : ℂ → V} {d : ℂ → V'}
    (hc : c ∈ regularMaps polyRing V) (hd : d ∈ regularMaps polyRing V') :
    curveDeriv (fun t => B (c t) (d t)) = B (curveDeriv c) (d 0) + B (c 0) (curveDeriv d) := by
  refine curveDeriv_eq (regularMaps_induction (P := fun c => c ∈ regularMaps polyRing V ∧
    ∀ φ : Module.Dual ℂ V'', HasDerivAt (fun t => φ (B (c t) (d t)))
      (φ (B (curveDeriv c) (d 0) + B (c 0) (curveDeriv d))) 0) hc
    (fun a ha v => ⟨smul_vec_mem_regularMaps ha v, fun φ => ?_⟩)
    (fun f g hf hg => ⟨add_mem hf.1 hg.1, fun φ => ?_⟩)).2
  · obtain ⟨a', ha'⟩ := exists_hasDerivAt_of_mem_polyRing ha 0
    rw [curveDeriv_smul_vec ha']
    simpa using HasDerivAt.fun_mul ha' (hasDerivAt_curveDeriv hd (φ.comp (B v)))
  · rw [curveDeriv_add hf.1 hg.1]
    simpa [add_add_add_comm] using HasDerivAt.fun_add (hf.2 φ) (hg.2 φ)

end MatrixFactorization
