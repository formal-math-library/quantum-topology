import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Group

/-!
# The centre of an algebra of invariant block matrices

Let a finite group `G` act on finite sets `Y` and `Z` and let `π : Y → Z` be equivariant. The
matrices on `Y` that are invariant under `G` and vanish between different fibres of `π` form an
algebra. If every fibre has a point with trivial stabiliser, then the centre of this algebra
consists of the combinations of permutation matrices with a coefficient function on the pairs
`(z, k)` with `k • z = z` that is constant on conjugacy classes, so its dimension is the number
of classes of such pairs.

These algebras are the boxes of a group–subgroup standard invariant and of its dual, and the
dimensions of their centres tell the two apart.

## Main results

* `SmallIndexSubfactors.finrank_center_invariantBlocks`
-/

open Finset Module

namespace SmallIndexSubfactors

section

variable (G : Type*) [Group G] {Y Z : Type*} [Fintype Y] [DecidableEq Y] [MulAction G Y]
  [MulAction G Z]

/-- The matrices on `Y` that are invariant under `G` and vanish between different fibres of
`π`. -/
def invariantBlocks (π : Y → Z) : Subalgebra ℂ (Matrix Y Y ℂ) where
  carrier := {M | (∀ (g : G) a b, M (g • a) (g • b) = M a b) ∧ ∀ a b, π a ≠ π b → M a b = 0}
  mul_mem' := by
    rintro M N ⟨hM, hM'⟩ ⟨hN, hN'⟩
    refine ⟨fun g a b => ?_, fun a b h => ?_⟩
    · rw [Matrix.mul_apply, Matrix.mul_apply,
        ← Equiv.sum_comp (MulAction.toPerm g) fun x => M (g • a) x * N x (g • b)]
      simp [hM, hN]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : π a = π x
      · rw [hN' x b (hx ▸ h), mul_zero]
      · rw [hM' a x hx, zero_mul]
  add_mem' := fun ⟨hM, hM'⟩ ⟨hN, hN'⟩ =>
    ⟨fun g a b => by simp [hM, hN], fun a b h => by simp [hM' a b h, hN' a b h]⟩
  algebraMap_mem' c := by
    refine ⟨fun g a b => ?_, fun a b h => ?_⟩ <;>
      simp only [Matrix.algebraMap_matrix_apply, smul_left_cancel_iff]
    rw [if_neg fun e => h (congrArg π e)]

/-- The pairs of a point of `Z` and an element fixing it, up to conjugation by `G`. -/
def loopSetoid (Z : Type*) [MulAction G Z] : Setoid {p : Z × G // p.2 • p.1 = p.1} where
  r p q := ∃ g : G, g • p.1.1 = q.1.1 ∧ g * p.1.2 * g⁻¹ = q.1.2
  iseqv :=
    { refl := fun p => ⟨1, one_smul _ _, by simp⟩
      symm := fun ⟨g, h₁, h₂⟩ => ⟨g⁻¹, by rw [← h₁, inv_smul_smul], by rw [← h₂]; group⟩
      trans := fun ⟨g, h₁, h₂⟩ ⟨g', h₁', h₂'⟩ =>
        ⟨g' * g, by rw [mul_smul, h₁, h₁'], by rw [← h₂', ← h₂]; group⟩ }

end

variable {G : Type*} [Group G] {Y Z : Type*} [Fintype Y] [DecidableEq Y] [MulAction G Y]
  [MulAction G Z]

open scoped Classical in
/-- A function on the classes of pairs `(z, k)` with `k • z = z`, read on all pairs with value
zero where `k` moves `z`. -/
noncomputable def loopFun (f : Quotient (loopSetoid G Z) → ℂ) (z : Z) (k : G) : ℂ :=
  if h : k • z = z then f (Quotient.mk _ ⟨(z, k), h⟩) else 0

/-- A function on the classes of pairs is constant on classes. -/
theorem loopFun_conj (f : Quotient (loopSetoid G Z) → ℂ) (g k : G) (z : Z) :
    loopFun f (g • z) (g * k * g⁻¹) = loopFun f z k := by
  have h : (g * k * g⁻¹) • g • z = g • k • z := by simp [← mul_smul]
  unfold loopFun
  by_cases hk : k • z = z
  · rw [dif_pos (by rw [h, hk]), dif_pos hk]
    exact congrArg f (Quotient.sound ⟨g⁻¹, by simp, by group⟩)
  · rw [dif_neg hk, dif_neg fun e => hk (MulAction.injective g (h.symm.trans e))]

variable [Fintype G]

open scoped Classical in
/-- The combination of permutation matrices with the coefficients of a function on the classes of
pairs `(z, k)` with `k • z = z`. -/
noncomputable def centralMatrix (π : Y → Z) :
    (Quotient (loopSetoid G Z) → ℂ) →ₗ[ℂ] Matrix Y Y ℂ where
  toFun f := Matrix.of fun a b => ∑ k : G, if k • b = a then loopFun f (π b) k else 0
  map_add' f f' := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold loopFun
    split_ifs <;> simp
  map_smul' c f := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold loopFun
    split_ifs <;> simp

variable {π : Y → Z}

/-- The combinations of permutation matrices lie in the algebra of invariant block matrices. -/
theorem centralMatrix_mem (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    (f : Quotient (loopSetoid G Z) → ℂ) : centralMatrix π f ∈ invariantBlocks G π := by
  classical
  refine ⟨fun g a b => ?_, fun a b h => Finset.sum_eq_zero fun k _ => ?_⟩
  · simp only [centralMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    refine (Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun k => ?_).symm
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hπ, loopFun_conj]
    refine if_congr ?_ rfl rfl
    simp [mul_smul]
  · split_ifs with hk
    · unfold loopFun
      rw [dif_neg fun e => h (by rw [← hk, hπ, e])]
    · rfl

/-- They commute with every invariant block matrix. -/
theorem centralMatrix_mul_comm (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    (f : Quotient (loopSetoid G Z) → ℂ) {M : Matrix Y Y ℂ} (hM : M ∈ invariantBlocks G π) :
    centralMatrix π f * M = M * centralMatrix π f := by
  classical
  ext a c
  simp only [Matrix.mul_apply, centralMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← eq_inv_smul_iff, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [eq_inv_smul_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h : M (k⁻¹ • a) c = M a (k • c) := by
    rw [← hM.1 k (k⁻¹ • a) c, smul_inv_smul]
  rw [h]
  by_cases hz : π a = π (k • c)
  · rw [show π (k⁻¹ • a) = π c by rw [hπ, hz, hπ, inv_smul_smul], mul_comm]
  · rw [hM.2 _ _ hz, mul_zero, zero_mul]

/-- A matrix that commutes with the invariant block matrices is given by its entries at one free
point of each fibre. -/
theorem eq_sum_of_commute (hπ : ∀ (g : G) y, π (g • y) = g • π y) {C : Matrix Y Y ℂ}
    (hC : ∀ M ∈ invariantBlocks G π, C * M = M * C) {y : Y}
    (hy : ∀ h : G, h • y = y → h = 1) {b : Y} (hb : π b = π y) (a : Y) :
    C a b = ∑ h : G, if h • b = a then C (h • y) y else 0 := by
  classical
  let P : Matrix Y Y ℂ :=
    Matrix.of fun x c => ∑ h : G, if h • y = c ∧ h • b = x then 1 else 0
  have hP : P ∈ invariantBlocks G π := by
    refine ⟨fun g x c => ?_, fun x c h => Finset.sum_eq_zero fun k _ => if_neg ?_⟩
    · simp only [P, Matrix.of_apply]
      refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_).symm
      simp [mul_smul, smul_left_cancel_iff]
    · rintro ⟨rfl, rfl⟩
      exact h (by rw [hπ, hπ, hb])
  have hcongr := congrFun₂ (hC P hP) a y
  simp only [Matrix.mul_apply, P, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul] at hcongr
  rw [Finset.sum_comm] at hcongr
  conv_rhs at hcongr => rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (1 : G) (fun h _ h1 => Finset.sum_eq_zero fun x _ => by
      rw [if_neg fun e => h1 (hy h e.1), mul_zero]) (by simp)] at hcongr
  simp only [one_smul, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hcongr
  rw [hcongr]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : h • b = a
  · simp [hh]
  · simp [hh]

/-- If every fibre has a point with trivial stabiliser, the centre of the algebra of invariant
block matrices has the number of classes of pairs `(z, k)` with `k • z = z` as dimension. -/
theorem finrank_center_invariantBlocks [Fintype Z] (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    (hfree : ∀ z, ∃ y, π y = z ∧ ∀ h : G, h • y = y → h = 1) :
    finrank ℂ (Subalgebra.center ℂ (invariantBlocks G π)) =
      Nat.card (Quotient (loopSetoid G Z)) := by
  classical
  choose y hyπ hy using hfree
  let L : (Quotient (loopSetoid G Z) → ℂ) →ₗ[ℂ] Subalgebra.center ℂ (invariantBlocks G π) :=
    { toFun := fun f => ⟨⟨centralMatrix π f, centralMatrix_mem hπ f⟩,
        Subalgebra.mem_center_iff.2 fun M =>
          Subtype.ext (centralMatrix_mul_comm hπ f M.2).symm⟩
      map_add' := fun f f' => Subtype.ext (Subtype.ext (map_add (centralMatrix π) f f'))
      map_smul' := fun c f => Subtype.ext (Subtype.ext (map_smul (centralMatrix π) c f)) }
  have hinj : Function.Injective L := fun f f' h => by
    funext q
    induction q using Quotient.inductionOn with
    | h p =>
      obtain ⟨⟨z, k⟩, hk⟩ := p
      have key : ∀ f, centralMatrix π f (k • y z) (y z) = f (Quotient.mk _ ⟨(z, k), hk⟩) := by
        intro f
        simp only [centralMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        rw [Finset.sum_eq_single k (fun l _ hl => if_neg fun e => hl ?_) (by simp), if_pos rfl,
          hyπ, loopFun, dif_pos hk]
        exact (inv_mul_eq_one.1 (hy z (k⁻¹ * l) (by rw [mul_smul, e, inv_smul_smul]))).symm
      rw [← key f, ← key f']
      exact congrFun₂ (congrArg (fun x => ((x.1 : invariantBlocks G π) : Matrix Y Y ℂ)) h) _ _
  have hsurj : Function.Surjective L := fun C => by
    have hC : ∀ M ∈ invariantBlocks G π, C.1.1 * M = M * C.1.1 := fun M hM =>
      congrArg Subtype.val ((Subalgebra.mem_center_iff.1 C.2 ⟨M, hM⟩).symm)
    refine ⟨Quotient.lift (fun p => C.1.1 (p.1.2 • y p.1.1) (y p.1.1)) ?_, ?_⟩
    · rintro ⟨⟨z, k⟩, hk⟩ ⟨⟨z', k'⟩, hk'⟩ ⟨g, h₁, h₂⟩
      dsimp only at h₁ h₂ ⊢
      subst h₁ h₂
      rw [← C.1.2.1 g (k • y z) (y z),
        eq_sum_of_commute hπ hC (hy (g • z)) (b := g • y z) (by rw [hπ, hyπ, hyπ]) _]
      rw [Finset.sum_eq_single (g * k * g⁻¹) (fun h _ hne => if_neg fun e => hne ?_) (by simp),
        if_pos (by simp [mul_smul])]
      have := hy z (k⁻¹ * g⁻¹ * h * g) (by simp [mul_smul, e])
      calc h = g * k * (k⁻¹ * g⁻¹ * h * g) * g⁻¹ := by group
        _ = g * k * g⁻¹ := by rw [this, mul_one]
    · refine Subtype.ext (Subtype.ext (Matrix.ext fun a b => ?_))
      change centralMatrix π _ a b = C.1.1 a b
      rw [eq_sum_of_commute hπ hC (hy (π b)) (hyπ _).symm a]
      simp only [centralMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · unfold loopFun
        split_ifs with hz
        · rfl
        · exact (C.1.2.2 _ _ (by rw [hπ, hyπ]; exact hz)).symm
      · rfl
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩),
    Module.finrank_pi, Nat.card_eq_fintype_card]

end SmallIndexSubfactors
