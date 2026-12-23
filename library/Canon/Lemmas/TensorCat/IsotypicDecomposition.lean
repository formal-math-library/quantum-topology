/-
Objects whose identity factors through objects with scalar endomorphisms are direct sums of
copies of these objects; objects without non-trivial idempotent endomorphisms, and functors that
kill the radical of a trace.
-/
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Retract
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Direct sums of copies of objects with scalar endomorphisms

Let `S` be a family of objects of a preadditive category. The morphisms that are finite sums of
morphisms factoring through members of `S` form a two-sided ideal `sumFactorsThrough S`, and the
objects whose identity lies in it are closed under retracts, direct sums and, if the tensor
products `S a ⊗ S b` are among them, tensor products.

If the category is linear over a field, the family is finite, every endomorphism of a member of
`S` is a scalar multiple of the identity, the identities of the members are not zero and there
are no non-zero morphisms between distinct members, then such an object is a direct sum of
finitely many copies of the members of `S`: the matrix of the composites through `S a` is
idempotent, and a rank factorisation of it gives the inclusions and projections.

## Main results

* `CategoryTheory.sumFactorsThrough`: the ideal of finite sums of morphisms factoring through
  members of a family.
* `CategoryTheory.exists_orthogonal_of_id_mem_sumFactorsThrough`: the decomposition, as families
  of morphisms `φ a i : X ⟶ S a` and `ψ a i : S a ⟶ X` with `ψ a i ≫ φ a j = δ_ij` and
  `∑ a, ∑ i, φ a i ≫ ψ a i = 𝟙 X`.
* `CategoryTheory.exists_bicone_of_id_mem_sumFactorsThrough`,
  `CategoryTheory.exists_bicone_of_id_mem_sumFactorsThrough_pair`: the decomposition as a
  bilimit bicone, for one object and for two objects.

## Objects without non-trivial idempotents

Over an algebraically closed field, let `X` be an object with finite-dimensional endomorphism
algebra, non-zero identity and no idempotent endomorphisms other than `0` and the identity. Every
endomorphism of `X` is the sum of a scalar and a nilpotent endomorphism
(`CategoryTheory.exists_isNilpotent_sub_smul_id`), and a morphism `f` from `X` to another such
object is an isomorphism, or else `f ≫ g` is nilpotent for every `g`
(`CategoryTheory.isIso_or_isNilpotent_comp`). Hence, if `tr` is a family of linear forms on the
endomorphism algebras that vanish on nilpotent endomorphisms, a functor `F` that kills the
morphisms `f` with `tr (f ≫ g) = 0` for all `g` kills the morphisms between such objects that
are not isomorphisms (`CategoryTheory.map_eq_zero_of_not_isIso`); the image of `X` has scalar
endomorphisms (`CategoryTheory.exists_eq_smul_id_map_obj`) and is a zero object exactly when
`tr (𝟙 X) = 0` (`CategoryTheory.map_id_eq_zero_iff`). These are the steps of the proof that the
quotient of a category by the negligible morphisms of a trace is semisimple.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CategoryTheory

/-- An idempotent square matrix `c` over a field factors as `u * w` with `w * u = 1`. -/
theorem _root_.Matrix.exists_mul_eq_of_mul_self_eq {k : Type*} [Field k] {T : Type*} [Fintype T]
    [DecidableEq T] (c : Matrix T T k) (hc : c * c = c) :
    ∃ (r : ℕ) (u : Matrix T (Fin r) k) (w : Matrix (Fin r) T k), u * w = c ∧ w * u = 1 := by
  classical
  set f : (T → k) →ₗ[k] (T → k) := Matrix.toLin' c with hf
  have hff : f ∘ₗ f = f := by
    rw [hf, ← Matrix.toLin'_mul, hc]
  let E := LinearMap.range f
  let b := Module.finBasis k E
  let u' : (Fin (Module.finrank k E) → k) →ₗ[k] (T → k) :=
    E.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let w' : (T → k) →ₗ[k] (Fin (Module.finrank k E) → k) :=
    b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have h1 : u' ∘ₗ w' = f := by
    refine LinearMap.ext fun x => ?_
    simp [u', w']
  have h2 : w' ∘ₗ u' = LinearMap.id := by
    have h3 : f.rangeRestrict ∘ₗ E.subtype = LinearMap.id := by
      ext ⟨y, x, rfl⟩ : 1
      apply Subtype.ext
      change f (f x) = f x
      exact LinearMap.congr_fun hff x
    refine LinearMap.ext fun x => ?_
    have h4 : f.rangeRestrict (E.subtype (b.equivFun.symm x)) = b.equivFun.symm x :=
      LinearMap.congr_fun h3 _
    simp only [u', w', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [h4, LinearEquiv.apply_symm_apply]
  refine ⟨Module.finrank k E, LinearMap.toMatrix' u', LinearMap.toMatrix' w', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, h1, hf, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]

section

variable {D : Type u} [Category.{v} D] [Preadditive D] {σ : Type*} (S : σ → D)

/-- The morphisms from `X` to `Y` that are finite sums of morphisms factoring through a member
of the family `S`. -/
def sumFactorsThrough (X Y : D) : AddSubgroup (X ⟶ Y) :=
  AddSubgroup.closure {f | ∃ (a : σ) (α : X ⟶ S a) (β : S a ⟶ Y), f = α ≫ β}

variable {S}

/-- The finite sums of morphisms factoring through members of `S` are stable under composition
on both sides. -/
theorem comp_mem_sumFactorsThrough {X Y : D} {f : X ⟶ Y} (hf : f ∈ sumFactorsThrough S X Y)
    {W Z : D} (g : W ⟶ X) (h : Y ⟶ Z) : g ≫ f ≫ h ∈ sumFactorsThrough S W Z := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a, α, β, rfl⟩ := hf
    exact AddSubgroup.subset_closure ⟨a, g ≫ α, β ≫ h, by simp⟩
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem h₁ h₂
  | neg f _ h₁ =>
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_mem h₁

/-- A morphism that factors through an object whose identity is a finite sum of morphisms
factoring through members of `S` is such a sum. -/
theorem comp_mem_sumFactorsThrough_of_id {X Y Z : D} (hZ : 𝟙 Z ∈ sumFactorsThrough S Z Z)
    (g : X ⟶ Z) (h : Z ⟶ Y) : g ≫ h ∈ sumFactorsThrough S X Y := by
  have := comp_mem_sumFactorsThrough hZ g h
  rwa [Category.id_comp] at this

/-- The identity of a member of `S` factors through a member of `S`. -/
theorem id_mem_sumFactorsThrough (a : σ) : 𝟙 (S a) ∈ sumFactorsThrough S (S a) (S a) :=
  AddSubgroup.subset_closure ⟨a, 𝟙 _, 𝟙 _, by simp⟩

/-- The objects whose identity is a finite sum of morphisms factoring through members of `S` are
closed under retracts. -/
theorem id_mem_sumFactorsThrough_of_retract {X Y : D} (r : Retract X Y)
    (hY : 𝟙 Y ∈ sumFactorsThrough S Y Y) : 𝟙 X ∈ sumFactorsThrough S X X := by
  rw [← r.retract]
  exact comp_mem_sumFactorsThrough_of_id hY r.i r.r

/-- The objects whose identity is a finite sum of morphisms factoring through members of `S` are
closed under isomorphisms. -/
theorem id_mem_sumFactorsThrough_of_iso {X Y : D} (e : X ≅ Y)
    (hY : 𝟙 Y ∈ sumFactorsThrough S Y Y) : 𝟙 X ∈ sumFactorsThrough S X X := by
  rw [← e.hom_inv_id]
  exact comp_mem_sumFactorsThrough_of_id hY e.hom e.inv

/-- The identity of a zero object is the empty sum. -/
theorem id_mem_sumFactorsThrough_of_isZero {X : D} (hX : IsZero X) :
    𝟙 X ∈ sumFactorsThrough S X X := by
  rw [hX.eq_of_src (𝟙 X) 0]
  exact zero_mem _

/-- The objects whose identity is a finite sum of morphisms factoring through members of `S` are
closed under direct sums of two objects. -/
theorem id_mem_sumFactorsThrough_of_binaryBicone {Y Z : D} (b : BinaryBicone Y Z)
    (hb : b.IsBilimit) (hY : 𝟙 Y ∈ sumFactorsThrough S Y Y)
    (hZ : 𝟙 Z ∈ sumFactorsThrough S Z Z) : 𝟙 b.pt ∈ sumFactorsThrough S b.pt b.pt := by
  rw [← IsBilimit.binary_total hb]
  exact add_mem (comp_mem_sumFactorsThrough_of_id hY b.fst b.inl)
    (comp_mem_sumFactorsThrough_of_id hZ b.snd b.inr)

/-- If the identities of the tensor products `S a ⊗ S b` are finite sums of morphisms factoring
through members of `S`, then the tensor product of two such sums is such a sum. -/
theorem tensorHom_mem_sumFactorsThrough [MonoidalCategory D] [MonoidalPreadditive D]
    (hS : ∀ a b, 𝟙 (S a ⊗ S b) ∈ sumFactorsThrough S (S a ⊗ S b) (S a ⊗ S b))
    {X Y X' Y' : D} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f ∈ sumFactorsThrough S X Y)
    (hg : g ∈ sumFactorsThrough S X' Y') :
    f ⊗ₘ g ∈ sumFactorsThrough S (X ⊗ X') (Y ⊗ Y') := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a, α, β, rfl⟩ := hf
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨b, α', β', rfl⟩ := hg
      rw [← tensorHom_comp_tensorHom]
      exact comp_mem_sumFactorsThrough_of_id (hS a b) _ _
    | zero =>
      rw [MonoidalPreadditive.tensor_zero]
      exact zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      rw [MonoidalPreadditive.tensor_add]
      exact add_mem h₁ h₂
    | neg g _ h₁ =>
      have h : (α ≫ β) ⊗ₘ (-g) = -((α ≫ β) ⊗ₘ g) := by
        rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.tensor_add, neg_add_cancel,
          MonoidalPreadditive.tensor_zero]
      rw [h]
      exact neg_mem h₁
  | zero =>
    rw [MonoidalPreadditive.zero_tensor]
    exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ =>
    rw [MonoidalPreadditive.add_tensor]
    exact add_mem h₁ h₂
  | neg f _ h₁ =>
    have h : (-f) ⊗ₘ g = -(f ⊗ₘ g) := by
      rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.add_tensor, neg_add_cancel,
        MonoidalPreadditive.zero_tensor]
    rw [h]
    exact neg_mem h₁

/-- If the identities of the tensor products `S a ⊗ S b` are finite sums of morphisms factoring
through members of `S`, then the objects whose identity is such a sum are closed under tensor
products. -/
theorem id_tensor_mem_sumFactorsThrough [MonoidalCategory D] [MonoidalPreadditive D]
    (hS : ∀ a b, 𝟙 (S a ⊗ S b) ∈ sumFactorsThrough S (S a ⊗ S b) (S a ⊗ S b))
    {X Y : D} (hX : 𝟙 X ∈ sumFactorsThrough S X X) (hY : 𝟙 Y ∈ sumFactorsThrough S Y Y) :
    𝟙 (X ⊗ Y) ∈ sumFactorsThrough S (X ⊗ Y) (X ⊗ Y) := by
  rw [← id_tensorHom_id]
  exact tensorHom_mem_sumFactorsThrough hS hX hY

/-- A finite sum of morphisms factoring through members of a finite family `S`, written as a
sum, over the members `S a`, of finitely many composites `α ≫ β` through `S a`. -/
theorem exists_sum_of_mem_sumFactorsThrough [Fintype σ] [DecidableEq σ] {X Y : D} {f : X ⟶ Y}
    (hf : f ∈ sumFactorsThrough S X Y) :
    ∃ (T : σ → Type) (_ : ∀ a, Fintype (T a)) (α : ∀ a, T a → (X ⟶ S a))
      (β : ∀ a, T a → (S a ⟶ Y)), f = ∑ a, ∑ t, α a t ≫ β a t := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a₀, α₀, β₀, rfl⟩ := hf
    refine ⟨fun a => {_u : Unit // a = a₀}, fun a => inferInstance,
      fun a t => α₀ ≫ eqToHom (congrArg S t.2.symm), fun a t => eqToHom (congrArg S t.2) ≫ β₀, ?_⟩
    rw [Finset.sum_eq_single a₀]
    · have : Unique {_u : Unit // a₀ = a₀} := ⟨⟨⟨(), rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
      rw [Fintype.sum_unique]
      simp
    · intro b _ hb
      have : IsEmpty {_u : Unit // b = a₀} := ⟨fun t => hb t.2⟩
      exact Finset.sum_of_isEmpty _
    · intro h
      exact absurd (Finset.mem_univ a₀) h
  | zero =>
    exact ⟨fun _ => Empty, fun _ => inferInstance, fun _ t => t.elim, fun _ t => t.elim, by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨T₁, _, α₁, β₁, rfl⟩ := h₁
    obtain ⟨T₂, _, α₂, β₂, rfl⟩ := h₂
    refine ⟨fun a => T₁ a ⊕ T₂ a, fun a => inferInstance, fun a => Sum.elim (α₁ a) (α₂ a),
      fun a => Sum.elim (β₁ a) (β₂ a), ?_⟩
    simp [Fintype.sum_sum_type, Finset.sum_add_distrib]
  | neg f _ h₁ =>
    obtain ⟨T, _, α, β, rfl⟩ := h₁
    refine ⟨T, inferInstance, fun a t => -α a t, β, ?_⟩
    simp [Finset.sum_neg_distrib]

end

section

variable {k : Type*} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {σ : Type*} {S : σ → D}

/-- Let `S` be a finite family of objects of a category linear over a field `k`, with scalar
endomorphisms, non-zero identities and no non-zero morphisms between distinct members. If the
identity of `X` is a sum, over the members `S a`, of finitely many composites `α ≫ β` through
`S a`, then there are morphisms `φ a i : X ⟶ S a` and `ψ a i : S a ⟶ X`, for `i < m a`, with
`ψ a i ≫ φ a j = δ_ij` and `∑ a, ∑ i, φ a i ≫ ψ a i = 𝟙 X`: the matrix of the composites
`β t ≫ α t'` is idempotent and is factored through its rank. -/
theorem exists_orthogonal_of_sum_eq_id [Fintype σ] [DecidableEq σ]
    (hS : ∀ a (f : S a ⟶ S a), ∃ c : k, f = c • 𝟙 (S a)) (hS₀ : ∀ a, 𝟙 (S a) ≠ 0)
    (hST : ∀ a b, a ≠ b → ∀ f : S a ⟶ S b, f = 0) {X : D}
    (T : σ → Type) [∀ a, Fintype (T a)] (α : ∀ a, T a → (X ⟶ S a)) (β : ∀ a, T a → (S a ⟶ X))
    (h : ∑ a, ∑ t, α a t ≫ β a t = 𝟙 X) :
    ∃ (m : σ → ℕ) (φ : ∀ a, Fin (m a) → (X ⟶ S a)) (ψ : ∀ a, Fin (m a) → (S a ⟶ X)),
      (∀ a i j, ψ a i ≫ φ a j = if i = j then 𝟙 (S a) else 0) ∧
      ∑ a, ∑ i, φ a i ≫ ψ a i = 𝟙 X := by
  classical
  choose coef hcoef using hS
  have hinj : ∀ a (x y : k), x • 𝟙 (S a) = y • 𝟙 (S a) → x = y := by
    intro a x y hxy
    by_contra hne
    have h0 : (x - y) • 𝟙 (S a) = 0 := by rw [sub_smul, hxy, sub_self]
    exact hS₀ a (by
      rw [← one_smul k (𝟙 (S a)), ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h0, smul_zero])
  -- the matrix of the composites `β t ≫ α t'`
  let c : ∀ a, Matrix (T a) (T a) k := fun a t t' => coef a (β a t ≫ α a t')
  have hcdef : ∀ a t t', β a t ≫ α a t' = c a t t' • 𝟙 (S a) := fun a t t' => hcoef a _
  -- inserting the identity of `X` between `β` and `α`
  have hmid : ∀ a (t t'' : T a),
      β a t ≫ α a t'' = ∑ t', (β a t ≫ α a t') ≫ (β a t' ≫ α a t'') := by
    intro a t t''
    calc β a t ≫ α a t'' = β a t ≫ (∑ b, ∑ t', α b t' ≫ β b t') ≫ α a t'' := by
          rw [h, Category.id_comp]
      _ = ∑ b, ∑ t', (β a t ≫ α b t') ≫ (β b t' ≫ α a t'') := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = ∑ t', (β a t ≫ α a t') ≫ (β a t' ≫ α a t'') := by
          rw [Finset.sum_eq_single a]
          · intro b _ hb
            refine Finset.sum_eq_zero fun t' _ => ?_
            rw [hST a b (Ne.symm hb) (β a t ≫ α b t'), zero_comp]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
  have hc : ∀ a, c a * c a = c a := by
    intro a
    ext t t''
    apply hinj a
    rw [← hcdef, hmid, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hcdef, hcdef, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]
  choose r u w huw hwu using fun a => Matrix.exists_mul_eq_of_mul_self_eq (c a) (hc a)
  refine ⟨r, fun a i => ∑ t, u a t i • α a t, fun a i => ∑ t, w a i t • β a t, ?_, ?_⟩
  · intro a i j
    have h1 : (∑ t, w a i t • β a t) ≫ (∑ t, u a t j • α a t) =
        (w a * c a * u a) i j • 𝟙 (S a) := by
      calc (∑ t, w a i t • β a t) ≫ (∑ t, u a t j • α a t)
          = ∑ t, ∑ t', (w a i t * c a t t' * u a t' j) • 𝟙 (S a) := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            rw [Linear.smul_comp, Linear.comp_smul, hcdef, smul_smul, smul_smul]
            congr 1
            ring
        _ = (w a * c a * u a) i j • 𝟙 (S a) := by
            rw [Matrix.mul_apply, Finset.sum_smul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun t' _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
    have h2 : w a * c a * u a = 1 := by
      rw [← huw a, Matrix.mul_assoc, Matrix.mul_assoc, hwu a, Matrix.mul_one, hwu a]
    rw [h1, h2, Matrix.one_apply]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  · have h3 : ∀ a, ∑ i, (∑ t, u a t i • α a t) ≫ (∑ t, w a i t • β a t) =
        ∑ t, ∑ t', c a t t' • (α a t ≫ β a t') := by
      intro a
      calc ∑ i, (∑ t, u a t i • α a t) ≫ (∑ t, w a i t • β a t)
          = ∑ i, ∑ t, ∑ t', (u a t i * w a i t') • (α a t ≫ β a t') := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
        _ = ∑ t, ∑ t', ∑ i, (u a t i * w a i t') • (α a t ≫ β a t') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ t, ∑ t', c a t t' • (α a t ≫ β a t') := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
            rw [← huw a, Matrix.mul_apply, Finset.sum_smul]
    have h4 : 𝟙 X = ∑ a, ∑ t, ∑ t', c a t t' • (α a t ≫ β a t') := by
      calc 𝟙 X = (∑ a, ∑ t, α a t ≫ β a t) ≫ (∑ b, ∑ t', α b t' ≫ β b t') := by
            rw [h, Category.id_comp]
        _ = ∑ a, ∑ t, ∑ b, ∑ t', α a t ≫ (β a t ≫ α b t') ≫ β b t' := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            simp only [Category.assoc]
        _ = ∑ a, ∑ t, ∑ t', c a t t' • (α a t ≫ β a t') := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun t' _ => ?_
              rw [hcdef, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
            · intro b _ hb
              refine Finset.sum_eq_zero fun t' _ => ?_
              rw [hST a b (Ne.symm hb) (β a t ≫ α b t'), zero_comp, comp_zero]
            · intro ha
              exact absurd (Finset.mem_univ a) ha
    rw [h4]
    exact Finset.sum_congr rfl fun a _ => h3 a

/-- If the identity of `X` is a finite sum of morphisms factoring through members of a finite
family `S` of objects with scalar endomorphisms and no morphisms between distinct members, then
`X` is a direct sum of copies of the members of `S`. -/
theorem exists_orthogonal_of_id_mem_sumFactorsThrough [Fintype σ] [DecidableEq σ]
    (hS : ∀ a (f : S a ⟶ S a), ∃ c : k, f = c • 𝟙 (S a)) (hS₀ : ∀ a, 𝟙 (S a) ≠ 0)
    (hST : ∀ a b, a ≠ b → ∀ f : S a ⟶ S b, f = 0) {X : D}
    (hX : 𝟙 X ∈ sumFactorsThrough S X X) :
    ∃ (m : σ → ℕ) (φ : ∀ a, Fin (m a) → (X ⟶ S a)) (ψ : ∀ a, Fin (m a) → (S a ⟶ X)),
      (∀ a i j, ψ a i ≫ φ a j = if i = j then 𝟙 (S a) else 0) ∧
      ∑ a, ∑ i, φ a i ≫ ψ a i = 𝟙 X := by
  obtain ⟨T, _, α, β, h⟩ := exists_sum_of_mem_sumFactorsThrough hX
  exact exists_orthogonal_of_sum_eq_id hS hS₀ hST T α β h.symm

/-- If the identity of `X` is a finite sum of morphisms factoring through an object `S` with
scalar endomorphisms, then `X` is a direct sum of finitely many copies of `S`. -/
theorem exists_bicone_of_id_mem_sumFactorsThrough {S : D}
    (hS : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) (hS₀ : 𝟙 S ≠ 0) {X : D}
    (hX : 𝟙 X ∈ sumFactorsThrough (fun _ : Unit => S) X X) :
    ∃ (m : ℕ) (b : Bicone fun _ : Fin m => S), b.pt = X ∧ Nonempty b.IsBilimit := by
  classical
  obtain ⟨m, φ, ψ, h2, h3⟩ := exists_orthogonal_of_id_mem_sumFactorsThrough (k := k)
    (S := fun _ : Unit => S) (fun _ f => hS f) (fun _ => hS₀)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) hX
  refine ⟨m (), { pt := X, π := φ (), ι := ψ (), ι_π := fun i j => ?_ }, rfl,
    ⟨isBilimitOfTotal _ ?_⟩⟩
  · rw [h2]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · rw [← h3]
    simp

/-- If the identity of `X` is a finite sum of morphisms factoring through one of two objects
`S₀` and `S₁` with scalar endomorphisms and no non-zero morphisms between them, then `X` is a
direct sum of finitely many copies of `S₀` and of `S₁`. -/
theorem exists_bicone_of_id_mem_sumFactorsThrough_pair {S₀ S₁ : D}
    (h₀ : ∀ f : S₀ ⟶ S₀, ∃ c : k, f = c • 𝟙 S₀) (h₁ : ∀ f : S₁ ⟶ S₁, ∃ c : k, f = c • 𝟙 S₁)
    (h₀' : 𝟙 S₀ ≠ 0) (h₁' : 𝟙 S₁ ≠ 0) (h₀₁ : ∀ f : S₀ ⟶ S₁, f = 0) (h₁₀ : ∀ f : S₁ ⟶ S₀, f = 0)
    {X : D} (hX : 𝟙 X ∈ sumFactorsThrough (fun b : Bool => cond b S₁ S₀) X X) :
    ∃ (m₀ m₁ : ℕ) (b : Bicone (Sum.elim (fun _ : Fin m₀ => S₀) (fun _ : Fin m₁ => S₁))),
      b.pt = X ∧ Nonempty b.IsBilimit := by
  classical
  obtain ⟨m, φ, ψ, h2, h3⟩ := exists_orthogonal_of_id_mem_sumFactorsThrough (k := k)
    (S := fun b : Bool => cond b S₁ S₀)
    (fun a => by cases a; exacts [h₀, h₁]) (fun a => by cases a; exacts [h₀', h₁'])
    (fun a b hab => by
      cases a <;> cases b
      · exact absurd rfl hab
      · exact h₀₁
      · exact h₁₀
      · exact absurd rfl hab) hX
  refine ⟨m false, m true,
    { pt := X
      π := fun j => match j with
        | Sum.inl i => φ false i
        | Sum.inr i => φ true i
      ι := fun j => match j with
        | Sum.inl i => ψ false i
        | Sum.inr i => ψ true i
      ι_π := fun j j' => ?_ }, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · rcases j with i | i <;> rcases j' with i' | i'
    · change ψ false i ≫ φ false i' = _
      rw [h2]
      by_cases hij : i = i'
      · subst hij
        rw [if_pos rfl, dif_pos rfl]
        rfl
      · rw [if_neg hij, dif_neg (by simpa using hij)]
        rfl
    · rw [dif_neg (by simp)]
      exact h₀₁ _
    · rw [dif_neg (by simp)]
      exact h₁₀ _
    · change ψ true i ≫ φ true i' = _
      rw [h2]
      by_cases hij : i = i'
      · subst hij
        rw [if_pos rfl, dif_pos rfl]
        rfl
      · rw [if_neg hij, dif_neg (by simpa using hij)]
        rfl
  · rw [← h3, Fintype.sum_sum_type, Fintype.sum_bool, add_comm]
    rfl

end

section

variable {T : Type u} [Category.{v} T] [Preadditive T]

/-- In a preadditive category in which idempotents split, an object has no idempotent
endomorphisms other than `0` and the identity exactly when it is not a direct sum of two non-zero
objects: in every decomposition of the object as a biproduct, one of the two summands is a zero
object. -/
theorem forall_idempotent_iff_forall_binaryBicone [IsIdempotentComplete T] (X : T) :
    (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ↔
      ∀ (Y Z : T) (b : BinaryBicone Y Z), b.IsBilimit → (b.pt ≅ X) → IsZero Y ∨ IsZero Z := by
  constructor
  · intro hX Y Z b hb φ
    have he : (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) ≫ (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) =
        φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, BinaryBicone.inl_fst_assoc]
    rcases hX _ he with h0 | h1
    · left
      have h2 : b.fst ≫ b.inl = 0 := by
        have h3 : φ.hom ≫ (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) ≫ φ.inv = 0 := by
          rw [h0, zero_comp, comp_zero]
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h3
      rw [IsZero.iff_id_eq_zero, ← b.inl_fst]
      calc b.inl ≫ b.fst = b.inl ≫ (b.fst ≫ b.inl) ≫ b.fst := by
            simp only [Category.assoc, BinaryBicone.inl_fst, BinaryBicone.inl_fst_assoc]
        _ = 0 := by rw [h2, zero_comp, comp_zero]
    · right
      have h2 : b.fst ≫ b.inl = 𝟙 b.pt := by
        have h3 : φ.hom ≫ (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) ≫ φ.inv = 𝟙 b.pt := by
          rw [h1, Category.id_comp, Iso.hom_inv_id]
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h3
      have h4 : b.snd ≫ b.inr = 0 := by
        have h5 := IsBilimit.binary_total hb
        rw [h2] at h5
        exact left_eq_add.1 h5.symm
      rw [IsZero.iff_id_eq_zero, ← b.inr_snd]
      calc b.inr ≫ b.snd = b.inr ≫ (b.snd ≫ b.inr) ≫ b.snd := by
            simp only [Category.assoc, BinaryBicone.inr_snd, BinaryBicone.inr_snd_assoc]
        _ = 0 := by rw [h4, zero_comp, comp_zero]
  · intro h e he
    obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X e he
    have he' : (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e := by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, he]
    obtain ⟨Z, j, r, hjr, hrj⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - e) he'
    have hir : i ≫ r = 0 := by
      have h1 : i ≫ e = i := by rw [← hpi, ← Category.assoc, hip, Category.id_comp]
      have h2 : (𝟙 X - e) ≫ r = r := by rw [← hrj, Category.assoc, hjr, Category.comp_id]
      calc i ≫ r = (i ≫ e) ≫ ((𝟙 X - e) ≫ r) := by rw [h1, h2]
        _ = i ≫ (e ≫ (𝟙 X - e)) ≫ r := by simp only [Category.assoc]
        _ = 0 := by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self, zero_comp, comp_zero]
    have hjp : j ≫ p = 0 := by
      have h3 : j ≫ (𝟙 X - e) = j := by rw [← hrj, ← Category.assoc, hjr, Category.id_comp]
      have h4 : e ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
      calc j ≫ p = (j ≫ (𝟙 X - e)) ≫ (e ≫ p) := by rw [h3, h4]
        _ = j ≫ ((𝟙 X - e) ≫ e) ≫ p := by simp only [Category.assoc]
        _ = 0 := by rw [Preadditive.sub_comp, Category.id_comp, he, sub_self, zero_comp, comp_zero]
    let b : BinaryBicone Y Z :=
      { pt := X, fst := p, snd := r, inl := i, inr := j
        inl_fst := hip, inl_snd := hir, inr_fst := hjp, inr_snd := hjr }
    have hb : b.IsBilimit := isBinaryBilimitOfTotal b (by
      change p ≫ i + r ≫ j = 𝟙 X
      rw [hpi, hrj]
      abel)
    rcases h Y Z b hb (Iso.refl X) with hY | hZ
    · left
      rw [← hpi, hY.eq_of_tgt p 0, zero_comp]
    · right
      have h0 : 𝟙 X - e = 0 := by rw [← hrj, hZ.eq_of_tgt r 0, zero_comp]
      exact (sub_eq_zero.1 h0).symm

/-- A simple object that is a direct sum of a finite family of objects is isomorphic to one of
the summands. -/
theorem exists_iso_of_simple_of_isBilimit {J : Type*} [Fintype J] {S : J → T} (b : Bicone S)
    (hb : b.IsBilimit) [Simple b.pt] : ∃ j, Nonempty (S j ≅ b.pt) := by
  classical
  have htot := IsBilimit.total hb
  obtain ⟨j, hj⟩ : ∃ j, b.ι j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine id_nonzero b.pt ?_
    rw [← htot]
    exact Finset.sum_eq_zero fun j _ => by rw [hcon j, comp_zero]
  have : Mono (b.ι j) := (SplitMono.mk (b.π j) (bicone_ι_π_self b j)).mono
  have := isIso_of_mono_of_nonzero hj
  exact ⟨j, ⟨asIso (b.ι j)⟩⟩

/-- An object of a category linear over a field all of whose endomorphisms are scalar multiples
of the identity has no idempotent endomorphisms other than `0` and the identity. -/
theorem eq_zero_or_eq_id_of_forall_eq_smul_id {k : Type*} [Field k] [Linear k T] {X : T}
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (e : X ⟶ X) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 X := by
  obtain ⟨c, rfl⟩ := hX e
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at he
  by_cases h1 : 𝟙 X = 0
  · left
    rw [h1, smul_zero]
  · have hc : c * c = c := by
      by_contra hne
      have h0 : (c * c - c) • 𝟙 X = 0 := by rw [sub_smul, he, sub_self]
      exact h1 ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne))
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h0 | h0
    · left
      rw [h0, zero_smul]
    · right
      rw [h0, one_smul]

end

section

open Polynomial in
/-- In a finite-dimensional algebra over an algebraically closed field whose only idempotents
are `0` and `1`, every element is the sum of a scalar and a nilpotent element. -/
theorem _root_.exists_isNilpotent_sub_algebraMap_of_isIdempotentElem {k E : Type*} [Field k]
    [IsAlgClosed k] [Ring E] [Algebra k E] [FiniteDimensional k E] [Nontrivial E]
    (hE : ∀ e : E, IsIdempotentElem e → e = 0 ∨ e = 1) (h : E) :
    ∃ c : k, IsNilpotent (h - algebraMap k E c) := by
  have hint : IsIntegral k h := Algebra.IsIntegral.isIntegral h
  have hp0 : minpoly k h ≠ 0 := minpoly.ne_zero hint
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly k h) (minpoly.degree_pos hint).ne'
  obtain ⟨r, hr1, hr2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k h) hp0 c
  have ha : 0 < (minpoly k h).rootMultiplicity c := (rootMultiplicity_pos hp0).2 hc
  generalize (minpoly k h).rootMultiplicity c = a at hr1 ha
  obtain ⟨u, v, huv⟩ : IsCoprime ((X - C c) ^ a) r :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 hr2).pow_left
  -- the idempotent `(v * r) (h)`, complementary to `(u * (X - c) ^ a) (h)`
  have hur : aeval h (u * (X - C c) ^ a) * aeval h (v * r) = 0 := by
    rw [← map_mul]
    have e1 : u * (X - C c) ^ a * (v * r) = u * v * minpoly k h := by rw [hr1]; ring
    rw [e1, map_mul, minpoly.aeval, mul_zero]
  have hsum : aeval h (u * (X - C c) ^ a) + aeval h (v * r) = 1 := by
    rw [← map_add, huv, map_one]
  have he : aeval h (v * r) * aeval h (v * r) = aeval h (v * r) := by
    have h1 : aeval h (v * r) =
        (aeval h (u * (X - C c) ^ a) + aeval h (v * r)) * aeval h (v * r) := by
      rw [hsum, one_mul]
    rw [add_mul, hur, zero_add] at h1
    exact h1.symm
  rcases hE _ he with h0 | h1
  · -- the idempotent is `0`: then `r (h) = 0`, against the minimality of the polynomial
    exfalso
    rw [h0, add_zero] at hsum
    have h2 : aeval h r = 0 := by
      have e2 : u * (X - C c) ^ a * r = u * minpoly k h := by rw [hr1]; ring
      calc aeval h r = aeval h (u * (X - C c) ^ a) * aeval h r := by rw [hsum, one_mul]
        _ = 0 := by rw [← map_mul, e2, map_mul, minpoly.aeval, mul_zero]
    have h3 : minpoly k h ∣ r := minpoly.dvd k h h2
    exact hr2 ((dvd_pow_self _ ha.ne').trans ((Dvd.intro _ hr1.symm).trans h3))
  · -- the idempotent is `1`: then `(h - c) ^ a = 0`
    refine ⟨c, a, ?_⟩
    have e3 : (X - C c) ^ a * (v * r) = v * minpoly k h := by rw [hr1]; ring
    calc (h - algebraMap k E c) ^ a = aeval h ((X - C c) ^ a) := by simp
      _ = aeval h ((X - C c) ^ a) * aeval h (v * r) := by rw [h1, mul_one]
      _ = 0 := by rw [← map_mul, e3, map_mul, minpoly.aeval, mul_zero]

variable {k : Type*} [Field k] [IsAlgClosed k] {T : Type u} [Category.{v} T] [Preadditive T]
  [Linear k T]

/-- In a linear category over an algebraically closed field, every endomorphism of an object
with finite-dimensional endomorphism algebra, non-zero identity and no idempotent endomorphisms
other than `0` and the identity is the sum of a scalar and a nilpotent endomorphism. -/
theorem exists_isNilpotent_sub_smul_id {X : T} [Module.Finite k (X ⟶ X)] (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) (h : X ⟶ X) :
    ∃ c : k, IsNilpotent (show End X from h - c • 𝟙 X) := by
  have : Module.Finite k (End X) := ‹Module.Finite k (X ⟶ X)›
  have : Nontrivial (End X) := ⟨⟨𝟙 X, 0, hX₀⟩⟩
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_algebraMap_of_isIdempotentElem (k := k) (E := End X)
    (fun e he => hX e he) (show End X from h)
  refine ⟨c, ?_⟩
  have e1 : algebraMap k (End X) c = c • 𝟙 X := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [e1] at hc
  exact hc

/-- A morphism `f : X ⟶ Y` between objects with no idempotent endomorphisms other than `0` and
the identity, where the identity of `X` is not zero, is an isomorphism, or else `f ≫ g` is
nilpotent for every `g : Y ⟶ X`. -/
theorem isIso_or_isNilpotent_comp {X Y : T} [Module.Finite k (X ⟶ X)] (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (hY : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsIso f ∨ IsNilpotent (show End X from f ≫ g) := by
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul_id (k := k) hX₀ hX (f ≫ g)
  by_cases hc0 : c = 0
  · right
    rw [hc0, zero_smul, sub_zero] at hc
    exact hc
  left
  -- `f ≫ g` is a non-zero scalar plus a nilpotent endomorphism, so it is invertible
  have hu : IsUnit (show End X from f ≫ g) := by
    have h1 : IsUnit (algebraMap k (End X) c) := (IsUnit.mk0 c hc0).map (algebraMap k (End X))
    have e1 : algebraMap k (End X) c = c • 𝟙 X := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    have h2 := hc.isUnit_add_left_of_commute h1 (Algebra.commute_algebraMap_right c _)
    rw [e1] at h2
    have e2 : (show End X from c • 𝟙 X + (f ≫ g - c • 𝟙 X)) = f ≫ g := by
      change c • 𝟙 X + (f ≫ g - c • 𝟙 X) = f ≫ g
      abel
    rw [← e2]
    exact h2
  obtain ⟨⟨u, w, huw, hwu⟩, rfl : u = f ≫ g⟩ := hu
  have hfr : f ≫ g ≫ w = 𝟙 X := by
    have h3 : (f ≫ g) ≫ w = 𝟙 X := hwu
    rwa [Category.assoc] at h3
  -- `g ≫ w` is a retraction of `f`, and the idempotent `(g ≫ w) ≫ f` of `Y` is the identity
  have hid : ((g ≫ w) ≫ f) ≫ ((g ≫ w) ≫ f) = (g ≫ w) ≫ f := by
    simp only [Category.assoc, reassoc_of% hfr]
  rcases hY _ hid with h0 | h1
  · exfalso
    apply hX₀
    have h3 : f = 0 := by
      calc f = (f ≫ g ≫ w) ≫ f := by rw [hfr, Category.id_comp]
        _ = f ≫ ((g ≫ w) ≫ f) := by simp only [Category.assoc]
        _ = 0 := by rw [h0, comp_zero]
    rw [← hfr, h3, zero_comp]
  · exact ⟨g ≫ w, hfr, h1⟩

variable {D : Type*} [Category D] [Preadditive D] (F : T ⥤ D) (tr : ∀ X : T, (X ⟶ X) →ₗ[k] k)

/-- Let `tr` be a family of linear forms on the endomorphism algebras of a linear category that
vanish on nilpotent endomorphisms, and let `F` be a functor that kills the morphisms `f` with
`tr (f ≫ g) = 0` for all `g`. Then `F` kills every morphism that is not an isomorphism between
two objects with no idempotent endomorphisms other than `0` and the identity. -/
theorem map_eq_zero_of_not_isIso
    (hnil : ∀ (X : T) (ν : End X), IsNilpotent ν → tr X ν = 0)
    (hker : ∀ {X Y : T} (f : X ⟶ Y), F.map f = 0 ↔ ∀ g : Y ⟶ X, tr X (f ≫ g) = 0)
    {X Y : T} [Module.Finite k (X ⟶ X)] (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (hY : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) (f : X ⟶ Y) (hf : ¬ IsIso f) :
    F.map f = 0 :=
  (hker f).2 fun g =>
    hnil X _ ((isIso_or_isNilpotent_comp (k := k) hX₀ hX hY f g).resolve_left hf)

/-- In the situation of `CategoryTheory.map_eq_zero_of_not_isIso`, if `F` is linear and full,
every endomorphism of the image of an object with non-zero identity and no idempotent
endomorphisms other than `0` and the identity is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_map_obj [Linear k D] [F.Additive] [F.Linear k]
    (hnil : ∀ (X : T) (ν : End X), IsNilpotent ν → tr X ν = 0)
    (hker : ∀ {X Y : T} (f : X ⟶ Y), F.map f = 0 ↔ ∀ g : Y ⟶ X, tr X (f ≫ g) = 0)
    (hfull : ∀ X Y : T, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))
    {X : T} [Module.Finite k (X ⟶ X)] (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) (φ : F.obj X ⟶ F.obj X) :
    ∃ c : k, φ = c • 𝟙 (F.obj X) := by
  obtain ⟨h, rfl⟩ := hfull X X φ
  obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul_id (k := k) hX₀ hX h
  refine ⟨c, ?_⟩
  -- the nilpotent part of `h` is not an isomorphism
  have hni : ¬ IsIso (h - c • 𝟙 X) := by
    intro hiso
    obtain ⟨N, hN⟩ := hc
    have h1 : IsUnit (show End X from h - c • 𝟙 X) := (isUnit_iff_isIso _).2 hiso
    have h2 := h1.pow N
    rw [hN] at h2
    exact hX₀ (isUnit_zero_iff.1 h2).symm
  have h0 := map_eq_zero_of_not_isIso F tr hnil hker hX₀ hX hX (h - c • 𝟙 X) hni
  rw [F.map_sub, F.map_smul, F.map_id, sub_eq_zero] at h0
  exact h0

/-- In the situation of `CategoryTheory.map_eq_zero_of_not_isIso`, the functor `F` kills the
identity of an object `X` with non-zero identity and no idempotent endomorphisms other than `0`
and the identity exactly when `tr (𝟙 X) = 0`. -/
theorem map_id_eq_zero_iff
    (hnil : ∀ (X : T) (ν : End X), IsNilpotent ν → tr X ν = 0)
    (hker : ∀ {X Y : T} (f : X ⟶ Y), F.map f = 0 ↔ ∀ g : Y ⟶ X, tr X (f ≫ g) = 0)
    {X : T} [Module.Finite k (X ⟶ X)] (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) :
    F.map (𝟙 X) = 0 ↔ tr X (𝟙 X) = 0 := by
  constructor
  · intro h
    have h1 := (hker (𝟙 X)).1 h (𝟙 X)
    rwa [Category.comp_id] at h1
  · intro h
    refine (hker _).2 fun g => ?_
    obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul_id (k := k) hX₀ hX g
    have h1 : tr X (g - c • 𝟙 X) = 0 := hnil X _ hc
    rw [map_sub, map_smul, h, smul_zero, sub_zero] at h1
    rw [Category.id_comp]
    exact h1

end

end CategoryTheory
