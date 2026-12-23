import Canon.Subfactor.BimodCat
import Canon.Subfactor.InnerProductBimodule
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Complex.Basic

/-!
# Inner products with values in the algebra on a bimodule

Let `A` be a complex algebra with an involution. An inner product on an `A`-`A`-bimodule `X` is a
map `⟨·, ·⟩ : X × X → A` which is additive and right `A`-linear in its second variable, hermitian
(`⟨x, y⟩⋆ = ⟨y, x⟩`), compatible with the left action (`⟨a x, y⟩ = ⟨x, a⋆ y⟩`), and which has a
finite frame: elements `u i` of `X` with `x = ∑ u i ⟨u i, x⟩` for all `x`. Such bimodules are the
algebraic counterpart of the bimodules of finite type over a factor of type II₁ with their Hilbert
space structure. The frame makes the inner product non-degenerate, and definite when the
involution of `A` is definite, because `⟨x, x⟩ = ∑ ⟨u i, x⟩⋆ ⟨u i, x⟩`.

Every map of bimodules between two bimodules with inner products has an adjoint, which is again a
map of bimodules; the adjoint is conjugate linear, reverses composition, is an involution and,
when the involution of `A` is definite, is positive.

## Main definitions

* `Subfactor.IsStarDefinite A`: a finite sum `∑ a⋆ a` in `A` vanishes only if every `a` does.
* `Subfactor.BimodPairing.mk`: the inner product with given values that satisfy the laws.
* `Subfactor.BimodPairing.Frame φ`: a finite frame of the inner product `φ`.
* `Subfactor.BimodPairing.adjoint φ ψ f`: the adjoint of a map of bimodules.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

section Actions

variable {A : Type u} [Ring A] [Algebra ℂ A] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- The left and the right action on a bimodule commute. -/
theorem bimodTensor.lsmul_rsmul_comm (a b : A) (x : X) :
    (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • (((1 : A) ⊗ₜ[ℂ] op b) • x) =
      ((1 : A) ⊗ₜ[ℂ] op b) • ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) := by
  rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]

/-- The action of `a ⊗ₜ b` is the right action of `b` followed by the left action of `a`. -/
theorem bimodTensor.tmul_smul (a : A) (b : Aᵐᵒᵖ) (x : X) :
    (a ⊗ₜ[ℂ] b) • x = (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • (((1 : A) ⊗ₜ[ℂ] b) • x) := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Two left actions compose to the left action of the product. -/
theorem bimodTensor.lsmul_lsmul (a b : A) (x : X) :
    (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • ((b ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) = ((a * b) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- Two right actions compose to the right action of the product. -/
theorem bimodTensor.rsmul_rsmul (a b : A) (x : X) :
    ((1 : A) ⊗ₜ[ℂ] op b) • (((1 : A) ⊗ₜ[ℂ] op a) • x) = ((1 : A) ⊗ₜ[ℂ] op (a * b)) • x := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← op_mul]

/-- A scalar acts on a bimodule as the right action of its image in the algebra. -/
theorem bimodTensor.base_smul_eq_rsmul (c : ℂ) (x : X) :
    c • x = ((1 : A) ⊗ₜ[ℂ] op (algebraMap ℂ A c)) • x := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, op_smul, op_one]

/-- The class of a pure tensor is additive in its first variable. -/
theorem bimodTensor.tmul_sum_left {Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} {ι : Type*} (s : Finset ι)
    (x : ι → X) (y : Y) :
    bimodTensor.tmul (∑ i ∈ s, x i) y = ∑ i ∈ s, bimodTensor.tmul (x i) y :=
  map_sum (AddMonoidHom.mk' (fun x => bimodTensor.tmul x y)
    (fun a b => bimodTensor.add_tmul a b y)) x s

/-- The class of a pure tensor is additive in its second variable. -/
theorem bimodTensor.tmul_sum_right {Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} {ι : Type*} (s : Finset ι)
    (x : X) (y : ι → Y) :
    bimodTensor.tmul x (∑ i ∈ s, y i) = ∑ i ∈ s, bimodTensor.tmul x (y i) :=
  map_sum (AddMonoidHom.mk' (fun y => bimodTensor.tmul x y)
    (fun a b => bimodTensor.tmul_add x a b)) y s

end Actions

/-- The involution of `A` is definite: a finite sum of elements `a⋆ a` vanishes only when every
`a` vanishes. Algebras of operators on a Hilbert space that are closed under adjoints have this
property. -/
class IsStarDefinite (A : Type*) [NonUnitalNonAssocSemiring A] [Star A] : Prop where
  eq_zero_of_sum_star_mul_self {ι : Type} [Fintype ι] (a : ι → A)
    (h : ∑ i, star (a i) * a i = 0) (i : ι) : a i = 0

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

namespace BimodPairing

variable {X Y Z : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- The inner product with the values `toFun x y`, for a map `toFun` that satisfies the laws of
an inner product with a finite frame. -/
def mk (toFun : X → X → A)
    (map_add_right' : ∀ x y z, toFun x (y + z) = toFun x y + toFun x z)
    (map_rsmul_right' : ∀ x y (a : A), toFun x (((1 : A) ⊗ₜ[ℂ] op a) • y) = toFun x y * a)
    (star_apply' : ∀ x y, star (toFun x y) = toFun y x)
    (map_lsmul_left' : ∀ (a : A) x y,
      toFun ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) y = toFun x ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y))
    (exists_frame' : ∃ (ι : Type) (_ : Fintype ι) (u : ι → X),
      ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (toFun (u i) x)) • u i = x) : BimodPairing X :=
  ⟨toFun, map_add_right', map_rsmul_right', star_apply', map_lsmul_left', exists_frame'⟩

variable (φ : BimodPairing X) (ψ : BimodPairing Y) (χ : BimodPairing Z)

/-- The inner product is additive in its second variable. -/
theorem map_add_right (x y z : X) : φ x (y + z) = φ x y + φ x z :=
  φ.2.1 x y z

/-- The inner product is right `A`-linear in its second variable: `⟨x, y a⟩ = ⟨x, y⟩ a`. -/
theorem map_rsmul_right (x y : X) (a : A) : φ x (((1 : A) ⊗ₜ[ℂ] op a) • y) = φ x y * a :=
  φ.2.2.1 x y a

/-- The inner product is hermitian: `⟨x, y⟩⋆ = ⟨y, x⟩`. -/
theorem star_apply (x y : X) : star (φ x y) = φ y x :=
  φ.2.2.2.1 x y

/-- The left action passes to the other side of the inner product as the adjoint:
`⟨a x, y⟩ = ⟨x, a⋆ y⟩`. -/
theorem map_lsmul_left (a : A) (x y : X) :
    φ ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) y = φ x ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y) :=
  φ.2.2.2.2.1 a x y

/-- The inner product has a finite frame: finitely many elements `u i` of `X` with
`x = ∑ u i ⟨u i, x⟩` for every `x`. -/
theorem exists_frame : ∃ (ι : Type) (_ : Fintype ι) (u : ι → X),
    ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i = x :=
  φ.2.2.2.2.2

/-- The inner product is additive in its first variable. -/
theorem map_add_left (x y z : X) : φ (x + y) z = φ x z + φ y z := by
  rw [← φ.star_apply z, φ.map_add_right, star_add, φ.star_apply, φ.star_apply]

/-- The inner product is conjugate `A`-linear in its first variable: `⟨x a, y⟩ = a⋆ ⟨x, y⟩`. -/
theorem map_rsmul_left (x y : X) (a : A) :
    φ (((1 : A) ⊗ₜ[ℂ] op a) • x) y = star a * φ x y := by
  rw [← φ.star_apply y, φ.map_rsmul_right, star_mul, φ.star_apply]

/-- The inner product with the element `(a ⊗ₜ b) • x` in the first variable. -/
theorem map_tmul_smul_left (a : A) (b : Aᵐᵒᵖ) (x y : X) :
    φ ((a ⊗ₜ[ℂ] b) • x) y = star b.unop * φ x ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y) := by
  rw [bimodTensor.tmul_smul, φ.map_lsmul_left, ← op_unop b, φ.map_rsmul_left, op_unop]

/-- The inner product with a fixed first variable, as an additive map. -/
def right (x : X) : X →+ A :=
  AddMonoidHom.mk' (φ x) (φ.map_add_right x)

/-- The additive map `φ.right x` is `y ↦ ⟨x, y⟩`. -/
@[simp] theorem right_apply (x y : X) : φ.right x y = φ x y := rfl

/-- The inner product with a fixed second variable, as an additive map. -/
def left (y : X) : X →+ A :=
  AddMonoidHom.mk' (fun x => φ x y) (fun x x' => φ.map_add_left x x' y)

/-- The additive map `φ.left y` is `x ↦ ⟨x, y⟩`. -/
@[simp] theorem left_apply (x y : X) : φ.left y x = φ x y := rfl

/-- The inner product with zero in the second variable vanishes. -/
theorem map_zero_right (x : X) : φ x 0 = 0 := map_zero (φ.right x)

/-- The inner product with zero in the first variable vanishes. -/
theorem map_zero_left (y : X) : φ 0 y = 0 := map_zero (φ.left y)

/-- The inner product commutes with negation in the second variable. -/
theorem map_neg_right (x y : X) : φ x (-y) = -φ x y := map_neg (φ.right x) y

/-- The inner product commutes with negation in the first variable. -/
theorem map_neg_left (x y : X) : φ (-x) y = -φ x y := map_neg (φ.left y) x

/-- The inner product commutes with differences in the second variable. -/
theorem map_sub_right (x y z : X) : φ x (y - z) = φ x y - φ x z := map_sub (φ.right x) y z

/-- The inner product commutes with finite sums in the second variable. -/
theorem map_sum_right {ι : Type*} (s : Finset ι) (x : X) (y : ι → X) :
    φ x (∑ i ∈ s, y i) = ∑ i ∈ s, φ x (y i) := map_sum (φ.right x) y s

/-- The inner product commutes with finite sums in the first variable. -/
theorem map_sum_left {ι : Type*} (s : Finset ι) (x : ι → X) (y : X) :
    φ (∑ i ∈ s, x i) y = ∑ i ∈ s, φ (x i) y := map_sum (φ.left y) x s

/-- The inner product is linear over the scalars in its second variable. -/
theorem map_smul_right (c : ℂ) (x y : X) : φ x (c • y) = c • φ x y := by
  rw [bimodTensor.base_smul_eq_rsmul, φ.map_rsmul_right, Algebra.smul_def, Algebra.commutes]

/-- The inner product is conjugate linear over the scalars in its first variable. -/
theorem map_smul_left [StarModule ℂ A] (c : ℂ) (x y : X) : φ (c • x) y = star c • φ x y := by
  rw [← φ.star_apply y, φ.map_smul_right, star_smul, φ.star_apply]

/-- A finite frame of an inner product `φ` on `X`: finitely many elements `u i` of `X` with
`x = ∑ u i ⟨u i, x⟩` for every `x`. -/
structure Frame (φ : BimodPairing X) where
  /-- The number of elements of the frame. -/
  n : ℕ
  /-- The elements of the frame. -/
  u : Fin n → X
  sum_eq : ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i = x

/-- Every inner product has a frame indexed by some `Fin n`. -/
theorem nonempty_frame : Nonempty φ.Frame := by
  obtain ⟨ι, hι, u, hu⟩ := φ.exists_frame
  exact ⟨⟨Fintype.card ι, fun i => u ((Fintype.equivFin ι).symm i), fun x =>
    (Equiv.sum_comp (Fintype.equivFin ι).symm
      (fun i => ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i)).trans (hu x)⟩⟩

/-- A frame of an inner product. -/
noncomputable def frame : φ.Frame :=
  Classical.choice φ.nonempty_frame

/-- An element is determined by the inner products of all elements with it. -/
theorem ext_right {x x' : X} (h : ∀ y, φ y x = φ y x') : x = x' := by
  rw [← φ.frame.sum_eq x, ← φ.frame.sum_eq x']
  simp only [h]

/-- An element is determined by its inner products with all elements. -/
theorem ext_left {x x' : X} (h : ∀ y, φ x y = φ x' y) : x = x' :=
  φ.ext_right fun y => by rw [← φ.star_apply x, h, φ.star_apply]

/-- The inner product of an element with itself is a sum of elements `a⋆ a`, one for each element
of a frame. -/
theorem self_eq_sum (F : φ.Frame) (x : X) :
    φ x x = ∑ i, star (φ (F.u i) x) * φ (F.u i) x :=
  calc φ x x = φ (∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (F.u i) x)) • F.u i) x := by rw [F.sum_eq]
    _ = ∑ i, star (φ (F.u i) x) * φ (F.u i) x := by
      rw [φ.map_sum_left]
      exact Finset.sum_congr rfl fun i _ => φ.map_rsmul_left _ _ _

section Definite

variable [IsStarDefinite A]

/-- When the involution of `A` is definite, a finite sum `∑ ⟨x i, x i⟩` of inner products on
several bimodules vanishes only when every `x i` vanishes. -/
theorem eq_zero_of_sum_self_eq_zero' {ι : Type} [Fintype ι]
    {X : ι → ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : ∀ i, BimodPairing (X i)) (x : ∀ i, X i)
    (h : ∑ i, φ i (x i) (x i) = 0) (i : ι) : x i = 0 := by
  have h' : ∑ p : (Σ i, Fin (φ i).frame.n),
      star (φ p.1 ((φ p.1).frame.u p.2) (x p.1)) * φ p.1 ((φ p.1).frame.u p.2) (x p.1) = 0 := by
    rw [Fintype.sum_sigma, ← h]
    exact Finset.sum_congr rfl fun i _ => ((φ i).self_eq_sum (φ i).frame (x i)).symm
  have h0 : ∀ j, φ i ((φ i).frame.u j) (x i) = 0 := fun j =>
    IsStarDefinite.eq_zero_of_sum_star_mul_self
      (fun p : (Σ i, Fin (φ i).frame.n) => φ p.1 ((φ p.1).frame.u p.2) (x p.1)) h' ⟨i, j⟩
  rw [← (φ i).frame.sum_eq (x i)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h0 j, op_zero, TensorProduct.tmul_zero]
  exact zero_smul (A ⊗[ℂ] Aᵐᵒᵖ) ((φ i).frame.u j)

/-- When the involution of `A` is definite, a finite sum `∑ ⟨x i, x i⟩` vanishes only when every
`x i` vanishes. -/
theorem eq_zero_of_sum_self_eq_zero {ι : Type} [Fintype ι] (x : ι → X)
    (h : ∑ i, φ (x i) (x i) = 0) (i : ι) : x i = 0 :=
  eq_zero_of_sum_self_eq_zero' (fun _ => φ) x h i

/-- When the involution of `A` is definite, the inner product is definite. -/
theorem eq_zero_of_self_eq_zero {x : X} (h : φ x x = 0) : x = 0 :=
  φ.eq_zero_of_sum_self_eq_zero (fun _ : Unit => x) (by simpa using h) ()

end Definite

section Adjoint

/-- Every map of bimodules has an adjoint for given inner products. -/
theorem exists_adjoint (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, ∀ (y : Y) (x : X), φ (g.hom y) x = ψ y (f.hom x) := by
  obtain ⟨ι, _, u, hu⟩ := φ.exists_frame
  let g₀ : Y →+ X := AddMonoidHom.mk'
    (fun y => ∑ i, ((1 : A) ⊗ₜ[ℂ] op (ψ (f.hom (u i)) y)) • u i) (fun y y' => by
      simp only [ψ.map_add_right, op_add, TensorProduct.tmul_add, add_smul,
        Finset.sum_add_distrib])
  have key : ∀ (y : Y) (x : X), φ (g₀ y) x = ψ y (f.hom x) := by
    intro y x
    have h1 : φ (g₀ y) x = ∑ i, ψ y (((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • f.hom (u i)) := by
      show φ (∑ i, ((1 : A) ⊗ₜ[ℂ] op (ψ (f.hom (u i)) y)) • u i) x = _
      rw [φ.map_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [φ.map_rsmul_left, ψ.star_apply, ψ.map_rsmul_right]
    rw [h1, ← ψ.map_sum_right]
    refine congrArg (ψ y) ?_
    conv_rhs => rw [← hu x, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul f.hom _ _).symm
  refine ⟨bimodTensor.homOfPure g₀ fun a b y => φ.ext_left fun x => ?_, key⟩
  rw [key, φ.map_tmul_smul_left, key, ψ.map_tmul_smul_left, map_smul]

/-- The adjoint of a map of bimodules for given inner products: the map `g` with
`⟨g y, x⟩ = ⟨y, f x⟩`. -/
noncomputable def adjoint (f : X ⟶ Y) : Y ⟶ X :=
  Classical.choose (exists_adjoint φ ψ f)

/-- The defining property of the adjoint: `⟨f† y, x⟩ = ⟨y, f x⟩`. -/
theorem adjoint_apply_left (f : X ⟶ Y) (y : Y) (x : X) :
    φ ((adjoint φ ψ f).hom y) x = ψ y (f.hom x) :=
  Classical.choose_spec (exists_adjoint φ ψ f) y x

/-- The defining property of the adjoint, with the adjoint on the right: `⟨x, f† y⟩ = ⟨f x, y⟩`. -/
theorem adjoint_apply_right (f : X ⟶ Y) (x : X) (y : Y) :
    φ x ((adjoint φ ψ f).hom y) = ψ (f.hom x) y := by
  rw [← φ.star_apply, adjoint_apply_left, ψ.star_apply]

variable {φ ψ} in
/-- The adjoint is the only map `g` with `⟨g y, x⟩ = ⟨y, f x⟩`. -/
theorem eq_adjoint {f : X ⟶ Y} {g : Y ⟶ X}
    (h : ∀ (y : Y) (x : X), φ (g.hom y) x = ψ y (f.hom x)) : g = adjoint φ ψ f := by
  ext y
  exact φ.ext_left fun x => by rw [h, adjoint_apply_left]

/-- The adjoint of the identity is the identity. -/
theorem adjoint_id : adjoint φ φ (𝟙 X) = 𝟙 X :=
  (eq_adjoint fun _ _ => rfl).symm

/-- The adjoint reverses composition. -/
theorem adjoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint φ χ (f ≫ g) = adjoint ψ χ g ≫ adjoint φ ψ f :=
  (eq_adjoint fun z x => by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, adjoint_apply_left, adjoint_apply_left,
      ModuleCat.hom_comp, LinearMap.comp_apply]).symm

/-- The adjoint of the adjoint of a map is the map. -/
theorem adjoint_adjoint (f : X ⟶ Y) : adjoint ψ φ (adjoint φ ψ f) = f :=
  (eq_adjoint fun x y => by rw [adjoint_apply_right]).symm

/-- The adjoint is additive. -/
theorem adjoint_add (f g : X ⟶ Y) : adjoint φ ψ (f + g) = adjoint φ ψ f + adjoint φ ψ g :=
  (eq_adjoint fun y x => by
    rw [ModuleCat.hom_add, LinearMap.add_apply, φ.map_add_left, adjoint_apply_left,
      adjoint_apply_left, ModuleCat.hom_add, LinearMap.add_apply, ψ.map_add_right]).symm

/-- The adjoint is conjugate linear over the scalars. -/
theorem adjoint_smul [StarModule ℂ A] (c : ℂ) (f : X ⟶ Y) :
    adjoint φ ψ (c • f) = star c • adjoint φ ψ f :=
  (eq_adjoint fun y x => by
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, φ.map_smul_left, star_star, adjoint_apply_left,
      ModuleCat.hom_smul, LinearMap.smul_apply, ψ.map_smul_right]).symm

/-- When the involution of `A` is definite, the adjoint is positive: a map `f` with `f f† = 0`
vanishes. -/
theorem eq_zero_of_adjoint_comp_self [IsStarDefinite A] (f : X ⟶ Y)
    (h : adjoint φ ψ f ≫ f = 0) : f = 0 := by
  have h0 : adjoint φ ψ f = 0 := by
    ext y
    refine φ.eq_zero_of_self_eq_zero ?_
    rw [adjoint_apply_left, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
    exact ψ.map_zero_right y
  rw [← adjoint_adjoint φ ψ f, h0]
  exact (eq_adjoint fun x y => by
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ψ.map_zero_left,
      φ.map_zero_right]).symm

/-- When the involution of `A` is definite, the adjoint is positive: two maps `f` and `g` of
bimodules with `f† f + g† g = 0` vanish. -/
theorem eq_zero_of_comp_adjoint_add_comp_adjoint [IsStarDefinite A] (f : X ⟶ Y) (χ : BimodPairing Z)
    (g : X ⟶ Z) (h : f ≫ adjoint φ ψ f + g ≫ adjoint φ χ g = 0) : f = 0 := by
  ext x
  refine eq_zero_of_sum_self_eq_zero' (ι := Bool) (X := fun t => bif t then Y else Z)
    (fun t => match t with | true => ψ | false => χ)
    (fun t => match t with | true => f.hom x | false => g.hom x) ?_ true
  rw [Fintype.sum_bool]
  change ψ _ _ + χ _ _ = 0
  rw [← adjoint_apply_left φ, ← adjoint_apply_left φ, ← map_add_left]
  exact (congrArg (fun k : X ⟶ X => φ (k.hom x) x) h).trans (φ.map_zero_left x)

/-- An isomorphism of bimodules that preserves the inner products is unitary: its adjoint is its
inverse. -/
theorem adjoint_of_isometry (e : X ≅ Y)
    (h : ∀ x x' : X, ψ (e.hom.hom x) (e.hom.hom x') = φ x x') : adjoint φ ψ e.hom = e.inv :=
  (eq_adjoint fun y x => by
    rw [← h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]).symm

end Adjoint

end BimodPairing

end Subfactor
