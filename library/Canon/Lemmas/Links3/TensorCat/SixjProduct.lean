/-
Linear maps into and out of the tensor products of a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The summands of a tensor product of families

The tensor product `A ⊗ B` of two families over a system of 6j-symbols is at the label `c` the
direct sum of a copy of `A_a ⊗ B_b` for each basic splitting of `c` into `a` and `b`. This file
names the inclusions of the summands and the linear maps given on the summands, and shows that a
linear map out of a product of two, three or four families is determined by its values on pure
tensors.
-/

open CategoryTheory TensorProduct DirectSum

universe u w

noncomputable section

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- The inclusion of the summand `A_a ⊗ B_b` of `(A ⊗ B)_c` at a basic splitting `ξ` of `c` into
`a` and `b`. -/
def split {A B : D.Cat} {a b c : M} (ξ : D.V a b c) :
    A.space a ⊗[k] B.space b →ₗ[k] (tensorObj A B).space c :=
  DirectSum.lof k (Σ a b, D.V a b c) (fun p => A.space p.1 ⊗[k] B.space p.2.1) ⟨a, b, ξ⟩

/-- The linear map out of `(A ⊗ B)_c` with given restrictions to the summands `A_a ⊗ B_b`. -/
def desc {A B : D.Cat} {c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    (φ : ∀ a b : M, D.V a b c → A.space a ⊗[k] B.space b →ₗ[k] N) :
    (tensorObj A B).space c →ₗ[k] N :=
  DirectSum.toModule k (Σ a b, D.V a b c) N fun p => φ p.1 p.2.1 p.2.2

/-- The map with given restrictions has these restrictions. -/
theorem desc_split {A B : D.Cat} {a b c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    (φ : ∀ a b : M, D.V a b c → A.space a ⊗[k] B.space b →ₗ[k] N) (ξ : D.V a b c)
    (t : A.space a ⊗[k] B.space b) : desc φ (split ξ t) = φ a b ξ t :=
  DirectSum.toModule_lof k (M := fun p : Σ a b, D.V a b c => A.space p.1 ⊗[k] B.space p.2.1)
    (φ := fun p => φ p.1 p.2.1 p.2.2) ⟨a, b, ξ⟩ t

/-- If `c` splits into `a` and `b`, then `(A ⊗ B)_c` is nonzero for `A_a` and `B_b` nonzero. -/
theorem nontrivial_tensorObj {A B : D.Cat} {a b c : M} (ξ : D.V a b c) [Nontrivial (A.space a)]
    [Nontrivial (B.space b)] : Nontrivial ((tensorObj A B).space c) :=
  have : Nontrivial (A.space a ⊗[k] B.space b) := inferInstance
  (DirectSum.of_injective (β := fun p : Σ a b, D.V a b c => A.space p.1 ⊗[k] B.space p.2.1)
    ⟨a, b, ξ⟩).nontrivial

/-- Linear maps out of `(A ⊗ B)_c` agree if they agree on pure tensors. -/
theorem split_ext {A B : D.Cat} {c : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj A B).space c →ₗ[k] N}
    (h : ∀ (a b : M) (ξ : D.V a b c) (x : A.space a) (y : B.space b),
      f (split ξ (x ⊗ₜ y)) = g (split ξ (x ⊗ₜ y))) : f = g :=
  DirectSum.linearMap_ext k fun p => TensorProduct.ext' fun x y => h p.1 p.2.1 p.2.2 x y

/-- Linear maps out of `((A ⊗ B) ⊗ C)_u` agree if they agree on pure tensors. -/
theorem split_ext₃ {A B C : D.Cat} {u : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj (tensorObj A B) C).space u →ₗ[k] N}
    (h : ∀ (a b c e : M) (ξ : D.V a b e) (η : D.V e c u) (x : A.space a) (y : B.space b)
      (z : C.space c), f (split η (split ξ (x ⊗ₜ y) ⊗ₜ z)) = g (split η (split ξ (x ⊗ₜ y) ⊗ₜ z))) :
    f = g := by
  refine split_ext fun e c η t z => ?_
  have key : (TensorProduct.curry (f ∘ₗ split η)).flip z =
      (TensorProduct.curry (g ∘ₗ split η)).flip z :=
    split_ext fun a b ξ x y => h a b c e ξ η x y z
  exact LinearMap.congr_fun key t

/-- Linear maps out of `(A ⊗ (B ⊗ C))_u` agree if they agree on pure tensors. -/
theorem split_ext₃' {A B C : D.Cat} {u : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj A (tensorObj B C)).space u →ₗ[k] N}
    (h : ∀ (a b c e : M) (ξ : D.V a e u) (η : D.V b c e) (x : A.space a) (y : B.space b)
      (z : C.space c), f (split ξ (x ⊗ₜ split η (y ⊗ₜ z))) = g (split ξ (x ⊗ₜ split η (y ⊗ₜ z)))) :
    f = g := by
  refine split_ext fun a e ξ x t => ?_
  have key : TensorProduct.curry (f ∘ₗ split ξ) x = TensorProduct.curry (g ∘ₗ split ξ) x :=
    split_ext fun b c η y z => h a b c e ξ η x y z
  exact LinearMap.congr_fun key t

/-- Linear maps out of `(((A ⊗ B) ⊗ C) ⊗ E)_u` agree if they agree on pure tensors. -/
theorem split_ext₄ {A B C E : D.Cat} {u : M} {N : Type*} [AddCommMonoid N] [Module k N]
    {f g : (tensorObj (tensorObj (tensorObj A B) C) E).space u →ₗ[k] N}
    (h : ∀ (a b c d e e' : M) (ξ : D.V a b e) (η : D.V e c e') (ζ : D.V e' d u) (x : A.space a)
      (y : B.space b) (z : C.space c) (w : E.space d),
      f (split ζ (split η (split ξ (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w)) =
        g (split ζ (split η (split ξ (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w))) :
    f = g := by
  refine split_ext fun e' d ζ t w => ?_
  have key : (TensorProduct.curry (f ∘ₗ split ζ)).flip w =
      (TensorProduct.curry (g ∘ₗ split ζ)).flip w :=
    split_ext₃ fun a b c e ξ η x y z => h a b c d e e' ξ η ζ x y z w
  exact LinearMap.congr_fun key t

end Published3.SixjSymbols
