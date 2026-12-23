/-
Extensionality for 2-cells of the Morita bicategory out of composite 1-cells.
-/
import Canon.Lemmas.Morita.Alg2

/-!
# Extensionality on pure tensors

Two maps of bimodules out of an iterated relative tensor product are equal as soon as they
agree on the pure tensors. The statements are in terms of the application of a 2-cell to an
element, for the bracketings that occur in the theory of Morita contexts.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C D E F G : Alg2.{u} k}

/-- A 2-cell out of `M ⊗ N` commutes with the left action on the left factor. -/
@[simp]
theorem map_lsmul_tmul {M : A ⟶ B} {N : B ⟶ C} {R : A ⟶ C} (f : M ≫ N ⟶ R) (a : A)
    (x : M.carrier) (y : N.carrier) :
    f (tmul M.str N.str (M.str.lsmul a x) y) = R.str.lsmul a (f (tmul M.str N.str x y)) :=
  map_lsmul f a (tmul M.str N.str x y)

/-- A 2-cell out of `M ⊗ N` commutes with the right action on the right factor. -/
@[simp]
theorem map_tmul_rsmul {M : A ⟶ B} {N : B ⟶ C} {R : A ⟶ C} (f : M ≫ N ⟶ R) (c : Cᵐᵒᵖ)
    (x : M.carrier) (y : N.carrier) :
    f (tmul M.str N.str x (N.str.rsmul c y)) = R.str.rsmul c (f (tmul M.str N.str x y)) :=
  map_rsmul f c (tmul M.str N.str x y)

/-- A 2-cell out of `M ⊗ N` is balanced: `f (x · b ⊗ y) = f (x ⊗ b · y)`. -/
theorem map_tmul_balanced {M : A ⟶ B} {N : B ⟶ C} {R : A ⟶ C} (f : M ≫ N ⟶ R) (b : B)
    (x : M.carrier) (y : N.carrier) :
    f (tmul M.str N.str (M.str.rsmul (op b) x) y) = f (tmul M.str N.str x (N.str.lsmul b y)) :=
  congrArg f (tmul_rsmul b x y)

/-- Two 2-cells that agree on all elements are equal. -/
theorem hom₂_ext_apply {M N : A ⟶ B} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  hom₂_ext (LinearMap.ext h)

/-- Two 2-cells out of `M ⊗ N` that agree on the pure tensors are equal. -/
theorem hom₂_ext₂ {M : A ⟶ B} {N : B ⟶ C} {R : A ⟶ C} {f g : M ≫ N ⟶ R}
    (h : ∀ x y, f (tmul M.str N.str x y) = g (tmul M.str N.str x y)) : f = g :=
  hom₂_ext (by ext x y; exact h x y)

/-- Two 2-cells out of `(M ⊗ N) ⊗ P` that agree on the pure tensors are equal. -/
theorem hom₂_ext₃ {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {R : A ⟶ D} {f g : (M ≫ N) ≫ P ⟶ R}
    (h : ∀ x y z, f (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z) =
      g (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z)) : f = g :=
  hom₂_ext (by ext x y z; exact h x y z)

/-- Two 2-cells out of `M ⊗ (N ⊗ P)` that agree on the pure tensors are equal. -/
theorem hom₂_ext₃' {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {R : A ⟶ D} {f g : M ≫ N ≫ P ⟶ R}
    (h : ∀ x y z, f (tmul M.str (N ≫ P).str x (tmul N.str P.str y z)) =
      g (tmul M.str (N ≫ P).str x (tmul N.str P.str y z))) : f = g :=
  hom₂_ext (by ext x y z; exact h x y z)

/-- Two 2-cells out of `(M ⊗ N) ⊗ (P ⊗ Q)` that agree on the pure tensors are equal. -/
theorem hom₂_ext₂₂ {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {Q : D ⟶ E} {R : A ⟶ E}
    {f g : (M ≫ N) ≫ P ≫ Q ⟶ R}
    (h : ∀ x y z w, f (tmul (M ≫ N).str (P ≫ Q).str (tmul M.str N.str x y) (tmul P.str Q.str z w)) =
      g (tmul (M ≫ N).str (P ≫ Q).str (tmul M.str N.str x y) (tmul P.str Q.str z w))) : f = g :=
  hom₂_ext (by ext x y z w; exact h x y z w)

/-- Two 2-cells out of `((M ⊗ N) ⊗ (P ⊗ Q)) ⊗ (S ⊗ T)` that agree on the pure tensors are
equal. -/
theorem hom₂_ext₂₂₂ {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {Q : D ⟶ E} {S : E ⟶ F} {T : F ⟶ G}
    {R : A ⟶ G} {f g : ((M ≫ N) ≫ P ≫ Q) ≫ S ≫ T ⟶ R}
    (h : ∀ x y z w u v,
      f (tmul ((M ≫ N) ≫ P ≫ Q).str (S ≫ T).str
        (tmul (M ≫ N).str (P ≫ Q).str (tmul M.str N.str x y) (tmul P.str Q.str z w))
        (tmul S.str T.str u v)) =
      g (tmul ((M ≫ N) ≫ P ≫ Q).str (S ≫ T).str
        (tmul (M ≫ N).str (P ≫ Q).str (tmul M.str N.str x y) (tmul P.str Q.str z w))
        (tmul S.str T.str u v))) : f = g :=
  hom₂_ext (by ext x y z w u v; exact h x y z w u v)

/-- Two 2-cells out of `(M ⊗ N) ⊗ ((P ⊗ Q) ⊗ (S ⊗ T))` that agree on the pure tensors are
equal. -/
theorem hom₂_ext₂₂₂' {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {Q : D ⟶ E} {S : E ⟶ F} {T : F ⟶ G}
    {R : A ⟶ G} {f g : (M ≫ N) ≫ (P ≫ Q) ≫ S ≫ T ⟶ R}
    (h : ∀ x y z w u v,
      f (tmul (M ≫ N).str ((P ≫ Q) ≫ S ≫ T).str (tmul M.str N.str x y)
        (tmul (P ≫ Q).str (S ≫ T).str (tmul P.str Q.str z w) (tmul S.str T.str u v))) =
      g (tmul (M ≫ N).str ((P ≫ Q) ≫ S ≫ T).str (tmul M.str N.str x y)
        (tmul (P ≫ Q).str (S ≫ T).str (tmul P.str Q.str z w) (tmul S.str T.str u v)))) : f = g :=
  hom₂_ext (by ext x y z w u v; exact h x y z w u v)

end Alg2

end Morita
