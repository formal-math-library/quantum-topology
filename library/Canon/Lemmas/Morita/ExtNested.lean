/-
Extensionality for 2-cells of the Morita bicategory out of nested composites.
-/
import Canon.Lemmas.Morita.Ext
import Canon.Morita.Flip

/-!
# Extensionality on pure tensors for nested composites

Two maps of bimodules out of an iterated relative tensor product that agree on the pure tensors
are equal; here for the bracketings that occur in the coherence of the composition of Morita
contexts and of the transfer of a Morita context.
-/

universe u

open CategoryTheory Bicategory

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C D E F G H I J K : Alg2.{u} k}

/-- Two 2-cells out of `((M ⊗ N) ⊗ P) ⊗ Q` that agree on the pure tensors are equal. -/
theorem hom₂_ext₄ {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {Q : D ⟶ E} {R : A ⟶ E}
    {f g : ((M ≫ N) ≫ P) ≫ Q ⟶ R}
    (h : ∀ x y z w,
      f (tmul ((M ≫ N) ≫ P).str Q.str (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z) w) =
      g (tmul ((M ≫ N) ≫ P).str Q.str (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z) w)) :
    f = g :=
  hom₂_ext (by ext x y z w; exact h x y z w)

/-- Two 2-cells out of `M ⊗ (N ⊗ (P ⊗ Q))` that agree on the pure tensors are equal. -/
theorem hom₂_ext₄' {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {Q : D ⟶ E} {R : A ⟶ E}
    {f g : M ≫ N ≫ P ≫ Q ⟶ R}
    (h : ∀ x y z w,
      f (tmul M.str (N ≫ P ≫ Q).str x (tmul N.str (P ≫ Q).str y (tmul P.str Q.str z w))) =
      g (tmul M.str (N ≫ P ≫ Q).str x (tmul N.str (P ≫ Q).str y (tmul P.str Q.str z w)))) :
    f = g :=
  hom₂_ext (by ext x y z w; exact h x y z w)

/-- Two `k`-linear maps out of the flip of a composite 1-cell `M ≫ N` that agree on the pure
tensors are equal. -/
@[ext high]
theorem linearMap_ext_flip_comp {M : A ⟶ B} {N : B ⟶ C} {Q : Type*} [AddCommMonoid Q]
    [Module k Q] {f g : (flip (M ≫ N)).carrier →ₗ[k] Q}
    (h : (tmul M.str N.str).compr₂ f = (tmul M.str N.str).compr₂ g) : f = g :=
  Tensor.ext h

/-- Two 2-cells out of `(X ⊗ Y)̲ ⊗ (Z ⊗ (U ⊗ V))` that agree on the pure tensors are equal. -/
theorem hom₂_ext_flip₂₃ {X : A ⟶ B} {Y : B ⟶ C} {Z : A.op ⟶ D} {U : D ⟶ E} {V : E ⟶ F}
    {R : C.op ⟶ F} {f g : flip (X ≫ Y) ≫ Z ≫ U ≫ V ⟶ R}
    (h : ∀ x y z u v,
      f (tmul (flip (X ≫ Y)).str (Z ≫ U ≫ V).str (tmul X.str Y.str x y)
        (tmul Z.str (U ≫ V).str z (tmul U.str V.str u v))) =
      g (tmul (flip (X ≫ Y)).str (Z ≫ U ≫ V).str (tmul X.str Y.str x y)
        (tmul Z.str (U ≫ V).str z (tmul U.str V.str u v)))) : f = g :=
  hom₂_ext (by ext x y z u v; exact h x y z u v)

/-- Two 2-cells out of `((U ⊗ V) ⊗ Z) ⊗ (X ⊗ Y)̲` that agree on the pure tensors are equal. -/
theorem hom₂_ext_flip₃₂ {U : A ⟶ B} {V : B ⟶ C} {Z : C ⟶ D.op} {X : E ⟶ F} {Y : F ⟶ D}
    {R : A ⟶ E.op} {f g : ((U ≫ V) ≫ Z) ≫ flip (X ≫ Y) ⟶ R}
    (h : ∀ u v z x y,
      f (tmul ((U ≫ V) ≫ Z).str (flip (X ≫ Y)).str
        (tmul (U ≫ V).str Z.str (tmul U.str V.str u v) z) (tmul X.str Y.str x y)) =
      g (tmul ((U ≫ V) ≫ Z).str (flip (X ≫ Y)).str
        (tmul (U ≫ V).str Z.str (tmul U.str V.str u v) z) (tmul X.str Y.str x y))) : f = g :=
  hom₂_ext (by ext u v z x y; exact h u v z x y)

/-- Two 2-cells out of `((X ⊗ Y)̲ ⊗ (Z ⊗ (U ⊗ V))) ⊗ (((P ⊗ Q) ⊗ W) ⊗ (S ⊗ T)̲)` that agree on the
pure tensors are equal. -/
theorem hom₂_ext_flip₂₃₃₂ {X : A ⟶ B} {Y : B ⟶ C} {Z : A.op ⟶ D} {U : D ⟶ E} {V : E ⟶ F}
    {P : F ⟶ G} {Q : G ⟶ H} {W : H ⟶ I.op} {S : J ⟶ K} {T : K ⟶ I} {R : C.op ⟶ J.op}
    {f g : (flip (X ≫ Y) ≫ Z ≫ U ≫ V) ≫ ((P ≫ Q) ≫ W) ≫ flip (S ≫ T) ⟶ R}
    (h : ∀ x y z u v p q w s t,
      f (tmul (flip (X ≫ Y) ≫ Z ≫ U ≫ V).str (((P ≫ Q) ≫ W) ≫ flip (S ≫ T)).str
        (tmul (flip (X ≫ Y)).str (Z ≫ U ≫ V).str (tmul X.str Y.str x y)
          (tmul Z.str (U ≫ V).str z (tmul U.str V.str u v)))
        (tmul ((P ≫ Q) ≫ W).str (flip (S ≫ T)).str
          (tmul (P ≫ Q).str W.str (tmul P.str Q.str p q) w) (tmul S.str T.str s t))) =
      g (tmul (flip (X ≫ Y) ≫ Z ≫ U ≫ V).str (((P ≫ Q) ≫ W) ≫ flip (S ≫ T)).str
        (tmul (flip (X ≫ Y)).str (Z ≫ U ≫ V).str (tmul X.str Y.str x y)
          (tmul Z.str (U ≫ V).str z (tmul U.str V.str u v)))
        (tmul ((P ≫ Q) ≫ W).str (flip (S ≫ T)).str
          (tmul (P ≫ Q).str W.str (tmul P.str Q.str p q) w) (tmul S.str T.str s t)))) : f = g :=
  hom₂_ext (by ext x y z u v p q w s t; exact h x y z u v p q w s t)

/-- Two 2-cells out of `(((P ⊗ Q) ⊗ W) ⊗ (S ⊗ T)̲) ⊗ ((X ⊗ Y)̲ ⊗ (Z ⊗ (U ⊗ V)))` that agree on the
pure tensors are equal. -/
theorem hom₂_ext_flip₃₂₂₃ {P : A ⟶ B} {Q : B ⟶ C} {W : C ⟶ D.op} {S : E ⟶ F} {T : F ⟶ D}
    {X : G ⟶ H} {Y : H ⟶ E} {Z : G.op ⟶ I} {U : I ⟶ J} {V : J ⟶ K} {R : A ⟶ K}
    {f g : (((P ≫ Q) ≫ W) ≫ flip (S ≫ T)) ≫ flip (X ≫ Y) ≫ Z ≫ U ≫ V ⟶ R}
    (h : ∀ p q w s t x y z u v,
      f (tmul (((P ≫ Q) ≫ W) ≫ flip (S ≫ T)).str (flip (X ≫ Y) ≫ Z ≫ U ≫ V).str
        (tmul ((P ≫ Q) ≫ W).str (flip (S ≫ T)).str
          (tmul (P ≫ Q).str W.str (tmul P.str Q.str p q) w) (tmul S.str T.str s t))
        (tmul (flip (X ≫ Y)).str (Z ≫ U ≫ V).str (tmul X.str Y.str x y)
          (tmul Z.str (U ≫ V).str z (tmul U.str V.str u v)))) =
      g (tmul (((P ≫ Q) ≫ W) ≫ flip (S ≫ T)).str (flip (X ≫ Y) ≫ Z ≫ U ≫ V).str
        (tmul ((P ≫ Q) ≫ W).str (flip (S ≫ T)).str
          (tmul (P ≫ Q).str W.str (tmul P.str Q.str p q) w) (tmul S.str T.str s t))
        (tmul (flip (X ≫ Y)).str (Z ≫ U ≫ V).str (tmul X.str Y.str x y)
          (tmul Z.str (U ≫ V).str z (tmul U.str V.str u v))))) : f = g :=
  hom₂_ext (by ext p q w s t x y z u v; exact h p q w s t x y z u v)

/-- Two 2-cells out of `((X ⊗ Y) ⊗ Z)̲ ⊗ (W ⊗ ((U ⊗ V) ⊗ T))` that agree on the pure tensors
are equal. -/
theorem hom₂_ext_flip₃₄ {X : A ⟶ B} {Y : B ⟶ C} {Z : C ⟶ D} {W : A.op ⟶ E} {U : E ⟶ F}
    {V : F ⟶ G} {T : G ⟶ H} {R : D.op ⟶ H} {f g : flip ((X ≫ Y) ≫ Z) ≫ W ≫ (U ≫ V) ≫ T ⟶ R}
    (h : ∀ x y z w u v t,
      f (tmul (flip ((X ≫ Y) ≫ Z)).str (W ≫ (U ≫ V) ≫ T).str
        (tmul (X ≫ Y).str Z.str (tmul X.str Y.str x y) z)
        (tmul W.str ((U ≫ V) ≫ T).str w (tmul (U ≫ V).str T.str (tmul U.str V.str u v) t))) =
      g (tmul (flip ((X ≫ Y) ≫ Z)).str (W ≫ (U ≫ V) ≫ T).str
        (tmul (X ≫ Y).str Z.str (tmul X.str Y.str x y) z)
        (tmul W.str ((U ≫ V) ≫ T).str w (tmul (U ≫ V).str T.str (tmul U.str V.str u v) t)))) :
    f = g :=
  hom₂_ext (by ext x y z w u v t; exact h x y z w u v t)

/-- Two 2-cells out of `((P ⊗ (Q ⊗ S)) ⊗ W) ⊗ (X ⊗ (Y ⊗ Z))̲` that agree on the pure tensors
are equal. -/
theorem hom₂_ext_flip₄₃ {P : A ⟶ B} {Q : B ⟶ C} {S : C ⟶ D} {W : D ⟶ E.op} {X : F ⟶ G}
    {Y : G ⟶ H} {Z : H ⟶ E} {R : A ⟶ F.op} {f g : ((P ≫ Q ≫ S) ≫ W) ≫ flip (X ≫ Y ≫ Z) ⟶ R}
    (h : ∀ p q s w x y z,
      f (tmul ((P ≫ Q ≫ S) ≫ W).str (flip (X ≫ Y ≫ Z)).str
        (tmul (P ≫ Q ≫ S).str W.str (tmul P.str (Q ≫ S).str p (tmul Q.str S.str q s)) w)
        (tmul X.str (Y ≫ Z).str x (tmul Y.str Z.str y z))) =
      g (tmul ((P ≫ Q ≫ S) ≫ W).str (flip (X ≫ Y ≫ Z)).str
        (tmul (P ≫ Q ≫ S).str W.str (tmul P.str (Q ≫ S).str p (tmul Q.str S.str q s)) w)
        (tmul X.str (Y ≫ Z).str x (tmul Y.str Z.str y z)))) : f = g :=
  hom₂_ext (by ext p q s w x y z; exact h p q s w x y z)

end Alg2

end Morita
