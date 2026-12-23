/-
Adjunctions and equivalences with zero cells in the bicategory of finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.TC.Bicategory

/-!
# Zero cells of the bicategory of finite bimodule categories

In the bicategory of finite bimodule categories between two finite tensor categories, right
exact bimodule functors and bimodule transformations, a bimodule functor all of whose values
are zero objects receives exactly one bimodule transformation from every bimodule functor and
sends exactly one to every bimodule functor.  Hence the functor `toZero M` from a finite
bimodule category `M` to the zero bimodule category and the zero functor `ofZero M` out of it
are adjoint to each other on both sides, and two finite bimodule categories with only zero
objects are equivalent.

* `TensorCat.FinBimodCat.toZeroAdjunction M`, `TensorCat.FinBimodCat.ofZeroAdjunction M`: the
  adjunctions `toZero M ⊣ ofZero M` and `ofZero M ⊣ toZero M`.
* `TensorCat.FinBimodCat.hasAdjointChain_toZero`, `TensorCat.FinBimodCat.hasAdjointChain_ofZero`:
  both are part of the infinite chain of adjunctions `⋯ ⊣ toZero M ⊣ ofZero M ⊣ toZero M ⊣ ⋯`.
* `TensorCat.FinBimodCat.equivalenceOfIsZero`: the equivalence between two finite bimodule
  categories with only zero objects.
* `TensorCat.FinBimodCat.isZero_of_isZero_tensorUnit_left`,
  `TensorCat.FinBimodCat.isZero_of_isZero_tensorUnit_right`: a finite bimodule category on
  which a finite tensor category with a zero unit object acts has only zero objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k A B}

/-- The bimodule transformation from a bimodule functor `f` to a bimodule functor `g` all of
whose values are zero objects. -/
noncomputable def homOfIsZeroRight (f g : M ⟶ N)
    (hg : ∀ m : M.carrier, IsZero (g.toFunctor.obj m)) : f ⟶ g :=
  ⟨{ app := fun m => (hg m).from_ _
     naturality := fun _ _ _ => (hg _).eq_of_tgt _ _ },
    fun a m => (isZero_leftAction N a (hg m)).eq_of_tgt _ _,
    fun m b => (isZero_rightAction N (hg m) b).eq_of_tgt _ _⟩

/-- The bimodule transformation from a bimodule functor `f` all of whose values are zero
objects to a bimodule functor `g`. -/
noncomputable def homOfIsZeroLeft (f g : M ⟶ N)
    (hf : ∀ m : M.carrier, IsZero (f.toFunctor.obj m)) : f ⟶ g :=
  ⟨{ app := fun m => (hf m).to_ _
     naturality := fun _ _ _ => (hf _).eq_of_src _ _ },
    fun _ _ => (hf _).eq_of_src _ _, fun _ _ => (hf _).eq_of_src _ _⟩

/-- Two bimodule transformations into a bimodule functor all of whose values are zero objects
are equal. -/
theorem hom_eq_of_isZero_right {f g : M ⟶ N} (hg : ∀ m : M.carrier, IsZero (g.toFunctor.obj m))
    (η θ : f ⟶ g) : η = θ := by
  apply BimoduleFunctor.hom_ext
  ext m
  exact (hg m).eq_of_tgt _ _

/-- Two bimodule transformations out of a bimodule functor all of whose values are zero
objects are equal. -/
theorem hom_eq_of_isZero_left {f g : M ⟶ N} (hf : ∀ m : M.carrier, IsZero (f.toFunctor.obj m))
    (η θ : f ⟶ g) : η = θ := by
  apply BimoduleFunctor.hom_ext
  ext m
  exact (hf m).eq_of_src _ _

/-- The functor to the zero bimodule category is left adjoint to the zero functor out of it:
the unit at `m` is the morphism from `m` to the zero object. -/
noncomputable def toZeroAdjunction (M : FinBimodCat k A B) :
    Bicategory.Adjunction (toZero M) (ofZero M) where
  unit := homOfIsZeroRight _ _ fun _ => isZero_zeroObject M
  counit := homOfIsZeroRight _ _ fun _ => zero_isZero _
  left_triangle := hom_eq_of_isZero_right (fun _ => zero_isZero _) _ _
  right_triangle := hom_eq_of_isZero_left (fun _ => isZero_zeroObject M) _ _

/-- The zero functor out of the zero bimodule category is left adjoint to the functor to it:
the counit at `m` is the morphism from the zero object to `m`. -/
noncomputable def ofZeroAdjunction (M : FinBimodCat k A B) :
    Bicategory.Adjunction (ofZero M) (toZero M) where
  unit := homOfIsZeroRight _ _ fun _ => zero_isZero _
  counit := homOfIsZeroLeft _ _ fun _ => isZero_zeroObject M
  left_triangle := hom_eq_of_isZero_left (fun _ => isZero_zeroObject M) _ _
  right_triangle := hom_eq_of_isZero_right (fun _ => zero_isZero _) _ _

/-- The functor to the zero bimodule category is part of an infinite chain of adjunctions, in
which it alternates with the zero functor in the other direction. -/
theorem hasAdjointChain_toZero (M : FinBimodCat k A B) : HasAdjointChain (toZero M) :=
  ⟨fun _ => toZero M, fun _ => ofZero M, rfl, fun _ =>
    ⟨⟨toZeroAdjunction M⟩, ⟨ofZeroAdjunction M⟩⟩⟩

/-- The zero functor out of the zero bimodule category is part of an infinite chain of
adjunctions, in which it alternates with the functor to the zero bimodule category. -/
theorem hasAdjointChain_ofZero (M : FinBimodCat k A B) : HasAdjointChain (ofZero M) :=
  ⟨fun _ => ofZero M, fun _ => toZero M, rfl, fun _ =>
    ⟨⟨ofZeroAdjunction M⟩, ⟨toZeroAdjunction M⟩⟩⟩

/-- Two finite bimodule categories all of whose objects are zero objects are equivalent, by
the zero functors. -/
noncomputable def equivalenceOfIsZero (hM : ∀ m : M.carrier, IsZero m)
    (hN : ∀ n : N.carrier, IsZero n) : Bicategory.Equivalence M N where
  hom := toZero M ≫ ofZero N
  inv := toZero N ≫ ofZero M
  unit :=
    { hom := homOfIsZeroRight _ _ fun _ => hM _
      inv := homOfIsZeroRight _ _ fun _ => hM _
      hom_inv_id := hom_eq_of_isZero_right (fun _ => hM _) _ _
      inv_hom_id := hom_eq_of_isZero_right (fun _ => hM _) _ _ }
  counit :=
    { hom := homOfIsZeroRight _ _ fun _ => hN _
      inv := homOfIsZeroRight _ _ fun _ => hN _
      hom_inv_id := hom_eq_of_isZero_right (fun _ => hN _) _ _
      inv_hom_id := hom_eq_of_isZero_right (fun _ => hN _) _ _ }
  left_triangle := Iso.ext (hom_eq_of_isZero_right (fun _ => hN _) _ _)

/-- A finite bimodule category on which a finite tensor category with a zero unit object
acts from the left has only zero objects: every object `m` is isomorphic to `𝟙 ⊙ₗ m`. -/
theorem isZero_of_isZero_tensorUnit_left (M : FinBimodCat k A B) (h : IsZero (𝟙_ A.carrier))
    (m : M.carrier) : IsZero m := by
  have hadd := (M.leftAction_bilinear.2 m).1
  exact (((MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj m).map_isZero
    h).of_iso (λₗ m).symm

/-- A finite bimodule category on which a finite tensor category with a zero unit object
acts from the right has only zero objects: every object `m` is isomorphic to `m ⊙ᵣ 𝟙`. -/
theorem isZero_of_isZero_tensorUnit_right (M : FinBimodCat k A B) (h : IsZero (𝟙_ B.carrier))
    (m : M.carrier) : IsZero m := by
  have hadd := (M.rightAction_bilinear.2 m).1
  exact (((MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m).map_isZero
    h).of_iso (ρᵣ m).symm

end FinBimodCat

end TensorCat
