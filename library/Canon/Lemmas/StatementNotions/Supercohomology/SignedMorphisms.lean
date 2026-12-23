import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces

/-!
# Morphisms with signs

Let `W` be a simplicial category with an involution.  A morphism with signs of `W` on the
`n`-simplices is a morphism together with a function `p` from the vertices `0, …, n` to `ℤ/2`.  The
involution of `W` with the constant function `1` is an involution.  Functions on the vertices of
simplices form a contractible space, so the morphisms with signs give an equivalent simplicial
category.

## Main definitions

* `HigherFusion.signed W`: the simplicial category of morphisms with signs.

## Main results

* `HigherFusion.isEquivariantWeakEquivalence_forgetSigns`: it is equivalent to `W`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

/-- The objects of a level of `W`, as objects of the category of morphisms with signs. -/
structure Signed (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) (n : SimplexCategoryᵒᵖ) where
  /-- The object. -/
  base : (W.obj n).carrier

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {n : SimplexCategoryᵒᵖ}

namespace Signed

instance : Category (Signed W n) where
  Hom X Y := (X.base ⟶ Y.base) × (Fin (n.unop.len + 1) → ZMod 2)
  id X := (𝟙 X.base, 0)
  comp f g := (f.1 ≫ g.1, f.2 + g.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (zero_add f.2)
  comp_id f := Prod.ext (Category.comp_id f.1) (add_zero f.2)
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (add_assoc f.2 g.2 h.2)

theorem hom_heq {X Y X' Y' : Signed W n} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : f.1 ≍ g.1) (h' : f.2 = g.2) : f ≍ g := by
  subst hX hY
  exact heq_of_eq (Prod.ext (eq_of_heq h) h')

/-- Multiplication of the signs by a function on the vertices. -/
def scale (e : Fin (n.unop.len + 1) → ZMod 2) : Signed W n ⥤ Signed W n where
  obj := id
  map f := (f.1, e * f.2)
  map_id _ := Prod.ext rfl (mul_zero e)
  map_comp f g := Prod.ext rfl (mul_add e f.2 g.2)

end Signed

variable (W)

/-- Morphisms with signs, with the involution whose signs are all `1`. -/
def signed : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u} where
  obj n :=
    { carrier := Signed W n
      involution :=
        { app X := ((W.obj n).involution.app X.base, 1)
          naturality f := Prod.ext ((W.obj n).involution.naturality f.1) (add_comm f.2 1)
          square X := Prod.ext ((W.obj n).involution.square X.base) (funext fun _ => rfl) } }
  map φ := ⟨{ obj := fun X => ⟨(W.map φ).1.obj X.base⟩
              map := fun f => ((W.map φ).1.map f.1, f.2 ∘ φ.unop.toOrderHom)
              map_id := fun X => Prod.ext ((W.map φ).1.map_id X.base) rfl
              map_comp := fun f g => Prod.ext ((W.map φ).1.map_comp f.1 g.1) rfl },
    fun X => Prod.ext ((W.map φ).2 X.base) rfl⟩
  map_id n := by
    have e : (W.map (𝟙 n)).1 = 𝟭 _ := congrArg Subtype.val (W.map_id n)
    have h (X : Signed W n) : (⟨(W.map (𝟙 n)).1.obj X.base⟩ : Signed W n) = X :=
      congrArg Signed.mk (Functor.congr_obj e X.base)
    exact Subtype.ext (Functor.hext h fun X Y f =>
      Signed.hom_heq (h X) (h Y) (Functor.hcongr_hom e f.1) rfl)
  map_comp φ ψ := by
    have e : (W.map (φ ≫ ψ)).1 = (W.map φ).1 ⋙ (W.map ψ).1 := congrArg Subtype.val (W.map_comp φ ψ)
    have h (X : Signed W _) : (⟨(W.map (φ ≫ ψ)).1.obj X.base⟩ : Signed W _) =
        ⟨(W.map ψ).1.obj ((W.map φ).1.obj X.base)⟩ :=
      congrArg Signed.mk (Functor.congr_obj e X.base)
    exact Subtype.ext (Functor.hext h fun X Y f =>
      Signed.hom_heq (h X) (h Y) (Functor.hcongr_hom e f.1) rfl)

/-- The projection that forgets the signs. -/
def forgetSigns : signed W ⟶ W where
  app n := ⟨{ obj := fun X => X.base, map := fun f => f.1 }, fun _ => rfl⟩

/-- Morphisms whose signs are trivial, on strings. -/
noncomputable def trivialSigns :
    (Superspace.diagonal.obj (W ⋙ InvolutiveCat.superspace)).X ⟶
      (Superspace.diagonal.obj (signed W ⋙ InvolutiveCat.superspace)).X where
  app n := ↾fun x : ComposableArrows (W.obj n).carrier n.unop.len =>
    (x ⋙ { obj := fun X => ⟨X⟩, map := fun f => (f, 0), map_id := fun _ => rfl
           map_comp := fun f g => Prod.ext rfl (add_zero 0).symm } :
      ComposableArrows (Signed W n) n.unop.len)
  naturality n m φ := by
    ext x
    rfl

open Classical in
/-- The contraction of the signs. -/
noncomputable def contractSigns :
    (Superspace.diagonal.obj (signed W ⋙ InvolutiveCat.superspace)).X ⊗ Δ[1] ⟶
      (Superspace.diagonal.obj (signed W ⋙ InvolutiveCat.superspace)).X where
  app n := ↾fun x =>
    ((show ComposableArrows (Signed W n) n.unop.len from x.1) ⋙ Signed.scale fun i =>
      if SSet.stdSimplex.asOrderHom x.2 i = 0 then 0 else 1 :
        ComposableArrows (Signed W n) n.unop.len)
  naturality n m φ := by
    ext x
    rfl

/-- **Morphisms with signs are equivalent to morphisms.** -/
theorem isEquivariantWeakEquivalence_forgetSigns :
    IsEquivariantWeakEquivalence (Superspace.diagonal.map
      (Functor.whiskerRight (forgetSigns W) InvolutiveCat.superspace)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (trivialSigns W)
    (HomotopyClass.mk_eq_of_homotopy ?_) (congrArg HomotopyClass.mk ?_)
  · exact
      { h := contractSigns W
        h₀ := by
          ext n x
          refine Functor.hext (fun _ => rfl) fun i j u => heq_of_eq (Prod.ext rfl ?_)
          exact (congrArg (· * _) (funext fun i => if_pos rfl)).trans (zero_mul _)
        h₁ := by
          ext n x
          refine Functor.hext (fun _ => rfl) fun i j u => heq_of_eq (Prod.ext rfl ?_)
          exact (congrArg (· * _) (funext fun i => if_neg one_ne_zero)).trans (one_mul _)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · ext n x
    rfl

end HigherFusion
