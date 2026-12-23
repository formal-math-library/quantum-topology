import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.Published3.SimplicialSet.TotalDecalage

/-!
# The slice over a simplex and the total décalage

A simplicial set, augmented by a point, is a presheaf on the augmented simplex category, and the one
of `Δ[n]` is representable.  Hence the `k`-simplices of the slice over an `n`-simplex `σ` are the
`(k + 1 + n)`-simplices with last face `σ`: the slice is the fibre over `σ` of the simplicial set
`(totalDecalage C).obj (op ⦋n⦌)`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inr inr' tensorObjOf
  inr_comp_tensorHom)

namespace Published3.SliceDecalage

/-- A simplicial set, augmented by a point, as a presheaf on the augmented simplex category. -/
noncomputable abbrev augment (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- The identity simplex of `Δ[n]`. -/
def idSimplex (n : SimplexCategory) : (augment (SSet.stdSimplex.{u}.obj n)).obj (op (.of n)) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n)

/-- The operator that gives a simplex of `Δ[n]`. -/
def operator (n : SimplexCategory) : (a : AugmentedSimplexCategoryᵒᵖ) →
    (augment (SSet.stdSimplex.{u}.obj n)).obj a → (a.unop ⟶ .of n) :=
  fun a s ↦ match a, s with
    | ⟨.of _⟩, s => (SSet.stdSimplex.objEquiv s : _ ⟶ n)
    | ⟨.star⟩, _ => WithInitial.starInitial.to _

lemma operator_map (n : SimplexCategory) {a b : AugmentedSimplexCategoryᵒᵖ} (f : a ⟶ b)
    (s : (augment (SSet.stdSimplex.{u}.obj n)).obj a) :
    operator n b ((augment (SSet.stdSimplex.{u}.obj n)).map f s) = f.unop ≫ operator n a s := by
  rcases a with ⟨a | a⟩ <;> rcases b with ⟨b | b⟩
  · rfl
  · exact WithInitial.starInitial.hom_ext _ _
  · exact (show PEmpty from f.unop).elim
  · exact WithInitial.starInitial.hom_ext _ _

/-- There is one simplex in degree `-1`. -/
lemma subsingleton_star (X : SSet.{u}) (s t : (augment X).obj (op .star)) : s = t :=
  Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim (α := PUnit) _ _)

lemma map_operator (n : SimplexCategory) (a : AugmentedSimplexCategoryᵒᵖ)
    (s : (augment (SSet.stdSimplex.{u}.obj n)).obj a) :
    (augment (SSet.stdSimplex.{u}.obj n)).map (operator n a s).op (idSimplex n) = s := by
  rcases a with ⟨a | a⟩
  · change SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s ≫ 𝟙 n) = s
    rw [Category.comp_id]
    exact SSet.stdSimplex.objEquiv.symm_apply_apply s
  · exact subsingleton_star _ _ _

/-- A natural family of functions on the simplices of `Δ[n]` is given by its value at the identity
simplex. -/
noncomputable def familyEquiv (n : SimplexCategory) (F : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) :
    (augment (SSet.stdSimplex.obj n) ⟶ F) ≃ F.obj (op (.of n)) where
  toFun η := η.app (op (.of n)) (idSimplex n)
  invFun x :=
    { app b := ↾fun y ↦ F.map (operator n b y).op x
      naturality b b' g := ConcreteCategory.hom_ext _ _ fun y ↦ by
        change F.map (operator n b' ((augment (SSet.stdSimplex.obj n)).map g y)).op x =
          F.map g (F.map (operator n b y).op x)
        rw [operator_map, op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop] }
  left_inv η := NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
    change F.map (operator n b y).op (η.app (op (.of n)) (idSimplex n)) = η.app b y
    rw [← NatTrans.naturality_apply, map_operator])
  right_inv x := Functor.map_id_apply F _ x

variable {C : SSet.{u}} {n : SimplexCategory}

/-- The map from the slice over an `n`-simplex `p` to the total décalage: a map `Δ[k] ⋆ Δ[n] ⟶ C`
is read as a `(k + 1 + n)`-simplex. -/
noncomputable def toDecalage (p : SSet.stdSimplex.obj n ⟶ C) :
    SSet.sliceOver p ⟶ (totalDecalage C).obj (op n) where
  app k := ↾fun s ↦ familyEquiv n _ s.1

/-- The last face of a simplex of the slice over `p` is `p`. -/
lemma toDecalage_face (p : SSet.stdSimplex.obj n ⟶ C) {k : SimplexCategory}
    (s : (SSet.sliceOver p).obj (op k)) :
    C.map (inr' k n).op ((toDecalage p).app (op k) s) = SSet.yonedaEquiv p :=
  s.2 (op (.of n)) (idSimplex n)

/-- A simplex of the slice over `p` is determined by the simplex of `C` that it is. -/
lemma toDecalage_injective (p : SSet.stdSimplex.obj n ⟶ C) (k : SimplexCategory) :
    Function.Injective ((toDecalage p).app (op k)) :=
  fun _ _ h ↦ Subtype.ext ((familyEquiv n _).injective h)

/-- Every simplex of `C` with last face `p` comes from the slice over `p`. -/
lemma exists_toDecalage_eq (p : SSet.stdSimplex.obj n ⟶ C) {k : SimplexCategory}
    (τ : C.obj (op (tensorObjOf k n))) (hτ : C.map (inr' k n).op τ = SSet.yonedaEquiv p) :
    ∃ s, (toDecalage p).app (op k) s = τ := by
  let F : AugmentedSimplexCategoryᵒᵖ ⥤ Type u := ((curriedTensor _).obj (.of k)).op ⋙ augment C
  refine ⟨⟨(familyEquiv n F).symm τ, ?_⟩, (familyEquiv n F).apply_symm_apply τ⟩
  rintro ⟨b⟩ y
  cases b with
  | star => exact subsingleton_star _ _ _
  | of b =>
    change (augment C).map (inr (WithInitial.of k) (WithInitial.of b)).op
      ((augment C).map (WithInitial.of k ◁ operator n (op (.of b)) y).op τ) = _
    refine (Functor.map_comp_apply (augment C) _ _ _).symm.trans ?_
    rw [← op_comp, ← id_tensorHom, inr_comp_tensorHom, op_comp]
    refine (Functor.map_comp_apply (augment C) _ _ _).trans ?_
    refine (congrArg (C.map (SSet.stdSimplex.objEquiv y).op) hτ).trans ?_
    refine (NatTrans.naturality_apply p _ _).symm.trans ?_
    exact congrArg (p.app (op b)) (map_operator n (op (.of b)) y)

end Published3.SliceDecalage
