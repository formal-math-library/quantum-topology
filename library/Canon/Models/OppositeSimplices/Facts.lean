import Canon.CategoryTheory.Omega.Basic.OppositeSimplices

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.OppositeSimplices

/-- An identity transport in a category of elements has an identity transport as its value.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem elements_eqToHom_val {F : SimplexCategoryᵒᵖ ⥤ Type u} {x y : F.Elements} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

/-- The reversal of `Δᵒᵖ_S` squares to the identity.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem revFunctor_comp_revFunctor (S : Type u) :
    deltaOpOver.revFunctor S ⋙ deltaOpOver.revFunctor S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · change (⟨x.1, (x.2 ∘ Fin.rev) ∘ Fin.rev⟩ : (objectTuples S).Elements) = x
    rcases x with ⟨n, σ⟩
    congr 1
    funext i
    exact congrArg σ (Fin.rev_rev i)
  · apply CategoryOfElements.ext
    rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, elements_eqToHom_val,
      elements_eqToHom_val]
    change (SimplexCategory.rev.map (SimplexCategory.rev.map f.1.unop)).op = 𝟙 _ ≫ f.1 ≫ 𝟙 _
    rw [SimplexCategory.rev_map_rev_map, Category.id_comp, Category.comp_id]
    rfl

/-- The reversal of `Δᵒᵖ_S`, on nerves, squares to the identity.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem nerveMap_revFunctor_comp_self (S : Type u) :
    nerveMap (deltaOpOver.revFunctor S) ≫ nerveMap (deltaOpOver.revFunctor S) = 𝟙 _ := by
  change nerveMap (deltaOpOver.revFunctor S ⋙ deltaOpOver.revFunctor S) = _
  rw [revFunctor_comp_revFunctor]
  rfl

/-- Postcomposing a named functor with `q` names the composite.
See more: Lurie, Higher Algebra, Definition 2.1.2.7.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem homOfVertex_map {A X Y : SSet.{u}} (q : X ⟶ Y) (w : ((ihom A).obj X) _⦋0⦌) :
    homOfVertex (((ihom A).map q).app _ w) = homOfVertex w ≫ q := by
  have hy : ∀ {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌),
      yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := fun F x => by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  simp only [homOfVertex, hy]
  rw [uncurry_natural_right, Category.assoc]

/-- The functor named by a vertex of `Fun_S(A, C)` lies over `S`.
See more: Lurie, Higher Algebra, Definition 2.1.2.7.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem toHom_comp {A B C : SSet.{u}} {f : A ⟶ B} {q : C ⟶ B}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  unfold relativeFunctorSpace.toHom
  rw [← homOfVertex_map, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
  have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  simp only [const_app, h0, op_id, Functor.map_id_apply, homOfVertex]
  change lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
    uncurry (yonedaEquiv.symm (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) = f
  rw [Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Read in `Fun(Δᵒᵖ_S, V)`, the map of functor spaces is precomposition with the reversal.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
@[reassoc]
theorem functorSpaceOp_fst {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    categoricalAlgebras.functorSpaceOp p S ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre (nerveMap (deltaOpOver.revFunctor S))).app V :=
  pullback.lift_fst _ _ _

/-- Read in `Fun(Δᵒᵖ_S, V)`, the involution is precomposition with the reversal of `Δᵒᵖ_S`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMap_fst {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    categoricalAlgebras.opMap p S ≫ (categoricalAlgebras (monoidalRev p) S).ι ≫
        pullback.fst _ _ =
      (categoricalAlgebras p S).ι ≫ pullback.fst _ _ ≫
        (pre (nerveMap (deltaOpOver.revFunctor S))).app V := by
  show (categoricalAlgebras p S).ι ≫ categoricalAlgebras.functorSpaceOp p S ≫
    pullback.fst _ _ = _
  rw [functorSpaceOp_fst]

/-- Maps into `Alg_{Δᵒᵖ_S}(V)` agree once they agree in `Fun(Δᵒᵖ_S, V)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem hom_ext {V X : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (a b : X ⟶ (categoricalAlgebras p S : SSet.{u}))
    (h : a ≫ (categoricalAlgebras p S).ι ≫ pullback.fst _ _ =
      b ≫ (categoricalAlgebras p S).ι ≫ pullback.fst _ _) : a = b := by
  rw [← cancel_mono (categoricalAlgebras p S).ι]
  apply pullback.hom_ext
  · simpa only [Category.assoc] using h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The involution is the only map that reads as precomposition with the reversal.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMap_unique {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u)
    (F : (categoricalAlgebras p S : SSet.{u}) ⟶
      (categoricalAlgebras (monoidalRev p) S : SSet.{u}))
    (hF : F ≫ (categoricalAlgebras (monoidalRev p) S).ι ≫ pullback.fst _ _ =
      (categoricalAlgebras p S).ι ≫ pullback.fst _ _ ≫
        (pre (nerveMap (deltaOpOver.revFunctor S))).app V) :
    F = categoricalAlgebras.opMap p S :=
  hom_ext _ _ (hF.trans (opMap_fst p S).symm)

/-- The functor of an enriched category is the functor named by its image in `Fun(Δᵒᵖ_S, V)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, §2.1, unnumbered + Notation 2.1.1.
Catalogue: none; auxiliary to ht-def-enriched-category-2. -/
theorem functor_eq {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) :
    CategoricalAlgebra.functor C =
      homOfVertex (((categoricalAlgebras p S).ι ≫ pullback.fst _ _).app _ C) :=
  rfl

/-- On vertices the involution gives the opposite functor `Δᵒᵖ_S →rev Δᵒᵖ_S → V⊗`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem functor_opMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u)
    (C : CategoricalAlgebra p S) :
    CategoricalAlgebra.functor ((categoricalAlgebras.opMap p S).app _ C) = C.opFunctor := by
  unfold CategoricalAlgebra.opFunctor
  rw [functor_eq, functor_eq, ← NatTrans.comp_app_apply (categoricalAlgebras.opMap p S),
    opMap_fst]
  simp only [NatTrans.comp_app_apply]
  exact homOfVertex_precomp _ _

/-- Applied twice, the involution is the identity, read in `Fun(Δᵒᵖ_S, V)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMap_opMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    categoricalAlgebras.opMap p S ≫ categoricalAlgebras.opMap (monoidalRev p) S ≫
        (categoricalAlgebras (monoidalRev (monoidalRev p)) S).ι ≫ pullback.fst _ _ =
      (categoricalAlgebras p S).ι ≫ pullback.fst _ _ := by
  rw [opMap_fst, reassoc_of% (opMap_fst p S), ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    nerveMap_revFunctor_comp_self, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]

/-- The morphism objects of the opposite: `Mor_{C○}(x, y) = Mor_C(y, x)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem mor_opMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u)
    (C : CategoricalAlgebra p S) (x y : S) :
    CategoricalAlgebra.mor ((categoricalAlgebras.opMap p S).app _ C) x y = C.mor y x := by
  unfold CategoricalAlgebra.mor
  rw [functor_opMap]
  unfold CategoricalAlgebra.opFunctor
  rw [NatTrans.comp_app_apply]
  congr 1
  erw [nerveMap_app_mk₀]
  congr 1
  change (⟨op ⦋1⦌, ![x, y] ∘ Fin.rev⟩ : (objectTuples S).Elements) = ⟨op ⦋1⦌, ![y, x]⟩
  congr 1
  funext i
  fin_cases i <;> rfl

end SSet.OppositeSimplices
