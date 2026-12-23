import Canon.Lemmas.HigherCat.CoherentReindex

/-!
# Coherent transformations between lifted diagrams

Small diagrams of simplicial sets are lifted to a larger universe level by level.  The homotopy
coherent transformations between the lifted diagrams are the lifted small ones, and so are the
n-uple simplicial spaces of coherent transformations along a functor to multi-indices.  The
comparison respects evaluation at a vertex and the maps induced by functors of shapes.

## Main definitions

* `StandardForms.AnySize.coherentNatLift F G`: coherent transformations between lifted diagrams.
* `StandardForms.AnySize.coherentHomLift P F G`: the same along a functor to multi-indices.

## Main results

* `StandardForms.AnySize.coherentHomLift_map`: compatibility with functors of shapes.
* `StandardForms.AnySize.coherentHomLift_evalAt`: compatibility with evaluation.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize

/-- The simplices of a small simplicial set times two standard simplices, in a larger universe. -/
def liftArg {A : SSet.{0}} {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ} :
    (A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{0}).obj q ≃
      (SSet.uliftFunctor.{w, 0}.obj A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b :
        SSet.{w}).obj q where
  toFun z := (ULift.up.{w, 0} z.1, SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.2))
  invFun z := (ULift.down.{w, 0} z.1,
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps out of products with standard simplices are the same after lifting. -/
def liftHom {A B : SSet.{0}} {a b : SimplexCategory} :
    (A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b ⟶ B) ≃
      ((SSet.uliftFunctor.{w, 0}.obj A ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b :
        SSet.{w}) ⟶ SSet.uliftFunctor.{w, 0}.obj B) where
  toFun g :=
    { app := fun q => TypeCat.ofHom fun z => ULift.up.{w, 0} (g.app q (liftArg.symm z))
      naturality := fun _ _ f => by
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply g f (liftArg.symm z)) }
  invFun g :=
    { app := fun q => TypeCat.ofHom fun z => (g.app q (liftArg z)).down
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun z =>
        congrArg ULift.down (NatTrans.naturality_apply g f (liftArg z)) }
  left_inv _ := rfl
  right_inv _ := rfl

section Coherent

variable {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{0})

/-- Homotopy coherent transformations between lifted diagrams are the lifted ones. -/
def coherentNatLift : SSet.uliftFunctor.{w, 0}.obj (coherentNat F G) ≅
    coherentNat (F ⋙ SSet.uliftFunctor.{w, 0}) (G ⋙ SSet.uliftFunctor.{w, 0}) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun φ => ⟨fun n σ => liftHom (φ.down.1 n σ), fun k n θ σ => by
        ext q z
        exact congrArg ULift.up
          (ConcreteCategory.congr_hom (congr_app (φ.down.2 k n θ σ) q) (liftArg.symm z))⟩
      invFun := fun φ => ULift.up ⟨fun n σ => liftHom.symm (φ.1 n σ), fun k n θ σ => by
        ext q z
        exact congrArg ULift.down
          (ConcreteCategory.congr_hom (congr_app (φ.2 k n θ σ) q) (liftArg z))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The lift of coherent transformations is compatible with transformations into the source. -/
theorem coherentNatLift_precomp {E : D ⥤ SSet.{0}} (t : E ⟶ F) :
    (coherentNatLift F G).hom ≫ coherentNat.precomp (Functor.whiskerRight t _) _ =
      SSet.uliftFunctor.{w, 0}.map (coherentNat.precomp t G) ≫ (coherentNatLift E G).hom :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Evaluation of coherent transformations at a lifted vertex is the lifted evaluation. -/
theorem coherentNatLift_evalAt (d : D) (x : F.obj d _⦋0⦌) :
    (coherentNatLift F G).hom ≫
        coherentNat.evalAt (F := F ⋙ SSet.uliftFunctor.{w, 0}) d (ULift.up x) =
      SSet.uliftFunctor.{w, 0}.map (coherentNat.evalAt (F := F) (G := G) d x) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end Coherent

section Hom

variable {n : ℕ} {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- A lifted diagram times a walking cell is the lift of the diagram times that cell. -/
def cellLift (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) (F : D ⥤ SSet.{0})
    (k : Fin n → SimplexCategory) :
    (F ⋙ SSet.uliftFunctor.{w, 0}) ⊗ (P ⋙ (NUpleSimplicialSpace.cell.{w} n).obj k) ≅
      (F ⊗ (P ⋙ (NUpleSimplicialSpace.cell.{0} n).obj k)) ⋙ SSet.uliftFunctor.{w, 0} :=
  NatIso.ofComponents
    (fun _ => NatIso.ofComponents
      (fun _ => Equiv.toIso
        { toFun := fun z => ULift.up.{w, 0} (ULift.down.{w, 0} z.1, ULift.up.{0, 0} z.2.down)
          invFun := fun z => (ULift.up.{w, 0} z.down.1, ULift.up.{w, 0} z.down.2.down)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- **Coherent transformations between lifted diagrams**, along a functor to multi-indices, are the
lifted coherent transformations at every multi-index. -/
def coherentHomLift (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) (F G : D ⥤ SSet.{0}) :
    coherentHom P F G ⋙ SSet.uliftFunctor.{w, 0} ≅
      coherentHom P (F ⋙ SSet.uliftFunctor.{w, 0}) (G ⋙ SSet.uliftFunctor.{w, 0}) :=
  NatIso.ofComponents
    (fun k =>
      { hom := (coherentNatLift _ _).hom ≫ coherentNat.precomp (cellLift P F k.unop).hom _
        inv := coherentNat.precomp (cellLift P F k.unop).inv _ ≫ (coherentNatLift _ _).inv
        hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
        inv_hom_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl })
    fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The lift of coherent transformations is compatible with evaluation at a vertex. -/
theorem coherentHomLift_evalAt (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) {F : D ⥤ SSet.{0}}
    (G : D ⥤ SSet.{0}) (d : D) (x : F.obj d _⦋0⦌) :
    (coherentHomLift.{w} P F G).hom.app (op (zeroIndex n)) ≫
        coherentHom.evalAt P (F := F ⋙ SSet.uliftFunctor.{w, 0}) d (ULift.up x) =
      SSet.uliftFunctor.{w, 0}.map (coherentHom.evalAt P d x) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The lift of coherent transformations is compatible with functors of shapes and with natural
transformations into the source and out of the target. -/
theorem coherentHomLift_map {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ}
    {P' : D' ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{0}} {F' G' : D' ⥤ SSet.{0}}
    (Φ : D' ⥤ D) (h : Φ ⋙ P = P') (α : F' ⟶ Φ ⋙ F) (β : Φ ⋙ G ⟶ G') :
    Functor.whiskerRight (coherentHom.map Φ h α β) SSet.uliftFunctor.{w, 0} ≫
        (coherentHomLift P' F' G').hom =
      (coherentHomLift P F G).hom ≫ coherentHom.map (G := G ⋙ SSet.uliftFunctor.{w, 0}) Φ h
        (Functor.whiskerRight α SSet.uliftFunctor.{w, 0})
        (Functor.whiskerRight β SSet.uliftFunctor.{w, 0}) := by
  subst h
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Hom

end StandardForms.AnySize
