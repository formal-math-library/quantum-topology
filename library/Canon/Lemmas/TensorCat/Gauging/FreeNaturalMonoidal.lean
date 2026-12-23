/-
The naturality of the free module functor is monoidal.
-/
import Canon.Lemmas.TensorCat.Gauging.FreeNaturalIso

/-!
# The comparison of free modules is monoidal

Let `P : AlgebraMap F T T'` and let pushing modules forward be monoidal over the projections of
the tensor products over the two algebras.  Then the comparison of free modules, and its lift to
the equivariant modules, are monoidal transformations.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {T : CentralFunctor (Rep.FinDim k G) D}

section Generators

variable [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

variable (T) in
/-- The oplax unit comparison of free modules on the generating object. -/
theorem freeUnit_freeModOplax_eta :
    letI := freeModOplaxMonoidal T
    freeUnit T.regularAlgebra.X (𝟙_ D) ≫ (Functor.OplaxMonoidal.η (freeModule T)).hom =
      ε (Mod.forget (D := D) T.regularAlgebra.X) := by
  change freeUnit T.regularAlgebra.X (𝟙_ D) ≫
    T.regularAlgebra.X ◁ ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
      T.regularAlgebra.X ◁ 𝟙 _ ≫ _ = _
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (freeHomEquiv T.regularAlgebra.X (𝟙_ D) _).apply_symm_apply _

variable (T) in
/-- The oplax tensor comparison of free modules on the generating object. -/
theorem freeUnit_freeModOplax_delta (X Y : D) :
    letI := freeModOplaxMonoidal T
    freeUnit T.regularAlgebra.X (X ⊗ Y) ≫ (δ (freeModule T) X Y).hom =
      (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
        proj T ((freeModule T).obj X) ((freeModule T).obj Y) := by
  rw [freeModOplax_delta]
  exact (freeHomEquiv _ _ _).apply_symm_apply _

end Generators

variable [BraidedCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] [BraidedCategory D']
  {T' : CentralFunctor (Rep.FinDim k G) D'} {F : D ⥤ D'} [F.Monoidal] (P : AlgebraMap F T T')
  [IsCommMonObj T.regularAlgebra.X] [IsCommMonObj T'.regularAlgebra.X]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  (hβ' : ∀ X : D', T'.regularBraiding X = β_ T'.regularAlgebra.X X)

namespace AlgebraMap

section Modules

variable [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal]
  (h : T.IsRelativeTensor inferInstance inferInstance)
  (h' : T'.IsRelativeTensor inferInstance inferInstance)
  [P.mapMod.Monoidal]
  (hε : ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫ (ε P.mapMod).hom =
    ε F ≫ F.map (ε (Mod.forget (D := D) T.regularAlgebra.X)))
  (hμ : ∀ M N : Mod D T.regularAlgebra.X,
    proj T' (P.mapMod.obj M) (P.mapMod.obj N) ≫ (Functor.LaxMonoidal.μ P.mapMod M N).hom =
      Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N))

include hε in
/-- The comparison of free modules respects the units. -/
theorem freeMapIso_unit :
    letI := freeModMonoidal hβ h
    letI := freeModMonoidal hβ' h'
    ε (F ⋙ freeModule T') ≫ P.freeMapIso.hom.app (𝟙_ D) = ε (freeModule T ⋙ P.mapMod) := by
  let _ := freeModMonoidal hβ h
  let _ := freeModMonoidal hβ' h'
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc,
    ← cancel_epi (Functor.OplaxMonoidal.η (freeModule T')), Functor.Monoidal.η_ε_assoc,
    ← cancel_mono (P.mapMod.map (Functor.OplaxMonoidal.η (freeModule T)))]
  simp only [Category.assoc, ← P.mapMod.map_comp, Functor.Monoidal.ε_η,
    CategoryTheory.Functor.map_id, Category.comp_id]
  refine free_hom_ext _ ?_
  change freeUnit T'.regularAlgebra.X (𝟙_ D') ≫ ((freeModule T').map (ε F)).hom ≫
      (P.freeMapIso.hom.app (𝟙_ D)).hom ≫ F.map (Functor.OplaxMonoidal.η (freeModule T)).hom =
    freeUnit T'.regularAlgebra.X (𝟙_ D') ≫ (Functor.OplaxMonoidal.η (freeModule T')).hom ≫
      (ε P.mapMod).hom
  have e1 : freeUnit T'.regularAlgebra.X (𝟙_ D') ≫ ((freeModule T').map (ε F)).hom =
      ε F ≫ freeUnit T'.regularAlgebra.X (F.obj (𝟙_ D)) := (freeUnit_naturality _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
    ((Category.assoc _ _ _).trans (((congrArg (ε F ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (P.freeUnit_freeMapIso _)).trans ((F.map_comp _ _).symm.trans
        (congrArg F.map (freeUnit_freeModOplax_eta T))))))).trans ?_)))
  exact hε.symm.trans (((congrArg (· ≫ _) (freeUnit_freeModOplax_eta T')).symm).trans
    (Category.assoc _ _ _))

include hμ in
/-- The comparison of free modules respects the tensor products. -/
theorem freeMapIso_tensor (X Y : D) :
    letI := freeModMonoidal hβ h
    letI := freeModMonoidal hβ' h'
    Functor.LaxMonoidal.μ (F ⋙ freeModule T') X Y ≫ P.freeMapIso.hom.app (X ⊗ Y) =
      (P.freeMapIso.hom.app X ⊗ₘ P.freeMapIso.hom.app Y) ≫
        Functor.LaxMonoidal.μ (freeModule T ⋙ P.mapMod) X Y := by
  let _ := freeModMonoidal hβ h
  let _ := freeModMonoidal hβ' h'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc,
    ← cancel_epi (δ (freeModule T') (F.obj X) (F.obj Y)), Functor.Monoidal.δ_μ_assoc,
    ← cancel_mono (P.mapMod.map (δ (freeModule T) X Y))]
  simp only [Category.assoc, ← P.mapMod.map_comp, Functor.Monoidal.μ_δ,
    CategoryTheory.Functor.map_id, Category.comp_id]
  refine free_hom_ext _ ?_
  change freeUnit T'.regularAlgebra.X (F.obj X ⊗ F.obj Y) ≫
      ((freeModule T').map (Functor.LaxMonoidal.μ F X Y)).hom ≫ (P.freeMapIso.hom.app (X ⊗ Y)).hom ≫
        F.map (δ (freeModule T) X Y).hom =
    freeUnit T'.regularAlgebra.X (F.obj X ⊗ F.obj Y) ≫
      (δ (freeModule T') (F.obj X) (F.obj Y)).hom ≫
        (P.freeMapIso.hom.app X ⊗ₘ P.freeMapIso.hom.app Y).hom ≫
          (Functor.LaxMonoidal.μ P.mapMod ((freeModule T).obj X) ((freeModule T).obj Y)).hom
  have e1 : freeUnit T'.regularAlgebra.X (F.obj X ⊗ F.obj Y) ≫
      ((freeModule T').map (Functor.LaxMonoidal.μ F X Y)).hom =
        Functor.LaxMonoidal.μ F X Y ≫ freeUnit T'.regularAlgebra.X (F.obj (X ⊗ Y)) :=
    (freeUnit_naturality _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans
    ((Category.assoc _ _ _).trans (((congrArg (Functor.LaxMonoidal.μ F X Y ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (P.freeUnit_freeMapIso _)).trans
        ((F.map_comp _ _).symm.trans (congrArg F.map
          (freeUnit_freeModOplax_delta T X Y))))))).trans ?_)))
  refine Eq.trans ?_ (((congrArg (· ≫ _)
    (freeUnit_freeModOplax_delta T' (F.obj X) (F.obj Y))).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (proj_naturality (T := T')
    (P.freeMapIso.hom.app X) (P.freeMapIso.hom.app Y))).trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (hμ _ _)).symm.trans
    (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg₂ (· ⊗ₘ ·) (P.freeUnit_freeMapIso X)
    (P.freeUnit_freeMapIso Y)).symm.trans (tensorHom_comp_tensorHom _ _ _ _).symm))
  exact (congrArg (_ ≫ ·) (F.map_comp _ _)).trans
    (Functor.LaxMonoidal.μ_natural_assoc F _ _ _).symm

end Modules

end AlgebraMap

section Equivariant

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable [IsIdempotentComplete D]

omit [BraidedCategory D'] in
/-- The unit comparison of the free equivariant modules is that of the free modules. -/
theorem freeEquivariant_ε_val :
    letI := freeEquivariantMonoidal T hβ
    letI := freeModMonoidal hβ T.tensorCategory_spec.1
    (ε (freeEquivariant T)).1 = ε (freeModule T) := by
  let _ := freeEquivariantMonoidal T hβ
  let _ := freeModMonoidal hβ T.tensorCategory_spec.1
  exact (cancel_mono (Functor.OplaxMonoidal.η (freeModule T))).1
    ((congrArg Subtype.val (Functor.Monoidal.ε_η (freeEquivariant T))).trans
      (Functor.Monoidal.ε_η (freeModule T)).symm)

omit [BraidedCategory D'] in
/-- The tensor comparison of the free equivariant modules is that of the free modules. -/
theorem freeEquivariant_μ_val (X Y : D) :
    letI := freeEquivariantMonoidal T hβ
    letI := freeModMonoidal hβ T.tensorCategory_spec.1
    (Functor.LaxMonoidal.μ (freeEquivariant T) X Y).1 =
      Functor.LaxMonoidal.μ (freeModule T) X Y := by
  let _ := freeEquivariantMonoidal T hβ
  let _ := freeModMonoidal hβ T.tensorCategory_spec.1
  exact (cancel_mono (δ (freeModule T) X Y)).1
    ((congrArg Subtype.val (Functor.Monoidal.μ_δ (freeEquivariant T) X Y)).trans
      (Functor.Monoidal.μ_δ (freeModule T) X Y).symm)

variable [IsIdempotentComplete D'] [P.mapMod.Monoidal]
  [∀ g : G, NatTrans.IsMonoidal (P.mapActionIso g).hom]
  (hε : ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫ (ε P.mapMod).hom =
    ε F ≫ F.map (ε (Mod.forget (D := D) T.regularAlgebra.X)))
  (hμ : ∀ M N : Mod D T.regularAlgebra.X,
    proj T' (P.mapMod.obj M) (P.mapMod.obj N) ≫ (Functor.LaxMonoidal.μ P.mapMod M N).hom =
      Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N))

include hε hμ in
/-- The comparison of free equivariant modules is monoidal. -/
theorem AlgebraMap.freeEquivariantMapIso_isMonoidal :
    letI := freeEquivariantMonoidal T hβ
    letI := freeEquivariantMonoidal T' hβ'
    NatTrans.IsMonoidal P.freeEquivariantMapIso.hom := by
  let _ := freeEquivariantMonoidal T hβ
  let _ := freeEquivariantMonoidal T' hβ'
  let _ := freeModMonoidal hβ T.tensorCategory_spec.1
  let _ := freeModMonoidal hβ' T'.tensorCategory_spec.1
  refine ⟨Equivariant.hom_ext ?_, fun X Y => Equivariant.hom_ext ?_⟩
  · change ((ε (freeEquivariant T')).1 ≫ (freeModule T').map (ε F)) ≫
        P.freeMapIso.hom.app (𝟙_ D) = ε P.mapMod ≫ P.mapMod.map (ε (freeEquivariant T)).1
    rw [freeEquivariant_ε_val hβ, freeEquivariant_ε_val hβ']
    exact P.freeMapIso_unit hβ hβ' T.tensorCategory_spec.1 T'.tensorCategory_spec.1 hε
  · rw [Equivariant.comp_val, Equivariant.comp_val, Equivariant.tensorHom_val]
    change ((Functor.LaxMonoidal.μ (freeEquivariant T') (F.obj X) (F.obj Y)).1 ≫
        (freeModule T').map (Functor.LaxMonoidal.μ F X Y)) ≫ P.freeMapIso.hom.app (X ⊗ Y) =
      (P.freeMapIso.hom.app X ⊗ₘ P.freeMapIso.hom.app Y) ≫
        Functor.LaxMonoidal.μ P.mapMod ((freeModule T).obj X) ((freeModule T).obj Y) ≫
          P.mapMod.map (Functor.LaxMonoidal.μ (freeEquivariant T) X Y).1
    rw [freeEquivariant_μ_val hβ, freeEquivariant_μ_val hβ']
    exact P.freeMapIso_tensor hβ hβ' T.tensorCategory_spec.1 T'.tensorCategory_spec.1 hμ X Y

end Equivariant

end TensorCat.Gauging
