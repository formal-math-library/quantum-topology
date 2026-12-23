/-
A standard solution of the conjugate equations as a duality in the Morita context.
-/
import Canon.LambdaLattice.Associated
import Canon.Lemmas.TensorCat.MoritaContext.Basic

/-!
# Standard solutions are dualities in the Morita context

A standard solution of the conjugate equations of an object `m` of a C*-module category makes the
object `n ↦ n ⊗ m̄` of the Morita context `B` a dual of the object `m` of `B`.

* `TensorCat.MoritaContext.adjunction`: the adjunction of a standard solution.
* `TensorCat.MoritaContext.pairing`: the duality in `B`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.MoritaContext

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

attribute [local instance] DirectSum.preadditive DirectSum.linear DirectSum.daggerCategory
  TensorCat.oppositeUnitaryModuleEndDagger MonoidalCategory.selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [hM : IsCStarModuleCategory C M]

attribute [local instance] isCStarModuleCategory_prod_self

variable {conj : M ⥤ C} [conj.LeftLinear C] {m : M} {rbar : 𝟭 C ⟶ actionRight C m ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C m} {d : ℝ}

omit [conj.LeftLinear C] in
/-- The adjoints of a natural family are natural. -/
theorem map_comp_dagger (hc : IsDaggerFunctor conj) (s : ∀ n, n ⟶ conj.obj n ⊙ₗ m)
    (hs : ∀ {n n'} (f : n ⟶ n'), f ≫ s n' = s n ≫ conj.map f ⊵ₗ m) {n n' : M} (f : n ⟶ n') :
    conj.map f ⊵ₗ m ≫ dagger (s n') = dagger (s n) ≫ f := by
  have h := congrArg (fun t => dagger t) (hs (dagger f))
  simp only [dagger_comp, dagger_dagger] at h
  rw [hc, IsUnitaryModuleCategory.dagger_actionHomLeft, dagger_dagger] at h
  exact h.symm

omit [conj.LeftLinear C] in
/-- The adjoint of a conjugate equation. -/
theorem comp_dagger_eq_id {c x : C} (b : c ⟶ x) (a : c ⊙ₗ m ⟶ x ⊙ₗ m)
    (h : a ≫ dagger b ⊵ₗ m = 𝟙 (c ⊙ₗ m)) : b ⊵ₗ m ≫ dagger a = 𝟙 (c ⊙ₗ m) := by
  have h' := congrArg (fun t => dagger t) h
  simpa [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, dagger_dagger, dagger_id]
    using h'

/-- The adjunction of a solution of the conjugate equations. -/
def adjunction (h : IsStandardSolution C m conj rbar r d) : actionRight C m ⊣ conj :=
  .mkOfUnitCounit
    { unit := rbar
      counit :=
        { app := fun n => dagger (r.app n)
          naturality := fun n n' f => map_comp_dagger h.1 (fun n => r.app n)
            (fun f => r.naturality f) f }
      left_triangle := by
        ext c
        exact (congrArg (rbar.app c ⊵ₗ m ≫ ·) (Category.id_comp _)).trans
          (comp_dagger_eq_id (rbar.app c) (r.app (c ⊙ₗ m)) (h.2.2.2.2.1 c))
      right_triangle := by
        ext n
        simpa using h.2.2.2.2.2.1 n }

omit [Preadditive C] [Linear ℂ C] hC [DaggerCategory C] [IsCStarFusion C] [Preadditive M]
  [Linear ℂ M] [DaggerCategory M] hM in
/-- A morphism of module functors into `conj`, with the inverse of the module structure. -/
theorem whiskerLeft_eq_comp_δₗ {c x : C} (b : x ⟶ conj.obj (x ⊙ₗ m))
    (a : c ⊗ x ⟶ conj.obj ((c ⊗ x) ⊙ₗ m))
    (h : a = c ◁ b ≫ μₗ conj c (x ⊙ₗ m) ≫ conj.map (αₗ c x m).inv) :
    𝟙 _ ≫ c ◁ b = a ≫ conj.map (αₗ c x m).hom ≫ δₗ conj c (x ⊙ₗ m) := by
  simp [h, ← Functor.map_comp_assoc]

/-- The adjoint of a morphism of module functors. -/
theorem comp_dagger_eq_of_eq {c : C} {n : M} (hμ : dagger (μₗ conj c n) = δₗ conj c n)
    (b : n ⟶ conj.obj n ⊙ₗ m) (a : c ⊙ₗ n ⟶ conj.obj (c ⊙ₗ n) ⊙ₗ m)
    (h : a = c ⊴ₗ b ≫ (αₗ c (conj.obj n) m).inv ≫ μₗ conj c n ⊵ₗ m) :
    (δₗ conj c n ⊵ₗ m ≫ (αₗ c (conj.obj n) m).hom) ≫ c ⊴ₗ dagger b = dagger a ≫ 𝟙 _ := by
  rw [h, dagger_comp, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, hμ,
    IsUnitaryModuleCategory.dagger_actionAssocIso_inv,
    IsUnitaryModuleCategory.dagger_actionHomRight, Category.comp_id]

variable [conj.Additive] [conj.Linear ℂ] (h : IsStandardSolution C m conj rbar r d) {w : C}
  (hw : IsZero w) {z : M} (hz : IsZero z)

/-- The coevaluation of the dual of `m` in `B`. -/
def pairingCoev : 𝟙_ (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory ⟶
    label hw m ⊗ dual conj hz h.1 h.2.1 :=
  ObjectProperty.homMk (Quiver.Hom.mop
    ⟨{  app := fun p => (rbar.app p.1, hz.from_ p.2)
        naturality := fun _ _ f => Prod.ext (rbar.naturality f.1) (hz.eq_of_tgt _ _) },
      fun c p => Prod.ext (whiskerLeft_eq_comp_δₗ (rbar.app p.1) (rbar.app (c ⊗ p.1))
        (h.2.2.1 c p.1)) ((isZero_actionObj hz c).eq_of_tgt _ _)⟩)

/-- The evaluation of the dual of `m` in `B`. -/
def pairingEv : dual conj hz h.1 h.2.1 ⊗ label hw m ⟶
    𝟙_ (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory :=
  ObjectProperty.homMk (Quiver.Hom.mop
    ⟨{  app := fun p => (hw.to_ p.1, dagger (r.app p.2))
        naturality := fun _ _ f => Prod.ext (hw.eq_of_src _ _)
          (map_comp_dagger h.1 (fun n => r.app n) (fun g => r.naturality g) f.2) },
      fun c p => Prod.ext (hw.eq_of_src _ _) (comp_dagger_eq_of_eq (h.2.1 c p.2) (r.app p.2)
        (r.app (c ⊙ₗ p.2)) (h.2.2.2.1 c p.2))⟩)

/-- A standard solution of the conjugate equations of `m` is a duality in `B`. -/
@[reducible]
def pairing : ExactPairing (label hw m) (dual conj hz h.1 h.2.1) where
  coevaluation' := pairingCoev h hw hz
  evaluation' := pairingEv h hw hz
  coevaluation_evaluation' := by
    refine ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun p =>
      Prod.ext ?_ (hz.eq_of_src _ _)))
    exact (congrArg (rbar.app (conj.obj p.2) ≫ ·) (Category.id_comp _)).trans
      ((h.2.2.2.2.2.1 p.2).trans (Category.id_comp _).symm)
  evaluation_coevaluation' := by
    refine ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun p =>
      Prod.ext (hw.eq_of_src _ _) ?_))
    exact (congrArg (rbar.app p.1 ⊵ₗ m ≫ ·) (Category.id_comp _)).trans
      ((comp_dagger_eq_id (rbar.app p.1) (r.app (p.1 ⊙ₗ m)) (h.2.2.2.2.1 p.1)).trans
        (Category.id_comp _).symm)

end TensorCat.MoritaContext
