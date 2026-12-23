/-
Objects of a module category as objects of the Morita context.
-/
import Canon.Lemmas.FurtherNotions.GappedBoundary.RegularDimension
import Canon.Lemmas.TensorCat.CStarDirectSum
import Canon.Lemmas.TensorCat.UnitaryDual

/-!
# The Morita context of a C*-module category

Let `M` be a C*-module category over a C*-fusion category `C`. The unitary module endofunctors of
`C ⊕ M`, composed from left to right, are the formal sums of objects of `C`, of `M`, of `Mᵒᵖ` and of
the dual category of `M`: the category `B` of the Morita context. An object `m` of `M` is in it the
functor `(x, n) ↦ (0, x ⊙ m)`, and a module functor from `M` to `C`, to be read as `n ↦ n ⊗ m̄`, is
the functor `(x, n) ↦ (n ⊗ m̄, 0)`.

* `TensorCat.MoritaContext.coev`, `TensorCat.MoritaContext.ev`: the components of a duality.
* `TensorCat.MoritaContext.label`: the object `m` of `B`.
* `TensorCat.MoritaContext.dual`: the object of `B` that a unitary module functor `M ⥤ C` is.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.MoritaContext

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

attribute [local instance] DirectSum.preadditive DirectSum.linear DirectSum.daggerCategory
  TensorCat.oppositeUnitaryModuleEndDagger MonoidalCategory.selfLeftAction

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {N : Type u} [Category.{v} N]
  [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N] [DaggerCategory N]

/-- The module functor that an object of the opposite dual category is. -/
abbrev functor (X : (oppositeUnitaryModuleEnd C N).FullSubcategory) : N ⥤ N := X.obj.unmop.toFunctor

/-- The value at an object of the natural transformation that a morphism is. -/
def app {X Y : (oppositeUnitaryModuleEnd C N).FullSubcategory} (f : X ⟶ Y) (p : N) :
    (functor X).obj p ⟶ (functor Y).obj p :=
  (ModuleEnd.natTrans f.hom.unmop).app p

variable {X Y Z : (oppositeUnitaryModuleEnd C N).FullSubcategory}

theorem app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : N) : app (f ≫ g) p = app f p ≫ app g p := rfl

theorem app_naturality (f : X ⟶ Y) {p q : N} (g : p ⟶ q) :
    (functor X).map g ≫ app f q = app f p ≫ (functor Y).map g :=
  (ModuleEnd.natTrans f.hom.unmop).naturality g

theorem app_action (f : X ⟶ Y) (c : C) (p : N) :
    c ⊴ₗ app f p ≫ μₗ (functor Y) c p = μₗ (functor X) c p ≫ app f (c ⊙ₗ p) :=
  ModuleEnd.natTrans_μₗ f.hom.unmop c p

/-- The coevaluation of a duality at an object. -/
def coev (X Y : (oppositeUnitaryModuleEnd C N).FullSubcategory) [ExactPairing X Y] (p : N) :
    p ⟶ (functor Y).obj ((functor X).obj p) :=
  app (η_ X Y) p

/-- The evaluation of a duality at an object. -/
def ev (X Y : (oppositeUnitaryModuleEnd C N).FullSubcategory) [ExactPairing X Y] (p : N) :
    (functor X).obj ((functor Y).obj p) ⟶ p :=
  app (ε_ X Y) p

theorem map_coev_ev [ExactPairing X Y] (p : N) :
    (functor X).map (coev X Y p) ≫ ev X Y ((functor X).obj p) = 𝟙 _ := by
  have h : (functor X).map (coev X Y p) ≫ 𝟙 _ ≫ ev X Y ((functor X).obj p) = 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun f => app f p) (ExactPairing.evaluation_coevaluation (X := X) (Y := Y))
  simpa using h

theorem coev_map_ev [ExactPairing X Y] (p : N) :
    coev X Y ((functor Y).obj p) ≫ (functor Y).map (ev X Y p) = 𝟙 _ := by
  have h : coev X Y ((functor Y).obj p) ≫ 𝟙 _ ≫ (functor Y).map (ev X Y p) = 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun f => app f p) (ExactPairing.coevaluation_evaluation (X := X) (Y := Y))
  simpa using h

theorem coev_action [ExactPairing X Y] (c : C) (p : N) :
    c ⊴ₗ coev X Y p ≫ μₗ (functor Y) c _ ≫ (functor Y).map (μₗ (functor X) c p) =
      coev X Y (c ⊙ₗ p) := by
  have h : c ⊴ₗ coev X Y p ≫ μₗ (functor Y) c _ ≫ (functor Y).map (μₗ (functor X) c p) =
    𝟙 _ ≫ coev X Y (c ⊙ₗ p) := app_action (η_ X Y) c p
  simpa using h

theorem ev_action [ExactPairing X Y] (c : C) (p : N) :
    μₗ (functor X) c _ ≫ (functor X).map (μₗ (functor Y) c p) ≫ ev X Y (c ⊙ₗ p) =
      c ⊴ₗ ev X Y p := by
  have h : c ⊴ₗ ev X Y p ≫ 𝟙 _ =
    (μₗ (functor X) c _ ≫ (functor X).map (μₗ (functor Y) c p)) ≫ ev X Y (c ⊙ₗ p) :=
    app_action (ε_ X Y) c p
  simpa using h.symm

end General

section Label

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [hM : IsCStarModuleCategory C M]

/-- The direct sum `C ⊕ M` is a C*-module category. -/
theorem isCStarModuleCategory_prod_self : IsCStarModuleCategory C (C × M) :=
  have := FurtherNotions.GappedBoundary.isCStarModuleCategory_self (C := C)
  DirectSum.isCStarModuleCategory C M C

attribute [local instance] isCStarModuleCategory_prod_self

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The product of an object with a zero object is a zero object. -/
theorem isZero_tensor_right {w : C} (hw : IsZero w) (c : C) : IsZero (c ⊗ w) := by
  have := hC.toIsMultifusion.toIsMultitensor.monoidalPreadditiveB
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hw.eq_zero_of_src (𝟙 w),
    MonoidalPreadditive.whiskerLeft_zero]

/-- The functor `(x, n) ↦ (0, x ⊙ m)`. -/
def labelFunctor (w : C) (m : M) : C × M ⥤ C × M where
  obj p := (w, p.1 ⊙ₗ m)
  map f := (𝟙 w, f.1 ⊵ₗ m)
  map_id p := Prod.ext rfl (id_actionHomLeft p.1 m)
  map_comp f g := Prod.ext (Category.comp_id _).symm (comp_actionHomLeft f.1 g.1 m)

/-- The functor `(x, n) ↦ (0, x ⊙ m)` is a module functor. -/
@[instance_reducible]
def labelLeftLinear {w : C} (hw : IsZero w) (m : M) : (labelFunctor w m).LeftLinear C where
  μₗ c p := ((isZero_tensor_right hw c).to_ w, (αₗ c p.1 m).inv)
  δₗ c p := (hw.to_ (c ⊗ w), (αₗ c p.1 m).hom)
  μₗ_naturality_left f p := Prod.ext (hw.eq_of_tgt _ _) (by
    change f ⊵ₗ (p.1 ⊙ₗ m) ≫ (αₗ _ p.1 m).inv = (αₗ _ p.1 m).inv ≫ (f ▷ p.1) ⊵ₗ m
    simp)
  μₗ_naturality_right c _ _ f := Prod.ext (hw.eq_of_tgt _ _) (by
    change c ⊴ₗ (f.1 ⊵ₗ m) ≫ (αₗ c _ m).inv = (αₗ c _ m).inv ≫ (c ◁ f.1) ⊵ₗ m
    simp)
  μₗ_associativity c c' p := Prod.ext (hw.eq_of_tgt _ _) (by
    change (αₗ (c ⊗ c') p.1 m).inv ≫ (α_ c c' p.1).hom ⊵ₗ m =
      (αₗ c c' (p.1 ⊙ₗ m)).hom ≫ c ⊴ₗ (αₗ c' p.1 m).inv ≫ (αₗ c (c' ⊗ p.1) m).inv
    rw [Iso.inv_comp_eq, ← associator_actionHom_assoc, ← actionHomRight_comp_assoc]
    simp)
  μₗ_unitality p := Prod.ext (hw.eq_of_tgt _ _) (by
    change (λₗ (p.1 ⊙ₗ m)).hom = (αₗ (𝟙_ C) p.1 m).inv ≫ (λ_ p.1).hom ⊵ₗ m
    simp)
  δₗ_naturality_left f p := Prod.ext (hw.eq_of_src _ _) (by
    change (f ▷ p.1) ⊵ₗ m ≫ (αₗ _ p.1 m).hom = (αₗ _ p.1 m).hom ≫ f ⊵ₗ (p.1 ⊙ₗ m)
    simp)
  δₗ_naturality_right c _ _ f := Prod.ext (hw.eq_of_src _ _) (by
    change (c ◁ f.1) ⊵ₗ m ≫ (αₗ c _ m).hom = (αₗ c _ m).hom ≫ c ⊴ₗ (f.1 ⊵ₗ m)
    simp)
  δₗ_associativity c c' p := Prod.ext (hw.eq_of_src _ _) (by
    change (αₗ (c ⊗ c') p.1 m).hom ≫ (αₗ c c' (p.1 ⊙ₗ m)).hom =
      (α_ c c' p.1).hom ⊵ₗ m ≫ (αₗ c (c' ⊗ p.1) m).hom ≫ c ⊴ₗ (αₗ c' p.1 m).hom
    exact (associator_actionHom c c' p.1 m).symm)
  δₗ_unitality_inv p := Prod.ext (hw.eq_of_src _ _) (by
    change (λₗ (p.1 ⊙ₗ m)).inv = (λ_ p.1).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) p.1 m).hom
    rw [← cancel_mono (λₗ (p.1 ⊙ₗ m)).hom, Category.assoc, ← leftUnitor_actionHom,
      ← comp_actionHomLeft]
    simp)
  μₗ_comp_δₗ c p := Prod.ext ((isZero_tensor_right hw c).eq_of_src _ _)
    (αₗ c p.1 m).inv_hom_id
  δₗ_comp_μₗ c p := Prod.ext (hw.eq_of_src _ _) (αₗ c p.1 m).hom_inv_id

/-- The object `m` of `M` as an object of `B`: the module functor `(x, n) ↦ (0, x ⊙ m)`. -/
def label {w : C} (hw : IsZero w) (m : M) :
    (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory :=
  have hadd : (labelFunctor w m).Additive := ⟨Prod.ext (hw.eq_of_src _ _)
    (ActionLinear.add_actionHomLeft (k := ℂ) _ _ m)⟩
  have hl := (isCStarModuleCategory_prod_self (C := C) (M := M)).finite_semisimple
  have := hl.1.toIsLocallyFinite
  have := hl.2
  { obj := .mop
      { toFunctor := labelFunctor w m
        additive := hadd
        linear := ⟨fun f r => Prod.ext (hw.eq_of_src _ _) (ActionLinear.smul_actionHomLeft r f.1 m)⟩
        preservesFiniteColimits :=
          preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
        leftLinear := labelLeftLinear hw m }
    property := ⟨fun p q f => Prod.ext (hw.eq_of_src _ _) (by
        exact (IsUnitaryModuleCategory.dagger_actionHomLeft f.1 m).symm), fun c p =>
          Prod.ext (hw.eq_of_src _ _) (by
        change dagger (αₗ c p.1 m).inv = (αₗ c p.1 m).hom
        exact IsUnitaryModuleCategory.dagger_actionAssocIso_inv c p.1 m)⟩ }

/-- The product of an object with a zero object of `M` is a zero object. -/
theorem isZero_actionObj {z : M} (hz : IsZero z) (c : C) : IsZero (c ⊙ₗ z) := by
  rw [IsZero.iff_id_eq_zero, ← actionHomRight_id, hz.eq_zero_of_src (𝟙 z)]
  simpa using ActionLinear.actionHomRight_smul (0 : ℂ) c (0 : z ⟶ z)

variable (conj : M ⥤ C)

/-- The functor `(x, n) ↦ (n ⊗ m̄, 0)`. -/
def dualFunctor (z : M) : C × M ⥤ C × M where
  obj p := (conj.obj p.2, z)
  map f := (conj.map f.2, 𝟙 z)
  map_id p := Prod.ext (conj.map_id p.2) rfl
  map_comp f g := Prod.ext (conj.map_comp f.2 g.2) (Category.comp_id _).symm

variable [conj.LeftLinear C]

/-- The functor `(x, n) ↦ (n ⊗ m̄, 0)` is a module functor. -/
@[instance_reducible]
def dualLeftLinear {z : M} (hz : IsZero z) : (dualFunctor conj z).LeftLinear C where
  μₗ c p := (μₗ conj c p.2, (isZero_actionObj hz c).to_ z)
  δₗ c p := (δₗ conj c p.2, hz.to_ (c ⊙ₗ z))
  μₗ_naturality_left f p := Prod.ext (μₗ_naturality_left conj f p.2) (hz.eq_of_tgt _ _)
  μₗ_naturality_right c _ _ f := Prod.ext (μₗ_naturality_right conj c f.2) (hz.eq_of_tgt _ _)
  μₗ_associativity c c' p := Prod.ext (μₗ_associativity conj c c' p.2) (hz.eq_of_tgt _ _)
  μₗ_unitality p := Prod.ext (μₗ_unitality conj p.2) (hz.eq_of_tgt _ _)
  δₗ_naturality_left f p := Prod.ext (δₗ_naturality_left conj f p.2) (hz.eq_of_src _ _)
  δₗ_naturality_right c _ _ f := Prod.ext (δₗ_naturality_right conj c f.2) (hz.eq_of_src _ _)
  δₗ_associativity c c' p := Prod.ext (δₗ_associativity conj c c' p.2) (hz.eq_of_src _ _)
  δₗ_unitality_inv p := Prod.ext (δₗ_unitality_inv conj p.2) (hz.eq_of_src _ _)
  μₗ_comp_δₗ c p := Prod.ext (μₗ_comp_δₗ conj c p.2) ((isZero_actionObj hz c).eq_of_src _ _)
  δₗ_comp_μₗ c p := Prod.ext (δₗ_comp_μₗ conj c p.2) (hz.eq_of_src _ _)

/-- A unitary module functor `n ↦ n ⊗ m̄` as an object of `B`. -/
def dual [conj.Additive] [conj.Linear ℂ] {z : M} (hz : IsZero z) (h : IsDaggerFunctor conj)
    (hμ : ∀ (c : C) (n : M), dagger (μₗ conj c n) = δₗ conj c n) :
    (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory :=
  have hadd : (dualFunctor conj z).Additive := ⟨Prod.ext conj.map_add (hz.eq_of_src _ _)⟩
  have hl := (isCStarModuleCategory_prod_self (C := C) (M := M)).finite_semisimple
  have := hl.1.toIsLocallyFinite
  have := hl.2
  { obj := .mop
      { toFunctor := dualFunctor conj z
        additive := hadd
        linear := ⟨fun f r => Prod.ext (conj.map_smul r f.2) (hz.eq_of_src _ _)⟩
        preservesFiniteColimits :=
          preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
        leftLinear := dualLeftLinear conj hz }
    property := ⟨fun _ _ f => Prod.ext (h f.2) (hz.eq_of_src _ _), fun c p =>
      Prod.ext (hμ c p.2) (hz.eq_of_src _ _)⟩ }

end Label

end TensorCat.MoritaContext
