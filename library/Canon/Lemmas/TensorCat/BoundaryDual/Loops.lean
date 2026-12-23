/-
The two loops of a dual of an object of a C*-module category.
-/
import Canon.Lemmas.TensorCat.BoundaryDual.Adjoint
import Canon.Lemmas.TensorCat.FullCentre.Existence

/-!
# The loops of a dual in a C*-module category

Let `C` be a C*-fusion category, `M` a C*-module category and `m` an object of `M`, read as the
module functor `c ↦ c ⊙ m`.  Let `G` be a right adjoint of it, a unitary module functor whose counit
is a module transformation.  An endomorphism `f` of `m` has two loops: `unitLoop adj f` of the unit
object of `C`, and `counitLoop adj f n` of every object `n` of `M`, a module transformation.

* `TensorCat.unit_comp_map_comp_dagger`: the loop of the unit at any object of `C`.
* `TensorCat.exists_counitLoop_eq_smul_id`: when `M` is indecomposable, the loop of the counit is a
  scalar.
-/

universe v u u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

attribute [local instance] selfLeftAction

section Adjunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v} M]
  [MonoidalLeftAction C M] {m : M} {G : M ⥤ C} (adj : actionRight C m ⊣ G)

/-- The unit `c ⟶ G (c ⊙ m)` of the dual. -/
def dualUnit (c : C) : c ⟶ G.obj (c ⊙ₗ m) :=
  adj.unit.app c

/-- The counit `G n ⊙ m ⟶ n` of the dual. -/
def dualCounit (n : M) : G.obj n ⊙ₗ m ⟶ n :=
  adj.counit.app n

/-- The unit of the dual is natural. -/
theorem dualUnit_naturality {c c' : C} (h : c ⟶ c') :
    h ≫ dualUnit adj c' = dualUnit adj c ≫ G.map (h ⊵ₗ m) :=
  adj.unit.naturality h

/-- The counit of the dual is natural. -/
theorem dualCounit_naturality {n n' : M} (g : n ⟶ n') :
    G.map g ⊵ₗ m ≫ dualCounit adj n' = dualCounit adj n ≫ g :=
  adj.counit.naturality g

/-- The conjugate equation on `c ⊙ m`. -/
theorem dualUnit_comp_dualCounit (c : C) :
    dualUnit adj c ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ m) = 𝟙 (c ⊙ₗ m) :=
  adj.left_triangle_components c

/-- The conjugate equation on the values of the dual. -/
theorem dualUnit_comp_map_dualCounit (n : M) :
    dualUnit adj (G.obj n) ≫ G.map (dualCounit adj n) = 𝟙 (G.obj n) :=
  adj.right_triangle_components n

/-- A morphism to a value of the dual is determined by its mate. -/
theorem hom_ext_dualCounit {c : C} {n : M} {f g : c ⟶ G.obj n}
    (h : f ⊵ₗ m ≫ dualCounit adj n = g ⊵ₗ m ≫ dualCounit adj n) : f = g := by
  have key : ∀ f : c ⟶ G.obj n,
      f = dualUnit adj c ≫ G.map (f ⊵ₗ m ≫ dualCounit adj n) := fun f => by
    rw [G.map_comp, ← Category.assoc, ← dualUnit_naturality, Category.assoc,
      dualUnit_comp_map_dualCounit, Category.comp_id]
  rw [key f, h, ← key g]

variable [G.LeftLinear C]
  (hadj : ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
    (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n)

include hadj

/-- The counit of the dual at `c ⊙ n`. -/
theorem dualCounit_action (c : C) (n : M) : dualCounit adj (c ⊙ₗ n) =
    δₗ G c n ⊵ₗ m ≫ (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n := by
  rw [← hadj c n, ← comp_actionHomLeft_assoc, Functor.LeftLinear.δₗ_comp_μₗ, id_actionHomLeft,
    Category.id_comp]

/-- The unit of the dual is a module transformation when the counit is. -/
theorem dualUnit_tensor (c c' : C) : dualUnit adj (c ⊗ c') =
    c ◁ dualUnit adj c' ≫ μₗ G c (c' ⊙ₗ m) ≫ G.map (αₗ c c' m).inv := by
  refine hom_ext_dualCounit adj ?_
  rw [dualUnit_comp_dualCounit]
  simp only [comp_actionHomLeft, Category.assoc]
  rw [dualCounit_naturality, reassoc_of% (hadj c (c' ⊙ₗ m))]
  have h : (c ◁ dualUnit adj c') ⊵ₗ m ≫ (αₗ c (G.obj (c' ⊙ₗ m)) m).hom =
      (αₗ c c' m).hom ≫ c ⊴ₗ (dualUnit adj c' ⊵ₗ m) := by
    simp
  rw [reassoc_of% h, ← actionHomRight_comp_assoc, dualUnit_comp_dualCounit, actionHomRight_id,
    Category.id_comp, Iso.hom_inv_id]

end Adjunction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M] {m : M} {G : M ⥤ C} (adj : actionRight C m ⊣ G)

/-- The loop of the unit of a dual around an endomorphism `f` of `m`. -/
def unitLoop (f : m ⟶ m) : 𝟙_ C ⟶ 𝟙_ C :=
  dualUnit adj (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ f) ≫ dagger (dualUnit adj (𝟙_ C))

/-- The loop of the counit of a dual around an endomorphism `f` of `m`, at an object `n`. -/
def counitLoop (f : m ⟶ m) (n : M) : n ⟶ n :=
  dagger (dualCounit adj n) ≫ G.obj n ⊴ₗ f ≫ dualCounit adj n

variable [G.LeftLinear C] (hG : IsDaggerFunctor G)
  (hGμ : ∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n)
  (hadj : ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
    (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n)

include hG hGμ hadj

/-- The loop of the unit at an object `c` is the loop at the unit object, tensored with `c`. -/
theorem unit_comp_map_comp_dagger (f : m ⟶ m) (c : C) :
    dualUnit adj c ≫ G.map (c ⊴ₗ f) ≫ dagger (dualUnit adj c) =
      (ρ_ c).inv ≫ c ◁ unitLoop adj f ≫ (ρ_ c).hom := by
  have hu : dualUnit adj c = (ρ_ c).inv ≫ c ◁ dualUnit adj (𝟙_ C) ≫ μₗ G c (𝟙_ C ⊙ₗ m) ≫
      G.map ((αₗ c (𝟙_ C) m).inv ≫ (ρ_ c).hom ⊵ₗ m) := by
    rw [G.map_comp, ← Category.assoc (μₗ G c (𝟙_ C ⊙ₗ m)), ← Category.assoc (c ◁ _),
      ← dualUnit_tensor adj hadj c (𝟙_ C), ← dualUnit_naturality, Iso.inv_hom_id_assoc]
  have hin : ((αₗ c (𝟙_ C) m).inv ≫ (ρ_ c).hom ⊵ₗ m) ≫ c ⊴ₗ f ≫
      dagger ((αₗ c (𝟙_ C) m).inv ≫ (ρ_ c).hom ⊵ₗ m) = c ⊴ₗ (𝟙_ C ⊴ₗ f) := by
    have h : (ρ_ c).hom ⊵ₗ m ≫ c ⊴ₗ f = (c ⊗ 𝟙_ C) ⊴ₗ f ≫ (ρ_ c).hom ⊵ₗ m :=
      (action_exchange (ρ_ c).hom f).symm
    have h' : (ρ_ c).hom ⊵ₗ m ≫ (ρ_ c).inv ⊵ₗ m = 𝟙 _ := by
      rw [← comp_actionHomLeft, Iso.hom_inv_id, id_actionHomLeft]
    rw [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft,
      IsUnitaryModuleCategory.dagger_actionAssocIso_inv, IsUnitaryFusion.dagger_rightUnitor,
      Category.assoc, reassoc_of% h, reassoc_of% h', tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hd : dagger (dualUnit adj c) = dagger (G.map ((αₗ c (𝟙_ C) m).inv ≫ (ρ_ c).hom ⊵ₗ m)) ≫
      δₗ G c (𝟙_ C ⊙ₗ m) ≫ c ◁ dagger (dualUnit adj (𝟙_ C)) ≫ (ρ_ c).hom := by
    rw [hu, dagger_comp, dagger_comp, dagger_comp, hGμ, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_rightUnitor_inv]
    simp only [Category.assoc]
  rw [hd, ← hG, hu]
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, hin]
  have hμ : μₗ G c (𝟙_ C ⊙ₗ m) ≫ G.map (c ⊴ₗ (𝟙_ C ⊴ₗ f)) ≫ δₗ G c (𝟙_ C ⊙ₗ m) =
      c ◁ G.map (𝟙_ C ⊴ₗ f) := by
    rw [← μₗ_naturality_right_assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
    rfl
  rw [reassoc_of% hμ, unitLoop]
  simp

omit [G.LeftLinear C] hGμ hadj in
/-- The loop of the counit is a natural transformation of the identity functor. -/
theorem counitLoop_naturality (f : m ⟶ m) {n n' : M} (g : n ⟶ n') :
    g ≫ counitLoop adj f n' = counitLoop adj f n ≫ g := by
  have h := congrArg (fun x => dagger x) (dualCounit_naturality adj (dagger g))
  simp only [dagger_comp, dagger_dagger] at h
  rw [IsUnitaryModuleCategory.dagger_actionHomLeft, ← hG, dagger_dagger] at h
  have h' : G.map g ⊵ₗ m ≫ G.obj n' ⊴ₗ f = G.obj n ⊴ₗ f ≫ G.map g ⊵ₗ m :=
    (action_exchange (G.map g) f).symm
  rw [counitLoop, counitLoop, ← reassoc_of% h, reassoc_of% h', dualCounit_naturality]
  simp only [Category.assoc]

omit hG in
/-- The adjoint of the counit of the dual at `c ⊙ n`. -/
theorem dagger_dualCounit_action (c : C) (n : M) : dagger (dualCounit adj (c ⊙ₗ n)) =
    c ⊴ₗ dagger (dualCounit adj n) ≫ (αₗ c (G.obj n) m).inv ≫ μₗ G c n ⊵ₗ m := by
  rw [dualCounit_action adj hadj, dagger_comp, dagger_comp,
    IsUnitaryModuleCategory.dagger_actionHomRight, IsUnitaryModuleCategory.dagger_actionAssocIso,
    IsUnitaryModuleCategory.dagger_actionHomLeft, ← hGμ, dagger_dagger, Category.assoc]

omit hG in
/-- The loop of the counit commutes with the action. -/
theorem counitLoop_action (f : m ⟶ m) (c : C) (n : M) :
    counitLoop adj f (c ⊙ₗ n) = c ⊴ₗ counitLoop adj f n := by
  have hμ : μₗ G c n ⊵ₗ m ≫ δₗ G c n ⊵ₗ m = 𝟙 _ := by
    rw [← comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ, id_actionHomLeft]
  have hf : μₗ G c n ⊵ₗ m ≫ G.obj (c ⊙ₗ n) ⊴ₗ f = (c ⊗ G.obj n) ⊴ₗ f ≫ μₗ G c n ⊵ₗ m :=
    (action_exchange (μₗ G c n) f).symm
  rw [counitLoop, dagger_dualCounit_action adj hGμ hadj, dualCounit_action adj hadj]
  simp only [Category.assoc]
  rw [reassoc_of% hf, reassoc_of% hμ, tensor_actionHomRight, counitLoop, actionHomRight_comp,
    actionHomRight_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The loop of the counit is a scalar** when the module category is indecomposable. -/
theorem exists_counitLoop_eq_smul_id (hM : IsIndecomposableModuleCategory C M) (f : m ⟶ m) :
    ∃ t : ℂ, ∀ n : M, counitLoop adj f n = t • 𝟙 n := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsFiniteAbelian ℂ M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).1
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : ActionLinear ℂ C M := IsModuleCategory.toActionLinear
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  let ν : 𝟙_ (ModuleEnd ℂ C M) ⟶ 𝟙_ (ModuleEnd ℂ C M) :=
    ⟨{ app := fun n => counitLoop adj f n
       naturality := fun n n' g => counitLoop_naturality adj hG f g }, fun c n =>
      (Category.id_comp _).trans
        ((counitLoop_action adj hGμ hadj f c n).symm.trans (Category.comp_id _).symm)⟩
  obtain ⟨t, ht⟩ := (FullCentre.isFusion_moduleEnd_mop ℂ C M hM).unit_end.2 ν.mop
  refine ⟨t, fun n => ?_⟩
  have h := congrArg (fun g : 𝟙_ (ModuleEnd ℂ C M)ᴹᵒᵖ ⟶ 𝟙_ (ModuleEnd ℂ C M)ᴹᵒᵖ =>
    (ModuleEnd.natTrans g.unmop).app n) ht
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact h.symm

end TensorCat
