import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.VertexProducts
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ZeroAbove
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Coreflective subcategories of multi-indices

Indices vanishing in a direction form a coreflective subcategory, by resetting that entry, and so
do, among these, the indices vanishing above the direction as well.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- A retraction onto a full subcategory, with a map to the identity invertible on the subcategory
and taken by the retraction to itself, is right adjoint to the inclusion. -/
noncomputable def coreflectionAdjunction {C : Type} [SmallCategory C] {P : ObjectProperty C}
    (r : C ⥤ P.FullSubcategory) (ε : r ⋙ P.ι ⟶ 𝟭 C)
    (hiso : ∀ k : P.FullSubcategory, IsIso (ε.app k.obj))
    (hε : ∀ x, P.ι.map (r.map (ε.app x)) = ε.app (r.obj x).obj) : P.ι ⊣ r :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun k x ↦
        { toFun := fun f ↦ ObjectProperty.homMk
            (haveI := hiso k; inv (ε.app k.obj) ≫ (r.map f).hom)
          invFun := fun g ↦ g.hom ≫ ε.app x
          left_inv := fun f ↦ by
            have := hiso k
            change (inv (ε.app k.obj) ≫ (r.map f).hom) ≫ ε.app x = f
            rw [Category.assoc]
            exact (congrArg (_ ≫ ·) (ε.naturality f)).trans (IsIso.inv_hom_id_assoc _ _)
          right_inv := fun g ↦ by
            have := hiso k
            refine ObjectProperty.hom_ext _ ?_
            change inv (ε.app k.obj) ≫ P.ι.map (r.map (g.hom ≫ ε.app x)) = g.hom
            rw [IsIso.inv_comp_eq, Functor.map_comp, Functor.map_comp]
            refine (congrArg (_ ≫ ·) (hε x)).trans ?_
            exact ε.naturality g.hom }
      homEquiv_naturality_left_symm := fun f g ↦ Category.assoc _ _ _
      homEquiv_naturality_right := fun {k x y} f g ↦ by
        refine ObjectProperty.hom_ext _ ?_
        change _ ≫ (r.map (f ≫ g)).hom = (_ ≫ (r.map f).hom) ≫ (r.map g).hom
        rw [Functor.map_comp, Category.assoc]
        rfl }

namespace MultiSimplex

variable {n : ℕ} (i : Fin n)

/-- The map onto the multi-index reset in a direction. -/
def toReset (x : MultiSimplex n) : x ⟶ (reset i).obj x := fun j ↦
  if h : j = i then SimplexCategory.const (x j) ⦋0⦌ 0 ≫
    eqToHom ((reset_obj_self i x).symm.trans (congrArg ((reset i).obj x) h.symm))
  else eqToHom (reset_obj_of_ne i h x).symm

theorem toReset_of_ne {j : Fin n} (h : j ≠ i) (x : MultiSimplex n) :
    toReset i x j = eqToHom (reset_obj_of_ne i h x).symm :=
  dif_neg h

theorem comp_toReset {x y : MultiSimplex n} (u : x ⟶ y) :
    u ≫ toReset i y = toReset i x ≫ (reset i).map u := by
  funext j
  change u j ≫ toReset i y j = toReset i x j ≫ (reset i).map u j
  by_cases h : j = i
  · subst h
    exact Subsingleton.elim _ _
  · rw [toReset_of_ne i h, toReset_of_ne i h, reset_map_of_ne i h, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

theorem toReset_eq_eqToHom {x : MultiSimplex n} (hx : x i = ⦋0⦌) :
    toReset i x = eqToHom (reset_obj_eq_self i hx).symm := by
  funext j
  rw [Functor.eqToHom_proj]
  by_cases h : j = i
  · subst h
    exact Subsingleton.elim _ _
  · exact toReset_of_ne i h x

theorem reset_map_toReset (x : MultiSimplex n) :
    (reset i).map (toReset i x) = toReset i ((reset i).obj x) := by
  funext j
  by_cases h : j = i
  · subst h
    exact Subsingleton.elim _ _
  · rw [reset_map_of_ne i h, toReset_of_ne i h, toReset_of_ne i h, eqToHom_trans, eqToHom_trans]

end MultiSimplex

namespace vertexProducts

variable (D : Type) [SmallCategory D] {n : ℕ} (i : Fin n)

/-- The map from the index reset in a direction. -/
abbrev resetHom (x : D × (MultiSimplex n)ᵒᵖ) : (incl D i).obj ((retraction D i).obj x) ⟶ x :=
  Prod.mkHom (𝟙 x.1) (MultiSimplex.toReset i x.2.unop).op

/-- The maps from the reset indices, natural in the index. -/
def resetCounit : retraction D i ⋙ incl D i ⟶ 𝟭 (D × (MultiSimplex n)ᵒᵖ) where
  app := resetHom D i
  naturality _ _ f := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (MultiSimplex.comp_toReset i f.2.unop).symm)

/-- The inclusion of the indices vanishing in a direction is left adjoint to resetting. -/
noncomputable def inclAdjunction : incl D i ⊣ retraction D i :=
  coreflectionAdjunction (retraction D i) (resetCounit D i)
    (fun k ↦ by
      have e : resetHom D i k.obj = eqToHom
          (congrArg (fun k ↦ k.obj) (retraction_obj_incl D i k)) := by
        rw [mkHom_eq_eqToHom D]
        refine Prod.ext rfl ?_
        change (MultiSimplex.toReset i k.obj.2.unop).op = _
        rw [MultiSimplex.toReset_eq_eqToHom i k.property, eqToHom_op]
      change IsIso (resetHom D i k.obj)
      rw [e]
      infer_instance)
    fun x ↦ Prod.ext rfl (Quiver.Hom.unop_inj (MultiSimplex.reset_map_toReset i x.2.unop))

end vertexProducts

namespace MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

theorem toZeroAbove_eq_eqToHom {x : MultiSimplex n} (hx : zeroAbove i x = x) :
    toZeroAbove i x = eqToHom hx.symm := by
  funext j
  rw [Functor.eqToHom_proj]
  by_cases h : i < j
  · have : Subsingleton (x j ⟶ zeroAbove i x j) := by
      rw [show zeroAbove i x j = ⦋0⦌ from if_pos h]
      infer_instance
    exact Subsingleton.elim _ _
  · exact dif_neg h

theorem zeroAbove_zeroAbove (x : MultiSimplex n) :
    zeroAbove i (zeroAbove i x) = zeroAbove i x :=
  funext fun j ↦ by
    by_cases h : i < j
    · exact (if_pos h).trans (if_pos h).symm
    · exact if_neg h

theorem zeroAboveMap_toZeroAbove (x : MultiSimplex n) :
    zeroAboveMap i (toZeroAbove i x) = toZeroAbove i (zeroAbove i x) := by
  funext j
  by_cases h : i < j
  · have : Subsingleton (zeroAbove i x j ⟶ zeroAbove i (zeroAbove i x) j) := by
      rw [show zeroAbove i (zeroAbove i x) j = ⦋0⦌ from if_pos h]
      infer_instance
    exact Subsingleton.elim _ _
  · simp only [zeroAboveMap, toZeroAbove, dif_neg h]
    exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))

end MultiSimplicialSpace

namespace vertexProducts

open MultiSimplicialSpace

variable (D : Type) [SmallCategory D] {n : ℕ} (i : Fin n)

/-- Among the indices vanishing in a direction, those vanishing above it. -/
abbrev VanishingAbove : Type :=
  ObjectProperty.FullSubcategory fun k : Vanishing D i ↦ zeroAbove i k.obj.2.unop = k.obj.2.unop

/-- The inclusion of the indices vanishing above a direction. -/
abbrev aboveIncl : VanishingAbove D i ⥤ Vanishing D i :=
  ObjectProperty.ι _

theorem zeroAbove_apply_self (x : MultiSimplex n) : zeroAbove i x i = x i :=
  if_neg (lt_irrefl i)

/-- Setting the entries above the direction to zero. -/
abbrev aboveRetraction : Vanishing D i ⥤ VanishingAbove D i :=
  ObjectProperty.lift _ (ObjectProperty.lift _
    (incl D i ⋙ (𝟭 D).prod (zeroAboveFunctor i).op)
    fun k ↦ (zeroAbove_apply_self i _).trans k.property) fun _ ↦ zeroAbove_zeroAbove i _

/-- The maps from the indices vanishing above the direction, natural in the index. -/
def aboveCounit : aboveRetraction D i ⋙ aboveIncl D i ⟶ 𝟭 (Vanishing D i) where
  app k := ObjectProperty.homMk (Prod.mkHom (𝟙 k.obj.1) (toZeroAbove i k.obj.2.unop).op)
  naturality _ _ g := ObjectProperty.hom_ext _
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Quiver.Hom.unop_inj (comp_toZeroAbove i g.hom.2.unop).symm))

instance isIso_aboveCounit (k : VanishingAbove D i) : IsIso ((aboveCounit D i).app k.obj) := by
  have h : ((aboveRetraction D i ⋙ aboveIncl D i).obj k.obj).obj = k.obj.obj :=
    Prod.ext (x := ((aboveRetraction D i ⋙ aboveIncl D i).obj k.obj).obj) rfl
      (congrArg op k.property)
  have e : (aboveCounit D i).app k.obj = eqToHom (ObjectProperty.FullSubcategory.ext h) := by
    apply (incl D i).map_injective
    rw [incl_map_eqToHom, mkHom_eq_eqToHom D]
    refine Prod.ext rfl ?_
    change (toZeroAbove i k.obj.obj.2.unop).op = _
    rw [toZeroAbove_eq_eqToHom i k.property, eqToHom_op]
    rfl
  rw [e]
  infer_instance

/-- The inclusion of the indices vanishing above the direction is left adjoint to setting those
entries to zero. -/
noncomputable def aboveAdjunction : aboveIncl D i ⊣ aboveRetraction D i :=
  coreflectionAdjunction (aboveRetraction D i) (aboveCounit D i) (isIso_aboveCounit D i) fun k ↦
    ObjectProperty.hom_ext _
      (Prod.ext rfl (Quiver.Hom.unop_inj (zeroAboveMap_toZeroAbove i k.obj.2.unop)))

end vertexProducts

end Canon
