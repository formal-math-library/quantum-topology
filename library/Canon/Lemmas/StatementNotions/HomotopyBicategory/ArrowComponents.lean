/-
Path components of 1-morphisms of the homotopy 2-category.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.HoCatClasses

/-!
# Path components of 1-morphisms of the homotopy 2-category

For a complete n-fold Segal space `W` with `n ≥ 2` the path component of the arrow of a
1-morphism of `h₂ W` is a morphism of the homotopy category of the first direction of `W`: the
identity and composition go to the identity and to composition, and isomorphic 1-morphisms have
one component. Read in a space of arrows, this sends the 1-morphisms to the 2-morphisms one level
up.

## Main results

* `FieldTheoryResults.component_arrow_id`, `FieldTheoryResults.component_arrow_comp`,
  `FieldTheoryResults.component_arrow_eq_of_iso`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FurtherTheory.FusionLoops.HigherCat (isCompleteNFoldSegal_homSpace)

namespace FieldTheoryResults

universe u

section Points

variable {n : ℕ} {W : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace W.zeroSlice}

/-- The path component of an arrow, as a morphism of the first homotopy category. -/
noncomputable def component {x y : W.Obj} (p : (W.homSpace x y).Obj) :
    FirstHoCat.Hom (h := h) ⟨x⟩ ⟨y⟩ :=
  SSet.π₀.mk (X := mapSpace W.zeroSlice (W.objZero x) (W.objZero y)) p

/-- Arrows in one path component give one morphism. -/
theorem component_eq {x y : W.Obj} {p q : (W.homSpace x y).Obj}
    (e : (SSet.π₀.mk p : SSet.π₀ ((W.homSpace x y).obj (op (zeroIndex n)))) = SSet.π₀.mk q) :
    component (h := h) p = component q :=
  e

/-- The component of an identity arrow is the identity. -/
theorem component_idHom (x : W.Obj) :
    component (h := h) (W.idHom x) =
      (CategoryStruct.id (⟨x⟩ : FirstHoCat W h) : FirstHoCat.Hom (h := h) ⟨x⟩ ⟨x⟩) :=
  congrArg (fun e => SSet.π₀.mk (X := mapSpace W.zeroSlice (W.objZero x) (W.objZero x)) e)
    (W.idHom_eq_idPoint x)

/-- The composite of the components of the sides of a witness is that of its composite. -/
theorem component_witness {x y z : W.Obj} (w : (W.compSpace x y z).Obj) :
    FirstHoCat.comp (component (h := h) (objMap (W.compFirst x y z) w))
        (component (objMap (W.compSecond x y z) w)) =
      component (objMap (W.compComposite x y z) w) :=
  FirstHoCat.comp_eq (a := (⟨x⟩ : FirstHoCat W h)) (b := ⟨y⟩) (c := ⟨z⟩) ⟨w, rfl, rfl, rfl⟩

end Points

variable {n : ℕ} {W : NUpleSimplicialSpace.{u} (n + 2)} {hW : IsNFoldSegal W}
  {a b c : HomotopyBicategory W hW} {h : IsSegalSpace W.zeroSlice}

/-- The component of an identity 1-morphism is the identity. -/
theorem component_arrow_id (a : HomotopyBicategory W hW) :
    component (h := h) (HomotopyBicategory.Hom.arrow (𝟙 a)) =
      (CategoryStruct.id (⟨a.obj⟩ : FirstHoCat W h) :
        FirstHoCat.Hom (h := h) ⟨a.obj⟩ ⟨a.obj⟩) := by
  rw [HomotopyBicategory.arrow_id]
  exact component_idHom a.obj

variable (hc : IsCompleteNFoldSegal W)
include hc

/-- Isomorphic 1-morphisms have one component. -/
theorem component_arrow_eq_of_iso {f g : a ⟶ b} (i : f ≅ g) :
    component (h := h) (HomotopyBicategory.Hom.arrow f) =
      component (HomotopyBicategory.Hom.arrow g) :=
  component_eq (π₀_mk_arrow_eq_of_iso hc i)

/-- The component of a composite is the composite of the components. -/
theorem component_arrow_comp (f : a ⟶ b) (g : b ⟶ c) :
    component (h := h) (HomotopyBicategory.Hom.arrow (f ≫ g)) =
      FirstHoCat.comp (component (HomotopyBicategory.Hom.arrow f))
        (component (HomotopyBicategory.Hom.arrow g)) := by
  obtain ⟨w, h₁, h₂⟩ := exists_witness_of_arrows hc f.arrow g.arrow
  have hf : SSet.KanComplex ((W.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1)))) :=
    (isCompleteNFoldSegal_homSpace hc a.obj b.obj).2.1 _
  have hg : SSet.KanComplex ((W.homSpace b.obj c.obj).obj (op (zeroIndex (n + 1)))) :=
    (isCompleteNFoldSegal_homSpace hc b.obj c.obj).2.1 _
  obtain ⟨i⟩ := @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ f
    (HomotopyBicategory.homMk (a := a) (b := b) (objMap (W.compFirst a.obj b.obj c.obj) w))
    hf h₁.symm
  obtain ⟨j⟩ := @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ g
    (HomotopyBicategory.homMk (a := b) (b := c) (objMap (W.compSecond a.obj b.obj c.obj) w))
    hg h₂.symm
  obtain ⟨k₀⟩ := nonempty_compFirst_comp_compSecond_iso a b c w
  let k := Bicategory.whiskerRightIso i g ≪≫ Bicategory.whiskerLeftIso _ j ≪≫ k₀
  exact (component_arrow_eq_of_iso hc k).trans ((component_witness w).symm.trans
    (congrArg₂ FirstHoCat.comp (component_eq h₁) (component_eq h₂)))

end FieldTheoryResults
