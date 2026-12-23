/-
Morphisms of the homotopy 2-category read in the homotopy category.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.FirstHoCat.Complete
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Morphisms of the homotopy 2-category read in the homotopy category

For a complete n-fold Segal space `X` with `n ≥ 2`, a 1-morphism of the homotopy 2-category `h₂ X`
has a class in the homotopy category `h₁ X`: the class of its arrow. Isomorphic 1-morphisms have
equal classes and the class of a composite is the composite of the classes.

## Main results

* `FieldTheoryResults.nonempty_compFirst_comp_compSecond_iso`
* `FieldTheoryResults.homMk_arrow_eq_of_iso`, `FieldTheoryResults.homMk_arrow_comp`, `FieldTheoryResults.homMk_arrow_id`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FurtherTheory.FusionLoops.HigherCat (isCompleteNFoldSegal_homSpace
  isCompleteSegalSpace_zeroSlice)

namespace FieldTheoryResults

universe u

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hc : IsCompleteNFoldSegal X)
  {hX : IsNFoldSegal X} {a b c : HomotopyBicategory X hX}

/-- The two sides of a composition witness compose to its composite. -/
theorem nonempty_compFirst_comp_compSecond_iso (a b c : HomotopyBicategory X hX)
    (w : (X.compSpace a.obj b.obj c.obj).Obj) :
    Nonempty ((show a ⟶ b from HomotopyBicategory.homMk
          (objMap (X.compFirst a.obj b.obj c.obj) w)) ≫
        (show b ⟶ c from HomotopyBicategory.homMk (objMap (X.compSecond a.obj b.obj c.obj) w)) ≅
      (show a ⟶ c from
        HomotopyBicategory.homMk (objMap (X.compComposite a.obj b.obj c.obj) w))) := by
  rw [← simplexMap_edge₀₁, ← simplexMap_edge₁₂, ← simplexMap_edge₀₂]
  exact ⟨((isSegalDiagram_simplexDiagram hX).pairIso a.obj b.obj c.obj).app
    (⟨w⟩ : FirstHoCat (simplexSpace X ![a.obj, b.obj, c.obj]) (isSegalSpace_simplexSpace hX _))⟩

include hc in
/-- Isomorphic 1-morphisms have arrows in one path component. -/
theorem π₀_mk_arrow_eq_of_iso {f g : a ⟶ b} (i : f ≅ g) :
    (SSet.π₀.mk (HomotopyBicategory.Hom.arrow f) :
      SSet.π₀ ((X.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1))))) =
      SSet.π₀.mk (HomotopyBicategory.Hom.arrow g) :=
  FirstHoCat.π₀_eq_of_iso
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hc a.obj b.obj)) i

/-- The class of an identity 1-morphism is the identity. -/
theorem homMk_arrow_id (a : HomotopyBicategory X hX) :
    hoCat.homMk (HomotopyBicategory.Hom.arrow (𝟙 a)) = 𝟙 (hoCat.mk a.obj) := by
  rw [HomotopyBicategory.arrow_id]
  exact hoCat.homMk_idHom a.obj

include hc in
/-- Isomorphic 1-morphisms have one class. -/
theorem homMk_arrow_eq_of_iso {f g : a ⟶ b} (i : f ≅ g) :
    hoCat.homMk (HomotopyBicategory.Hom.arrow f) =
      hoCat.homMk (HomotopyBicategory.Hom.arrow g) := by
  have : SSet.KanComplex ((X.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1)))) :=
    (isCompleteNFoldSegal_homSpace hc a.obj b.obj).2.1 _
  exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_of_π₀_mk_eq _
      (π₀_mk_arrow_eq_of_iso hc i)))

include hc in
/-- Two composable arrows are, up to paths, the sides of a composition witness. -/
theorem exists_witness_of_arrows {x y z : X.Obj} (p : (X.homSpace x y).Obj)
    (q : (X.homSpace y z).Obj) : ∃ w : (X.compSpace x y z).Obj,
      (SSet.π₀.mk (objMap (X.compFirst x y z) w) :
          SSet.π₀ ((X.homSpace x y).obj (op (zeroIndex (n + 1))))) = SSet.π₀.mk p ∧
        (SSet.π₀.mk (objMap (X.compSecond x y z) w) :
          SSet.π₀ ((X.homSpace y z).obj (op (zeroIndex (n + 1))))) = SSet.π₀.mk q := by
  obtain ⟨_, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique
    (isCompleteSegalSpace_zeroSlice hc).1 (x := X.objZero x) (y := X.objZero y)
    (z := X.objZero z) (SSet.π₀.mk p) (SSet.π₀.mk q)
  exact ⟨t, h₁, h₂⟩

include hc in
/-- The class of a composite is the composite of the classes. -/
theorem homMk_arrow_comp (f : a ⟶ b) (g : b ⟶ c) :
    hoCat.homMk (HomotopyBicategory.Hom.arrow (f ≫ g)) =
      hoCat.homMk (HomotopyBicategory.Hom.arrow f) ≫
        hoCat.homMk (HomotopyBicategory.Hom.arrow g) := by
  obtain ⟨w, h₁, h₂⟩ := exists_witness_of_arrows hc f.arrow g.arrow
  have hf : SSet.KanComplex ((X.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1)))) :=
    (isCompleteNFoldSegal_homSpace hc a.obj b.obj).2.1 _
  have hg : SSet.KanComplex ((X.homSpace b.obj c.obj).obj (op (zeroIndex (n + 1)))) :=
    (isCompleteNFoldSegal_homSpace hc b.obj c.obj).2.1 _
  obtain ⟨i⟩ := @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ f
    (HomotopyBicategory.homMk (a := a) (b := b) (objMap (X.compFirst a.obj b.obj c.obj) w))
    hf h₁.symm
  obtain ⟨j⟩ := @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ g
    (HomotopyBicategory.homMk (a := b) (b := c) (objMap (X.compSecond a.obj b.obj c.obj) w))
    hg h₂.symm
  obtain ⟨k₀⟩ := nonempty_compFirst_comp_compSecond_iso a b c w
  let k := Bicategory.whiskerRightIso i g ≪≫ Bicategory.whiskerLeftIso _ j ≪≫ k₀
  calc _ = hoCat.homMk (objMap (X.compComposite a.obj b.obj c.obj) w) :=
        homMk_arrow_eq_of_iso hc k
    _ = _ := (hoCat.homMk_comp w).symm
    _ = _ := congrArg₂ (· ≫ ·) (homMk_arrow_eq_of_iso hc i).symm
        (homMk_arrow_eq_of_iso hc j).symm

end FieldTheoryResults
