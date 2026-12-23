/-
Path components of arrows read as classes of 1-morphisms.
-/
import Canon.StatementNotions.HomotopyBicategoryMap
import Canon.StatementNotions.HomotopyOneCategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ArrowComponents

/-!
# Path components of arrows as classes of 1-morphisms

For a complete n-fold Segal space `W` with `n ≥ 2` the homotopy category of the first direction is
the category of isomorphism classes of 1-morphisms of the homotopy 2-category `h₂ W`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FurtherTheory.FusionLoops.HigherCat (isCompleteNFoldSegal_homSpace)
open StatementNotions

namespace FieldTheoryResults

universe u

variable {n : ℕ} {W W' : NUpleSimplicialSpace.{u} (n + 2)} {hW : IsNFoldSegal W}
  {hW' : IsNFoldSegal W'} {h : IsSegalSpace W.zeroSlice} {h' : IsSegalSpace W'.zeroSlice}

variable (hc : IsCompleteNFoldSegal W)

include hc in
/-- 1-morphisms whose arrows lie in one path component are isomorphic. -/
theorem nonempty_iso_of_component_eq {a b : HomotopyBicategory W hW} {f g : a ⟶ b}
    (e : component (h := h) (HomotopyBicategory.Hom.arrow f) =
      component (HomotopyBicategory.Hom.arrow g)) : Nonempty (f ≅ g) := by
  have : SSet.KanComplex ((W.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1)))) :=
    (isCompleteNFoldSegal_homSpace hc a.obj b.obj).2.1 _
  exact @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ f g this e

/-- A morphism of the first homotopy category is the component of a 1-morphism. -/
theorem exists_component_eq {a b : FirstHoCat W h} (u : a ⟶ b) :
    ∃ f : (⟨a.obj⟩ : HomotopyBicategory W hW) ⟶ ⟨b.obj⟩,
      component (h := h) (HomotopyBicategory.Hom.arrow f) = u :=
  ⟨HomotopyBicategory.homMk (SSet.π₀.mk_surjective u).choose,
    (SSet.π₀.mk_surjective u).choose_spec⟩

/-- The functor from path components of arrows to classes of 1-morphisms: the component of an arrow
goes to the class of the arrow. -/
noncomputable def arrowFunctor (hW : IsNFoldSegal W) (hc : IsCompleteNFoldSegal W) :
    FirstHoCat W h ⥤ HomotopyOneCategory (HomotopyBicategory W hW) where
  obj a := ⟨⟨a.obj⟩⟩
  map {a b} := SSet.π₀.lift (fun p => HomotopyOneCategory.homMk (HomotopyBicategory.homMk
      (a := (⟨a.obj⟩ : HomotopyBicategory W hW)) (b := ⟨b.obj⟩) p))
    fun _ _ e => Quotient.sound (nonempty_iso_of_component_eq hc (h := h) (SSet.π₀.sound e))
  map_id a := congrArg _ (component_arrow_id (h := h) (⟨a.obj⟩ : HomotopyBicategory W hW)).symm
  map_comp {a b c} u v := by
    obtain ⟨f, rfl⟩ := exists_component_eq (hW := hW) u
    obtain ⟨g, rfl⟩ := exists_component_eq (hW := hW) v
    exact congrArg _ (component_arrow_comp (h := h) hc f g).symm

/-- It sends the component of a 1-morphism to its class. -/
theorem arrowFunctor_map_component {a b : HomotopyBicategory W hW} (f : a ⟶ b) :
    (arrowFunctor (h := h) hW hc).map (component (HomotopyBicategory.Hom.arrow f)) =
      HomotopyOneCategory.homMk f :=
  rfl

instance full_arrowFunctor : (arrowFunctor (h := h) hW hc).Full where
  map_surjective := Quotient.ind fun f => ⟨_, arrowFunctor_map_component hc f⟩

instance faithful_arrowFunctor : (arrowFunctor (h := h) hW hc).Faithful where
  map_injective {a b} u v e := by
    obtain ⟨f, rfl⟩ := exists_component_eq (hW := hW) u
    obtain ⟨g, rfl⟩ := exists_component_eq (hW := hW) v
    exact (HomotopyOneCategory.homMk_eq_iff.1 e).elim (component_arrow_eq_of_iso hc)

instance essSurj_arrowFunctor : (arrowFunctor (h := h) hW hc).EssSurj where
  mem_essImage a := ⟨⟨a.as.obj⟩, ⟨Iso.refl _⟩⟩

instance isEquivalence_arrowFunctor : (arrowFunctor (h := h) hW hc).IsEquivalence where

/-- The component of an image is the image of the component. -/
theorem component_arrow_map (φ : W ⟶ W') {a b : HomotopyBicategory W hW} (f : a ⟶ b) :
    component (h := h') (HomotopyBicategory.Hom.arrow
        ((homotopyBicategoryMap (hY := hW') φ).map f)) =
      (FirstHoCat.map (h := h) φ).map (component (HomotopyBicategory.Hom.arrow f)) :=
  (SSet.mapπ₀_mk _ _).symm

/-- It sends the image of the component of a 1-morphism to the class of the image. -/
theorem arrowFunctor_map_map (hc' : IsCompleteNFoldSegal W') (φ : W ⟶ W')
    {a b : HomotopyBicategory W hW} (f : a ⟶ b) :
    (arrowFunctor (h := h') hW' hc').map ((FirstHoCat.map (h := h) φ).map
      (component (HomotopyBicategory.Hom.arrow f))) =
      HomotopyOneCategory.homMk ((homotopyBicategoryMap (hY := hW') φ).map f) :=
  (congrArg (arrowFunctor (h := h') hW' hc').map (component_arrow_map (hW' := hW') φ f).symm).trans
    (arrowFunctor_map_component hc' _)

end FieldTheoryResults
