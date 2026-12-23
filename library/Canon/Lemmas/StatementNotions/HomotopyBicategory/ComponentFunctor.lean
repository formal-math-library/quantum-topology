/-
Path components of arrows as classes of 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ArrowComponents
import Canon.Lemmas.StatementNotions.HomotopyOneCategory
import Canon.StatementNotions.HomotopyBicategoryMap

/-!
# Path components of arrows as classes of 1-morphisms

The homotopy category of the first direction of an n-fold Segal space `W` with `n ≥ 2` has the path
components of arrows as morphisms. They go to the isomorphism classes of 1-morphisms of the homotopy
2-category `h₂ W`. For a complete `W` this is an equivalence.

## Main definitions

* `FieldTheoryResults.componentFunctor hW`: this functor.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open StatementNotions

namespace FieldTheoryResults

universe u

variable {n : ℕ} {W W' : NUpleSimplicialSpace.{u} (n + 2)} {hW : IsNFoldSegal W}
  {hW' : IsNFoldSegal W'} {h : IsSegalSpace W.zeroSlice} {h' : IsSegalSpace W'.zeroSlice}

/-- 1-morphisms whose arrows lie in one path component are isomorphic. -/
theorem nonempty_iso_of_component_arrow_eq {a b : HomotopyBicategory W hW} {f g : a ⟶ b}
    (e : component (h := h) (HomotopyBicategory.Hom.arrow f) =
      component (HomotopyBicategory.Hom.arrow g)) : Nonempty (f ≅ g) := by
  have : SSet.KanComplex ((W.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1)))) :=
    kanComplex_simplexSpace hW ![a.obj, b.obj] _
  exact @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ f g this e

/-- Two composable arrows are, up to paths, the sides of a composition witness. -/
theorem exists_witness (h : IsSegalSpace W.zeroSlice) {x y z : W.Obj} (p : (W.homSpace x y).Obj)
    (q : (W.homSpace y z).Obj) : ∃ w : (W.compSpace x y z).Obj,
      component (h := h) (objMap (W.compFirst x y z) w) = component p ∧
        component (h := h) (objMap (W.compSecond x y z) w) = component q := by
  obtain ⟨_, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique h (x := W.objZero x)
    (y := W.objZero y) (z := W.objZero z) (SSet.π₀.mk p) (SSet.π₀.mk q)
  exact ⟨t, h₁, h₂⟩

/-- The composite of two components is the component of a composite. -/
theorem exists_iso_comp (h : IsSegalSpace W.zeroSlice) {a b c : HomotopyBicategory W hW}
    (f : a ⟶ b) (g : b ⟶ c) : ∃ k : a ⟶ c, Nonempty (f ≫ g ≅ k) ∧
      FirstHoCat.comp (component (h := h) (HomotopyBicategory.Hom.arrow f))
        (component (HomotopyBicategory.Hom.arrow g)) =
          component (HomotopyBicategory.Hom.arrow k) := by
  obtain ⟨w, e₁, e₂⟩ := exists_witness h f.arrow g.arrow
  obtain ⟨i⟩ := nonempty_iso_of_component_arrow_eq (h := h) (f := f)
    (g := HomotopyBicategory.homMk (a := a) (b := b) _) e₁.symm
  obtain ⟨j⟩ := nonempty_iso_of_component_arrow_eq (h := h) (f := g)
    (g := HomotopyBicategory.homMk (a := b) (b := c) _) e₂.symm
  obtain ⟨k⟩ := nonempty_compFirst_comp_compSecond_iso a b c w
  have e : FirstHoCat.comp (component (h := h) f.arrow) (component g.arrow) =
      component (objMap (W.compComposite a.obj b.obj c.obj) w) :=
    (congrArg₂ FirstHoCat.comp e₁.symm e₂.symm).trans (component_witness w)
  exact ⟨HomotopyBicategory.homMk (objMap (W.compComposite a.obj b.obj c.obj) w),
    ⟨Bicategory.whiskerRightIso i g ≪≫ Bicategory.whiskerLeftIso _ j ≪≫ k⟩, e⟩

/-- A morphism of the first homotopy category is the component of a 1-morphism. -/
theorem exists_component_arrow_eq {a b : FirstHoCat W h} (u : a ⟶ b) :
    ∃ f : (⟨a.obj⟩ : HomotopyBicategory W hW) ⟶ ⟨b.obj⟩,
      component (h := h) (HomotopyBicategory.Hom.arrow f) = u :=
  ⟨HomotopyBicategory.homMk (SSet.π₀.mk_surjective u).choose,
    (SSet.π₀.mk_surjective u).choose_spec⟩

/-- The functor from path components of arrows to classes of 1-morphisms: the component of an arrow
goes to the class of the arrow. -/
noncomputable def componentFunctor (hW : IsNFoldSegal W) (h : IsSegalSpace W.zeroSlice) :
    Cat.of (FirstHoCat W h) ⥤ HomotopyOneCategory (Bicat.of (HomotopyBicategory W hW)) where
  obj a := ⟨⟨a.obj⟩⟩
  map {a b} := SSet.π₀.lift (fun p => HomotopyOneCategory.homMk (HomotopyBicategory.homMk
      (a := (⟨a.obj⟩ : HomotopyBicategory W hW)) (b := ⟨b.obj⟩) p))
    fun _ _ e => Quotient.sound (nonempty_iso_of_component_arrow_eq (h := h) (SSet.π₀.sound e))
  map_id a := congrArg _ (component_arrow_id (h := h) (⟨a.obj⟩ : HomotopyBicategory W hW)).symm
  map_comp {a b c} u v := by
    obtain ⟨f, rfl⟩ := exists_component_arrow_eq (hW := hW) u
    obtain ⟨g, rfl⟩ := exists_component_arrow_eq (hW := hW) v
    obtain ⟨k, i, e⟩ := exists_iso_comp h f g
    exact (congrArg _ e).trans ((HomotopyOneCategory.homMk_eq_iff (B := HomotopyBicategory W hW)).2
      (i.map Iso.symm))

/-- It sends the component of a 1-morphism to its class. -/
theorem componentFunctor_map_component {a b : HomotopyBicategory W hW} (f : a ⟶ b) :
    (componentFunctor hW h).map (component (HomotopyBicategory.Hom.arrow f)) =
      HomotopyOneCategory.homMk f :=
  rfl

/-- It is natural. -/
theorem componentFunctor_comp_map (φ : W ⟶ W') :
    componentFunctor hW h ⋙ HomotopyOneCategory.map (homotopyBicategoryMap (hY := hW') φ) =
      FirstHoCat.map (h' := h') φ ⋙ componentFunctor hW' h' :=
  Functor.hext (fun _ => rfl) fun a b u => by
    obtain ⟨f, rfl⟩ := exists_component_arrow_eq (hW := hW) u
    have e : component (h := h') (HomotopyBicategory.Hom.arrow
        ((homotopyBicategoryMap (hY := hW') φ).map f)) = (FirstHoCat.map (h := h) φ).map
          (component (HomotopyBicategory.Hom.arrow f)) := (SSet.mapπ₀_mk _ _).symm
    exact heq_of_eq (congrArg (componentFunctor hW' h').map e)

/-- For a complete Segal space it is an equivalence. -/
theorem isEquivalence_componentFunctor (hc : IsCompleteNFoldSegal W) :
    (componentFunctor hW h).IsEquivalence where
  faithful := ⟨fun {a b} u v e => by
    obtain ⟨f, rfl⟩ := exists_component_arrow_eq (hW := hW) u
    obtain ⟨g, rfl⟩ := exists_component_arrow_eq (hW := hW) v
    exact (HomotopyOneCategory.homMk_eq_iff.1 e).elim (component_arrow_eq_of_iso hc)⟩
  full := ⟨fun {a b} => Quotient.ind fun f => ⟨_, componentFunctor_map_component f⟩⟩
  essSurj := ⟨fun a => ⟨⟨a.as.obj⟩, ⟨Iso.refl _⟩⟩⟩

end FieldTheoryResults
