import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Actions
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Small
import Canon.Other.Proofs.Lemmas.Category.Action.ShrinkHoms

/-!
# The bimodule category of module functors

For a `C`-`D`-bimodule category `M` and a `C`-`E`-bimodule category `L` with actions cocontinuous
in each variable, the cocontinuous module functors from `M` to `L`, with small spaces of
morphisms, form a `D`-`E`-bimodule category with actions cocontinuous in each variable.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃ u₄ u₅ u₆

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]

omit [Preadditive C] [Linear k C] in
/-- A cocone of module functors is a colimit if it is one at every object. -/
theorem nonempty_isColimit_of_evaluation {J : Type v} [Category.{v} J]
    {K : J ⥤ CocontinuousModuleFunctor k C M L} (s : Cocone K)
    (h : ∀ m, Nonempty (IsColimit ((forget k C M L ⋙ (evaluation M L).obj m).mapCocone s))) :
    Nonempty (IsColimit s) := by
  have := fun m : M ↦ preservesColimitsOfShape_evaluation (k := k) (C := C) (L := L) (J := J) m
  let hc := colimitCoconeIsColimit K
  have : IsIso (hc.desc s) := isIso_of_isIso_app _ fun m ↦ by
    obtain ⟨hs⟩ := h m
    let F := forget k C M L ⋙ (evaluation M L).obj m
    let hc' := isColimitOfPreserves F hc
    let f : F.mapCocone (colimitCocone K) ⟶ F.mapCocone s :=
      (Cocone.functoriality K F).map (hc.descCoconeMorphism s)
    have : IsIso f := IsColimit.hom_isIso hc' hs f
    exact inferInstanceAs (IsIso ((Cocone.forget _).map f))
  exact ⟨IsColimit.ofPointIso hc⟩

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

omit [Preadditive C] [Linear k C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)] in
/-- Components of identities of the small copy. -/
theorem app_inverse_map_id (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) (m : M) :
    app ((ShrinkHoms.inverse _).map (𝟙 X)) m =
      𝟙 ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) :=
  congrArg (fun t ↦ app t m) ((ShrinkHoms.inverse _).map_id X)

omit [Preadditive C] [Linear k C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)] in
/-- Components of composites of the small copy. -/
theorem app_inverse_map_comp {X Y Z : ShrinkHoms (CocontinuousModuleFunctor k C M L)}
    (f : X ⟶ Y) (f' : Y ⟶ Z) (m : M) :
    app ((ShrinkHoms.inverse _).map (f ≫ f')) m =
      app ((ShrinkHoms.inverse _).map f) m ≫ app ((ShrinkHoms.inverse _).map f') m :=
  congrArg (fun t ↦ app t m) ((ShrinkHoms.inverse _).map_comp f f')

omit [Preadditive C] [Linear k C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)] in
/-- Equal morphisms have equal components. -/
theorem app_congr {F G : CocontinuousModuleFunctor k C M L} {α β : F ⟶ G} (h : α = β) (m : M) :
    app α m = app β m :=
  congrArg (fun t ↦ app t m) h

omit [Preadditive C] [Linear k C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)] in
/-- A square in the small copy commutes at an object if the components do. -/
theorem app_inverse_map_square {X Y Y' Z : ShrinkHoms (CocontinuousModuleFunctor k C M L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {m : M} {a b c d}
    (hf : app ((ShrinkHoms.inverse _).map f) m = a) (hg : app ((ShrinkHoms.inverse _).map g) m = b)
    (hf' : app ((ShrinkHoms.inverse _).map f') m = c)
    (hg' : app ((ShrinkHoms.inverse _).map g') m = d) (h : a ≫ b = c ≫ d) :
    app ((ShrinkHoms.inverse _).map (f ≫ g)) m = app ((ShrinkHoms.inverse _).map (f' ≫ g')) m := by
  rw [app_inverse_map_comp, app_inverse_map_comp, hf, hg, hf', hg', h]

omit [Preadditive C] [Linear k C] in
/-- A functor into module functors preserves colimits if all its evaluations do. -/
theorem preservesColimitsOfSize_of_evaluation {X : Type u₆} [Category.{v} X]
    (G : X ⥤ ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (h : ∀ m, PreservesColimitsOfSize.{v, v}
      (G ⋙ (ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m)) :
    PreservesColimitsOfSize.{v, v} G := by
  let e := ShrinkHoms.equivalence.{v} (CocontinuousModuleFunctor k C M L)
  refine ⟨fun {J} _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  obtain ⟨hc'⟩ := nonempty_isColimit_of_evaluation ((G ⋙ e.inverse).mapCocone c) fun m ↦
    ⟨isColimitOfPreserves (G ⋙ e.inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m) hc⟩
  exact ⟨isColimitOfReflects e.inverse hc'⟩

section

variable [IsBilinearAction k C L]

omit [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)] in
@[simp]
theorem app_inverse_map_add {X Y : ShrinkHoms (CocontinuousModuleFunctor k C M L)}
    (f g : X ⟶ Y) (m : M) :
    app ((ShrinkHoms.inverse _).map (f + g)) m =
      app ((ShrinkHoms.inverse _).map f) m + app ((ShrinkHoms.inverse _).map g) m :=
  congrArg (fun t ↦ app t m)
    ((ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)).map_add (f := f) (g := g))

omit [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)] in
@[simp]
theorem app_inverse_map_smul {X Y : ShrinkHoms (CocontinuousModuleFunctor k C M L)}
    (r : k) (f : X ⟶ Y) (m : M) :
    app ((ShrinkHoms.inverse _).map (r • f)) m = r • app ((ShrinkHoms.inverse _).map f) m :=
  congrArg (fun t ↦ app t m) (inverse_map_smul r f)

omit [Preadditive C] [Linear k C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [IsBilinearAction k C L] in
/-- Morphisms of the small copy are determined by their components. -/
theorem shrink_hom_ext {X Y : ShrinkHoms (CocontinuousModuleFunctor k C M L)} {f g : X ⟶ Y}
    (h : ∀ m, app ((ShrinkHoms.inverse _).map f) m = app ((ShrinkHoms.inverse _).map g) m) :
    f = g :=
  shrinkHoms_hom_ext (hom_ext h)

variable [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]

omit [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [IsBilinearAction k C L] in
/-- Acting on module functors by a fixed object of `D` preserves colimits. -/
theorem preservesColimits_precomp_left (d : D) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft 
      (ShrinkHoms (CocontinuousModuleFunctor k C M L)) d) := by
  refine preservesColimitsOfSize_of_evaluation _ fun m ↦ ⟨fun {J} _ ↦ ?_⟩
  have := preservesColimitsOfShape_evaluation (k := k) (C := C) (L := L) (J := J) (m ⊙ᵣ d)
  let e : (ShrinkHoms.equivalence (CocontinuousModuleFunctor k C M L)).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj (m ⊙ᵣ d) ≅
    MonoidalLeftAction.actionLeft (ShrinkHoms (CocontinuousModuleFunctor k C M L)) d ⋙
      (ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_actionHomRight d f)).symm
  exact preservesColimitsOfShape_of_natIso (J := J) e

omit [IsBilinearAction k C L] in
/-- Acting on a fixed module functor by objects of `D` preserves colimits. -/
theorem preservesColimits_precomp_right (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight D X) := by
  refine preservesColimitsOfSize_of_evaluation _ fun m ↦ ?_
  let e : MonoidalRightAction.actionLeft D m ⋙ (ShrinkHoms.fromShrinkHoms X).obj.functor ≅
    MonoidalLeftAction.actionRight D X ⋙ (ShrinkHoms.equivalence _).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj m :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {d d'} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_actionHomLeft f X)).symm
  exact preservesColimits_of_natIso e

omit [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]
  [IsBilinearAction k C L] in
/-- Acting on module functors by a fixed object of `E` preserves colimits. -/
theorem preservesColimits_postcomp_right (e' : E) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight 
      (ShrinkHoms (CocontinuousModuleFunctor k C M L)) e') := by
  refine preservesColimitsOfSize_of_evaluation _ fun m ↦ ⟨fun {J} _ ↦ ?_⟩
  have := preservesColimitsOfShape_evaluation (k := k) (C := C) (L := L) (J := J) m
  let e : ((ShrinkHoms.equivalence (CocontinuousModuleFunctor k C M L)).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj m) ⋙ MonoidalRightAction.actionRight L e' ≅
    MonoidalRightAction.actionRight (ShrinkHoms (CocontinuousModuleFunctor k C M L)) e' ⋙
      (ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_rightActionHomLeft f e')).symm
  exact preservesColimitsOfShape_of_natIso (J := J) e

omit [IsBilinearAction k C L] in
/-- Acting on a fixed module functor by objects of `E` preserves colimits. -/
theorem preservesColimits_postcomp_left (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E X) := by
  refine preservesColimitsOfSize_of_evaluation _ fun m ↦ ?_
  let e : MonoidalRightAction.actionLeft E ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) ≅
    MonoidalRightAction.actionLeft E X ⋙ (ShrinkHoms.equivalence _).inverse ⋙
      forget k C M L ⋙ (evaluation M L).obj m :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {e₁ e₂} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_rightActionHomRight X f)).symm
  exact preservesColimits_of_natIso e

/-- The isomorphism by which the two actions on module functors commute. -/
noncomputable def shrinkMiddle (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (e : E) :
    (d ⊙ₗ X) ⊙ᵣ e ≅ d ⊙ₗ (X ⊙ᵣ e) :=
  (ShrinkHoms.functor _).mapIso (middleIso d (ShrinkHoms.fromShrinkHoms X) e)

omit [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [IsBilinearAction k C L]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
theorem app_shrinkMiddle_hom (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) (e : E)
    (m : M) :
    app ((ShrinkHoms.inverse _).map (shrinkMiddle d X e).hom) m = 𝟙 _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map (middleIso d _ e).hom)

omit [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [IsBilinearAction k C L]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
theorem app_shrinkMiddle_inv (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) (e : E)
    (m : M) :
    app ((ShrinkHoms.inverse _).map (shrinkMiddle d X e).inv) m = 𝟙 _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map (middleIso d _ e).inv)

omit [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)] in
theorem isRightExactLinear_precomp_left (d : D) :
    IsRightExactLinear k
      (MonoidalLeftAction.actionLeft (ShrinkHoms (CocontinuousModuleFunctor k C M L)) d) := by
  refine IsCocontinuousLinear.isRightExactLinear k
    ⟨⟨fun {X Y f g} ↦ shrink_hom_ext fun m ↦ ?_⟩, ⟨fun {X Y} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
      preservesColimits_precomp_left d⟩
  · change app ((ShrinkHoms.inverse _).map (d ⊴ₗ (f + g))) m =
      app ((ShrinkHoms.inverse _).map (d ⊴ₗ f + d ⊴ₗ g)) m
    rw [app_inverse_map_add, shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_actionHomRight,
      shrinkHoms_inverse_actionHomRight]
    exact app_inverse_map_add f g (m ⊙ᵣ d)
  · change app ((ShrinkHoms.inverse _).map (d ⊴ₗ (r • f))) m =
      app ((ShrinkHoms.inverse _).map (r • (d ⊴ₗ f))) m
    rw [app_inverse_map_smul, shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_actionHomRight]
    exact app_inverse_map_smul r f (m ⊙ᵣ d)

theorem isRightExactLinear_precomp_right (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    IsRightExactLinear k (MonoidalLeftAction.actionRight D X) := by
  have : ∀ m : M, (MonoidalRightAction.actionLeft D m : D ⥤ M).Additive := fun m ↦
    (BimoduleCategory.right_actionLeft (k := k) (C := C) m).additive
  have : ∀ m : M, (MonoidalRightAction.actionLeft D m : D ⥤ M).Linear k := fun m ↦
    (BimoduleCategory.right_actionLeft (k := k) (C := C) m).linear
  refine IsCocontinuousLinear.isRightExactLinear k
    ⟨⟨fun {d d' f g} ↦ shrink_hom_ext fun m ↦ ?_⟩, ⟨fun {d d'} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
      preservesColimits_precomp_right X⟩
  · change app ((ShrinkHoms.inverse _).map ((f + g) ⊵ₗ X)) m =
      app ((ShrinkHoms.inverse _).map (f ⊵ₗ X + g ⊵ₗ X)) m
    rw [app_inverse_map_add, shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_actionHomLeft,
      shrinkHoms_inverse_actionHomLeft]
    exact (MonoidalRightAction.actionLeft D m ⋙
      (ShrinkHoms.fromShrinkHoms X).obj.functor).map_add
  · change app ((ShrinkHoms.inverse _).map ((r • f) ⊵ₗ X)) m =
      app ((ShrinkHoms.inverse _).map (r • (f ⊵ₗ X))) m
    rw [app_inverse_map_smul, shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_actionHomLeft]
    exact (MonoidalRightAction.actionLeft D m ⋙
      (ShrinkHoms.fromShrinkHoms X).obj.functor).map_smul r f

omit [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
theorem isRightExactLinear_postcomp_right (e : E) :
    IsRightExactLinear k
      (MonoidalRightAction.actionRight (ShrinkHoms (CocontinuousModuleFunctor k C M L)) e) := by
  obtain ⟨_, _, -⟩ := BimoduleCategory.right_actionRight (k := k) (C := C) (M := L) e
  refine IsCocontinuousLinear.isRightExactLinear k
    ⟨⟨fun {X Y f g} ↦ shrink_hom_ext fun m ↦ ?_⟩, ⟨fun {X Y} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
      preservesColimits_postcomp_right e⟩
  · change app ((ShrinkHoms.inverse _).map ((f + g) ⊵ᵣ e)) m =
      app ((ShrinkHoms.inverse _).map (f ⊵ᵣ e + g ⊵ᵣ e)) m
    rw [app_inverse_map_add, shrinkHoms_inverse_rightActionHomLeft,
      shrinkHoms_inverse_rightActionHomLeft, shrinkHoms_inverse_rightActionHomLeft]
    exact (congrArg (MonoidalRightAction.actionRight L e).map (app_inverse_map_add f g m)).trans
      (MonoidalRightAction.actionRight L e).map_add
  · change app ((ShrinkHoms.inverse _).map ((r • f) ⊵ᵣ e)) m =
      app ((ShrinkHoms.inverse _).map (r • (f ⊵ᵣ e))) m
    rw [app_inverse_map_smul, shrinkHoms_inverse_rightActionHomLeft,
      shrinkHoms_inverse_rightActionHomLeft]
    exact (congrArg (MonoidalRightAction.actionRight L e).map (app_inverse_map_smul r f m)).trans
      ((MonoidalRightAction.actionRight L e).map_smul r _)

theorem isRightExactLinear_postcomp_left (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    IsRightExactLinear k (MonoidalRightAction.actionLeft E X) := by
  have : ∀ l : L, (MonoidalRightAction.actionLeft E l : E ⥤ L).Additive := fun l ↦
    (BimoduleCategory.right_actionLeft (k := k) (C := C) l).additive
  have : ∀ l : L, (MonoidalRightAction.actionLeft E l : E ⥤ L).Linear k := fun l ↦
    (BimoduleCategory.right_actionLeft (k := k) (C := C) l).linear
  refine IsCocontinuousLinear.isRightExactLinear k
    ⟨⟨fun {e e' f g} ↦ shrink_hom_ext fun m ↦ ?_⟩, ⟨fun {e e'} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
      preservesColimits_postcomp_left X⟩
  · change app ((ShrinkHoms.inverse _).map (X ⊴ᵣ (f + g))) m =
      app ((ShrinkHoms.inverse _).map (X ⊴ᵣ f + X ⊴ᵣ g)) m
    rw [app_inverse_map_add, shrinkHoms_inverse_rightActionHomRight,
      shrinkHoms_inverse_rightActionHomRight, shrinkHoms_inverse_rightActionHomRight]
    exact (MonoidalRightAction.actionLeft E
      ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)).map_add
  · change app ((ShrinkHoms.inverse _).map (X ⊴ᵣ (r • f))) m =
      app ((ShrinkHoms.inverse _).map (r • (X ⊴ᵣ f))) m
    rw [app_inverse_map_smul, shrinkHoms_inverse_rightActionHomRight,
      shrinkHoms_inverse_rightActionHomRight]
    exact (MonoidalRightAction.actionLeft E
      ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)).map_smul r f

/-- The module functors from a `C`-`D`-bimodule category to a `C`-`E`-bimodule category form a
`D`-`E`-bimodule category. -/
noncomputable instance bimoduleCategory :
    BimoduleCategory k D E (ShrinkHoms (CocontinuousModuleFunctor k C M L)) where
  left_actionLeft := isRightExactLinear_precomp_left
  left_actionRight := isRightExactLinear_precomp_right
  right_actionRight := isRightExactLinear_postcomp_right
  right_actionLeft := isRightExactLinear_postcomp_left
  middle := shrinkMiddle
  middle_naturality_left {d d'} f X e := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_rightActionHomLeft,
      shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_actionHomLeft]
    change _ ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ _
    rw [app_shrinkMiddle_hom, app_shrinkMiddle_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middle_naturality d {X Y} g e := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_rightActionHomLeft,
      shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_actionHomRight,
      shrinkHoms_inverse_rightActionHomLeft]
    change _ ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ _
    rw [app_shrinkMiddle_hom, app_shrinkMiddle_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  middle_naturality_right d X {e e'} h := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_rightActionHomRight,
      shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_rightActionHomRight]
    change _ ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ _
    rw [app_shrinkMiddle_hom, app_shrinkMiddle_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  pentagon_left d d' X e := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      shrinkHoms_inverse_leftAssoc_hom, shrinkHoms_inverse_rightActionHomLeft,
      shrinkHoms_inverse_leftAssoc_hom, shrinkHoms_inverse_actionHomRight]
    change app ((ShrinkHoms.inverse _).map (shrinkMiddle (d ⊗ d') X e).hom) m ≫ _ =
      _ ≫ app ((ShrinkHoms.inverse _).map (shrinkMiddle d (d' ⊙ₗ X) e).hom) m ≫
        app ((ShrinkHoms.inverse _).map (shrinkMiddle d' X e).hom) (m ⊙ᵣ d)
    rw [app_shrinkMiddle_hom, app_shrinkMiddle_hom, app_shrinkMiddle_hom]
    refine (Category.id_comp _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm)
    rfl
  pentagon_right d X e e' := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_rightAssoc_hom,
      shrinkHoms_inverse_rightAssoc_hom, shrinkHoms_inverse_rightActionHomLeft]
    change app ((ShrinkHoms.inverse _).map _) m ≫ _ =
      _ ≫ app ((ShrinkHoms.inverse _).map (shrinkMiddle d X e).hom) m ⊵ᵣ e' ≫
        app ((ShrinkHoms.inverse _).map (shrinkMiddle d (X ⊙ᵣ e) e').hom) m
    rw [app_shrinkMiddle_hom, app_shrinkMiddle_hom, app_shrinkMiddle_hom]
    refine (Category.id_comp _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
        (MonoidalRightAction.id_actionHomLeft _ _))).trans (Category.comp_id _)).symm)
    rfl
  triangle_left X e := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, shrinkHoms_inverse_leftUnit_hom, shrinkHoms_inverse_rightActionHomLeft,
      shrinkHoms_inverse_leftUnit_hom]
    change app ((ShrinkHoms.inverse _).map _) m ≫ _ = _
    rw [app_shrinkMiddle_hom]
    exact (Category.id_comp _).trans rfl
  triangle_right d X := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_rightUnit_hom,
      shrinkHoms_inverse_rightUnit_hom]
    change app ((ShrinkHoms.inverse _).map _) m ≫ _ = _
    rw [app_shrinkMiddle_hom]
    exact (Category.id_comp _).trans rfl

end

end Canon.CocontinuousModuleFunctor
