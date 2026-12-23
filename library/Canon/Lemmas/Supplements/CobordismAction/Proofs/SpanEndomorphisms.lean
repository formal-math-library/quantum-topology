import Canon.Lemmas.HigherCat.IteratedSpans.PointedGrids
import Canon.Lemmas.HigherCat.IteratedSpans.SpaceObjects
import Canon.Lemmas.HigherCat.ObjectwiseExtension
import Canon.Lemmas.Supplements.CobordismAction.Proofs.UniversalEndomorphisms

/-!
# The 2-endomorphisms of pointed spaces in iterated spans

The objects of the iterated spans of pointed spaces are the pointed spaces.  The 2-endomorphisms of
such an object over the identity of its space are those of its base point, naturally in the chains
of pointed spaces.  Both are obtained from the universal family of spaces by base change.

## Main result

* `Supplements.exists_equivalence_pointEndomorphisms`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismGeneral.FirstVertex (firstObject)
open CobordismSingularities
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- 2-endomorphisms of a space of objects after a base change. -/
theorem exists_equivalence_endomorphismFamilies {X : SSet.{u}}
    {E D E' D' : NUpleSimplicialSpace.{u} 3} {p : E ⟶ D} {p' : E' ⟶ D'} {e : E ⟶ E'} {d : D ⟶ D'}
    (h : p ≫ d = e ≫ p') (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    (hE' : ∀ k, SSet.KanComplex (E'.obj k)) (hD' : ∀ k, SSet.KanComplex (D'.obj k))
    (sq : ∀ k, IsHomotopyPullback (e.app k) (p.app k) (p'.app k) (d.app k)) (v : X ⟶ E.core)
    {v' : X ⟶ E'.core} (hv : v ≫ e.app (op (zeroIndex 3)) = v') :
    ∃ b : endomorphismFamilies v p ⟶ endomorphismFamilies v' p',
      ∀ x k, IsWeakEquivalence ((b.app x).app k) := by
  subst hv
  exact ⟨Functor.whiskerLeft (CategoryOfElements.map v) (twoEndomorphismFamilies.postcomp e d h),
    fun _ k => isWeakEquivalence_twoEndomorphismFamilies_postcomp h hE hD hE' hD' sq _ k⟩

/-- The universal family of spaces as a map of Kan complexes. -/
abbrev universalMap : kanReplacement.obj universalFamily ⟶
    kanReplacement.obj (nerve (AsSmall.{1} KanSpace)) :=
  kanReplacement.map (homotopyColimit.toNerve _)

/-- The spaces are the fibres of this map. -/
theorem isHomotopyPullback_universalMap (X : AsSmall.{1} KanSpace) :
    IsHomotopyPullback (homotopyColimit.ι _ X ≫ kanReplacementUnit.app universalFamily)
      (SSet.stdSimplex.isTerminalObj₀.from _) universalMap
        (SSet.const (ComposableArrows.mk₀ X) ≫ kanReplacementUnit.app _) := by
  have h := isHomotopyPullback_universalFamily X
  have e : homotopyColimit.toNerve _ ≫ kanReplacementUnit.app _ =
      kanReplacementUnit.app universalFamily ≫ universalMap := kanReplacementUnit.naturality _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_kanReplacementUnit_app _) (isWeakEquivalence_id _)
    (isWeakEquivalence_kanReplacementUnit_app _) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm) e (Category.id_comp _).symm h.w ?_).1 h
  exact (Category.assoc _ _ _).trans ((congrArg (homotopyColimit.ι _ X ≫ ·) e.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ kanReplacementUnit.app _) h.w).trans
      (Category.assoc _ _ _))))

/-- **The 2-endomorphisms of a pointed space in the iterated spans**, over the identity of its
space, are the 2-endomorphisms of its base point, naturally in the chains of pointed spaces. -/
theorem exists_equivalence_pointEndomorphisms :
    ∃ (M : (nerve PointedSpace).Elements ⥤ NUpleSimplicialSpace.{1} 3)
      (a : firstObject PointedSpace ⋙ pointEndomorphisms.{1} ⟶ M)
      (b : endomorphismFamilies (PointedSpace.toCore 3) ((forgetPoint 3).app (1 : ℕ)) ⟶ M),
      (∀ x k, IsWeakEquivalence ((a.app x).app k)) ∧
        ∀ x k, IsWeakEquivalence ((b.app x).app k) := by
  have kan (X : SSet.{1}) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
      SSet.KanComplex (((Functor.const _).obj (kanReplacement.obj X)).obj k) :=
    kanComplex_kanReplacement_obj X
  have we {X Y : SSet.{1}} {f : X ⟶ Y} (h : IsWeakEquivalence f) :
      IsWeakEquivalence (kanReplacement.map f) :=
    .of_comp_left (isWeakEquivalence_kanReplacementUnit_app X)
      ((congrArg IsWeakEquivalence (kanReplacementUnit.naturality f)).mp
        (h.comp (isWeakEquivalence_kanReplacementUnit_app Y)))
  let η := kanReplacementUnit.app (nerve PointedSpace)
  let p := kanReplacement.map (nerveMap PointedSpace.forget)
  have w₁ : kanReplacement.map pointedSpaces ≫ universalMap =
      p ≫ kanReplacement.map (InfinityCat.nerveToAsSmall KanSpace) :=
    (kanReplacement.map_comp _ _).symm.trans ((congrArg (fun t => kanReplacement.map
      (InfinityCat.nerveToAsSmall _ ≫ t)) universalPoint_toNerve).trans
        (kanReplacement.map_comp (nerveMap PointedSpace.forget) (InfinityCat.nerveToAsSmall _)))
  obtain ⟨b₁, hb₁⟩ := exists_equivalence_endomorphismFamilies
    (E := (Functor.const _).obj (kanReplacement.obj (nerve PointedSpace)))
    (D := (Functor.const _).obj (kanReplacement.obj (nerve KanSpace)))
    (p := (Functor.const _).map p) (p' := (Functor.const _).map universalMap)
    (e := (Functor.const _).map (kanReplacement.map pointedSpaces))
    (d := (Functor.const _).map (kanReplacement.map (InfinityCat.nerveToAsSmall KanSpace)))
    (NatTrans.ext (funext fun _ => w₁.symm)) (kan _) (kan _) (kan _) (kan _)
    (fun _ => (Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
      (we (isWeakEquivalence_of_isIso _))).2 ⟨w₁, we isWeakEquivalence_pointedSpaces⟩)
    η (v' := pointedSpaces ≫ kanReplacementUnit.app _) (kanReplacementUnit.naturality _).symm
  have w₂ (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
      (degenerateCells ((pointedSpans 3).obj (1 : ℕ))).app K ≫ ((forgetPoint 3).app (1 : ℕ)).app K =
        ((forgetPoint 3).app (1 : ℕ)).app (op (zeroIndex 3)) ≫
          (degenerateCells ((spaceSpans 3).obj (1 : ℕ))).app K :=
    ((forgetPoint 3).app (1 : ℕ)).naturality _
  obtain ⟨b₂, hb₂⟩ := exists_equivalence_endomorphismFamilies
    (E := (Functor.const _).obj (kanReplacement.obj (nerve PointedSpace)))
    (D := (Functor.const _).obj (kanReplacement.obj (nerve KanSpace)))
    (p := (Functor.const _).map p) (p' := (forgetPoint 3).app (1 : ℕ))
    (e := (Functor.const _).map (PointedSpace.toObjects 3) ≫ degenerateCells _)
    (d := (Functor.const _).map (KanSpace.toObjects 3) ≫ degenerateCells _)
    (NatTrans.ext (funext fun K => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (PointedSpace.toObjects_forgetPoint 3).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (PointedSpace.toObjects 3 ≫ ·) (w₂ K).symm).trans
          (Category.assoc _ _ _).symm)))))
    (kan _) (kan _) (fun _ => kanComplex_kanReplacement_obj _)
    (fun _ => kanComplex_kanReplacement_obj _)
    (fun K => (Pullback.isHomotopyPullback_paste_iff (isHomotopyPullback_forgetPoint K)
      (PointedSpace.toObjects_forgetPoint 3)).1
        ((Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
          (KanSpace.isWeakEquivalence_toObjects 3)).2
            ⟨PointedSpace.toObjects_forgetPoint 3, PointedSpace.isWeakEquivalence_toObjects 3⟩))
    η (v' := PointedSpace.toCore 3) (by
      have h : (degenerateCells ((pointedSpans 3).obj (1 : ℕ))).app (op (zeroIndex 3)) = 𝟙 _ :=
        (congrArg ((pointedSpans 3).obj (1 : ℕ)).map (Quiver.Hom.unop_inj
          (funext fun _ => Subsingleton.elim _ _))).trans (((pointedSpans 3).obj (1 : ℕ)).map_id _)
      exact (congrArg (η ≫ PointedSpace.toObjects 3 ≫ ·) h).trans
        ((congrArg (η ≫ ·) (Category.comp_id _)).trans (PointedSpace.unit_toObjects 3)))
  obtain ⟨M, _, r, _, _, b, -, -, -, hr, -, hb, -⟩ :=
    exists_extension_of_levelwise b₁ b₂ (𝟙 _) hb₁ hb₂
  refine ⟨M, familyEndomorphisms (kanReplacementUnit.app _) (kanReplacementUnit.app _)
    (kanReplacementUnit.naturality _).symm ≫ r, b, fun x k => ?_, hb⟩
  exact (isWeakEquivalence_familyEndomorphisms _ _ _ (kanComplex_kanReplacement_obj _)
    (kanComplex_kanReplacement_obj _) isHomotopyPullback_universalMap x k).comp (hr x k)

end Supplements

end
