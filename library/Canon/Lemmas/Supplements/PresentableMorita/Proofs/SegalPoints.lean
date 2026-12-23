import Canon.Lemmas.Supplements.CobordismAction.Proofs.SegalFamilies
import Canon.Lemmas.Supplements.PresentableMorita.FibreChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AdjointableParts
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ChainLifts

/-!
# The chains of points of an algebra form Segal spaces

An algebra with two compatible multiplications is a diagram in `V`, and the chains of its points are
the lifts of this diagram to chains in the fibres of `w`.  They are its 2-endomorphisms, so they
satisfy the Segal conditions and are trivial where one of the first two directions is.

## Main definition

* `Supplements.chainLiftsRestrict`: the chains of a family are those of its members.

## Main results

* `Supplements.PointedMorita.isNUpleSegal_chainLifts`
* `Supplements.PointedMorita.isWeakEquivalence_toUnit_chainLifts`
* `Supplements.PointedMorita.isWeakEquivalence_chainLifts_map`: they are locally constant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace CobordismProgram.AreWeaklyEquivalent

section Spaces

variable {D : Type*} [Category* D] {F G : D ⥤ SSet.{u}} (h : AreWeaklyEquivalent F G)
include h

/-- Weakly equivalent diagrams have the same contractible values. -/
theorem isWeakEquivalence_toUnit_iff (x : D) :
    IsWeakEquivalence (toUnit (F.obj x)) ↔ IsWeakEquivalence (toUnit (G.obj x)) := by
  have key {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
      IsWeakEquivalence (toUnit X) ↔ IsWeakEquivalence (toUnit Y) := by
    rw [← toUnit_unique (f ≫ toUnit Y) (toUnit X)]
    exact ⟨fun h => hf.of_comp_left h, hf.comp⟩
  obtain ⟨M, a, b, ha, hb⟩ := h.exists_cospan
  exact (key (ha x)).trans (key (hb x)).symm

/-- Weakly equivalent diagrams take the same maps to weak equivalences. -/
theorem isWeakEquivalence_map_iff {x y : D} (f : x ⟶ y) :
    IsWeakEquivalence (F.map f) ↔ IsWeakEquivalence (G.map f) := by
  have key {F M : D ⥤ SSet.{u}} (a : F ⟶ M) (ha : ∀ x, IsWeakEquivalence (a.app x)) :
      IsWeakEquivalence (F.map f) ↔ IsWeakEquivalence (M.map f) :=
    ⟨fun h => (ha x).of_comp_left (a.naturality f ▸ h.comp (ha y)),
      fun h => IsWeakEquivalence.of_comp_right (ha y) ((a.naturality f).symm ▸ (ha x).comp h)⟩
  obtain ⟨M, a, b, ha, hb⟩ := h.exists_cospan
  exact (key a ha).trans (key b hb).symm

end Spaces

/-- Weakly equivalent diagrams of spaces satisfy the same Segal conditions. -/
theorem isNUpleSegal_iff {J : Type*} [Category* J] {F G : J ⥤ NUpleSimplicialSpace.{u} 3}
    (h : AreWeaklyEquivalent (Functor.uncurry.obj F) (Functor.uncurry.obj G))
    (hF : ∀ x K, SSet.KanComplex ((F.obj x).obj K)) (hG : ∀ x K, SSet.KanComplex ((G.obj x).obj K))
    (x : J) : IsNUpleSegal (F.obj x) ↔ IsNUpleSegal (G.obj x) := by
  obtain ⟨M, a, b, ha, hb⟩ := h.exists_cospan
  let η : M ⟶ M ⋙ SSet.toTop ⋙ TopCat.toSSet := Functor.whiskerLeft M sSetTopAdj.unit
  have hη (x) : IsWeakEquivalence (η.app x) :=
    CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit (M.obj x)
  have hM (x) : SSet.KanComplex ((M ⋙ SSet.toTop ⋙ TopCat.toSSet).obj x) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (M.obj x))))
  exact (isNUpleSegal_iff_of_levelwise (Supplements.curriedValue (a ≫ η) x) (hF x)
    (fun K => hM (x, K)) fun K => (ha (x, K)).comp (hη (x, K))).trans
      (isNUpleSegal_iff_of_levelwise (Supplements.curriedValue (b ≫ η) x) (hG x)
        (fun K => hM (x, K)) fun K => (hb (x, K)).comp (hη (x, K))).symm

end CobordismProgram.AreWeaklyEquivalent

namespace Supplements

open CobordismProgram (AreWeaklyEquivalent)

section Restriction

variable {X Y V W : SSet.{u}} (r : X ⟶ Y) (F : Y ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V)

/-- The shapes of a family of diagrams that is restricted along a map of parameters. -/
def familyShapesRestrict : familyShapes X 2 ⋙ (Over.map (r ▷ _ ≫ F)).op ≅
    (CategoryOfElements.map r).prod (𝟭 _) ⋙ familyShapes Y 2 ⋙ (Over.map F).op :=
  NatIso.ofComponents (fun a => Iso.op (Over.isoMk
    (f := Over.mk ((SSet.yonedaEquiv.symm (r.app _ a.1.2) ⊗ₘ NDelta.overProj a.2.unop) ≫ F))
    (g := Over.mk ((SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj a.2.unop) ≫ r ▷ _ ≫ F))
    (Iso.refl _) (by
      refine (Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ?_))
      refine (tensorHom_comp_whiskerRight _ _ _).trans ?_
      exact congrArg (· ⊗ₘ NDelta.overProj a.2.unop) (SSet.yonedaEquiv_symm_comp _ _))))
    fun f => Quiver.Hom.unop_inj (Over.OverMorphism.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- **The chains of a restricted family** are those of the members of the family. -/
def chainLiftsRestrict : chainLifts (r ▷ _ ≫ F) w ≅ CategoryOfElements.map r ⋙ chainLifts F w :=
  Functor.curry.mapIso (Functor.isoWhiskerRight (NatIso.ofComponents
    (F := Functor.prod' ((𝟭 _).prod (initFunctor 2).op ⋙ familyShapes X 2 ⋙
      (Over.map (r ▷ _ ≫ F)).op) (CategoryTheory.Prod.snd _ _ ⋙
        (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙ fibreChainsOver w))
    (G := (CategoryOfElements.map r).prod (𝟭 _) ⋙ Functor.prod'
      ((𝟭 _).prod (initFunctor 2).op ⋙ familyShapes Y 2 ⋙ (Over.map F).op)
      (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙
        fibreChainsOver w))
    (fun a => Iso.prod ((familyShapesRestrict r F).app (a.1, (initFunctor 2).op.obj a.2))
      (Iso.refl _)) fun f => Prod.ext
        ((familyShapesRestrict r F).hom.naturality ((𝟭 _).prod (initFunctor 2).op |>.map f))
        ((Category.comp_id _).trans (Category.id_comp _).symm)) spacesOver)

end Restriction

/-- The lifts of a family to chains form Kan complexes. -/
theorem kanComplex_chainLifts {X V W : SSet.{u}} [SSet.Quasicategory V]
    (F : X ⊗ NDelta.{u} 2 ⟶ V) {w : W ⟶ V} (hw : IsCoCartesianFibration w) (x K) :
    SSet.KanComplex (((chainLifts F w).obj x).obj K) :=
  (leftFibrations_fibreChains hw _).kanComplex_mapOver _

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsPointing q w)
  (P : PointedMorita q w 2) {X : SSet.{u}} (r : X ⟶ P.pointedFold.core)

include h

/-- The 2-endomorphisms of a family of algebras are the chains of their points. -/
theorem areWeaklyEquivalent_chainLifts_restrict :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (CategoryOfElements.map r ⋙ twoEndomorphismFamilies P.forgetFold))
      (Functor.uncurry.obj (chainLifts (r ▷ _ ≫ P.values) w)) :=
  ((P.areWeaklyEquivalent_chainLifts h).whiskerLeft
    ((CategoryOfElements.map r).prod (𝟭 _))).trans _ _ _ (.rel _ _
      ⟨Functor.uncurry.map (chainLiftsRestrict r P.values w).inv, fun _ =>
        isWeakEquivalence_of_isIso _⟩)

/-- The chains of points form Kan complexes. -/
theorem kanComplex_chainLifts (x K) :
    SSet.KanComplex (((chainLifts (r ▷ _ ≫ P.values) w).obj x).obj K) := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  exact Supplements.kanComplex_chainLifts _ h.isCoCartesianFibration x K

omit h in
/-- Algebras with points satisfy the Segal conditions. -/
theorem isNUpleSegal_pointedFold : IsNUpleSegal P.pointedFold :=
  (P.isCompletion_source (1 : ℕ)).1.1

omit h in
/-- Algebras satisfy the Segal conditions. -/
theorem isNUpleSegal_plainFold : IsNUpleSegal P.plainFold :=
  (P.isCompletion_target (1 : ℕ)).1.1

/-- **The chains of points of an algebra satisfy the Segal conditions** in every direction. -/
theorem isNUpleSegal_chainLifts (x) :
    IsNUpleSegal ((chainLifts (r ▷ _ ≫ P.values) w).obj x) := by
  have hx (x) := isNUpleSegal_twoEndomorphismFamilies P.forgetFold P.isNUpleSegal_pointedFold
    P.isNUpleSegal_plainFold ((CategoryOfElements.map r).obj x)
  exact ((P.areWeaklyEquivalent_chainLifts_restrict h r).isNUpleSegal_iff
    (fun x K => (hx x).kanComplex_obj 0 K.unop) (P.kanComplex_chainLifts h r) x).1 (hx x)

/-- **The chains of points of an algebra are trivial** where one of the first two directions is. -/
theorem isWeakEquivalence_toUnit_chainLifts (x) {K : Fin 3 → SimplexCategory}
    (hK : K 0 = ⦋0⦌ ∨ K 1 = ⦋0⦌) :
    IsWeakEquivalence (toUnit (((chainLifts (r ▷ _ ≫ P.values) w).obj x).obj (op K))) :=
  ((P.areWeaklyEquivalent_chainLifts_restrict h r).isWeakEquivalence_toUnit_iff (x, op K)).1
    (isWeakEquivalence_toUnit_twoEndomorphismFamilies P.forgetFold
      (fun K => P.isNUpleSegal_pointedFold.kanComplex_obj 0 K.unop)
      (fun K => P.isNUpleSegal_plainFold.kanComplex_obj 0 K.unop) _ hK)

/-- **The chains of points of a family of algebras are those of each member.** -/
theorem isWeakEquivalence_chainLifts_map {x y : X.Elements} (f : x ⟶ y) (K) :
    IsWeakEquivalence (((chainLifts (r ▷ _ ≫ P.values) w).map f).app K) := by
  have key (F : X.Elements ⥤ NUpleSimplicialSpace.{u} 3) :
      (Functor.uncurry.obj F).map (Prod.mkHom f (𝟙 K)) = (F.map f).app K :=
    (congrArg ((F.map f).app K ≫ ·) ((F.obj y).map_id K)).trans (Category.comp_id _)
  rw [← key, ← (P.areWeaklyEquivalent_chainLifts_restrict h r).isWeakEquivalence_map_iff, key]
  exact isWeakEquivalence_twoEndomorphismFamilies_map P.forgetFold
    (fun K => P.isNUpleSegal_pointedFold.kanComplex_obj 0 K.unop)
    (fun K => P.isNUpleSegal_plainFold.kanComplex_obj 0 K.unop) _ K

end PointedMorita

end Supplements

end
