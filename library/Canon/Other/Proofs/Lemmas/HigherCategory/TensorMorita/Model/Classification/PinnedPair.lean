import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgePower
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifiedPair
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComplete

/-!
# Pinned powers of edges over their ends

At an index with entry `⦋1⦌` in a direction the pinned power maps by a levelwise fibration to the
pinned powers at the two ends, also on vertices: it factors through the powers of the objects by
the vertices by an isomorphism.

## Main definitions

* `Canon.MultiSimplicialSpace.lineIso`
* `Canon.MultiSimplicialSpace.pinnedPair`
* `Canon.MultiSimplicialSpace.pinnedPoints`

## Main results

* `Canon.MultiSimplicialSpace.fibration_pinnedPair_app`
* `Canon.MultiSimplicialSpace.fibration_levelVerticesMap_pinnedPair`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Restriction of exponentials along an isomorphism is one. -/
theorem isIso_pre_app {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C] {A B : C}
    (f : A ⟶ B) [IsIso f] (Z : C) : IsIso ((MonoidalClosed.pre f).app Z) :=
  ⟨(MonoidalClosed.pre (inv f)).app Z,
    by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id]
       rfl,
    by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]
       rfl⟩

namespace MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ} (i : Fin n) (k : MultiSimplex n)

/-- Replacing an entry twice is replacing it once. -/
theorem directionIndex_eq (b a : SimplexCategory) (l : Fin n) :
    (directionFunctor i ((directionFunctor i k).obj b)).obj a l =
      (directionFunctor i k).obj a l := by
  by_cases h : l = i
  · subst h; rw [directionFunctor_obj_self, directionFunctor_obj_self]
  · rw [directionFunctor_obj_of_ne h, directionFunctor_obj_of_ne h, directionFunctor_obj_of_ne h]

/-- A direction only depends on the other entries of the index. -/
def directionIndexIso (b : SimplexCategory) :
    directionFunctor i ((directionFunctor i k).obj b) ≅ directionFunctor i k :=
  NatIso.ofComponents (fun a ↦ Pi.isoMk fun l ↦ eqToIso (directionIndex_eq i k b a l))
    fun {a a'} f ↦ funext fun l ↦ by
    change (directionFunctor i _).map f l ≫ eqToHom (directionIndex_eq i k b a' l) =
      eqToHom (directionIndex_eq i k b a l) ≫ (directionFunctor i k).map f l
    by_cases h : l = i
    · subst h; rw [directionFunctor_map_self, directionFunctor_map_self]; simp
    · rw [directionFunctor_map_of_ne h, directionFunctor_map_of_ne h]; simp

/-- The vertices and simplices of an index in a direction, as maps along it. -/
theorem directionVertex_directionFunctor (b : SimplexCategory) {a : SimplexCategory}
    (v : a ⟶ (directionFunctor i k).obj b i) :
    directionVertex i ((directionFunctor i k).obj b) v =
      (directionIndexIso i k b).hom.app a ≫
        (directionFunctor i k).map (v ≫ eqToHom (directionFunctor_obj_self b)) := by
  funext l
  change (directionFunctor i _).map v l ≫ GammaSpace.directionSelf i _ l =
    eqToHom (directionIndex_eq i k b a l) ≫ (directionFunctor i k).map _ l
  by_cases h : l = i
  · subst h
    rw [directionFunctor_map_self, directionFunctor_map_self, GammaSpace.directionSelf,
      dif_pos rfl]
    simp
  · rw [directionFunctor_map_of_ne h, directionFunctor_map_of_ne h, GammaSpace.directionSelf,
      dif_neg h]
    simp

/-- Maps along a direction do not move the lines there. -/
theorem directionMap_directionIndexIso {b b' : SimplexCategory} (θ : b ⟶ b')
    (a : SimplexCategory) :
    ((directionFunctors i).map ((directionFunctor i k).map θ)).app a ≫
      (directionIndexIso i k b').hom.app a = (directionIndexIso i k b).hom.app a := by
  funext l
  change dite _ _ _ ≫ eqToHom (directionIndex_eq i k b' a l) = eqToHom (directionIndex_eq i k b a l)
  by_cases h : l = i
  · rw [dif_pos h]; simp
  · rw [dif_neg h, directionFunctor_map_of_ne h]; simp

variable (X : MultiSimplicialSpace.{u} n)

/-- The line at an index in a direction does not depend on its entry there. -/
def lineIso (b : SimplexCategory) :
    ((directions i).obj X).obj (op ((directionFunctor i k).obj b)) ≅ X.direction i k :=
  Functor.isoWhiskerRight (NatIso.op (directionIndexIso i k b).symm) X

/-- The identifications of the lines are natural. -/
@[reassoc]
theorem map_lineIso {b b' : SimplexCategory} (θ : b ⟶ b') :
    ((directions i).obj X).map ((directionFunctor i k).map θ).op ≫ (lineIso i k X b).hom =
      (lineIso i k X b').hom := by
  refine NatTrans.ext (funext fun a ↦ (X.map_comp _ _).symm.trans (congrArg X.map ?_))
  refine Quiver.Hom.unop_inj ?_
  change (directionIndexIso i k b).inv.app a.unop ≫
    ((directionFunctors i).map ((directionFunctor i k).map θ)).app a.unop =
      (directionIndexIso i k b').inv.app a.unop
  exact (Iso.inv_comp_eq ((directionIndexIso i k b).app a.unop)).2
    ((Iso.eq_comp_inv ((directionIndexIso i k b').app a.unop)).2
      (directionMap_directionIndexIso i k θ a.unop))

/-- Maps along a direction induce isomorphisms of the objects of its lines. -/
theorem isIso_objectsLineMap {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k')
    (h : ∀ j, j ≠ i → IsIso (u.unop j)) : IsIso (objectsLineMap i X u) := by
  have hd : IsIso (((directions i).obj X).map (zeroAboveMap i u.unop).op) := by
    have : IsIso ((directionFunctors i).map (zeroAboveMap i u.unop)) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun a ↦ (isIso_pi_iff _).2 fun j ↦ ?_
      change IsIso (dite (j = i) _ _)
      have he : ∀ {p q : SimplexCategory} (e : p = q), IsIso (eqToHom e) := fun _ ↦ inferInstance
      have hc : ∀ {p p' q q' : SimplexCategory} (e : p = p') (f : p' ⟶ q) (e' : q = q') [IsIso f],
          IsIso (eqToHom e ≫ f ≫ eqToHom e') := fun _ _ _ _ ↦ inferInstance
      by_cases hj : j = i
      · exact (congrArg IsIso (dif_pos hj)).mpr (he _)
      · have hu := h j hj
        have : IsIso (zeroAboveMap i u.unop j) := by
          change IsIso (dite (i < j) _ _)
          by_cases hij : i < j
          · exact (congrArg IsIso (dif_pos hij)).mpr (he _)
          · exact (congrArg IsIso (dif_neg hij)).mpr (hc _ _ _)
        exact (congrArg IsIso (dif_neg hj)).mpr (hc _ _ _)
    have : IsIso (NatTrans.op ((directionFunctors i).map (zeroAboveMap i u.unop))) :=
      (NatIso.op (asIso ((directionFunctors i).map (zeroAboveMap i u.unop)))).isIso_hom
    exact inferInstanceAs (IsIso
      (Functor.whiskerRight (NatTrans.op ((directionFunctors i).map (zeroAboveMap i u.unop))) X))
  refine ⟨invertiblePartMap (inv (((directions i).obj X).map (zeroAboveMap i u.unop).op)), ?_, ?_⟩
  all_goals
    rw [← cancel_mono (invertiblePartι _), Category.assoc]
    simp [objectsLineMap, invertiblePartMap_ι, invertiblePartMap_ι_assoc]

/-- At a vanishing entry the pinned power is the power of the objects by the vertices. -/
theorem isIso_pinnedPower_snd (hk : k i = ⦋0⦌) :
    IsIso ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app (op k)) := by
  have := isIso_vertexPart_ι.{u} hk
  have : IsIso (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj k)).ι) := inferInstance
  have := isIso_pre_app (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj (op k).unop)).ι)
    (((directions i).obj X).obj (op k))
  exact (isPullback_pinnedPower i X (op k)).isIso_snd_of_isIso

/-- The pair of ends of the pinned powers at an edge in a direction. -/
noncomputable def pinnedPair :
    (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋1⦌)) ⟶
      (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗
        (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  lift ((pinnedPower i X).map ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))).op)
    ((pinnedPower i X).map ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))).op)

/-- Two objects with degenerate vertices as a point of the pair of pinned powers; as for edges
the target comes first. -/
noncomputable def pinnedPoints
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌) :
    SimplicialSpace.point ⟶
      (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗
        (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  lift
    ((Functor.const _).map (SSet.const y) ≫
      (pinnedSelf i X).app (op ((directionFunctor i k).obj ⦋0⦌)))
    ((Functor.const _).map (SSet.const x) ≫
      (pinnedSelf i X).app (op ((directionFunctor i k).obj ⦋0⦌)))

/-- The vertex part at an end of the interval. -/
private theorem bijective_endVertices (l : SimplexCategoryᵒᵖ) :
    Function.Bijective (Sum.elim
        ((directionShapeVerticesMap.{u} i
                ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2)))).app l)
      ((directionShapeVerticesMap.{u} i
          ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2)))).app l)) := by
  let a := SimplexCategory.const l.unop ⦋0⦌ 0
  let e₀ := eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋0⦌).symm
  let e₁ := eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌)
  have sub : ∀ x y : l.unop ⟶ ((directionFunctor i k).obj ⦋0⦌) i, x = y := fun x y ↦
    (cancel_mono (eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋0⦌))).1
      (Subsingleton.elim (α := l.unop ⟶ ⦋0⦌) _ _)
  have val : ∀ (t : Fin 2)
      (s : (vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋0⦌)) :
        SSet.{u}).obj l),
      SSet.stdSimplex.objEquiv ((directionShapeVerticesMap.{u} i
          ((directionFunctor i k).map (SimplexCategory.δ (t : Fin 2)))).app l s).1 ≫ e₁ =
        a ≫ SimplexCategory.δ t := by
    intro t s
    have hm : ((directionFunctor i k).map (SimplexCategory.δ (t : Fin 2))) i ≫ e₁ =
        eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋0⦌) ≫ SimplexCategory.δ t := by
      rw [directionFunctor_map_self]
      simp [e₁]
    exact (Category.assoc (SSet.stdSimplex.objEquiv s.1) _ e₁).trans ((congrArg (_ ≫ ·) hm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ SimplexCategory.δ t) (Subsingleton.elim (α := l.unop ⟶ ⦋0⦌) _ a))))
  constructor
  · have : Subsingleton
        ((vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋0⦌)) :
          SSet.{u}).obj l) :=
      ⟨fun s t ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective (sub _ _))⟩
    have hne : ∀ s t,
        (directionShapeVerticesMap.{u} i
            ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2)))).app l s ≠
        (directionShapeVerticesMap.{u} i
            ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2)))).app l t := fun s t h ↦ by
      have := (val 0 s).symm.trans ((congrArg (fun w : (vertexPart ((directionShape.{u} i).obj
        ((directionFunctor i k).obj ⦋1⦌)) : SSet.{u}).obj l ↦
          SSet.stdSimplex.objEquiv w.1 ≫ e₁) h :).trans (val 1 t))
      exact absurd (congrArg (fun f : l.unop ⟶ ⦋1⦌ ↦ f.toOrderHom 0) this :) (by
        change (1 : Fin 2) ≠ 0
        decide)
    rintro (s | s) (t | t) h
    · exact congrArg Sum.inl (Subsingleton.elim s t)
    · exact (hne _ _ h).elim
    · exact (hne _ _ h.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim s t)
  · rintro ⟨_, p, rfl⟩
    let w := SSet.stdSimplex.objEquiv p ≫ e₁
    let s : (vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋0⦌)) :
        SSet.{u}).obj l :=
      ⟨_, SSet.stdSimplex.objEquiv.symm e₀, rfl⟩
    have key : ∀ t : Fin 2, w = SimplexCategory.δ t →
        (directionShapeVerticesMap.{u} i
            ((directionFunctor i k).map (SimplexCategory.δ (t : Fin 2)))).app l s = ⟨_, p, rfl⟩ :=
                fun t ht ↦
      Subtype.ext (SSet.stdSimplex.objEquiv.injective ((cancel_mono e₁).1 ((val t s).trans
        (((congrArg (a ≫ ·) ht).symm.trans (Category.assoc _ _ _).symm)))))
    have : ∀ v : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌,
        v = SimplexCategory.δ (0 : Fin 2) ∨ v = SimplexCategory.δ (1 : Fin 2) := fun v ↦ by
      rw [SimplexCategory.eq_const_of_zero v]
      have : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j = SimplexCategory.δ (0 : Fin 2) ∨
          SimplexCategory.const ⦋0⦌ ⦋1⦌ j = SimplexCategory.δ (1 : Fin 2) := fun j ↦ by
        fin_cases j
        · exact Or.inr (by ext x; fin_cases x; rfl)
        · exact Or.inl (by ext x; fin_cases x; rfl)
      exact this _
    rcases this w with h | h
    · exact ⟨Sum.inl s, key 0 h⟩
    · exact ⟨Sum.inr s, key 1 h⟩

/-- At an end the pinned power as the power of the objects. -/
private noncomputable def endInv :
    (powerFamily (directionShapeVertices i) (objectsLines i X)).obj
        (op ((directionFunctor i k).obj ⦋0⦌)) ⟶
      (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  @inv _ _ _ _ ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
      (op ((directionFunctor i k).obj ⦋0⦌)))
    (isIso_pinnedPower_snd i _ X (directionFunctor_obj_self _))

/-- The powers of the objects by the two ends, as pinned powers at the ends. -/
private noncomputable def endsTarget :
    (powerFamily (directionShapeVertices i) (objectsLines i X)).obj
        (op ((directionFunctor i k).obj ⦋1⦌)) ⟶
      (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗
        (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  lift
    ((powerFamily (directionShapeVertices i) (objectsLines i X)).map
      ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))).op ≫ endInv i k X)
    ((powerFamily (directionShapeVertices i) (objectsLines i X)).map
      ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))).op ≫ endInv i k X)

/-- The pair of ends factors through the powers of the objects by an isomorphism. -/
theorem exists_pinnedPair_eq :
    ∃ (π : (powerFamily (directionShapeVertices i) (objectsLines i X)).obj
        (op ((directionFunctor i k).obj ⦋1⦌)) ⟶
        (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗ (pinnedPower i X).obj
            (op ((directionFunctor i k).obj ⦋0⦌))),
      IsIso π ∧
      (pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
          (op ((directionFunctor i k).obj ⦋1⦌)) ≫ π =
        pinnedPair i k X ∧
      π ≫ fst _ _ ≫
          (pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
              (op ((directionFunctor i k).obj ⦋0⦌)) =
        (powerFamily (directionShapeVertices i) (objectsLines i X)).map
            ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))).op ∧
      π ≫ snd _ _ ≫
          (pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
              (op ((directionFunctor i k).obj ⦋0⦌)) =
        (powerFamily (directionShapeVertices i) (objectsLines i X)).map
            ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))).op := by
  have hs := isIso_pinnedPower_snd i ((directionFunctor i k).obj ⦋0⦌) X
      (directionFunctor_obj_self _)
  refine ⟨endsTarget i k X, ?_, ?_, ?_, ?_⟩
  · have hm : ∀ t : Fin 2, IsIso
        (objectsLineMap i X ((directionFunctor i k).map (SimplexCategory.δ (t : Fin 2))).op) := fun
            t ↦
      isIso_objectsLineMap i X _ fun j hj ↦ by
        change IsIso (((directionFunctor i k).map (SimplexCategory.δ (t : Fin 2))) j)
        rw [directionFunctor_map_of_ne hj]
        infer_instance
    have hb := isIso_lift_pre_of_bijective
        (directionShapeVerticesMap.{u} i
            ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))))
      (directionShapeVerticesMap.{u} i ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))))
          (bijective_endVertices i k)
      ((objectsLines i X).obj (op ((directionFunctor i k).obj ⦋1⦌)))
    let r := fun t : Fin 2 ↦
      (ihom (discreteSpace ((directionShapeVertices.{u} i).obj
          ((directionFunctor i k).obj ⦋0⦌)))).map
          (objectsLineMap i X ((directionFunctor i k).map (SimplexCategory.δ t)).op) ≫ endInv i k X
    have hr : ∀ t, IsIso (r t) := fun t ↦ by
      have := hm t
      exact IsIso.comp_isIso' (Functor.map_isIso _ _)
        (@IsIso.inv_isIso _ _ _ _ _ hs)
    have e : endsTarget i k X = lift
        ((MonoidalClosed.pre (discreteSpaceMap (directionShapeVerticesMap.{u} i
          ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2)))))).app _)
        ((MonoidalClosed.pre (discreteSpaceMap (directionShapeVerticesMap.{u} i
          ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2)))))).app _) ≫
          (r 0 ⊗ₘ r 1) :=
      (congrArg₂ lift (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
        (CartesianMonoidalCategory.lift_map _ _ _ _).symm
    rw [e]
    exact IsIso.comp_isIso' hb
      (MonoidalCategory.tensorIso (@asIso _ _ _ _ _ (hr 0)) (@asIso _ _ _ _ _ (hr 1))).isIso_hom
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans ?_).trans
        (CartesianMonoidalCategory.lift_fst _ _).symm
      exact (@IsIso.comp_inv_eq _ _ _ _ _ _ hs _ _).2
        ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).naturality _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans ?_).trans
        (CartesianMonoidalCategory.lift_snd _ _).symm
      exact (@IsIso.comp_inv_eq _ _ _ _ _ _ hs _ _).2
        ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).naturality _).symm
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (CartesianMonoidalCategory.lift_fst _ _))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (@IsIso.inv_hom_id _ _ _ _ _ hs)).trans (Category.comp_id _))
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (CartesianMonoidalCategory.lift_snd _ _))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (@IsIso.inv_hom_id _ _ _ _ _ hs)).trans (Category.comp_id _))

/-- The pair of ends is a levelwise Kan fibration. -/
theorem fibration_pinnedPair_app (hX : IsInjectivelyFibrant X) (p : SimplexCategoryᵒᵖ) :
    Fibration ((pinnedPair i k X).app p) := by
  obtain ⟨π, hπ, e, -⟩ := exists_pinnedPair_eq i k X
  have := mono_discreteSpaceMap
    (vertexPart ((directionShape.{u} i).obj (op ((directionFunctor i k).obj ⦋1⦌)).unop)).ι
  have hp := IsInjectiveFibration.fibration_app (isInjectiveFibration_pre
    (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj
      (op ((directionFunctor i k).obj ⦋1⦌)).unop)).ι)
    (isInjectivelyFibrant_direction hX i ((directionFunctor i k).obj ⦋1⦌))) p
  have : Fibration
      (((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
        (op ((directionFunctor i k).obj ⦋1⦌))).app p) := by
    rw [SSet.modelCategoryQuillen.fibration_iff] at hp ⊢
    exact MorphismProperty.of_isPullback
      ((isPullback_pinnedPower i X (op ((directionFunctor i k).obj ⦋1⦌))).map
          ((evaluation _ _).obj p)) hp
  have : IsIso (π.app p) := inferInstance
  have h' : Fibration (((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
      (op ((directionFunctor i k).obj ⦋1⦌))).app p ≫ π.app p) := inferInstance
  rw [← e]
  exact h'

/-- The pair of ends is a Kan fibration on vertices. -/
theorem fibration_levelVerticesMap_pinnedPair (hX : IsSegalAlong i X) :
    Fibration (levelVerticesMap (pinnedPair i k X)) := by
  obtain ⟨e, -⟩ := exists_classifyNatIso hX
  have hiso : ∀ t : Fin 2, ∀ l, l ≠ i → IsIso
      (((directionFunctor i k).map (SimplexCategory.δ (t : Fin 2))) l) := fun t l hl ↦ by
    rw [directionFunctor_map_of_ne hl]; infer_instance
  have h := fibration_classify_pair hX (directionFunctor_obj_self _)
      ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2)))
          ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2)))
    (hiso 0) (hiso 1) fun v hv ↦ by
      have := congrArg (· ≫ eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌)) hv
      simp only [directionFunctor_map_self, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] at this
      simp only [← Category.assoc, Subsingleton.elim
        (v ≫ eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋0⦌))
        (𝟙 (⦋0⦌ : SimplexCategory)), Category.id_comp] at this
      exact absurd (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ f.toOrderHom 0) this :) (by
        change (1 : Fin 2) ≠ 0
        decide)
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  refine (J.rlp.arrow_mk_iso_iff (Arrow.isoMk (e.app (op ((directionFunctor i k).obj ⦋1⦌)))
    (MonoidalCategory.tensorIso (e.app (op ((directionFunctor i k).obj ⦋0⦌)))
        (e.app (op ((directionFunctor i k).obj ⦋0⦌)))) ?_)).1 h
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, MonoidalCategory.tensorIso_hom,
      CartesianMonoidalCategory.tensorHom_fst]
    exact (e.hom.naturality ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))).op).symm
  · simp only [Category.assoc, MonoidalCategory.tensorIso_hom,
      CartesianMonoidalCategory.tensorHom_snd]
    exact (e.hom.naturality ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))).op).symm

end MultiSimplicialSpace

end Canon
