import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.FibreComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgesBetweenFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FullyFaithfulEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.MorphismFamilies

/-!
# Weak equivalences on loops, one direction at a time

A map which is fully faithful at an object along one of the looped directions is a weak
equivalence on loops there: full faithfulness along a later direction passes to the spaces of
morphisms, whose loops are those of the space.

## Main results

* `Canon.MultiSimplicialSpace.isWeakEquivalence_edgesBetweenMap_mapHom`
* `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMap_of_edgesBetweenMap`
* `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMap_of_fullyFaithful_last`
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

/-- A map which is fully faithful along a later direction at the first indices zero, on two
objects, and one is fully faithful along that direction on their spaces of morphisms. -/
theorem isWeakEquivalence_edgesBetweenMap_mapHom {n : ℕ}
    {X Y : MultiSimplicialSpace.{u} (n + 1)} (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) (u : X ⟶ Y) (c c' : X.Object) (j : Fin n) (k : MultiSimplex n)
    (z z' : (((Hom c c').direction j k) _⦋0⦌) _⦋0⦌)
    (h₁ : IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋1⦌, k))).op u :
        laterLine j k X ⦋1⦌ ⟶ laterLine j k Y ⦋1⦌)
      (((homLine c c').app _).app _ z) (((homLine c c').app _).app _ z')))
    (h₀ : ∀ d ∈ ({c, c'} : Set X.Object), IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).op u :
        laterLine j k X ⦋0⦌ ⟶ laterLine j k Y ⦋0⦌)
      (degenerate d ((directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌))
      (degenerate d ((directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌)))) :
    IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor j k).op (mapHom u c c') :
        (Hom c c').direction j k ⟶ (Hom (c.map u) (c'.map u)).direction j k) z z') := by
  let φ := fun b : SimplexCategory ↦
    (Functor.whiskerLeft (directionFunctor j.succ ((MultiSimplex.cons n).obj (b, k))).op u :
      laterLine j k X b ⟶ laterLine j k Y b)
  let φC : endsBase j k X ⟶ endsBase j k Y :=
    pullback.map _ _ _ _ (φ ⦋0⦌) (φ ⦋0⦌) (𝟙 _) (isTerminalPoint.hom_ext _ _)
      (isTerminalPoint.hom_ext _ _)
  have cast : ∀ {A B : SimplicialSpace.{u}} (ψ : A ⟶ B) {a a' b b' : (A _⦋0⦌) _⦋0⦌}
      (_ : a = a') (_ : b = b'), IsWeakEquivalence (edgesBetweenMap ψ a b) →
        IsWeakEquivalence (edgesBetweenMap ψ a' b') := by
    rintro A B ψ a a' b b' rfl rfl h
    exact h
  have hpoint : ∀ {a b : (point.{u} _⦋0⦌) _⦋0⦌},
      IsWeakEquivalence (edgesBetweenMap (𝟙 point.{u}) a b) := fun {a b} ↦
    have : IsIso (edgesBetweenMap (𝟙 point.{u}) a b) :=
      isIso_edgesBetweenMapTo (𝟙 point.{u}) (x := a) (y := b) rfl rfl
    IsWeakEquivalence.of_isIso _
  have hd : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)}, IsInjectivelyFibrant Z →
      (laterLine j k Z ⦋0⦌).IsDiscretelyFibrant := fun {Z} hZ ↦
    isDiscretelyFibrant_direction hZ j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))
  refine isWeakEquivalence_edgesBetweenMap_of_isPullback (isPullback_homLine c c')
    (isPullback_homLine (c.map u) (c'.map u))
    (IsDiscreteFibration.of_isInjectiveFibration (isInjectiveFibration_endsMap j k hX))
    (IsDiscreteFibration.of_isInjectiveFibration (isInjectiveFibration_endsMap j k hY))
    isDiscretelyFibrant_point isDiscretelyFibrant_point (isDiscretelyFibrant_endsBase hX)
    (isDiscretelyFibrant_endsBase hY) (φA := φ ⦋1⦌) (φB := 𝟙 _) (φC := φC)
    ?_ (isTerminalPoint.hom_ext _ _) ?_ ?_ z z' h₁ hpoint ?_
  · refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun σ ↦ ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (u.naturality ((consDirectionIso j k ⦋1⦌).inv.app a.unop).op) l) σ.1).symm
  · have key : ∀ e : Fin 2, laterLineMap j k X (SimplexCategory.δ e) ≫ φ ⦋0⦌ =
        φ ⦋1⦌ ≫ laterLineMap j k Y (SimplexCategory.δ e) := fun e ↦
      NatTrans.ext (funext fun a ↦ u.naturality _)
    refine pullback.hom_ext ?_ ?_ <;> refine (Category.assoc _ _ _).trans ?_
    · refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ (((congrArg (φ ⦋1⦌ ≫ ·) (pullback.lift_fst _ _ _)).symm).trans
        (Category.assoc _ _ _).symm)
      exact (congrArg (· ≫ φ ⦋0⦌) (pullback.lift_fst _ _ _)).trans (key 1)
    · refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ (((congrArg (φ ⦋1⦌ ≫ ·) (pullback.lift_snd _ _ _)).symm).trans
        (Category.assoc _ _ _).symm)
      exact (congrArg (· ≫ φ ⦋0⦌) (pullback.lift_snd _ _ _)).trans (key 0)
  · have key : ∀ d : X.Object, objectPoint (j := j) (k := k) d ≫ φ ⦋0⦌ = objectPoint (d.map u) :=
      fun d ↦ NatTrans.ext (funext fun a ↦
        (SSet.const_comp _ _).trans (congrArg SSet.const (map_degenerate u d _)))
    refine pullback.hom_ext ?_ ?_ <;> refine (Category.assoc _ _ _).trans ?_
    · refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ ((pullback.lift_fst _ _ _).symm.trans
        (congrArg (· ≫ pullback.fst _ _) (Category.id_comp _)).symm)
      exact (congrArg (· ≫ φ ⦋0⦌) (pullback.lift_fst _ _ _)).trans (key c)
    · refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ ((pullback.lift_snd _ _ _).symm.trans
        (congrArg (· ≫ pullback.snd _ _) (Category.id_comp _)).symm)
      exact (congrArg (· ≫ φ ⦋0⦌) (pullback.lift_snd _ _ _)).trans (key c')
  · have w := (isPullback_homLine (j := j) (k := k) c c').w
    have hval : ∀ (d : X.Object) (π : endsBase j k X ⟶ laterLine j k X ⦋0⦌),
        objectsPoint c c' ≫ π = objectPoint d → ∀ a : (((Hom c c').direction j k) _⦋0⦌) _⦋0⦌,
        (π.app _).app _ (((endsMap j k X).app _).app _ (((homLine c c').app _).app _ a)) =
          degenerate d
            ((directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj ⦋0⦌) := by
      intro d π hπ a
      have e : (homLine c c' ≫ endsMap j k X) ≫ π = isTerminalPoint.from _ ≫ objectPoint d := by
        rw [w, Category.assoc, hπ]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e _) _) a).trans ?_
      exact SSet.yonedaEquiv_const _
    have hfst := hval c (pullback.fst _ _) (pullback.lift_fst _ _ _)
    have hsnd := hval c' (pullback.snd _ _) (pullback.lift_snd _ _ _)
    exact isWeakEquivalence_edgesBetweenMap_of_isPullback (IsPullback.of_hasPullback _ _)
      (IsPullback.of_hasPullback _ _) (hd hX).isDiscreteFibration_toPoint
      (hd hY).isDiscreteFibration_toPoint (hd hX) (hd hY) isDiscretelyFibrant_point
      isDiscretelyFibrant_point (φA := φ ⦋0⦌) (φB := φ ⦋0⦌) (φC := 𝟙 _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (isTerminalPoint.hom_ext _ _)
      (isTerminalPoint.hom_ext _ _) _ _
      (cast _ (hfst z).symm (hfst z').symm (h₀ c (Or.inl rfl)))
      (cast _ (hsnd z).symm (hsnd z').symm (h₀ c' (Or.inr rfl))) hpoint

/-- A map which is fully faithful along the first direction on two objects is a weak equivalence
on their spaces of morphisms. -/
theorem isWeakEquivalence_mapHom_of_edgesBetweenMap {n : ℕ}
    {X Y : MultiSimplicialSpace.{u} (n + 1)} (u : X ⟶ Y) (c c' : X.Object)
    (k : (MultiSimplex n)ᵒᵖ)
    (h : IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor 0 ((MultiSimplex.cons n).obj (⦋0⦌, k.unop))).op u :
        X.direction 0 ((MultiSimplex.cons n).obj (⦋0⦌, k.unop)) ⟶
          Y.direction 0 ((MultiSimplex.cons n).obj (⦋0⦌, k.unop)))
      (degenerate c ((directionFunctor 0 ((MultiSimplex.cons n).obj (⦋0⦌, k.unop))).obj ⦋0⦌))
      (degenerate c' ((directionFunctor 0 ((MultiSimplex.cons n).obj (⦋0⦌, k.unop))).obj ⦋0⦌)))) :
    IsWeakEquivalence ((mapHom u c c').app k) := by
  let p : (MultiSimplex (n + 1))ᵒᵖ := op ((MultiSimplex.cons n).obj (⦋0⦌, k.unop))
  let ψ : X.slice.flip.obj k ⟶ Y.slice.flip.obj k :=
    { app := fun a ↦ (sliceMap u a).app k
      naturality := fun a b g ↦ u.naturality _ }
  let eX : X.slice.flip.obj k ≅ X.direction 0 p.unop := (directionFirstIso X).app p
  let eY : Y.slice.flip.obj k ≅ Y.direction 0 p.unop := (directionFirstIso Y).app p
  have hpt : ∀ {Z : MultiSimplicialSpace.{u} (n + 1)} (d : Z.Object),
      ((((directionFirstIso Z).app p).hom.app _).app _ (objectSimplex d k.unop) :) =
        degenerate d ((directionFunctor 0 p.unop).obj ⦋0⦌) := fun d ↦ map_degenerate_self d _
  let ψ' := edgesBetweenMapTo ψ (x := objectSimplex c k.unop) (y := objectSimplex c' k.unop)
    (x' := objectSimplex (c.map u) k.unop) (y' := objectSimplex (c'.map u) k.unop)
    (map_degenerate u c _) (map_degenerate u c' _)
  have hψ : IsWeakEquivalence ψ' :=
    isWeakEquivalence_edgesBetweenMapTo_of_iso (f := ψ)
      (f' := Functor.whiskerLeft (directionFunctor 0 p.unop).op u) eX eY
      (NatTrans.ext (funext fun a ↦ (u.naturality _).symm))
      (map_degenerate u c _) (map_degenerate u c' _) (hpt c) (hpt c') h
  refine (IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso (homEdges (c.map u) (c'.map u) k))).1 ?_
  have e : (mapHom u c c').app k ≫ homEdges (c.map u) (c'.map u) k = homEdges c c' k ≫ ψ' :=
    (cancel_mono (edgesBetween _ _).ι).1 rfl
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp hψ

/-- Being a weak equivalence on loops does not depend on the name of the image of the base
object. -/
private theorem toMapTo {k : ℕ} {X Y : MultiSimplicialSpace.{u} (k + 1)} (F : X ⟶ Y)
    {c : X.Object} {c' : Y.Object} (e : Object.map F c = c')
    (h : IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) F c)) :
    IsLevelwiseWeakEquivalence (loopsMapTo (k := k) (n := 1) F e) := by
  subst e
  exact h

/-- A map which is fully faithful at an object along a looped direction is a weak equivalence on
loops there. -/
theorem isLevelwiseWeakEquivalence_loopsMap_of_edgesBetweenMap {k : ℕ}
    {X Y : MultiSimplicialSpace.{u} (k + 1)} (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) (u : X ⟶ Y) (c : X.Object) {i : Fin (k + 1)}
    (hi : i ≠ Fin.last k)
    (h : ∀ p : MultiSimplex (k + 1), IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor i p).op u : X.direction i p ⟶ Y.direction i p)
      (degenerate c ((directionFunctor i p).obj ⦋0⦌))
      (degenerate c ((directionFunctor i p).obj ⦋0⦌)))) :
    IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) u c) := by
  induction k with
  | zero => exact absurd (Subsingleton.elim (α := Fin 1) i _) hi
  | succ k ih =>
    have hH : IsInjectivelyFibrant (Hom c c) := isInjectivelyFibrant_hom c c hX
    have hH' := isInjectivelyFibrant_hom (c.map u) (c.map u) hY
    have hid : Object.map (mapHom u c c) (identity c) = identity (c.map u) :=
      Subtype.ext (map_degenerate u c _)
    have hm : IsLevelwiseWeakEquivalence (loopsMapTo (k := k) (n := 1) (mapHom u c c) hid) := by
      cases i using Fin.cases with
      | zero =>
        exact isLevelwiseWeakEquivalence_loopsMapTo hH hH'
          (fun j ↦ isWeakEquivalence_mapHom_of_edgesBetweenMap u c c j (h _)) hid
      | succ j =>
        have hj : j ≠ Fin.last k := fun e ↦ hi (e ▸ Fin.succ_last k)
        have h' := ih hH hH' (mapHom u c c) (identity c) hj fun q ↦ by
          have hz : (((homLine (j := j) (k := q) c c).app _).app _
              (degenerate (identity c) ((directionFunctor j q).obj ⦋0⦌))) =
              degenerate c ((directionFunctor j.succ
                ((MultiSimplex.cons (k + 1)).obj (⦋1⦌, q))).obj ⦋0⦌) :=
            (congrArg ((X.map ((consDirectionIso j q ⦋1⦌).inv.app ⦋0⦌).op).app _)
              (degenerate_identity_val (c := c) ((directionFunctor j q).obj ⦋0⦌))).trans
                (map_degenerate_self c _)
          refine isWeakEquivalence_edgesBetweenMap_mapHom hX hY u c c j q _ _ ?_
            fun d hd ↦ ?_
          · rw [hz]
            exact h _
          · obtain rfl : d = c := by simpa using hd
            exact h _
        exact toMapTo (mapHom u c c) hid h' 
    intro a
    have := isIso_loopsOfHom X c
    have := isIso_loopsOfHom Y (c.map u)
    have hn : (loopsOfHom X c).app a ≫ (loopsMap (k := k + 1) (n := 1) u c).app a =
        (loopsMapTo (k := k) (n := 1) (mapHom u c c) hid).app a ≫
          (loopsOfHom Y (c.map u)).app a := by
      exact NatTrans.congr_app (loopsOfHom_naturality (c := c) u) a
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso ((loopsOfHom X c).app a))).1 ?_
    rw [hn]
    exact (hm a).comp (IsWeakEquivalence.of_isIso _)

open CartesianMonoidalCategory (fst snd lift) in
open MonoidalCategory in
/-- A map which at the first index zero is a weak equivalence and at one is surjective on
components is surjective on components of spaces of morphisms. -/
theorem surjective_mapπ₀_mapHom_app {n : ℕ} {X Y : MultiSimplicialSpace.{u} (n + 1)}
    (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y) (u : X ⟶ Y) (c c' : X.Object)
    {k : (MultiSimplex n)ᵒᵖ} (h₀ : IsWeakEquivalence ((sliceMap u (op ⦋0⦌)).app k))
    (h₁ : Function.Surjective (SSet.mapπ₀ ((sliceMap u (op ⦋1⦌)).app k))) :
    Function.Surjective (SSet.mapπ₀ ((mapHom u c c').app k)) := by
  have := fibration_source_target hX k.unop
  have := fibration_source_target hY k.unop
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k) := hX.kanComplex_obj _
  have : SSet.KanComplex ((Y.slice.obj (op ⦋0⦌)).obj k) := hY.kanComplex_obj _
  have : SSet.KanComplex ((Y.slice.obj (op ⦋1⦌)).obj k) := hY.kanComplex_obj _
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj k ⊗ (X.slice.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor
  have : SSet.KanComplex ((Y.slice.obj (op ⦋0⦌)).obj k ⊗ (Y.slice.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor
  let pX := lift (X.sourceMap.app k) (X.targetMap.app k)
  let pY := lift (Y.sourceMap.app k) (Y.targetMap.app k)
  let φ := (sliceMap u (op ⦋0⦌)).app k ⊗ₘ (sliceMap u (op ⦋0⦌)).app k
  have w : (sliceMap u (op ⦋1⦌)).app k ≫ pY = pX ≫ φ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [pX, pY, φ, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc] <;>
      exact (u.naturality _).symm
  let f := pullback.lift ((sliceMap u (op ⦋1⦌)).app k) pX w
  have hW : IsWeakEquivalence (pullback.fst pY φ) :=
    IsWeakEquivalence.of_isPullback (h₀.tensorHom h₀) (IsPullback.of_hasPullback pY φ)
  have hf : Function.Surjective (SSet.mapπ₀ f) := fun z ↦ by
    obtain ⟨a, ha⟩ := h₁ (SSet.mapπ₀ (pullback.fst pY φ) z)
    refine ⟨a, hW.bijective_mapπ₀.1 ?_⟩
    rw [← SSet.mapπ₀_comp_apply, pullback.lift_fst, ha]
  have : Fibration (pullback.snd pY φ) := fibration_pullback_snd _ _
  have : SSet.KanComplex (pullback pY φ) := isFibrant_of_fibration (pullback.snd pY φ)
  intro z
  obtain ⟨σ, rfl⟩ := z.mk_surjective
  let b : ((X.slice.obj (op ⦋0⦌)).obj k ⊗ (X.slice.obj (op ⦋0⦌)).obj k) _⦋0⦌ :=
    (objectSimplex c k.unop, objectSimplex c' k.unop)
  have hσ : pY.app _ σ.1 = φ.app _ b := by
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := σ.2
    obtain rfl : g = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    obtain rfl : g' = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [Functor.map_id_apply] at hg hg'
    exact Prod.ext (hg.symm.trans (map_degenerate u c _).symm)
      (hg'.symm.trans (map_degenerate u c' _).symm)
  let y := SSet.yonedaEquiv (pullback.lift (SSet.const (X := Δ[0]) σ.1) (SSet.const b)
    (by rw [SSet.const_comp, SSet.const_comp, hσ]))
  have hy₁ : (pullback.fst pY φ).app _ y = σ.1 := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hy₂ : (pullback.snd pY φ).app _ y = b := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  obtain ⟨x, e, hx, he₁, he₀, he⟩ :=
    exists_edge_over_of_surjective_π₀ (pullback.lift_snd _ _ _ : f ≫ _ = pX) hf y
  rw [hy₂] at hx he
  have hxm : x ∈ (homSubcomplex c c' k.unop).obj (op ⦋0⦌) :=
    ⟨⟨𝟙 _, (Functor.map_id_apply _ _ _).trans (congrArg Prod.fst hx).symm⟩,
      ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans (congrArg Prod.snd hx).symm⟩⟩
  let e' := (pullback.fst pY φ).app _ e
  have hpe : pY.app _ e' = φ.app _
      (((X.slice.obj (op ⦋0⦌)).obj k ⊗ (X.slice.obj (op ⦋0⦌)).obj k).σ 0 b) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := pY) (g := φ))
      (op ⦋1⦌)) e).trans (congrArg (φ.app _) he)
  have hem : e' ∈ (homSubcomplex (c.map u) (c'.map u) k.unop).obj (op ⦋1⦌) :=
    ⟨⟨(SimplexCategory.σ (0 : Fin 1)).op, ((congrArg _ (map_degenerate u c _).symm).trans
      (NatTrans.naturality_apply ((sliceMap u (op ⦋0⦌)).app k) _ _).symm).trans
        (congrArg Prod.fst hpe).symm⟩,
    ⟨(SimplexCategory.σ (0 : Fin 1)).op, ((congrArg _ (map_degenerate u c' _).symm).trans
      (NatTrans.naturality_apply ((sliceMap u (op ⦋0⦌)).app k) _ _).symm).trans
        (congrArg Prod.snd hpe).symm⟩⟩
  refine ⟨SSet.π₀.mk ⟨x, hxm⟩, (SSet.mapπ₀_mk _ _).trans ?_⟩
  refine SSet.π₀.sound (SSet.Edge.mk ⟨e', hem⟩ (Subtype.ext ?_) (Subtype.ext ?_))
  · exact (SSet.δ_naturality_apply (pullback.fst pY φ) 1 e).symm.trans
      ((congrArg _ he₁).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ w) _) x))
  · exact (SSet.δ_naturality_apply (pullback.fst pY φ) 0 e).symm.trans
      ((congrArg _ he₀).trans hy₁)

/-- A map fully faithful along the last direction, surjective on components where its index
vanishes and a weak equivalence where also another does, is a weak equivalence on complete loops
into a space complete along that direction. -/
theorem isLevelwiseWeakEquivalence_loopsMap_of_fullyFaithful_last {k : ℕ}
    {X Y : MultiSimplicialSpace.{u} (k + 1)} (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y)
    (hY' : ∀ p, (Y.direction (Fin.last k) p).IsCompleteSegalSpace)
    (u : X ⟶ Y) (c : X.Object) (hc : (loops (k := k) (n := 1) X c).IsCompleteNFoldSegalSpace)
    (hff : ∀ (p : MultiSimplex (k + 1)) (x y : ((X.direction (Fin.last k) p) _⦋0⦌) _⦋0⦌),
      IsWeakEquivalence (edgesBetweenMap
        (Functor.whiskerLeft (directionFunctor (Fin.last k) p).op u :
          X.direction (Fin.last k) p ⟶ Y.direction (Fin.last k) p) x y))
    (hs : ∀ p : MultiSimplex (k + 1), p (Fin.last k) = ⦋0⦌ →
      Function.Surjective (SSet.mapπ₀ (u.app (op p))))
    (hz : ∀ p : MultiSimplex (k + 1), p (Fin.last k) = ⦋0⦌ →
      (∃ l, l ≠ Fin.last k ∧ p l = ⦋0⦌) → IsWeakEquivalence (u.app (op p))) :
    IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) u c) := by
  induction k with
  | zero =>
    intro j
    have h0 : Fin.last 0 = (0 : Fin (0 + 1)) := rfl
    let p := (MultiSimplex.innerIncl fun _ : Fin 0 ↦ ⦋1⦌).obj j.unop
    have hXl : (X.direction (Fin.last 0) p).IsCompleteSegalSpace := by
      let e := loopsZeroIso X c
      refine SimplicialSpace.IsCompleteSegalSpace.of_levelwise
        (F := Functor.whiskerRight (NatTrans.op (lineIndexIso j.unop).hom) X)
        ((hc.isComplete 0 j.unop fun l hl ↦ absurd hl (by
            rw [Subsingleton.elim (α := Fin 1) l 0]; exact lt_irrefl _)).of_levelwise
          (F := Functor.whiskerLeft (directionFunctor (0 : Fin 1) j.unop).op e.hom)
          (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _ (e.app _).isIso_hom)
          fun a ↦ hX.kanComplex_obj _)
        (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _
          (X.mapIso ((lineIndexIso j.unop).app a.unop).op).isIso_hom)
        fun a ↦ hX.kanComplex_obj _
    have hw := fun a ↦ isWeakEquivalence_app_of_fullyFaithful
      (isDiscretelyFibrant_direction hX (Fin.last 0) p)
      (isDiscretelyFibrant_direction hY (Fin.last 0) p) hXl (hY' p)
      (Functor.whiskerLeft (directionFunctor (Fin.last 0) p).op u) (hff p) (fun y ↦ by
        obtain ⟨a, ha⟩ := hs ((directionFunctor (Fin.last 0) p).obj ⦋0⦌)
          (directionFunctor_obj_self _) (SSet.π₀.mk y)
        obtain ⟨x, rfl⟩ := a.mk_surjective
        exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans ha⟩) a
    have hp : (directionFunctor (Fin.last 0) p).obj (p (Fin.last 0)) = p := funext fun l ↦ by
      obtain rfl : l = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
      exact directionFunctor_obj_self _
    have hu : IsWeakEquivalence (u.app (op ((directionFunctor (Fin.last 0) p).obj
        (p (Fin.last 0))))) := hw (op _)
    rw [hp] at hu
    refine (IsWeakEquivalence.comp_iff_left (@IsWeakEquivalence.of_isIso _ _ _
      ((loopsZeroIso Y (c.map u)).app j).isIso_hom)).1 ?_
    exact (@IsWeakEquivalence.of_isIso _ _ _ ((loopsZeroIso X c).app j).isIso_hom).comp
      (g := u.app _) hu
  | succ k ih =>
    have hH : IsInjectivelyFibrant (Hom c c) := isInjectivelyFibrant_hom c c hX
    have hH' : IsInjectivelyFibrant (Hom (c.map u) (c.map u)) := isInjectivelyFibrant_hom _ _ hY
    have hid : Object.map (mapHom u c c) (identity c) = identity (c.map u) :=
      Subtype.ext (map_degenerate u c _)
    have hi := isIso_loopsOfHom X c
    have hi' := isIso_loopsOfHom Y (c.map u)
    have hl : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    have hc' : (loops (k := k) (n := 1) (Hom c c) (identity c)).IsCompleteNFoldSegalSpace :=
      hc.of_levelwise (F := inv (loopsOfHom X c)) (fun a ↦ IsWeakEquivalence.of_isIso _)
        fun a ↦ @kanComplex_of_iso _ _ ((asIso (loopsOfHom X c)).app a).symm (hc.isKan a)
    have hY'' : ∀ p, (Y.direction (Fin.last k).succ p).IsCompleteSegalSpace := by
      rw [hl]; exact hY'
    have hff' : ∀ (p : MultiSimplex (k + 2))
        (x y : ((X.direction (Fin.last k).succ p) _⦋0⦌) _⦋0⦌), IsWeakEquivalence (edgesBetweenMap
        (Functor.whiskerLeft (directionFunctor (Fin.last k).succ p).op u :
          X.direction (Fin.last k).succ p ⟶ Y.direction (Fin.last k).succ p) x y) := by
      rw [hl]; exact hff
    have hlast : ∀ (b : SimplexCategory) {q : MultiSimplex (k + 1)}, q (Fin.last k) = ⦋0⦌ →
        ((MultiSimplex.cons (k + 1)).obj (b, q)) (Fin.last (k + 1)) = ⦋0⦌ := fun b q hq ↦ by
      rw [← hl]; exact hq
    have h0ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := (Fin.last_pos).ne
    have hm := ih hH hH' (fun q ↦ isCompleteSegalSpace_direction_hom hY (hY'' _) (hY'' _) _ _)
      (mapHom u c c) (identity c) hc'
      (fun q x y ↦ isWeakEquivalence_edgesBetweenMap_mapHom hX hY u c c _ q x y
        (hff' _ _ _) fun d _ ↦ hff' _ _ _)
      (fun q hq ↦ surjective_mapπ₀_mapHom_app hX hY u c c
        (hz _ (hlast _ hq) ⟨0, h0ne, rfl⟩) (hs _ (hlast _ hq)))
      (fun q hq ⟨l, hl', hql⟩ ↦ isWeakEquivalence_mapHom_app hX.kanComplex_obj hY.kanComplex_obj
        (fun i ↦ fibration_source_target hX i.unop) (fun i ↦ fibration_source_target hY i.unop) c c
        (hz _ (hlast _ hq) ⟨0, h0ne, rfl⟩)
        (hz _ (hlast _ hq) ⟨l.succ, fun e ↦ hl' (Fin.succ_injective _ (e.trans hl.symm)), hql⟩))
    intro a
    have hn : (loopsOfHom X c).app a ≫ (loopsMap (k := k + 1) (n := 1) u c).app a =
        (loopsMapTo (k := k) (n := 1) (mapHom u c c) hid).app a ≫
          (loopsOfHom Y (c.map u)).app a := by
      exact NatTrans.congr_app (loopsOfHom_naturality (c := c) u) a
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso ((loopsOfHom X c).app a))).1 ?_
    rw [hn]
    exact (toMapTo (mapHom u c c) hid hm a).comp (IsWeakEquivalence.of_isIso _)

end Canon.MultiSimplicialSpace
