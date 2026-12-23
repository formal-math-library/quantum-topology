import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibrewiseComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Objects
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction

/-!
# The ends along a later direction

In an injectively fibrant multi-simplicial space the pair of ends of the first direction is, along
each later direction, an injective fibration of simplicial spaces, whose fibre over a pair of
objects is that direction of their space of morphisms. So completeness along that direction passes
between the first index one and the spaces of morphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- A multi-simplicial space as a diagram constant in the finite pointed sets. -/
abbrev constantLevels (W : MultiSimplicialSpace.{u} n) : GammaSpace.{u} n :=
  CategoryTheory.Prod.snd SegalGamma _ ⋙ W

/-- The map of a finite pointed set onto the point. -/
def toBasePoint (γ : SegalGamma) : γ ⟶ SegalGamma.mk 0 :=
  ⟨fun _ ↦ none⟩

/-- The point is terminal among finite pointed sets. -/
theorem eq_toBasePoint {γ : SegalGamma} (f : γ ⟶ SegalGamma.mk 0) : f = toBasePoint γ :=
  SegalGamma.Hom.ext (funext fun i ↦ by
    cases h : f.toFun i with
    | none => rfl
    | some j => exact j.elim0)

/-- A diagram constant in the finite pointed sets is injectively fibrant with its value: these
have a terminal object. -/
theorem isInjectivelyFibrant_constantLevels {W : MultiSimplicialSpace.{u} n}
    (hW : IsInjectivelyFibrant W) : IsInjectivelyFibrant (constantLevels W) := by
  intro A B i hi hw u
  let γ : SegalGamma := SegalGamma.mk 0
  let i₀ : (GammaSpace.levels A).obj γ ⟶ (GammaSpace.levels B).obj γ :=
    { app := fun k ↦ i.app (γ, k), naturality := fun _ _ _ ↦ i.naturality _ }
  let u₀ : (GammaSpace.levels A).obj γ ⟶ W :=
    { app := fun k ↦ u.app (γ, k), naturality := fun _ _ _ ↦ u.naturality _ }
  have : ∀ k, Mono (i₀.app k) := fun k ↦ inferInstanceAs (Mono (i.app (γ, k)))
  obtain ⟨v₀, hv⟩ := hW i₀ (NatTrans.mono_of_mono_app _) (fun k ↦ hw (γ, k)) u₀
  let e : ∀ x : SegalGamma × (MultiSimplex n)ᵒᵖ, x ⟶ (γ, x.2) := fun x ↦
    (toBasePoint x.1, 𝟙 x.2)
  refine ⟨{ app := fun x ↦ B.map (e x) ≫ v₀.app x.2
            naturality := fun x y f ↦ ?_ }, NatTrans.ext (funext fun x ↦ ?_)⟩
  · have h : f ≫ e y = e x ≫ ((𝟙 γ, f.2) : (γ, x.2) ⟶ (γ, y.2)) :=
      Prod.ext ((eq_toBasePoint _).trans (eq_toBasePoint _).symm)
        ((Category.comp_id f.2).trans (Category.id_comp f.2).symm)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v₀.app y.2)
      ((B.map_comp _ _).symm.trans ((congrArg B.map h).trans (B.map_comp _ _))))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (B.map (e x) ≫ ·) (v₀.naturality f.2)).trans
      (Category.assoc _ _ _).symm)
  · change i.app x ≫ B.map (e x) ≫ v₀.app x.2 = u.app x
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v₀.app x.2)
      (i.naturality (e x)).symm).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (A.map (e x) ≫ ·) (NatTrans.congr_app hv x.2)).trans ?_
    exact (u.naturality (e x)).trans
      ((congrArg (u.app x ≫ ·) (W.map_id x.2)).trans (Category.comp_id _))

variable (j : Fin n) (k : MultiSimplex n)

/-- An index in the first direction put in front of one along a later direction. -/
theorem cons_directionFunctor_obj (b a : SimplexCategory) :
    (directionFunctor j k ⋙ (Functor.curry.obj (MultiSimplex.cons n)).obj b).obj a =
      (directionFunctor j.succ ((MultiSimplex.cons n).obj (b, k))).obj a := by
  rw [directionFunctor_obj]
  change (Fin.cons b ((directionFunctor j k).obj a) : MultiSimplex (n + 1)) =
    Function.update (Fin.cons b k : MultiSimplex (n + 1)) j.succ a
  rw [directionFunctor_obj, Fin.cons_update]

/-- An index in the first direction put in front, along a later direction, naturally. -/
def consDirectionIso (b : SimplexCategory) :
    directionFunctor j k ⋙ (Functor.curry.obj (MultiSimplex.cons n)).obj b ≅
      directionFunctor j.succ ((MultiSimplex.cons n).obj (b, k)) :=
  NatIso.ofComponents (fun a ↦ eqToIso (cons_directionFunctor_obj j k b a))
    fun {a a'} f ↦ funext fun l ↦ by
      change ((Functor.curry.obj (MultiSimplex.cons n)).obj b).map
          ((directionFunctor j k).map f) l ≫
          (eqToHom (cons_directionFunctor_obj j k b a') : _ ⟶ _) l =
        (eqToHom (cons_directionFunctor_obj j k b a) : _ ⟶ _) l ≫
          (directionFunctor j.succ ((MultiSimplex.cons n).obj (b, k))).map f l
      rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
      cases l using Fin.cases with
      | zero =>
        rw [directionFunctor_map_of_ne (Fin.succ_ne_zero j).symm]
        change 𝟙 b ≫ _ = _
        simp only [eqToHom_trans]
        exact Category.id_comp _
      | succ l =>
        change (directionFunctor j k).map f l ≫ _ = _
        by_cases h : l = j
        · subst h
          rw [directionFunctor_map_self, directionFunctor_map_self]
          simp only [eqToHom_trans_assoc]
          exact congrArg (_ ≫ ·) (congrArg (f ≫ ·) (eqToHom_trans _ _))
        · rw [directionFunctor_map_of_ne h, directionFunctor_map_of_ne (by simpa using h)]
          simp only [eqToHom_trans]
          exact eqToHom_trans _ _

variable {W : MultiSimplicialSpace.{u} (n + 1)}

/-- The line in a later direction over an index of the first. -/
abbrev laterLine (W : MultiSimplicialSpace.{u} (n + 1)) (b : SimplexCategory) :
    SimplicialSpace.{u} :=
  W.direction j.succ ((MultiSimplex.cons n).obj (b, k))

/-- The map of lines in a later direction of a map in the first. -/
abbrev laterLineMap (W : MultiSimplicialSpace.{u} (n + 1)) {b b' : SimplexCategory} (θ : b ⟶ b') :
    laterLine j k W b' ⟶ laterLine j k W b :=
  Functor.whiskerRight (NatTrans.op ((directionFunctors j.succ).map
    ((MultiSimplex.cons n).map (X := (b, k)) (Y := (b', k)) (Prod.mkHom θ (𝟙 k))))) W

/-- The pairs of lines over the objects of the first direction. -/
noncomputable abbrev endsBase (W : MultiSimplicialSpace.{u} (n + 1)) : SimplicialSpace.{u} :=
  pullback (SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))

/-- The pair of ends along a later direction. -/
noncomputable def endsMap (W : MultiSimplicialSpace.{u} (n + 1)) :
    laterLine j k W ⦋1⦌ ⟶ endsBase j k W :=
  pullback.lift (laterLineMap j k W (SimplexCategory.δ 1))
    (laterLineMap j k W (SimplexCategory.δ 0)) (SimplicialSpace.isTerminalPoint.hom_ext _ _)

/-- Pushing the coordinates along an end is injective. -/
theorem injective_restrictIndex_end (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌)
    {γ : SegalGamma} (x : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) :
    Function.Injective (GammaSpace.restrictIndex (i := j.succ) (x := x)
      (Prod.mkHom (𝟙 γ) ((MultiSimplex.cons n).map (X := (⦋0⦌, k)) (Y := (⦋1⦌, k))
        (Prod.mkHom θ (𝟙 k))).op :
          (γ, op ((MultiSimplex.cons n).obj (⦋1⦌, k))) ⟶
            (γ, op ((MultiSimplex.cons n).obj (⦋0⦌, k))))) := fun e e' h ↦ by
  refine Prod.ext ?_ (funext fun l ↦ ?_)
  · exact (Category.id_comp _).symm.trans ((congrArg Prod.fst h).trans (Category.id_comp _))
  · have h₂ := congrFun (congrArg Prod.snd h) l
    obtain ⟨l, hl⟩ := l
    cases l using Fin.cases with
    | zero => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
    | succ l => exact (Category.comp_id _).symm.trans (h₂.trans (Category.comp_id _))

/-- In an injectively fibrant multi-simplicial space the pair of ends along a later direction is an
injective fibration. -/
theorem isInjectiveFibration_endsMap (hW : IsInjectivelyFibrant W) :
    IsInjectiveFibration (endsMap j k W) := by
  intro S T c hc hw
  refine ⟨fun {φ ψ} sq ↦ ?_⟩
  let γ : SegalGamma := SegalGamma.mk 0
  let p : Fin 2 → ((γ, op ((MultiSimplex.cons n).obj (⦋1⦌, k))) ⟶
      (γ, op ((MultiSimplex.cons n).obj (⦋0⦌, k)))) := fun e ↦
    Prod.mkHom (𝟙 γ) ((MultiSimplex.cons n).map (X := (⦋0⦌, k)) (Y := (⦋1⦌, k))
      (Prod.mkHom (SimplexCategory.δ e) (𝟙 k))).op
  have hp : ∀ e, ((constantLevels W).directionFamily j.succ).map (p e) =
      laterLineMap j k W (SimplexCategory.δ e) := fun e ↦ NatTrans.ext (funext fun a ↦ by
    change (constantLevels W).map _ ≫ (constantLevels W).map _ = _
    rw [← (constantLevels W).map_comp]
    exact congrArg W.map (Category.id_comp _))
  have h₁ : φ ≫ ((constantLevels W).directionFamily j.succ).map (p 1) =
      c ≫ ψ ≫ pullback.fst _ _ := by
    rw [hp]
    exact (congrArg (φ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((sq.w =≫ pullback.fst _ _).trans (Category.assoc _ _ _)))
  have h₂ : φ ≫ ((constantLevels W).directionFamily j.succ).map (p 0) =
      c ≫ ψ ≫ pullback.snd _ _ := by
    rw [hp]
    exact (congrArg (φ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((sq.w =≫ pullback.snd _ _).trans (Category.assoc _ _ _)))
  have h₀ : GammaSpace.AgreeOnCommon (constantLevels W) (p 1) (p 0) (ψ ≫ pullback.fst _ _)
      (ψ ≫ pullback.snd _ _) := by
    intro x e₁ e₂ he
    have h := congrArg (fun f ↦ (f : x.2.unop 0 ⟶ (⦋1⦌ : SimplexCategory)).toOrderHom 0)
      (congrFun (congrArg Prod.snd he) ⟨0, (Fin.succ_ne_zero j).symm⟩)
    have hz : ∀ (e : Fin 2) (g : x.2.unop 0 ⟶ (⦋0⦌ : SimplexCategory)),
        (g ≫ SimplexCategory.δ e).toOrderHom 0 = e.succAbove 0 := fun e g ↦
      congrArg e.succAbove (Subsingleton.elim (α := Fin 1) _ _)
    exact absurd ((hz 1 _).symm.trans (h.trans (hz 0 _))) (by decide)
  obtain ⟨L, hL, hL₁, hL₂⟩ := GammaSpace.exists_lift_of_agreeOnCommon
    (isInjectivelyFibrant_constantLevels hW) hw (injective_restrictIndex_end j k _)
    (injective_restrictIndex_end j k _) h₁ h₂ h₀
  rw [hp] at hL₁ hL₂
  refine CommSq.HasLift.mk' ⟨L, hL, pullback.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (L ≫ ·) (pullback.lift_fst _ _ _)).trans hL₁)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (L ≫ ·) (pullback.lift_snd _ _ _)).trans hL₂)

variable {j k}

/-- An object as a point of a line over the objects of the first direction. -/
def objectPoint (x : W.Object) : SimplicialSpace.point ⟶ laterLine j k W ⦋0⦌ where
  app a := SSet.const
    (degenerate x ((directionFunctor j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj a.unop))
  naturality a a' f := by
    exact (SSet.comp_const _ _).trans ((congrArg SSet.const (map_degenerate_self x _)).symm.trans
      (SSet.const_comp _ _).symm)

/-- A pair of objects as a point of the base of the ends. -/
noncomputable def objectsPoint (x y : W.Object) : SimplicialSpace.point ⟶ endsBase j k W :=
  pullback.lift (objectPoint x) (objectPoint y) (SimplicialSpace.isTerminalPoint.hom_ext _ _)

/-- A later direction of a space of morphisms inside that of the first index one. -/
def homLine (x y : W.Object) : (Hom x y).direction j k ⟶ laterLine j k W ⦋1⦌ :=
  Functor.whiskerLeft _ (homι x y) ≫
    Functor.whiskerRight (NatTrans.op (consDirectionIso j k ⦋1⦌).inv) W

instance (x y : W.Object) (a : SimplexCategoryᵒᵖ) : Mono ((homLine (j := j) (k := k) x y).app a) :=
  have : Mono ((homι x y).app (op ((directionFunctor j k).obj a.unop))) :=
    inferInstanceAs (Mono (homSubcomplex x y ((directionFunctor j k).obj a.unop)).ι)
  @mono_comp SSet.{u} _ _ _ _ _ this _ (@IsIso.mono_of_iso SSet.{u} _ _ _ _
    (W.mapIso ((consDirectionIso j k ⦋1⦌).app a.unop).symm.op).isIso_hom)

/-- The ends of the first direction along a later one and over a fixed index. -/
theorem laterLineMap_app_consDirectionIso (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (a : SimplexCategoryᵒᵖ) :
    W.map ((consDirectionIso j k ⦋1⦌).inv.app a.unop).op ≫ (laterLineMap j k W θ).app a =
      (W.slice.map θ.op).app (op ((directionFunctor j k).obj a.unop)) ≫
        W.map ((consDirectionIso j k ⦋0⦌).inv.app a.unop).op := by
  change W.map _ ≫ W.map _ = W.map _ ≫ W.map _
  refine (W.map_comp _ _).symm.trans ((congrArg W.map ?_).trans (W.map_comp _ _))
  refine Quiver.Hom.unop_inj (funext fun l ↦ ?_)
  change dite (l = j.succ) _ _ ≫
      (eqToHom (cons_directionFunctor_obj j k ⦋1⦌ a.unop).symm : _ ⟶ _) l =
    (eqToHom (cons_directionFunctor_obj j k ⦋0⦌ a.unop).symm : _ ⟶ _) l ≫
      (MultiSimplex.cons n).map (X := (⦋0⦌, (directionFunctor j k).obj a.unop))
        (Y := (⦋1⦌, (directionFunctor j k).obj a.unop)) (Prod.mkHom θ (𝟙 _)) l
  rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
  cases l using Fin.cases with
  | zero =>
    rw [dif_neg (Fin.succ_ne_zero j).symm]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) (eqToHom_trans _ _)).trans ?_)
    exact Category.comp_id θ
  | succ l =>
    by_cases h : l = j
    · subst h
      rw [dif_pos rfl, eqToHom_trans]
      exact (Category.comp_id _).symm
    · rw [dif_neg (by simpa using h)]
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact (congrArg (· ≫ _) ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (eqToHom_trans _ _))).trans (eqToHom_trans _ _)

/-- The fibre of the ends along a later direction over a pair of objects is that direction of
their space of morphisms. -/
theorem isPullback_homLine (x y : W.Object) :
    IsPullback (homLine (j := j) (k := k) x y) (SimplicialSpace.isTerminalPoint.from _)
      (endsMap j k W) (objectsPoint x y) := by
  have hmem : ∀ (a : SimplexCategoryᵒᵖ) (e : Fin 2) (z : W.Object) {T : SSet.{u}}
      (u : T ⟶ W.obj (op ((directionFunctor j k ⋙
        (Functor.curry.obj (MultiSimplex.cons n)).obj ⦋1⦌).obj a.unop))),
      (u ≫ W.map ((consDirectionIso j k ⦋1⦌).inv.app a.unop).op) ≫
          (laterLineMap j k W (SimplexCategory.δ e)).app a =
          SSet.const (degenerate z ((directionFunctor j.succ
            ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj a.unop)) ↔
        ∀ l (t : T.obj l), ((W.slice.map (SimplexCategory.δ e).op).app _).app l (u.app l t) ∈
          (SSet.Subcomplex.ofSimplex
            (objectSimplex z ((directionFunctor j k).obj a.unop))).obj l := by
    intro a e z T u
    have hz : SSet.const (X := T) (degenerate z ((directionFunctor j.succ
        ((MultiSimplex.cons n).obj (⦋0⦌, k))).obj a.unop)) =
        SSet.const (objectSimplex z ((directionFunctor j k).obj a.unop)) ≫
          W.map ((consDirectionIso j k ⦋0⦌).inv.app a.unop).op := by
      exact (congrArg SSet.const (map_degenerate_self z _).symm).trans (SSet.const_comp _ _).symm
    have hm := @IsIso.mono_of_iso SSet.{u} _ _ _ _
      (W.mapIso ((consDirectionIso j k ⦋0⦌).app a.unop).symm.op).isIso_hom
    refine Iff.trans (Eq.to_iff (congrArg₂ Eq ((Category.assoc _ _ _).trans
      ((congrArg (u ≫ ·) (laterLineMap_app_consDirectionIso _ a)).trans
        (Category.assoc _ _ _).symm)) hz)) ?_
    refine (@cancel_mono SSet.{u} _ _ _ _ _ hm _ _).trans ⟨fun h l t ↦ ?_, fun h ↦ ?_⟩
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app h l) t
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ _ 0, this.symm⟩
    · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
      obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h l t)
      obtain rfl := Subsingleton.elim f (SimplexCategory.const l.unop ⦋0⦌ 0)
      exact hf.symm
  have hι : Mono (homLine (j := j) (k := k) x y) := NatTrans.mono_of_mono_app _
  refine IsPullback.mk' ?_ (fun _ _ _ h _ ↦ (cancel_mono _).1 h) fun T u r h ↦ ?_
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, endsMap, objectsPoint, pullback.lift_fst,
        pullback.lift_fst]
      refine NatTrans.ext (funext fun a ↦ ?_)
      exact ((hmem a 1 x ((homι x y).app _)).2 fun l t ↦ t.2.1).trans (SSet.comp_const _ _).symm
    · rw [Category.assoc, Category.assoc, endsMap, objectsPoint, pullback.lift_snd,
        pullback.lift_snd]
      refine NatTrans.ext (funext fun a ↦ ?_)
      exact ((hmem a 0 y ((homι x y).app _)).2 fun l t ↦ t.2.2).trans (SSet.comp_const _ _).symm
  · have h₁ := h =≫ pullback.fst _ _
    have h₂ := h =≫ pullback.snd _ _
    simp only [endsMap, objectsPoint, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    let u' := fun a : SimplexCategoryᵒᵖ ↦
      u.app a ≫ W.map ((consDirectionIso j k ⦋1⦌).hom.app a.unop).op
    have hu : ∀ a, u' a ≫ W.map ((consDirectionIso j k ⦋1⦌).inv.app a.unop).op = u.app a :=
      fun a ↦ by
        refine (Category.assoc _ _ _).trans ((congrArg (u.app a ≫ ·)
          ((W.map_comp _ _).symm.trans ((congrArg W.map ?_).trans (W.map_id _)))).trans
            (Category.comp_id _))
        exact congrArg Quiver.Hom.op (Iso.inv_hom_id_app (consDirectionIso j k ⦋1⦌) a.unop)
    have e₁ := fun a ↦ (hmem a 1 x (u' a)).1 ((congrArg (· ≫ _) (hu a)).trans
      ((NatTrans.congr_app h₁ a).trans (SSet.comp_const _ _)))
    have e₂ := fun a ↦ (hmem a 0 y (u' a)).1 ((congrArg (· ≫ _) (hu a)).trans
      ((NatTrans.congr_app h₂ a).trans (SSet.comp_const _ _)))
    let v : ∀ a, T.obj a ⟶ ((Hom x y).direction j k).obj a := fun a ↦
      SSet.Subcomplex.lift (u' a) (by
        rintro l _ ⟨t, rfl⟩
        exact ⟨e₁ a l t, e₂ a l t⟩)
    have hv : ∀ a, v a ≫ (homLine x y).app a = u.app a := fun a ↦ hu a
    refine ⟨{ app := v, naturality := fun a a' f ↦ (cancel_mono ((homLine x y).app a')).1 ?_ },
      NatTrans.ext (funext hv), SimplicialSpace.isTerminalPoint.hom_ext _ _⟩
    rw [Category.assoc, hv, Category.assoc, (homLine x y).naturality, ← Category.assoc, hv]
    exact u.naturality f

/-- The pairs of lines over the objects are discretely fibrant. -/
theorem isDiscretelyFibrant_endsBase (hW : IsInjectivelyFibrant W) :
    (endsBase j k W).IsDiscretelyFibrant :=
  have hd := isDiscretelyFibrant_direction hW j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))
  (hd.isDiscreteFibration_toPoint.of_isPullback (IsPullback.of_hasPullback _ _)).isDiscretelyFibrant
    hd

/-- The pairs of Segal lines over the objects form a Segal space. -/
theorem isSegalSpace_endsBase (hW : IsInjectivelyFibrant W)
    (h₀ : (laterLine j k W ⦋0⦌).IsSegalSpace) : (endsBase j k W).IsSegalSpace :=
  have hd := isDiscretelyFibrant_direction hW j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))
  .of_isPullback (IsPullback.of_hasPullback _ _) hd.isDiscreteFibration_toPoint hd hd
    SimplicialSpace.isDiscretelyFibrant_point h₀ h₀
    (isCompleteSegalSpace_const (discreteSSet PUnit) inferInstance).toIsSegalSpace

/-- The pairs of complete lines over the objects form a complete Segal space. -/
theorem isCompleteSegalSpace_endsBase (hW : IsInjectivelyFibrant W)
    (h₀ : (laterLine j k W ⦋0⦌).IsCompleteSegalSpace) : (endsBase j k W).IsCompleteSegalSpace :=
  have hd := isDiscretelyFibrant_direction hW j.succ ((MultiSimplex.cons n).obj (⦋0⦌, k))
  .of_isPullback (IsPullback.of_hasPullback _ _) hd.isDiscreteFibration_toPoint hd
    SimplicialSpace.isDiscretelyFibrant_point h₀ h₀
    (isCompleteSegalSpace_const (discreteSSet PUnit) inferInstance)

/-- Completeness along a later direction passes to the spaces of morphisms. -/
theorem isCompleteSegalSpace_direction_hom (hW : IsInjectivelyFibrant W)
    (h₀ : (laterLine j k W ⦋0⦌).IsCompleteSegalSpace)
    (h₁ : (laterLine j k W ⦋1⦌).IsCompleteSegalSpace) (x y : W.Object) :
    ((Hom x y).direction j k).IsCompleteSegalSpace :=
  (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_endsMap j k hW)).isCompleteSegalSpace_fibre
      (isDiscretelyFibrant_endsBase hW) h₁ (isCompleteSegalSpace_endsBase hW h₀)
      (isPullback_homLine x y)

/-- Completeness along a later direction follows from that of the spaces of morphisms between
objects meeting every component. -/
theorem isCompleteSegalSpace_direction_of_hom (hW : IsInjectivelyFibrant W)
    (h₀ : (laterLine j k W ⦋0⦌).IsCompleteSegalSpace)
    (sW : (laterLine j k W ⦋1⦌).IsSegalSpace) (S : Set W.Object)
    (hS : ∀ v : ((laterLine j k W ⦋0⦌) _⦋0⦌) _⦋0⦌, ∃ x ∈ S,
      SSet.π₀.mk (SimplicialSpace.pointVertex (objectPoint x)) = SSet.π₀.mk v)
    (h : ∀ x ∈ S, ∀ y ∈ S, ((Hom x y).direction j k).IsCompleteSegalSpace) :
    (laterLine j k W ⦋1⦌).IsCompleteSegalSpace := by
  refine (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_endsMap j k hW)).isCompleteSegalSpace_of_fibres
      (isDiscretelyFibrant_endsBase hW) sW (isCompleteSegalSpace_endsBase hW h₀) fun w ↦ ?_
  obtain ⟨x, hx, ex⟩ := hS (((pullback.fst _ _ : endsBase j k W ⟶ _).app _).app _ w)
  obtain ⟨y, hy, ey⟩ := hS (((pullback.snd _ _ : endsBase j k W ⟶ _).app _).app _ w)
  refine ⟨_, _, _, _, isPullback_homLine x y, ?_, h x hx y hy⟩
  -- edges in the two factors give one in the product
  have := h₀.isKan (op ⦋0⦌)
  obtain ⟨f⟩ := nonempty_edge_of_π₀_mk_eq ex
  obtain ⟨g⟩ := nonempty_edge_of_π₀_mk_eq ey
  have sq := (IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))).map
      ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌))
  let d := sq.lift (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have e₁ : d ≫ _ = _ := sq.lift_fst _ _ _
  have e₂ : d ≫ _ = _ := sq.lift_snd _ _ _
  have hend : ∀ (i : Fin 2) (z : ((endsBase j k W) _⦋0⦌) _⦋0⦌),
      (laterLine j k W ⦋0⦌ _⦋0⦌).δ i f.edge =
          ((pullback.fst _ _ : endsBase j k W ⟶ _).app _).app _ z →
        (laterLine j k W ⦋0⦌ _⦋0⦌).δ i g.edge =
          ((pullback.snd _ _ : endsBase j k W ⟶ _).app _).app _ z →
        ((endsBase j k W) _⦋0⦌).δ i (SSet.yonedaEquiv d) = z := by
    intro i z hf hg
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, e₁]
      exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm hf).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
    · rw [Category.assoc, e₂]
      exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm hg).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv d) (hend 1 _ ?_ ?_) (hend 0 _ ?_ ?_))
  · refine f.src_eq.trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pullback.lift_fst (f := SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))
        (g := SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌)) (objectPoint x)
        (objectPoint y) (SimplicialSpace.isTerminalPoint.hom_ext _ _)) (op ⦋0⦌)) (op ⦋0⦌))
            PUnit.unit).symm
  · refine g.src_eq.trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pullback.lift_snd (f := SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))
        (g := SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌)) (objectPoint x)
        (objectPoint y) (SimplicialSpace.isTerminalPoint.hom_ext _ _)) (op ⦋0⦌)) (op ⦋0⦌))
            PUnit.unit).symm
  · exact f.tgt_eq
  · exact g.tgt_eq

end Canon.MultiSimplicialSpace
