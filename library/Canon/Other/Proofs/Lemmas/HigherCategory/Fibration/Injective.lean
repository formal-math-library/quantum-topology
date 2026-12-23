import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Path

/-!
# Injective fibrations

Injective fibrations compose and are stable under base change, their sources over injectively
fibrant targets are injectively fibrant, and they give Kan fibrations at every index and on
mapping spaces. A map of injectively fibrant diagrams is a levelwise weak equivalence followed by
an injective fibration: its mapping path diagram.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {J : Type} [SmallCategory J] {X Y Z : J ⥤ SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}

namespace IsInjectiveFibration

/-- Injective fibrations compose. -/
theorem comp (hF : IsInjectiveFibration F) (hG : IsInjectiveFibration G) :
    IsInjectiveFibration (F ≫ G) := fun _ _ i hi hw ↦ by
  have := hF i hi hw
  have := hG i hi hw
  infer_instance

/-- Injective fibrations are stable under base change. -/
theorem of_isPullback {W : J ⥤ SSet.{u}} {F' : W ⟶ Z} {p : W ⟶ X} {H : Z ⟶ Y}
    (sq : IsPullback p F' F H) (hF : IsInjectiveFibration F) : IsInjectiveFibration F' :=
  fun _ _ i hi hw ↦ by
    have := hF i hi hw
    exact sq.hasLiftingProperty i

/-- The source of an injective fibration over an injectively fibrant diagram is one. -/
theorem isInjectivelyFibrant (hF : IsInjectiveFibration F) (hY : IsInjectivelyFibrant Y) :
    IsInjectivelyFibrant X := fun A B i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hY i hi hw (u ≫ F)
  have sq : CommSq u i F v := ⟨hv.symm⟩
  have := hF i hi hw
  exact ⟨sq.lift, sq.fac_left⟩

/-- An injective fibration stays one when restricted along an equivalence of index categories. -/
theorem comp_equivalence {I : Type} [SmallCategory I] (hF : IsInjectiveFibration F) (e : I ≌ J) :
    IsInjectiveFibration (Functor.whiskerLeft e.functor F) := fun A B i hi hw ↦ by
  let adj := (e.congrLeft (E := SSet.{u})).toAdjunction
  have : ∀ j, Mono ((Functor.whiskerLeft e.inverse i).app j) := fun j ↦ by
    have := hi
    exact inferInstanceAs (Mono (i.app _))
  exact (adj.hasLiftingProperty_iff i F).1
    (hF (Functor.whiskerLeft e.inverse i) (NatTrans.mono_of_mono_app _) fun _ ↦ hw _)

/-- Composition with an injective fibration is a Kan fibration of mapping spaces. -/
theorem fibration_postcomp (hF : IsInjectiveFibration F) (W : J ⥤ SSet.{u}) :
    Fibration (mapSpace.postcomp W F) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  have ha : SSet.anodyneExtensions i := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ hi
  let g := Functor.whiskerLeft W ((tensoringRight SSet.{u}).map i)
  have : ∀ j, Mono (g.app j) := fun j ↦ mono_of_anodyneExtensions (ha.whiskerLeft (W.obj j))
  have := hF g (NatTrans.mono_of_mono_app _) (fun j ↦ .of_anodyne (ha.whiskerLeft (W.obj j)))
  have sq' : CommSq (mapSpace.homEquiv u) g F (mapSpace.homEquiv v) :=
    ⟨(congrArg mapSpace.homEquiv sq.w).trans (mapSpace.homEquiv_comp i v)⟩
  refine CommSq.HasLift.mk' ⟨mapSpace.homEquiv.symm sq'.lift, mapSpace.homEquiv.injective ?_,
    mapSpace.homEquiv.injective ?_⟩
  · rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
    exact sq'.fac_left
  · refine Eq.trans ?_ sq'.fac_right
    change mapSpace.homEquiv (mapSpace.homEquiv.symm sq'.lift) ≫ F = _
    rw [Equiv.apply_symm_apply]

/-- An injective fibration is a Kan fibration at every index. -/
theorem fibration_app (hF : IsInjectiveFibration F) (j : J) : Fibration (F.app j) := by
  have := hF.fibration_postcomp (mapSpace.uliftCorep j)
  have e : F.app j = (mapSpace.evalUliftCorep j X).inv ≫ mapSpace.postcomp
      (mapSpace.uliftCorep j) F ≫
      (mapSpace.evalUliftCorep j Y).hom := by
    rw [mapSpace.postcomp_evalUliftCorep, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

end IsInjectiveFibration

variable {A : J ⥤ SSet.{u}}

/-- An end of a family of paths, as a vertex of the mapping space. -/
theorem δ_comp_homEquiv_symm_eq_ofHom_iff (H : A ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Z) (w : A ⟶ Z)
    (e : Fin 2) : SSet.stdSimplex.δ e ≫ mapSpace.homEquiv.symm H =
      SSet.yonedaEquiv.symm (mapSpace.ofHom w) ↔
      ∀ j, A.obj j ◁ SSet.stdSimplex.δ e ≫ H.app j =
        CartesianMonoidalCategory.fst (A.obj j) (Δ[0] : SSet.{u}) ≫ w.app j := by
  rw [← mapSpace.homEquiv.apply_eq_iff_eq, mapSpace.homEquiv_comp, Equiv.apply_symm_apply,
    NatTrans.ext_iff, funext_iff]
  have key : ∀ j, (mapSpace.homEquiv (SSet.yonedaEquiv.symm (mapSpace.ofHom w))).app j =
      CartesianMonoidalCategory.fst (A.obj j) (Δ[0] : SSet.{u}) ≫ w.app j := fun j ↦
    SSet.hom_ext fun l ↦ by ext p; rfl
  exact forall_congr' fun j ↦ by rw [key]; rfl

/-- A map of injectively fibrant diagrams is a levelwise weak equivalence followed by an injective
fibration. -/
theorem exists_injectiveFibration_factorization (f : A ⟶ Z) (hA : IsInjectivelyFibrant A)
    (hZ : IsInjectivelyFibrant Z) :
    ∃ (M : J ⥤ SSet.{u}) (s : A ⟶ M) (p : M ⟶ Z),
      s ≫ p = f ∧ IsLevelwiseWeakEquivalence s ∧ IsInjectiveFibration p := by
  let constPath : Z ⟶ pathDiagram Z :=
    { app := fun j ↦ curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) (Z.obj j))
      naturality := fun j j' a ↦ uncurry_injective (by
        rw [uncurry_natural_left, uncurry_curry]
        refine (CartesianMonoidalCategory.whiskerLeft_snd _ _).trans ?_
        refine Eq.trans ?_ (uncurry_natural_right _ _).symm
        rw [uncurry_curry]) }
  have hconst : ∀ e, constPath ≫ pathDiagram.eval Z e = 𝟙 Z := fun e ↦ by
    ext j : 2
    refine (comp_evalVertex _ _).trans ?_
    rw [uncurry_curry, CartesianMonoidalCategory.lift_snd]
    rfl
  let fst' := pullback.fst f (pathDiagram.eval Z 0)
  let snd' := pullback.snd f (pathDiagram.eval Z 0)
  let s := pullback.lift (𝟙 A) (f ≫ constPath)
    (by rw [Category.assoc, hconst 0, Category.id_comp, Category.comp_id])
  refine ⟨_, s, snd' ≫ pathDiagram.eval Z 1, ?_, fun j ↦ ?_,
    fun P Q i hi hw ↦ ⟨fun {u v} sq ↦ ?_⟩⟩
  · rw [← Category.assoc, pullback.lift_snd, Category.assoc, hconst 1, Category.comp_id]
  · have hfst : IsWeakEquivalence (fst'.app j) := .of_rlp (MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback f (pathDiagram.eval Z 0)).map
        ((evaluation J SSet.{u}).obj j)).flip
      (pathDiagram.rlp_monomorphisms_eval hZ.kanComplex_obj 0 j))
    refine (IsWeakEquivalence.comp_iff_left hfst).1 ?_
    rw [← NatTrans.comp_app, pullback.lift_fst]
    exact IsWeakEquivalence.id _
  obtain ⟨a, ha⟩ := hA i hi hw (u ≫ fst')
  let θ : P ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Z :=
    { app := fun j ↦ (β_ (P.obj j) Δ[1]).hom ≫ uncurry ((u ≫ snd').app j)
      naturality := fun j j' b ↦ by
        change P.map b ▷ _ ≫ _ ≫ _ = _
        rw [BraidedCategory.braiding_naturality_left_assoc, Category.assoc,
          ← uncurry_natural_left, ← uncurry_natural_right]
        exact congrArg (_ ≫ ·) (congrArg uncurry ((u ≫ snd').naturality b)) }
  have split : ∀ X : SSet.{u}, IsSplitEpi (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u})) :=
    fun X ↦ ⟨⟨⟨CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.lift_fst _ _⟩⟩⟩
  have hι : ∀ (X : SSet.{u}) (e : Fin 2), X ◁ SSet.stdSimplex.δ e ≫ (β_ X (Δ[1] : SSet.{u})).hom =
      CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u}) ≫ CartesianMonoidalCategory.lift
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (![1, 0] e))) (𝟙 X) := fun X e ↦ by
    fin_cases e
    · refine (congrArg (· ≫ _) (fst_comp_ι X).2.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ?_))
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.ι₁]) (by simp [SSet.ι₁])
    · refine (congrArg (· ≫ _) (fst_comp_ι X).1.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ?_))
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.ι₀]) (by simp [SSet.ι₀])
  let w : Fin 2 → (Q ⟶ Z) := ![v, a ≫ f]
  obtain ⟨φ, hφ⟩ := BoundaryColimit.exists_desc_one (fun e : Fin 2 ↦
    SSet.yonedaEquiv.symm (mapSpace.ofHom (w e)))
  have hend : ∀ e, u ≫ snd' ≫ pathDiagram.eval Z (![1, 0] e) = i ≫ w e := fun e ↦ by
    fin_cases e
    · exact sq.w
    · exact (congrArg (u ≫ ·) pullback.condition.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) ha.symm).trans (Category.assoc _ _ _)))
  have sq' : CommSq φ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (mapSpace.precomp i Z)
      (mapSpace.homEquiv.symm θ) := ⟨SSet.boundary.hom_ext fun e ↦ by
    rw [← Category.assoc, hφ, ← Category.assoc, SSet.boundary.ι_ι, SSet.yonedaEquiv_symm_comp,
      mapSpace.precomp_ofHom]
    refine ((δ_comp_homEquiv_symm_eq_ofHom_iff θ _ e).2 fun j ↦ ?_).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ uncurry _) (hι _ e)).trans ?_)
    rw [Category.assoc, ← comp_evalVertex, ← hend e]
    rfl⟩
  have := mapSpace.rlp_precomp_of_isLevelwiseWeakEquivalence i hw hZ
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  let H := mapSpace.homEquiv sq'.lift
  have hH : Functor.whiskerRight i _ ≫ H = θ :=
    (congrArg mapSpace.homEquiv sq'.fac_right).trans (Equiv.apply_symm_apply _ _)
  let q : Q ⟶ pathDiagram Z :=
    { app := fun j ↦ curry ((β_ (Δ[1] : SSet.{u}) (Q.obj j)).hom ≫ H.app j)
      naturality := fun j j' b ↦ uncurry_injective (by
        rw [uncurry_natural_left, uncurry_curry]
        refine Eq.trans ?_ (uncurry_natural_right _ _).symm
        rw [uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (H.naturality b)) }
  have hq : ∀ e, q ≫ pathDiagram.eval Z (![1, 0] e) = w e := fun e ↦ by
    ext j : 2
    have he : SSet.stdSimplex.δ e ≫ mapSpace.homEquiv.symm H =
        SSet.yonedaEquiv.symm (mapSpace.ofHom (w e)) := by
      rw [Equiv.symm_apply_apply, ← SSet.boundary.ι_ι, Category.assoc, sq'.fac_left, hφ]
    have := split (Q.obj j)
    refine (cancel_epi (CartesianMonoidalCategory.fst (Q.obj j) (Δ[0] : SSet.{u}))).1 ?_
    refine Eq.trans ?_ ((δ_comp_homEquiv_symm_eq_ofHom_iff H (w e) e).1 he j)
    refine (congrArg (_ ≫ ·) (comp_evalVertex _ _)).trans ?_
    rw [uncurry_curry, ← Category.assoc, ← hι, Category.assoc, SymmetricCategory.symmetry_assoc]
  have hq₀ : a ≫ f = q ≫ pathDiagram.eval Z 0 := (hq 1).symm
  refine CommSq.HasLift.mk' ⟨pullback.lift a q hq₀, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    exact ha
  · rw [Category.assoc, pullback.lift_snd]
    ext j : 2
    refine uncurry_injective ((uncurry_natural_left _ _).trans ?_)
    rw [uncurry_curry, BraidedCategory.braiding_naturality_right_assoc]
    refine (congrArg (_ ≫ ·) (NatTrans.congr_app hH j)).trans ?_
    exact SymmetricCategory.symmetry_assoc _ _ _
  · rw [← Category.assoc, pullback.lift_snd]
    exact hq 0

/-- Composition with the maps of a fibre product square gives one of mapping spaces. -/
theorem mapSpace.isPullback_postcomp {P U₁ U₂ U₀ : J ⥤ SSet.{u}} {p₁ : P ⟶ U₁} {p₂ : P ⟶ U₂}
    {q₁ : U₁ ⟶ U₀} {q₂ : U₂ ⟶ U₀} (sq : IsPullback p₁ p₂ q₁ q₂) (W : J ⥤ SSet.{u}) :
    IsPullback (mapSpace.postcomp W p₁) (mapSpace.postcomp W p₂) (mapSpace.postcomp W q₁)
      (mapSpace.postcomp W q₂) :=
  IsPullback.of_forall_isPullback_app fun l ↦
    sq.map (coyoneda.obj (op (W ⋙ tensorRight (SSet.stdSimplex.obj l.unop))))

end Canon
