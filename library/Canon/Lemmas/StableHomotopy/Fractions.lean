import Canon.Lemmas.StableHomotopy.Roofs

/-!
# Homotopy classes of maps of spectra as roofs

For spectra `R` and `Y`, a roof from `R` to `Y` is a pair of maps `R ← A → Y` whose first map is
a weak equivalence.  Two roofs are identified when one is obtained from the other by composing
both maps with a weak equivalence `B → A`, or by a homotopy of the second map.  This file proves
that the classes of roofs are the morphisms `R ⟶ Y` of the homotopy category `ho S`: every
morphism is the class of a roof, and two roofs with the same class in `ho S` are joined by a
chain of the two moves.  It is the case of the trivial group of
`Canon.Lemmas.StableHomotopy.Roofs`, stated for spectra without an action.

## Main results

* `SequentialSpectrum.Roof`, `SequentialSpectrum.Roof.Step`, `SequentialSpectrum.Roof.toHom`:
  roofs, the two moves, and the morphism of `ho S` of a roof.
* `SequentialSpectrum.Roof.exists_toHom_eq`: every morphism of `ho S` is the morphism of a roof.
* `SequentialSpectrum.Roof.iff_of_toHom_eq`: a property of roofs that the two moves do not
  change depends only on the morphism of the roof.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

/-- A roof from `R` to `Y`: a spectrum `A` with a weak equivalence `A → R` and an
equivariant map `A → Y`. -/
structure Roof (R Y : SequentialSpectrum.{u}) where
  /-- The source of the two maps. -/
  apex : SequentialSpectrum.{u}
  /-- The weak equivalence to `R`. -/
  back : apex ⟶ R
  /-- The map to `R` is a weak equivalence. -/
  back_mem : weakEquivalences back
  /-- The map to `Y`. -/
  fwd : apex ⟶ Y

namespace Roof

variable {R Y Y' : SequentialSpectrum.{u}}

/-- The two moves between roofs from `R` to `Y`: both maps of a roof are composed with a Borel
weak equivalence into its apex, or the map to `Y` is changed by a homotopy. -/
inductive Step : Roof R Y → Roof R Y → Prop
  | refine {A B : SequentialSpectrum.{u}} (w : A ⟶ R) (hw : weakEquivalences w) (p : A ⟶ Y)
      (t : B ⟶ A) (ht : weakEquivalences t) :
      Step ⟨A, w, hw, p⟩ ⟨B, t ≫ w, weakEquivalences.comp_mem _ _ ht hw, t ≫ p⟩
  | homotopy {A : SequentialSpectrum.{u}} (w : A ⟶ R) (hw : weakEquivalences w)
      (H : A ⟶ Y.pathSpectrum) :
      Step ⟨A, w, hw, H ≫ Y.pathEval 0⟩ ⟨A, w, hw, H ≫ Y.pathEval 1⟩

/-- The first move, with the two composites given up to equality. -/
theorem Step.refine' {A B : SequentialSpectrum.{u}} {w : A ⟶ R} {hw : weakEquivalences w}
    {p : A ⟶ Y} (t : B ⟶ A) (ht : weakEquivalences t) {w' : B ⟶ R}
    {hw' : weakEquivalences w'} {p' : B ⟶ Y} (h₁ : t ≫ w = w') (h₂ : t ≫ p = p') :
    Step ⟨A, w, hw, p⟩ ⟨B, w', hw', p'⟩ := by
  subst h₁ h₂
  exact Step.refine w hw p t ht

/-- The second move, with the two ends of the homotopy given up to equality. -/
theorem Step.homotopy' {A : SequentialSpectrum.{u}} {w : A ⟶ R} {hw : weakEquivalences w}
    (H : A ⟶ Y.pathSpectrum) {p₀ p₁ : A ⟶ Y} (h₀ : H ≫ Y.pathEval 0 = p₀)
    (h₁ : H ≫ Y.pathEval 1 = p₁) : Step ⟨A, w, hw, p₀⟩ ⟨A, w, hw, p₁⟩ := by
  subst h₀ h₁
  exact Step.homotopy w hw H

/-- A roof from `R` to `Y` followed by a map `Y → Y'`. -/
def comp (ρ : Roof R Y) (φ : Y ⟶ Y') : Roof R Y' :=
  ⟨ρ.apex, ρ.back, ρ.back_mem, ρ.fwd ≫ φ⟩

/-- The moves are compatible with the composition with a map of the target. -/
theorem Step.comp {ρ ξ : Roof R Y} (h : Step ρ ξ) (φ : Y ⟶ Y') : Step (ρ.comp φ) (ξ.comp φ) := by
  cases h with
  | refine w hw p t ht => exact Step.refine' t ht rfl rfl
  | homotopy w hw H => exact Step.homotopy' (H ≫ pathMap φ) rfl rfl

variable (R) in
/-- The classes of roofs from `R`, as a functor of the target. -/
def classFunctor : SequentialSpectrum.{u} ⥤ Type (u + 1) where
  obj Y := Quot (Step (R := R) (Y := Y))
  map φ := TypeCat.ofHom (Quot.map (fun ρ => ρ.comp φ) fun _ _ h => h.comp φ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    rfl

/-- The homotopy pullback of a roof from `R` to `Y'` along a weak equivalence `Y → Y'`, a
roof from `R` to `Y`. -/
def pull (v : Y ⟶ Y') (hv : weakEquivalences v) (ρ : Roof R Y') : Roof R Y :=
  ⟨homotopyPullback v ρ.fwd, homotopyPullbackSnd v ρ.fwd ≫ ρ.back,
    weakEquivalences.comp_mem _ _ (weakEquivalences_homotopyPullbackSnd ρ.fwd hv)
      ρ.back_mem, homotopyPullbackFst v ρ.fwd⟩

/-- The homotopy pullbacks of two roofs that differ by a move are joined by moves. -/
theorem mk_pull_eq_of_step (v : Y ⟶ Y') (hv : weakEquivalences v) {ρ ξ : Roof R Y'}
    (h : Step ρ ξ) : Quot.mk Step (pull v hv ρ) = Quot.mk Step (pull v hv ξ) := by
  cases h with
  | refine w hw p t ht =>
    have ht' : weakEquivalences (homotopyPullbackLift (homotopyPullbackFst v (t ≫ p))
        (homotopyPullbackSnd v (t ≫ p) ≫ t) (homotopyPullbackPath v (t ≫ p))
        (homotopyPullbackPath_pathEval_zero _ _) (homotopyPullbackPath_pathEval_one _ _)) :=
      weakEquivalences.of_postcomp _ (homotopyPullbackSnd v p)
        (weakEquivalences_homotopyPullbackSnd p hv)
        (show weakEquivalences (homotopyPullbackSnd v (t ≫ p) ≫ t) from
          weakEquivalences.comp_mem _ _
            (weakEquivalences_homotopyPullbackSnd (t ≫ p) hv) ht)
    exact Quot.sound (Step.refine' _ ht' rfl rfl)
  | homotopy w hw H =>
    have hs := weakEquivalences_homotopyPullbackSnd H (weakEquivalences_pathMap hv)
    have he (i : I) : weakEquivalences (homotopyPullbackLift
        (f := v) (g := H ≫ Y'.pathEval i)
        (homotopyPullbackFst (pathMap v) H ≫ Y.pathEval i) (homotopyPullbackSnd (pathMap v) H)
        (homotopyPullbackPath (pathMap v) H ≫ pathMap (Y'.pathEval i))
        (congrArg (· ≫ Y'.pathEval i) (homotopyPullbackPath_pathEval_zero (pathMap v) H))
        (congrArg (· ≫ Y'.pathEval i) (homotopyPullbackPath_pathEval_one (pathMap v) H))) :=
      weakEquivalences.of_postcomp _ (homotopyPullbackSnd v (H ≫ Y'.pathEval i))
        (weakEquivalences_homotopyPullbackSnd _ hv) hs
    have h₀ : Quot.mk Step (pull v hv ⟨_, w, hw, H ≫ Y'.pathEval 0⟩) =
        Quot.mk Step ⟨_, homotopyPullbackSnd (pathMap v) H ≫ w,
          weakEquivalences.comp_mem _ _ hs hw,
          homotopyPullbackFst (pathMap v) H ≫ Y.pathEval 0⟩ :=
      Quot.sound (Step.refine' _ (he 0) rfl rfl)
    have h₁ : Quot.mk Step (pull v hv ⟨_, w, hw, H ≫ Y'.pathEval 1⟩) =
        Quot.mk Step ⟨_, homotopyPullbackSnd (pathMap v) H ≫ w,
          weakEquivalences.comp_mem _ _ hs hw,
          homotopyPullbackFst (pathMap v) H ≫ Y.pathEval 1⟩ :=
      Quot.sound (Step.refine' _ (he 1) rfl rfl)
    exact h₀.trans ((Quot.sound (Step.homotopy _ _ (homotopyPullbackFst (pathMap v) H))).trans
      h₁.symm)

/-- The homotopy pullback along a weak equivalence, on classes of roofs. -/
def pullClass (v : Y ⟶ Y') (hv : weakEquivalences v) :
    Quot (Step (R := R) (Y := Y')) → Quot (Step (R := R) (Y := Y)) :=
  Quot.lift (fun ρ => Quot.mk Step (pull v hv ρ)) fun _ _ h => mk_pull_eq_of_step v hv h

/-- The homotopy pullback of a roof along a weak equivalence `v`, followed by `v`, is
joined to the roof by moves: by the homotopy of the homotopy pullback and its projection. -/
theorem mk_comp_pull (v : Y ⟶ Y') (hv : weakEquivalences v) (ρ : Roof R Y') :
    Quot.mk Step ((pull v hv ρ).comp v) = Quot.mk Step ρ :=
  (Quot.sound (Step.homotopy' (w := homotopyPullbackSnd v ρ.fwd ≫ ρ.back)
    (homotopyPullbackPath v ρ.fwd) (homotopyPullbackPath_pathEval_zero v ρ.fwd)
      (homotopyPullbackPath_pathEval_one v ρ.fwd))).trans
    (Quot.sound (Step.refine' (homotopyPullbackSnd v ρ.fwd)
      (weakEquivalences_homotopyPullbackSnd ρ.fwd hv) rfl rfl)).symm

/-- A roof followed by a weak equivalence `v` and pulled back along `v` is joined to the
roof by a move: the apex maps to the homotopy pullback by a weak equivalence. -/
theorem mk_pull_comp (v : Y ⟶ Y') (hv : weakEquivalences v) (ρ : Roof R Y) :
    Quot.mk Step (pull v hv (ρ.comp v)) = Quot.mk Step ρ := by
  have hj : weakEquivalences (homotopyPullbackLift (f := v) (g := ρ.fwd ≫ v) ρ.fwd
      (𝟙 ρ.apex) ((ρ.fwd ≫ v) ≫ Y'.pathConst) rfl rfl) :=
    weakEquivalences.of_postcomp _ (homotopyPullbackSnd v (ρ.fwd ≫ v))
      (weakEquivalences_homotopyPullbackSnd _ hv) (weakEquivalences.id_mem _)
  exact Quot.sound (Step.refine' _ hj rfl rfl)

variable (R) in
/-- The classes of roofs from `R` form a functor that inverts the weak equivalences. -/
theorem classFunctor_isInvertedBy : weakEquivalences.IsInvertedBy (classFunctor R) :=
  fun _ _ v hv => (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
    ⟨pullClass v hv, fun x => by
      induction x using Quot.ind with
      | _ ρ => exact mk_pull_comp v hv ρ, fun x => by
      induction x using Quot.ind with
      | _ ρ => exact mk_comp_pull v hv ρ⟩)

variable (R) in
/-- The classes of roofs from `R`, as a functor on the homotopy category `ho S`. -/
noncomputable def hoClassFunctor : HomotopyCategory.{u} ⥤ Type (u + 1) :=
  Localization.Construction.lift (classFunctor R) (classFunctor_isInvertedBy R)

/-- The morphism of the homotopy category `ho S` of a roof `R ← A → Y`: the inverse of the
image of the weak equivalence followed by the image of the map to `Y`. -/
noncomputable def toHom (ρ : Roof R Y) : HomotopyClasses R Y :=
  Localization.Construction.wInv ρ.back ρ.back_mem ≫ toHomotopyCategory.map ρ.fwd

/-- The image of the map `A → R` of a roof followed by the morphism of the roof is the image of
the map `A → Y`. -/
theorem map_back_comp_toHom (ρ : Roof R Y) :
    toHomotopyCategory.map ρ.back ≫ ρ.toHom = toHomotopyCategory.map ρ.fwd := by
  have h := (Localization.Construction.wIso ρ.back ρ.back_mem).hom_inv_id
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- The morphism of a roof `R ← A → Y` is the only morphism `φ` of `ho S` such that the image
of `A → Y` is the image of `A → R` followed by `φ`. -/
theorem toHom_eq_iff (ρ : Roof R Y) (φ : HomotopyClasses R Y) :
    ρ.toHom = φ ↔
      toHomotopyCategory.map ρ.fwd = toHomotopyCategory.map ρ.back ≫ φ := by
  have : IsIso (toHomotopyCategory.map ρ.back) :=
    weakEquivalences.Q_inverts _ ρ.back_mem
  rw [← map_back_comp_toHom, cancel_epi]

/-- Roofs that differ by a move have the same morphism in the homotopy category `ho S`. -/
theorem toHom_eq_of_step {ρ ξ : Roof R Y} (h : Step ρ ξ) : ρ.toHom = ξ.toHom := by
  cases h with
  | refine w hw p t ht =>
    refine ((toHom_eq_iff _ _).2 ?_).symm
    show toHomotopyCategory.map (t ≫ p) = toHomotopyCategory.map (t ≫ w) ≫ _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    exact congrArg _ (map_back_comp_toHom ⟨_, w, hw, p⟩).symm
  | homotopy w hw H =>
    refine congrArg (Localization.Construction.wInv w hw ≫ ·) ?_
    show toHomotopyCategory.map (H ≫ Y.pathEval 0) =
      toHomotopyCategory.map (H ≫ Y.pathEval 1)
    rw [Functor.map_comp, Functor.map_comp,
      Y.map_pathEval_eq _ weakEquivalences.Q_inverts 0 1]

/-- The morphism of `ho S` of a class of roofs. -/
noncomputable def classToHom : Quot (Step (R := R) (Y := Y)) → HomotopyClasses R Y :=
  Quot.lift toHom fun _ _ h => toHom_eq_of_step h

/-- The morphism of a roof takes the class of the identity roof of `R` to the class of the
roof. -/
theorem hoClassFunctor_map_toHom (ρ : Roof R Y) :
    (hoClassFunctor R).map ρ.toHom
        (Quot.mk Step ⟨R, 𝟙 R, weakEquivalences.id_mem R, 𝟙 R⟩) = Quot.mk Step ρ := by
  have h := Functor.map_inv_comp_apply_map_hom (hoClassFunctor R)
    (Localization.Construction.wIso ρ.back ρ.back_mem)
    (toHomotopyCategory.map ρ.fwd)
    (Quot.mk Step ⟨ρ.apex, ρ.back, ρ.back_mem, 𝟙 ρ.apex⟩)
  have h1 : (Quot.mk Step ⟨R, 𝟙 R, weakEquivalences.id_mem R, 𝟙 R⟩ :
      Quot (Step (R := R) (Y := R))) =
        Quot.mk Step ⟨ρ.apex, ρ.back, ρ.back_mem, 𝟙 ρ.apex ≫ ρ.back⟩ :=
    Quot.sound (Step.refine' ρ.back ρ.back_mem rfl rfl)
  exact (congrArg (fun x => (hoClassFunctor R).map ρ.toHom x) h1).trans h

/-- The classes of roofs from `R` to `Y` are the morphisms `R ⟶ Y` of the homotopy category
`ho S`. -/
theorem classToHom_bijective (R Y : SequentialSpectrum.{u}) :
    Function.Bijective (classToHom : Quot (Step (R := R) (Y := Y)) → HomotopyClasses R Y) := by
  refine Localization.Construction.bijective_of_corepresents weakEquivalences
    (hoClassFunctor R) R (Quot.mk Step ⟨R, 𝟙 R, weakEquivalences.id_mem R, 𝟙 R⟩)
    (fun X => classToHom) (fun X X' f x => ?_) ?_ (fun X x => ?_) Y
  · induction x using Quot.ind with
    | _ ρ =>
      show ρ.toHom ≫ toHomotopyCategory.map f = (ρ.comp f).toHom
      exact (Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm)
  · exact (Localization.Construction.wIso (𝟙 R) _).inv_hom_id
  · induction x using Quot.ind with
    | _ ρ => exact hoClassFunctor_map_toHom ρ

/-- Every morphism of the homotopy category `ho S` is the morphism of a roof. -/
theorem exists_toHom_eq (φ : HomotopyClasses R Y) : ∃ ρ : Roof R Y, ρ.toHom = φ := by
  obtain ⟨x, hx⟩ := (classToHom_bijective R Y).2 φ
  induction x using Quot.ind with
  | _ ρ => exact ⟨ρ, hx⟩

/-- Two roofs with the same morphism in the homotopy category `ho S` are joined by a chain
of moves. -/
theorem eqvGen_step_of_toHom_eq {ρ ξ : Roof R Y} (h : ρ.toHom = ξ.toHom) :
    Relation.EqvGen Step ρ ξ :=
  Quot.eq.1 ((classToHom_bijective R Y).1 h)

/-- A property of roofs from `R` to `Y` that is not changed by the two moves depends only on the
morphism of the roof in the homotopy category `ho S`. -/
theorem iff_of_toHom_eq {P : Roof R Y → Prop} (hP : ∀ ρ ξ, Step ρ ξ → (P ρ ↔ P ξ))
    {ρ ξ : Roof R Y} (h : ρ.toHom = ξ.toHom) : P ρ ↔ P ξ := by
  have e := eqvGen_step_of_toHom_eq h
  clear h
  induction e with
  | rel ρ ξ h => exact hP ρ ξ h
  | refl ρ => exact Iff.rfl
  | symm ρ ξ _ ih => exact ih.symm
  | trans ρ ξ τ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Roof

end SequentialSpectrum
