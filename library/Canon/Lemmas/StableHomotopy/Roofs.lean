import Canon.Lemmas.StableHomotopy.EquivariantHomotopy
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.HomotopyPullback
import Canon.Lemmas.StableHomotopy.LocalizationTools

/-!
# Equivariant homotopy classes as roofs

For naive `G`-spectra `R` and `Y`, a roof from `R` to `Y` is a pair of equivariant maps
`R ← A → Y` whose first map is a Borel weak equivalence.  Two roofs are identified when one is
obtained from the other by composing both maps with a Borel weak equivalence `B → A`, or by an
equivariant homotopy of the second map.  This file proves that the classes of roofs are the
morphisms `R ⟶ Y` of the homotopy category `ho Sh_G`: every morphism is the class of a roof, and
two roofs with the same class in `ho Sh_G` are joined by a chain of the two moves.

The proof shows that the classes of roofs form a functor of `Y` that inverts the Borel weak
equivalences: the inverse of the composition with a Borel weak equivalence `v : Y → Y'` is the
homotopy pullback along `v`, whose projection is a Borel weak equivalence.

## Main results

* `GSpectrum.homotopyPullback`: the homotopy pullback of two maps of naive `G`-spectra.
* `GSpectrum.Roof`, `GSpectrum.Roof.Step`, `GSpectrum.Roof.toHom`: roofs, the two moves, and the
  morphism of `ho Sh_G` of a roof.
* `GSpectrum.Roof.exists_toHom_eq`: every morphism of `ho Sh_G` is the morphism of a roof.
* `GSpectrum.Roof.eqvGen_step_of_toHom_eq`: roofs with the same morphism are joined by moves.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

variable {Y Y' : SequentialSpectrum.{u}}

/-- The map of path spectra induced by a map of spectra: the map is applied at each time of a
path. -/
def pathMap (φ : Y ⟶ Y') : Y.pathSpectrum ⟶ Y'.pathSpectrum where
  app n := ⟨fun p => (Hom.app φ n).comp p, ContinuousMap.continuous_postcomp _⟩
  app_base n := ContinuousMap.ext fun _ => φ.app_base n
  app_structMap n t p := ContinuousMap.ext fun r => φ.app_structMap n t (p r)

/-- The induced map of path spectra commutes with the maps of constant paths. -/
theorem pathConst_pathMap (φ : Y ⟶ Y') : Y.pathConst ≫ pathMap φ = φ ≫ Y'.pathConst :=
  hom_ext fun _ _ => ContinuousMap.ext fun _ => rfl

/-- The evaluations of the path spectrum are weak equivalences. -/
theorem weakEquivalences_pathEval (Y : SequentialSpectrum.{u}) (t : I) :
    weakEquivalences (Y.pathEval t) :=
  weakEquivalences.of_precomp Y.pathConst _ Y.weakEquivalences_pathConst
    (by rw [pathConst_pathEval]; exact weakEquivalences.id_mem Y)

/-- The map of path spectra induced by a weak equivalence is a weak equivalence. -/
theorem weakEquivalences_pathMap {φ : Y ⟶ Y'} (hφ : weakEquivalences φ) :
    weakEquivalences (pathMap φ) :=
  weakEquivalences.of_precomp Y.pathConst _ Y.weakEquivalences_pathConst
    (by
      rw [pathConst_pathMap]
      exact weakEquivalences.comp_mem _ _ hφ Y'.weakEquivalences_pathConst)

end SequentialSpectrum

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

section PathMap

variable {Y Y' : GSpectrum.{u} G}

/-- The map of path spectra induced by a map of naive `G`-spectra. -/
def pathMap (φ : Y ⟶ Y') : Y.pathSpectrum ⟶ Y'.pathSpectrum :=
  ⟨SequentialSpectrum.pathMap φ.hom, fun n γ p => ContinuousMap.ext fun r => φ.hom_act n γ (p r)⟩

/-- The evaluations of the path spectrum are Borel weak equivalences. -/
theorem borelWeakEquivalences_pathEval (Y : GSpectrum.{u} G) (t : I) :
    borelWeakEquivalences G (Y.pathEval t) :=
  SequentialSpectrum.weakEquivalences_pathEval _ t

/-- The map of path spectra induced by a Borel weak equivalence is a Borel weak equivalence. -/
theorem borelWeakEquivalences_pathMap {φ : Y ⟶ Y'} (hφ : borelWeakEquivalences G φ) :
    borelWeakEquivalences G (pathMap φ) :=
  SequentialSpectrum.weakEquivalences_pathMap hφ

end PathMap

section HomotopyPullback

variable {X Y Z : GSpectrum.{u} G} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The homotopy pullback of two maps of naive `G`-spectra `f : X → Z` and `g : Y → Z`: the
homotopy pullback of the underlying maps of spectra, with `G` acting on the two points and,
pointwise, on the path. -/
abbrev homotopyPullback : GSpectrum.{u} G where
  toSequentialSpectrum := SequentialSpectrum.homotopyPullback f.hom g.hom
  act n γ q := ⟨((X.act n γ q.1.1.1, Y.act n γ q.1.1.2), Z.pathSpectrum.act n γ q.1.2),
    (congrArg (Z.act n γ) q.2.1).trans (f.hom_act n γ q.1.1.1).symm,
    (congrArg (Z.act n γ) q.2.2).trans (g.hom_act n γ q.1.1.2).symm⟩
  act_one n _ := Subtype.ext (Prod.ext (Prod.ext (X.act_one n _) (Y.act_one n _))
    (Z.pathSpectrum.act_one n _))
  act_mul n a b _ := Subtype.ext (Prod.ext (Prod.ext (X.act_mul n a b _) (Y.act_mul n a b _))
    (Z.pathSpectrum.act_mul n a b _))
  continuous_act n := Continuous.subtype_mk ((((X.continuous_act n).comp (continuous_fst.prodMk
    (continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd))))).prodMk ((Y.continuous_act n).comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_snd)))))).prodMk ((Z.pathSpectrum.continuous_act n).comp
            (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp
              continuous_snd))))) _
  act_base n γ := Subtype.ext (Prod.ext (Prod.ext (X.act_base n γ) (Y.act_base n γ))
    (Z.pathSpectrum.act_base n γ))
  act_structMap n γ t _ := Subtype.ext (Prod.ext (Prod.ext (X.act_structMap n γ t _)
    (Y.act_structMap n γ t _)) (Z.pathSpectrum.act_structMap n γ t _))

/-- The projection of the homotopy pullback of `f : X → Z` and `g : Y → Z` to `X`. -/
def homotopyPullbackFst : homotopyPullback f g ⟶ X :=
  ⟨SequentialSpectrum.homotopyPullbackFst f.hom g.hom, fun _ _ _ => rfl⟩

/-- The projection of the homotopy pullback of `f : X → Z` and `g : Y → Z` to `Y`. -/
def homotopyPullbackSnd : homotopyPullback f g ⟶ Y :=
  ⟨SequentialSpectrum.homotopyPullbackSnd f.hom g.hom, fun _ _ _ => rfl⟩

/-- The paths of the points of the homotopy pullback of `f : X → Z` and `g : Y → Z`. -/
def homotopyPullbackPath : homotopyPullback f g ⟶ Z.pathSpectrum :=
  ⟨SequentialSpectrum.homotopyPullbackPath f.hom g.hom, fun _ _ _ => rfl⟩

/-- The paths of the homotopy pullback start at the images of the first projections. -/
theorem homotopyPullbackPath_pathEval_zero :
    homotopyPullbackPath f g ≫ Z.pathEval 0 = homotopyPullbackFst f g ≫ f :=
  hom_ext (SequentialSpectrum.homotopyPullbackPath_pathEval_zero f.hom g.hom)

/-- The paths of the homotopy pullback end at the images of the second projections. -/
theorem homotopyPullbackPath_pathEval_one :
    homotopyPullbackPath f g ≫ Z.pathEval 1 = homotopyPullbackSnd f g ≫ g :=
  hom_ext (SequentialSpectrum.homotopyPullbackPath_pathEval_one f.hom g.hom)

/-- The base change of a Borel weak equivalence `f : X → Z` along a map `g : Y → Z` of naive
`G`-spectra, the second projection of their homotopy pullback, is a Borel weak equivalence. -/
theorem borelWeakEquivalences_homotopyPullbackSnd (hf : borelWeakEquivalences G f) :
    borelWeakEquivalences G (homotopyPullbackSnd f g) :=
  SequentialSpectrum.weakEquivalences_homotopyPullbackSnd g.hom hf

variable {f g} {A : GSpectrum.{u} G}

/-- The map into the homotopy pullback of `f : X → Z` and `g : Y → Z` given by equivariant maps
`a : A → X` and `b : A → Y` and an equivariant homotopy from `a ≫ f` to `b ≫ g`. -/
def homotopyPullbackLift (a : A ⟶ X) (b : A ⟶ Y) (h : A ⟶ Z.pathSpectrum)
    (h₀ : h ≫ Z.pathEval 0 = a ≫ f) (h₁ : h ≫ Z.pathEval 1 = b ≫ g) :
    A ⟶ homotopyPullback f g :=
  ⟨SequentialSpectrum.homotopyPullbackLift a.hom b.hom h.hom (congrArg Hom.hom h₀)
    (congrArg Hom.hom h₁), fun n γ x => Subtype.ext (Prod.ext (Prod.ext (a.hom_act n γ x)
      (b.hom_act n γ x)) (h.hom_act n γ x))⟩

end HomotopyPullback

/-- A roof from `R` to `Y`: a naive `G`-spectrum `A` with a Borel weak equivalence `A → R` and an
equivariant map `A → Y`. -/
structure Roof (R Y : GSpectrum.{u} G) where
  /-- The source of the two maps. -/
  apex : GSpectrum.{u} G
  /-- The Borel weak equivalence to `R`. -/
  back : apex ⟶ R
  /-- The map to `R` is a Borel weak equivalence. -/
  back_mem : borelWeakEquivalences G back
  /-- The map to `Y`. -/
  fwd : apex ⟶ Y

namespace Roof

variable {R Y Y' : GSpectrum.{u} G}

/-- The two moves between roofs from `R` to `Y`: both maps of a roof are composed with a Borel
weak equivalence into its apex, or the map to `Y` is changed by an equivariant homotopy. -/
inductive Step : Roof R Y → Roof R Y → Prop
  | refine {A B : GSpectrum.{u} G} (w : A ⟶ R) (hw : borelWeakEquivalences G w) (p : A ⟶ Y)
      (t : B ⟶ A) (ht : borelWeakEquivalences G t) :
      Step ⟨A, w, hw, p⟩ ⟨B, t ≫ w, (borelWeakEquivalences G).comp_mem _ _ ht hw, t ≫ p⟩
  | homotopy {A : GSpectrum.{u} G} (w : A ⟶ R) (hw : borelWeakEquivalences G w)
      (H : A ⟶ Y.pathSpectrum) :
      Step ⟨A, w, hw, H ≫ Y.pathEval 0⟩ ⟨A, w, hw, H ≫ Y.pathEval 1⟩

/-- The first move, with the two composites given up to equality. -/
theorem Step.refine' {A B : GSpectrum.{u} G} {w : A ⟶ R} {hw : borelWeakEquivalences G w}
    {p : A ⟶ Y} (t : B ⟶ A) (ht : borelWeakEquivalences G t) {w' : B ⟶ R}
    {hw' : borelWeakEquivalences G w'} {p' : B ⟶ Y} (h₁ : t ≫ w = w') (h₂ : t ≫ p = p') :
    Step ⟨A, w, hw, p⟩ ⟨B, w', hw', p'⟩ := by
  subst h₁ h₂
  exact Step.refine w hw p t ht

/-- The second move, with the two ends of the homotopy given up to equality. -/
theorem Step.homotopy' {A : GSpectrum.{u} G} {w : A ⟶ R} {hw : borelWeakEquivalences G w}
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
def classFunctor : GSpectrum.{u} G ⥤ Type (u + 1) where
  obj Y := Quot (Step (R := R) (Y := Y))
  map φ := TypeCat.ofHom (Quot.map (fun ρ => ρ.comp φ) fun _ _ h => h.comp φ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    rfl

/-- The homotopy pullback of a roof from `R` to `Y'` along a Borel weak equivalence `Y → Y'`, a
roof from `R` to `Y`. -/
def pull (v : Y ⟶ Y') (hv : borelWeakEquivalences G v) (ρ : Roof R Y') : Roof R Y :=
  ⟨homotopyPullback v ρ.fwd, homotopyPullbackSnd v ρ.fwd ≫ ρ.back,
    (borelWeakEquivalences G).comp_mem _ _ (borelWeakEquivalences_homotopyPullbackSnd v ρ.fwd hv)
      ρ.back_mem, homotopyPullbackFst v ρ.fwd⟩

/-- The homotopy pullbacks of two roofs that differ by a move are joined by moves. -/
theorem mk_pull_eq_of_step (v : Y ⟶ Y') (hv : borelWeakEquivalences G v) {ρ ξ : Roof R Y'}
    (h : Step ρ ξ) : Quot.mk Step (pull v hv ρ) = Quot.mk Step (pull v hv ξ) := by
  cases h with
  | refine w hw p t ht =>
    have ht' : borelWeakEquivalences G (homotopyPullbackLift (homotopyPullbackFst v (t ≫ p))
        (homotopyPullbackSnd v (t ≫ p) ≫ t) (homotopyPullbackPath v (t ≫ p))
        (homotopyPullbackPath_pathEval_zero _ _) (homotopyPullbackPath_pathEval_one _ _)) :=
      (borelWeakEquivalences G).of_postcomp _ (homotopyPullbackSnd v p)
        (borelWeakEquivalences_homotopyPullbackSnd v p hv)
        (show borelWeakEquivalences G (homotopyPullbackSnd v (t ≫ p) ≫ t) from
          (borelWeakEquivalences G).comp_mem _ _
            (borelWeakEquivalences_homotopyPullbackSnd v (t ≫ p) hv) ht)
    exact Quot.sound (Step.refine' _ ht' rfl rfl)
  | homotopy w hw H =>
    have hs := borelWeakEquivalences_homotopyPullbackSnd (pathMap v) H
      (borelWeakEquivalences_pathMap hv)
    have he (i : I) : borelWeakEquivalences G (homotopyPullbackLift
        (f := v) (g := H ≫ Y'.pathEval i)
        (homotopyPullbackFst (pathMap v) H ≫ Y.pathEval i) (homotopyPullbackSnd (pathMap v) H)
        (homotopyPullbackPath (pathMap v) H ≫ pathMap (Y'.pathEval i))
        (congrArg (· ≫ Y'.pathEval i) (homotopyPullbackPath_pathEval_zero (pathMap v) H))
        (congrArg (· ≫ Y'.pathEval i) (homotopyPullbackPath_pathEval_one (pathMap v) H))) :=
      (borelWeakEquivalences G).of_postcomp _ (homotopyPullbackSnd v (H ≫ Y'.pathEval i))
        (borelWeakEquivalences_homotopyPullbackSnd v _ hv) hs
    have h₀ : Quot.mk Step (pull v hv ⟨_, w, hw, H ≫ Y'.pathEval 0⟩) =
        Quot.mk Step ⟨_, homotopyPullbackSnd (pathMap v) H ≫ w,
          (borelWeakEquivalences G).comp_mem _ _ hs hw,
          homotopyPullbackFst (pathMap v) H ≫ Y.pathEval 0⟩ :=
      Quot.sound (Step.refine' _ (he 0) rfl rfl)
    have h₁ : Quot.mk Step (pull v hv ⟨_, w, hw, H ≫ Y'.pathEval 1⟩) =
        Quot.mk Step ⟨_, homotopyPullbackSnd (pathMap v) H ≫ w,
          (borelWeakEquivalences G).comp_mem _ _ hs hw,
          homotopyPullbackFst (pathMap v) H ≫ Y.pathEval 1⟩ :=
      Quot.sound (Step.refine' _ (he 1) rfl rfl)
    exact h₀.trans ((Quot.sound (Step.homotopy _ _ (homotopyPullbackFst (pathMap v) H))).trans
      h₁.symm)

/-- The homotopy pullback along a Borel weak equivalence, on classes of roofs. -/
def pullClass (v : Y ⟶ Y') (hv : borelWeakEquivalences G v) :
    Quot (Step (R := R) (Y := Y')) → Quot (Step (R := R) (Y := Y)) :=
  Quot.lift (fun ρ => Quot.mk Step (pull v hv ρ)) fun _ _ h => mk_pull_eq_of_step v hv h

/-- The homotopy pullback of a roof along a Borel weak equivalence `v`, followed by `v`, is
joined to the roof by moves: by the homotopy of the homotopy pullback and its projection. -/
theorem mk_comp_pull (v : Y ⟶ Y') (hv : borelWeakEquivalences G v) (ρ : Roof R Y') :
    Quot.mk Step ((pull v hv ρ).comp v) = Quot.mk Step ρ :=
  (Quot.sound (Step.homotopy' (w := homotopyPullbackSnd v ρ.fwd ≫ ρ.back)
    (homotopyPullbackPath v ρ.fwd) (homotopyPullbackPath_pathEval_zero v ρ.fwd)
      (homotopyPullbackPath_pathEval_one v ρ.fwd))).trans
    (Quot.sound (Step.refine' (homotopyPullbackSnd v ρ.fwd)
      (borelWeakEquivalences_homotopyPullbackSnd v ρ.fwd hv) rfl rfl)).symm

/-- A roof followed by a Borel weak equivalence `v` and pulled back along `v` is joined to the
roof by a move: the apex maps to the homotopy pullback by a Borel weak equivalence. -/
theorem mk_pull_comp (v : Y ⟶ Y') (hv : borelWeakEquivalences G v) (ρ : Roof R Y) :
    Quot.mk Step (pull v hv (ρ.comp v)) = Quot.mk Step ρ := by
  have hj : borelWeakEquivalences G (homotopyPullbackLift (f := v) (g := ρ.fwd ≫ v) ρ.fwd
      (𝟙 ρ.apex) ((ρ.fwd ≫ v) ≫ Y'.pathConst) rfl rfl) :=
    (borelWeakEquivalences G).of_postcomp _ (homotopyPullbackSnd v (ρ.fwd ≫ v))
      (borelWeakEquivalences_homotopyPullbackSnd v _ hv) ((borelWeakEquivalences G).id_mem _)
  exact Quot.sound (Step.refine' _ hj rfl rfl)

variable (R) in
/-- The classes of roofs from `R` form a functor that inverts the Borel weak equivalences. -/
theorem classFunctor_isInvertedBy : (borelWeakEquivalences G).IsInvertedBy (classFunctor R) :=
  fun _ _ v hv => (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
    ⟨pullClass v hv, fun x => by
      induction x using Quot.ind with
      | _ ρ => exact mk_pull_comp v hv ρ, fun x => by
      induction x using Quot.ind with
      | _ ρ => exact mk_comp_pull v hv ρ⟩)

variable (R) in
/-- The classes of roofs from `R`, as a functor on the homotopy category `ho Sh_G`. -/
noncomputable def hoClassFunctor : BorelHomotopyCategory.{u} G ⥤ Type (u + 1) :=
  Localization.Construction.lift (classFunctor R) (classFunctor_isInvertedBy R)

/-- The morphism of the homotopy category `ho Sh_G` of a roof `R ← A → Y`: the inverse of the
image of the Borel weak equivalence followed by the image of the map to `Y`. -/
noncomputable def toHom (ρ : Roof R Y) : BorelHomotopyClasses R Y :=
  Localization.Construction.wInv ρ.back ρ.back_mem ≫ (toBorelHomotopyCategory G).map ρ.fwd

/-- The image of the map `A → R` of a roof followed by the morphism of the roof is the image of
the map `A → Y`. -/
theorem map_back_comp_toHom (ρ : Roof R Y) :
    (toBorelHomotopyCategory G).map ρ.back ≫ ρ.toHom = (toBorelHomotopyCategory G).map ρ.fwd := by
  have h := (Localization.Construction.wIso ρ.back ρ.back_mem).hom_inv_id
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- The morphism of a roof `R ← A → Y` is the only morphism `φ` of `ho Sh_G` such that the image
of `A → Y` is the image of `A → R` followed by `φ`. -/
theorem toHom_eq_iff (ρ : Roof R Y) (φ : BorelHomotopyClasses R Y) :
    ρ.toHom = φ ↔
      (toBorelHomotopyCategory G).map ρ.fwd = (toBorelHomotopyCategory G).map ρ.back ≫ φ := by
  have : IsIso ((toBorelHomotopyCategory G).map ρ.back) :=
    (borelWeakEquivalences G).Q_inverts _ ρ.back_mem
  rw [← map_back_comp_toHom, cancel_epi]

/-- Roofs that differ by a move have the same morphism in the homotopy category `ho Sh_G`. -/
theorem toHom_eq_of_step {ρ ξ : Roof R Y} (h : Step ρ ξ) : ρ.toHom = ξ.toHom := by
  cases h with
  | refine w hw p t ht =>
    refine ((toHom_eq_iff _ _).2 ?_).symm
    show (toBorelHomotopyCategory G).map (t ≫ p) = (toBorelHomotopyCategory G).map (t ≫ w) ≫ _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    exact congrArg _ (map_back_comp_toHom ⟨_, w, hw, p⟩).symm
  | homotopy w hw H =>
    refine congrArg (Localization.Construction.wInv w hw ≫ ·) ?_
    show (toBorelHomotopyCategory G).map (H ≫ Y.pathEval 0) =
      (toBorelHomotopyCategory G).map (H ≫ Y.pathEval 1)
    rw [Functor.map_comp, Functor.map_comp,
      Y.map_pathEval_eq _ (borelWeakEquivalences G).Q_inverts 0 1]

/-- The morphism of `ho Sh_G` of a class of roofs. -/
noncomputable def classToHom : Quot (Step (R := R) (Y := Y)) → BorelHomotopyClasses R Y :=
  Quot.lift toHom fun _ _ h => toHom_eq_of_step h

/-- The morphism of a roof takes the class of the identity roof of `R` to the class of the
roof. -/
theorem hoClassFunctor_map_toHom (ρ : Roof R Y) :
    (hoClassFunctor R).map ρ.toHom
        (Quot.mk Step ⟨R, 𝟙 R, (borelWeakEquivalences G).id_mem R, 𝟙 R⟩) = Quot.mk Step ρ := by
  have h := Functor.map_inv_comp_apply_map_hom (hoClassFunctor R)
    (Localization.Construction.wIso ρ.back ρ.back_mem)
    ((toBorelHomotopyCategory G).map ρ.fwd)
    (Quot.mk Step ⟨ρ.apex, ρ.back, ρ.back_mem, 𝟙 ρ.apex⟩)
  have h1 : (Quot.mk Step ⟨R, 𝟙 R, (borelWeakEquivalences G).id_mem R, 𝟙 R⟩ :
      Quot (Step (R := R) (Y := R))) =
        Quot.mk Step ⟨ρ.apex, ρ.back, ρ.back_mem, 𝟙 ρ.apex ≫ ρ.back⟩ :=
    Quot.sound (Step.refine' ρ.back ρ.back_mem rfl rfl)
  exact (congrArg (fun x => (hoClassFunctor R).map ρ.toHom x) h1).trans h

/-- The classes of roofs from `R` to `Y` are the morphisms `R ⟶ Y` of the homotopy category
`ho Sh_G`. -/
theorem classToHom_bijective (R Y : GSpectrum.{u} G) :
    Function.Bijective (classToHom : Quot (Step (R := R) (Y := Y)) → BorelHomotopyClasses R Y) := by
  refine Localization.Construction.bijective_of_corepresents (borelWeakEquivalences G)
    (hoClassFunctor R) R (Quot.mk Step ⟨R, 𝟙 R, (borelWeakEquivalences G).id_mem R, 𝟙 R⟩)
    (fun X => classToHom) (fun X X' f x => ?_) ?_ (fun X x => ?_) Y
  · induction x using Quot.ind with
    | _ ρ =>
      show ρ.toHom ≫ (toBorelHomotopyCategory G).map f = (ρ.comp f).toHom
      exact (Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm)
  · exact (Localization.Construction.wIso (𝟙 R) _).inv_hom_id
  · induction x using Quot.ind with
    | _ ρ => exact hoClassFunctor_map_toHom ρ

/-- Every morphism of the homotopy category `ho Sh_G` is the morphism of a roof. -/
theorem exists_toHom_eq (φ : BorelHomotopyClasses R Y) : ∃ ρ : Roof R Y, ρ.toHom = φ := by
  obtain ⟨x, hx⟩ := (classToHom_bijective R Y).2 φ
  induction x using Quot.ind with
  | _ ρ => exact ⟨ρ, hx⟩

/-- Two roofs with the same morphism in the homotopy category `ho Sh_G` are joined by a chain
of moves. -/
theorem eqvGen_step_of_toHom_eq {ρ ξ : Roof R Y} (h : ρ.toHom = ξ.toHom) :
    Relation.EqvGen Step ρ ξ :=
  Quot.eq.1 ((classToHom_bijective R Y).1 h)

/-- A property of roofs from `R` to `Y` that is not changed by the two moves depends only on the
morphism of the roof in the homotopy category `ho Sh_G`. -/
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

end GSpectrum
