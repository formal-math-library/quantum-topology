import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Operations
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Base change along smooth maps

Direct images along a smooth map commute with extraordinary inverse images: along a closed
immersion because the left adjoints do, along a projection because every slice inverts the mate,
and along any map by its graph. Hence open immersions have fully faithful direct images.

## Main results

* `SatakeTheory.TraceOperations.nonempty_baseChange`
* `SatakeTheory.TraceOperations.isIso_openAdj_counit`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {X Y W V Z : SmoothVariety k}

/-- The shifted inverse image `f^![-2n]`. -/
abbrev smoothPull (f : X ⟶ Y) (n : ℕ) : H Y ⥤ H X :=
  O.pull f ⋙ shiftFunctor (H X) (-(2 * n : ℤ))

/-- Shifted inverse images compose. -/
theorem nonempty_smoothPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) (n m : ℕ) :
    Nonempty (O.smoothPull g m ⋙ O.smoothPull f n ≅ O.smoothPull h (n + m)) :=
  ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((O.pull f).commShiftIso (-(2 * m : ℤ))) _ ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (O.nonempty_pullComp_eq f g e).some _ ≪≫
    Functor.isoWhiskerLeft _
      (shiftFunctorAdd' (H X) (-(2 * m : ℤ)) (-(2 * n : ℤ)) (-(2 * (n + m : ℕ) : ℤ))
        (by push_cast; ring)).symm⟩

/-- Direct images along smooth maps compose. -/
theorem nonempty_pushComp_smooth (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) (n m : ℕ)
    [hf : SmoothOfRelativeDimension n (toSchemeHom f)]
    [hg : SmoothOfRelativeDimension m (toSchemeHom g)] :
    Nonempty (O.push f ⋙ O.push g ≅ O.push h) := by
  have hh : SmoothOfRelativeDimension (n + m) (toSchemeHom h) := e ▸
    inferInstanceAs (SmoothOfRelativeDimension (n + m) (toSchemeHom f ≫ toSchemeHom g))
  exact ⟨(((O.smoothAdj g m hg).comp (O.smoothAdj f n hf)).ofNatIsoLeft
    (O.nonempty_smoothPull_comp f g e n m).some).rightAdjointUniq (O.smoothAdj h (n + m) hh)⟩

/-- Base change of the direct image along a closed immersion. -/
theorem nonempty_baseChange_closed (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    [hf : IsClosedImmersion (toSchemeHom f)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (O.push f ⋙ O.pull g ≅ O.pull g' ⋙ O.push f') :=
  nonempty_baseChange_of_closedImmersion_left O.pull O.push O.pullComp O.closedAdj
    O.isIso_closedAdj_unit O.isZero_pull_push O.essImage_push g' f' f g h

/-- Base change along a closed immersion of the direct image along a smooth map. -/
theorem nonempty_baseChange_smooth_closed (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    (n : ℕ) [hf : SmoothOfRelativeDimension n (toSchemeHom f)]
    [hg : IsClosedImmersion (toSchemeHom g)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (O.push f ⋙ O.pull g ≅ O.pull g' ⋙ O.push f') := by
  have hg' : IsClosedImmersion (toSchemeHom g') := MorphismProperty.of_isPullback h.flip hg
  have hf' : SmoothOfRelativeDimension n (toSchemeHom f') :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange n
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) h hf
  let e : O.push g ⋙ O.smoothPull f n ≅ O.smoothPull f' n ⋙ O.push g' :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (O.nonempty_baseChange_closed f' g' g f h.flip).some _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((O.push g').commShiftIso (-(2 * n : ℤ))).symm ≪≫
      (Functor.associator _ _ _).symm
  exact ⟨(((O.closedAdj g hg).comp (O.smoothAdj f n hf)).ofNatIsoLeft e).rightAdjointUniq
    ((O.smoothAdj f' n hf').comp (O.closedAdj g' hg'))⟩

/-- Base change of the direct image along a smooth map, along a projection. -/
theorem nonempty_baseChange_projection (W : SmoothVariety k) (f : X ⟶ Y) (n : ℕ)
    [hf : SmoothOfRelativeDimension n (toSchemeHom f)] (g' : V ⟶ X)
    (f' : V ⟶ pullbackVariety (toPoint W) (toPoint Y))
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f)
      (toSchemeHom (pullbackSnd (toPoint W) (toPoint Y)))) :
    Nonempty (O.push f ⋙ O.pull (pullbackSnd (toPoint W) (toPoint Y)) ≅
      O.pull g' ⋙ O.push f') := by
  let P := pullbackVariety (toPoint W) (toPoint Y)
  let r := pullbackSnd (toPoint W) (toPoint Y)
  have hf' : SmoothOfRelativeDimension n (toSchemeHom f') :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange n
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) h hf
  have hw : g' ≫ f = f' ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  let e : O.pull r ⋙ O.smoothPull f' n ≅ O.smoothPull f n ⋙ O.pull g' :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((O.nonempty_pullComp_eq f' r hw.symm).some ≪≫
        (O.pullComp g' f).some.symm) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((O.pull g').commShiftIso (-(2 * n : ℤ))).symm ≪≫
      (Functor.associator _ _ _).symm
  let φ := (mateEquiv (O.smoothAdj f n hf) (O.smoothAdj f' n hf')
    (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have : IsIso φ := by
    suffices ∀ M, IsIso (φ.app M) from NatIso.isIso_of_isIso_app φ
    refine fun M => O.isIso_of_point _ fun x => ?_
    -- the slice through the point `x`
    obtain ⟨s, hs₁, hs₂⟩ := exists_lift (toPoint W) (toPoint Y)
      (toPoint Y ≫ x ≫ pullbackFst _ _) (𝟙 Y) ((eq_toPoint _).trans (eq_toPoint _).symm)
    have hs := isClosedImmersion_of_comp_eq_id hs₂
    have hl : 𝟙 X.obj.left ≫ toSchemeHom f = (toSchemeHom f ≫ toSchemeHom s) ≫ toSchemeHom r := by
      rw [Category.id_comp, Category.assoc,
        show toSchemeHom s ≫ toSchemeHom r = 𝟙 _ from congrArg toSchemeHom hs₂, Category.comp_id]
    let l : X.obj.left ⟶ V.obj.left := h.lift (𝟙 _) (toSchemeHom f ≫ toSchemeHom s) hl
    have hlg : l ≫ toSchemeHom g' = 𝟙 _ := h.lift_fst _ _ _
    let s' : X ⟶ V := ObjectProperty.homMk (Over.homMk l (by
      refine (congrArg (l ≫ ·) (Over.w g'.hom).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.obj.hom) hlg).trans (Category.id_comp _))))
    have hs'₁ : s' ≫ g' = 𝟙 X := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hlg)
    have hs'₂ : s' ≫ f' = f ≫ s :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_snd _ _ hl))
    have hs' := isClosedImmersion_of_comp_eq_id hs'₁
    have hsq : IsPullback (toSchemeHom f) (toSchemeHom s') (toSchemeHom s) (toSchemeHom f') := by
      refine IsPullback.of_bot ?_ (congrArg toSchemeHom hs'₂).symm h.flip
      rw [show toSchemeHom s' ≫ toSchemeHom g' = 𝟙 _ from congrArg toSchemeHom hs'₁,
        show toSchemeHom s ≫ toSchemeHom (pullbackSnd (toPoint W) (toPoint Y)) = 𝟙 _ from
          congrArg toSchemeHom hs₂]
      exact IsPullback.of_vert_isIso ⟨by simp⟩
    have hx : (x ≫ r) ≫ s = x := pullbackVariety_hom_ext
      (by rw [Category.assoc, hs₁, ← Category.assoc, eq_toPoint ((x ≫ r) ≫ toPoint Y),
        ← eq_toPoint (𝟙 point), Category.id_comp])
      (by rw [Category.assoc, hs₂, Category.comp_id])
    obtain ⟨ec⟩ := O.nonempty_baseChange_closed f s' s f' hsq
    have := O.isIso_closedAdj_unit s hs
    have := O.isIso_closedAdj_unit s' hs'
    have : IsIso ((O.pull s).map (φ.app M)) :=
      Adjunction.isIso_map_mate_app (O.smoothAdj f n hf) (O.smoothAdj f' n hf') e
        ((O.nonempty_pullComp_eq s r hs₂).some ≪≫ (O.pull_id Y).some)
        ((O.nonempty_pullComp_eq s' g' hs'₁).some ≪≫ (O.pull_id X).some)
        (O.closedAdj s hs) (O.closedAdj s' hs')
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ((O.nonempty_pullComp_eq f s hs'₂.symm).some ≪≫
            (O.pullComp s' f').some.symm) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ ((O.pull s').commShiftIso (-(2 * n : ℤ))).symm ≪≫
          (Functor.associator _ _ _).symm)
        (fun A => ⟨_, ⟨((O.push s').commShiftIso (-(2 * n : ℤ))).app ((O.pull f).obj A) ≪≫
          (shiftFunctor (H V) (-(2 * n : ℤ))).mapIso (ec.app A).symm⟩⟩) M
    exact (NatIso.isIso_map_iff (O.nonempty_pullComp_eq (x ≫ r) s hx).some (φ.app M)).1
      (inferInstanceAs (IsIso ((O.pull (x ≫ r)).map ((O.pull s).map (φ.app M)))))
  exact ⟨asIso φ⟩

/-- **Base change of the direct image along a smooth map.** -/
theorem nonempty_baseChange (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y) (n : ℕ)
    [hf : SmoothOfRelativeDimension n (toSchemeHom f)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (O.push f ⋙ O.pull g ≅ O.pull g' ⋙ O.push f') := by
  let r := pullbackSnd (toPoint W) (toPoint Y)
  have : Smooth (toSchemeHom f) := SmoothOfRelativeDimension.smooth n _
  let f₁ := pullbackSnd f r
  let g₁ := pullbackFst f r
  have hf₁ : SmoothOfRelativeDimension n (toSchemeHom f₁) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange n
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      (isPullback_pullbackVariety f r) hf
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint W) (toPoint Y) (𝟙 W) g
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hγ := isClosedImmersion_of_comp_eq_id hγ₁
  have hw : g' ≫ f = (f' ≫ γ) ≫ r := by
    rw [Category.assoc, hγ₂]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift f r g' (f' ≫ γ) hw
  have hsq : IsPullback (toSchemeHom l) (toSchemeHom f') (toSchemeHom f₁) (toSchemeHom γ) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hl₂) (isPullback_pullbackVariety f r)
    rw [show toSchemeHom l ≫ toSchemeHom (pullbackFst f r) = toSchemeHom g' from
        congrArg toSchemeHom hl₁,
      show toSchemeHom γ ≫ toSchemeHom r = toSchemeHom g from congrArg toSchemeHom hγ₂]
    exact h
  obtain ⟨e₁⟩ := O.nonempty_baseChange_projection W f n g₁ f₁ (isPullback_pullbackVariety f r)
  obtain ⟨e₂⟩ := O.nonempty_baseChange_smooth_closed l f' f₁ γ n hsq
  exact ⟨Functor.isoWhiskerLeft (O.push f) (O.nonempty_pullComp_eq γ r hγ₂).some.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₂ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (O.nonempty_pullComp_eq l g₁ hl₁).some _⟩

section Open

variable (j : X ⟶ Y) [IsOpenImmersion (toSchemeHom j)]

/-- Along an open immersion `j^! ⊣ j_*`. -/
def openAdj : O.pull j ⊣ O.push j :=
  (O.smoothAdj j 0 inferInstance).ofNatIsoLeft (Functor.isoWhiskerLeft (O.pull j)
    (shiftFunctorZero' (H X) (-(2 * (0 : ℕ) : ℤ)) (by simp)) ≪≫ Functor.rightUnitor _)

/-- The direct image along an open immersion is fully faithful. -/
theorem isIso_openAdj_counit : IsIso (O.openAdj j).counit := by
  have h : IsPullback (toSchemeHom (𝟙 X)) (toSchemeHom (𝟙 X)) (toSchemeHom j) (toSchemeHom j) :=
    IsKernelPair.id_of_mono (toSchemeHom j)
  exact (O.openAdj j).isIso_counit_of_iso ((O.nonempty_baseChange (𝟙 X) (𝟙 X) j j 0 h).some ≪≫
    Functor.isoWhiskerRight (O.pull_id X).some _ ≪≫ Functor.leftUnitor _ ≪≫ (O.push_id X).some)

instance : IsIso (O.openAdj j).counit := O.isIso_openAdj_counit j

/-- The direct image along an open immersion is fully faithful. -/
def pushFullyFaithfulOpen : (O.push j).FullyFaithful :=
  (O.openAdj j).fullyFaithfulROfIsIsoCounit

end Open

end SatakeTheory.TraceOperations
