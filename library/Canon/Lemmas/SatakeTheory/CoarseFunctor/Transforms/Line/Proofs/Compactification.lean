import Canon.Lemmas.CategoryTheory.Adjunction.RestrictedRightAdjoint
import Canon.Lemmas.FurtherProofs.BundleProducts.AffineSpaces
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.Duality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Acyclic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.OpenParts

/-!
# Cohomology along affine spaces by smooth proper schemes

Pullback of crystals along projections from products with the projective line is left adjoint to
direct images up to a shift by `-2`.  The `n`-th power of the line is smooth and proper and has the
affine space of dimension `n` as an open part.  So direct images along the power of crystals
supported on this part are their cohomology along the affine space, up to the shift by `2 * n`.

## Main definitions and results

* `SatakeTheory.Transforms.HasShiftedDuality`: the duality, kept under composition.
* `SatakeTheory.Transforms.exists_compactification`: the cohomology along affine spaces.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec IsProper Smooth SmoothOfRelativeDimension IsSeparated QuasiCompact
  IsOpenImmersion IsAffineHom projectiveLine smoothOfRelativeDimension_comp
  smoothOfRelativeDimension_isStableUnderBaseChange)

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k] [CharZero k] {E X Y : ClassicalPrestack k}

/-- **Duality**: pullback has a left adjoint, and this is right adjoint to a shift of pullback. -/
def HasShiftedDuality (f : E.toBasedCategory ⥤ᵇ X.toBasedCategory) (m : ℤ) : Prop :=
  ∃ L : Crystals E ⥤ Crystals X, Nonempty (L ⊣ pull f) ∧ Nonempty (pull f ⋙ shiftFunctor _ m ⊣ L)

namespace HasShiftedDuality

variable {f : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {m : ℤ}

/-- Duality for any left adjoint. -/
theorem nonempty_adjunction (h : HasShiftedDuality f m) {L : Crystals E ⥤ Crystals X}
    (adj : L ⊣ pull f) : Nonempty (pull f ⋙ shiftFunctor _ m ⊣ L) :=
  let ⟨_, ⟨a⟩, ⟨b⟩⟩ := h
  ⟨b.ofNatIsoRight (a.leftAdjointUniq adj)⟩

/-- Duality for composites. -/
theorem comp (hf : HasShiftedDuality f m) {g : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {n : ℤ}
    (hg : HasShiftedDuality g n) : HasShiftedDuality (f.comp g) (m + n) := by
  obtain ⟨L, ⟨a⟩, ⟨b⟩⟩ := hf
  obtain ⟨L', ⟨a'⟩, ⟨b'⟩⟩ := hg
  rw [HasShiftedDuality, pull_comp]
  exact ⟨_, ⟨a.comp a'⟩, ⟨(b'.comp b).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pull g) ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((pull f).commShiftIso n) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (shiftFunctorAdd' _ n m _ (add_comm n m)).symm) ≪≫
          (Functor.associator _ _ _).symm)⟩⟩

/-- Duality for isomorphisms of schemes. -/
theorem schemeMap_of_isIso {S T : Over (Spec (.of k))} (φ : S ⟶ T) [IsIso φ] :
    HasShiftedDuality (schemeMap φ) 0 := by
  have := quasicategory_dgAlgebra k
  have : IsIso (deRhamMap (schemeMap φ)) := inferInstanceAs
    (IsIso ((AlgebraicGeometry.Scheme.schemePoints (.of k) ⋙ functorDeRham k).map φ))
  have : (pull (schemeMap φ)).IsEquivalence :=
    CoarseFunctor.isEquivalence_pullbackColourMap_of_isIso
      (isCoCartesianFamily_moduleFamilyProj k) _
  let e := (pull (schemeMap φ)).asEquivalence
  exact ⟨_, ⟨e.symm.toAdjunction⟩, ⟨e.toAdjunction.ofNatIsoLeft
    (Functor.isoWhiskerLeft e.functor (shiftFunctorZero _ ℤ).symm)⟩⟩

/-- **Duality for the projective line.** -/
theorem schemeMap_snd (S : Over (Spec (.of k))) :
    HasShiftedDuality (schemeMap (snd (projectiveLine k) S)) (-2) := by
  let s := schemeMap (snd (projectiveLine k) S)
  let p := (schemePoints S).toFinal
  have h : IsProduct s (schemeMap (fst (projectiveLine k) S)) :=
    isProduct_schemeMap (IsPullback.of_hasPullback _ _).flip
  have hP : HasDirectImages (schemePoints (projectiveLine k)).toFinal := hasDirectImages_toFinal
  have := (hP.of_isCartesian (s := p) (IsPullback.flip h)).isRightAdjoint_pull
  let adj := Adjunction.ofIsRightAdjoint (pull s)
  obtain ⟨a⟩ := h.nonempty_dualAdjunction adj
  obtain ⟨i⟩ := nonempty_tensorRight_pull_iso (s.comp p) (-2)
  rw [pull_comp] at i
  exact ⟨_, ⟨adj⟩, ⟨a.ofNatIsoLeft (Functor.isoWhiskerLeft (pull s) i)⟩⟩

end HasShiftedDuality

variable (k) in
/-- **Smooth proper schemes with duality** around affine spaces. -/
theorem exists_isOpenImmersion_affineSpace (n : ℕ) : ∃ (T : Over (Spec (.of k)))
    (_ : IsProper T.hom) (_ : SmoothOfRelativeDimension n T.hom) (j : affineSpace k n ⟶ T),
      IsOpenImmersion j.left ∧ ∀ S, HasShiftedDuality (schemeMap (snd T S)) (-(2 * n)) := by
  induction n with
  | zero =>
    have : IsIso (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 0) k))) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨MvPolynomial.C_injective _ _, MvPolynomial.C_surjective _⟩
    have : IsIso (affineSpace k 0).hom := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom _)))
    refine ⟨affineSpace k 0, inferInstance, inferInstance, 𝟙 _,
      inferInstanceAs (IsOpenImmersion (𝟙 _)), fun S => ?_⟩
    have : IsIso ((Over.forget _).map (snd (affineSpace k 0) S)) :=
      pullback_snd_iso_of_left_iso (affineSpace k 0).hom S.hom
    have := isIso_of_reflects_iso (snd (affineSpace k 0) S) (Over.forget _)
    exact .schemeMap_of_isIso _
  | succ n ih =>
    obtain ⟨T, _, _, j, hj, hT⟩ := ih
    let P := projectiveLine k
    have hP := projectiveLine.isSmoothProjectiveCurve_hom k
    let j' : affineLine k ⟶ P :=
      Over.homMk (projectiveLine.chart k 0) (projectiveLine.chart_hom k 0)
    have : SmoothOfRelativeDimension 1 (pullback.fst T.hom P.hom) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
        (IsPullback.of_hasPullback T.hom P.hom).flip inferInstance
    have hj' : IsOpenImmersion j'.left :=
      inferInstanceAs (IsOpenImmersion (projectiveLine.chart k 0))
    obtain ⟨e⟩ : Nonempty (affineSpace k n ⊗ affineLine k ≅ affineSpace k (n + 1)) :=
      AlgebraicGeometry.nonempty_iso_affineSpace_of_isLimit (tensorProductIsBinaryProduct _ _)
        (Iso.refl _) (Iso.refl _)
    refine ⟨T ⊗ P, inferInstanceAs (IsProper (pullback.fst _ _ ≫ T.hom)),
      add_comm 1 n ▸ smoothOfRelativeDimension_comp 1 n (pullback.fst _ _) T.hom,
      e.inv ≫ (j ⊗ₘ j'), ?_, fun S => ?_⟩
    · have : IsOpenImmersion (j ⊗ₘ j').left := by
        rw [Over.tensorHom_left]
        infer_instance
      exact inferInstanceAs (IsOpenImmersion (e.inv.left ≫ (j ⊗ₘ j').left))
    have h := (HasShiftedDuality.schemeMap_of_isIso (α_ T P S).hom).comp
      ((hT (P ⊗ S)).comp (.schemeMap_snd S))
    rw [schemeMap_comp, schemeMap_comp, associator_hom_snd_snd] at h
    convert h using 1
    push_cast
    ring

/-- **Cohomology along affine spaces**: the affine space is an open part of a smooth proper scheme
`T` such that direct images along `T` of crystals supported on it are their cohomology along the
affine space. -/
theorem exists_compactification (n : ℕ) : ∃ (T : Over (Spec (.of k))) (_ : IsProper T.hom)
    (_ : Smooth T.hom) (j : affineSpace k n ⟶ T), IsOpenImmersion j.left ∧
      ∀ (S : Over (Spec (.of k))) [Smooth S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
        {L : Crystals (schemePoints (T ⊗ S)) ⥤ Crystals (schemePoints S)}
        {R : Crystals (schemePoints (affineSpace k n ⊗ S)) ⥤ Crystals (schemePoints S)},
        (L ⊣ Crystals.pull (schemeMap (snd T S))) →
          (Crystals.pull (schemeMap (snd (affineSpace k n) S)) ⊣ R) →
            Nonempty ((IsSupportedOn (j ▷ S)).ι ⋙ L ≅ (IsSupportedOn (j ▷ S)).ι ⋙
              Crystals.pull (schemeMap (j ▷ S)) ⋙ R ⋙ shiftFunctor _ (2 * n : ℤ)) := by
  obtain ⟨T, hT, _, j, hj, h⟩ := exists_isOpenImmersion_affineSpace k n
  have hT' : Smooth T.hom := AlgebraicGeometry.SmoothOfRelativeDimension.smooth n _
  refine ⟨T, hT, hT', j, hj, fun S _ _ _ L R adj adj' => ?_⟩
  obtain ⟨b⟩ := (h S).nonempty_adjunction adj
  have : IsSeparated (T ⊗ S).hom := inferInstanceAs (IsSeparated (pullback.fst _ _ ≫ T.hom))
  have : Smooth (T ⊗ S).hom := inferInstanceAs (Smooth (pullback.fst _ _ ≫ T.hom))
  have : QuasiCompact (T ⊗ S).hom := inferInstanceAs (QuasiCompact (pullback.fst _ _ ≫ T.hom))
  have : IsOpenImmersion (j ▷ S).left := by
    rw [Over.whiskerRight_left]
    infer_instance
  have : IsAffineHom (j ▷ S).left := by
    have : IsAffineHom ((j ▷ S).left ≫ (snd T S).left) := by
      rw [← Over.comp_left, whiskerRight_snd]
      exact MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback (affineSpace k n).hom S.hom)
        (inferInstanceAs (IsAffineHom (Spec.map _)))
    have : IsSeparated (snd T S).left := inferInstanceAs (IsSeparated (pullback.snd T.hom S.hom))
    exact .of_comp _ (snd T S).left
  obtain ⟨R', c, _, _⟩ := exists_rightAdjoint_pull (isCartesian_schemeMap_id (j ▷ S))
  exact b.nonempty_iso_of_bijective
    ((shiftEquiv' _ (-(2 * n : ℤ)) (2 * n) (by simp)).toAdjunction.comp adj')
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((pull (schemeMap (j ▷ S))).commShiftIso _) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullComp (j ▷ S) (snd T S) ≪≫
          eqToIso (by rw [whiskerRight_snd])) _ ≪≫ ((pull _).commShiftIso _).symm)
    fun N M => bijective_map_of_isSupportedOn c N.2 M

end SatakeTheory.Transforms

end
