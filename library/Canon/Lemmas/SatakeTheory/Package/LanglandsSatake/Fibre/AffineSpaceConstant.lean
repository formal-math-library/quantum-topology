import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# Inverse image from the point to an affine space

Inverse image along the projection `A¹ × Y ⟶ Y` is fully faithful on holonomic complexes: this is
homotopy invariance. By induction the inverse image from the point to every affine space is fully
faithful.

## Main definitions

* `LanglandsSatake.affineSpaceVariety`: the affine space as a smooth variety.

## Main results

* `LanglandsSatake.nonempty_fullyFaithful_holPull_affineLineProduct`
* `LanglandsSatake.nonempty_fullyFaithful_holPull_toPoint_affineSpace`
-/

universe w u v

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison MvPolynomial

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y Z : SmoothVariety k}

/-- If `q^!` is a shift of `q^*` and the unit of `q^* ⊣ q_*` is invertible, `q^!` is fully
faithful. -/
theorem nonempty_fullyFaithful_pull_of_isIso_unit (q : X ⟶ Y) {n : ℤ}
    (e : shiftFunctor (H Y) n ⋙ O.star q ≅ O.pull q) [IsIso (O.starAdj q).unit] :
    Nonempty (O.pull q).FullyFaithful :=
  ⟨((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (H Y) n)).comp
    (O.starAdj q).fullyFaithfulLOfIsIsoUnit).ofIso e⟩

/-- Full faithfulness of inverse images passes to composites. -/
theorem nonempty_fullyFaithful_pull_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Nonempty (O.pull f).FullyFaithful) (hg : Nonempty (O.pull g).FullyFaithful) :
    Nonempty (O.pull (f ≫ g)).FullyFaithful :=
  ⟨(hg.some.comp hf.some).ofIso (O.pullComp f g).some⟩

/-- Inverse image along an isomorphism is fully faithful. -/
theorem nonempty_fullyFaithful_pull_of_iso (f : X ≅ Y) :
    Nonempty (O.pull f.hom).FullyFaithful :=
  ⟨(CategoryTheory.Equivalence.mk (O.pull f.hom) (O.pull f.inv)
    (((O.pullComp f.inv f.hom).some ≪≫ eqToIso (congrArg O.pull f.inv_hom_id) ≪≫
      (O.pull_id Y).some).symm)
    ((O.pullComp f.hom f.inv).some ≪≫ eqToIso (congrArg O.pull f.hom_inv_id) ≪≫
      (O.pull_id X).some)).fullyFaithfulFunctor⟩

end Operations

variable (k : Type u) [Field k]

/-- The affine space with coordinates `Fin m` as a smooth variety. -/
def affineSpaceVariety (m : ℕ) : SmoothVariety k :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k)))),
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2
      (RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩),
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩

/-- The affine space with `m + 1` coordinates is the product of the line and the affine space with
`m` coordinates. -/
theorem nonempty_affineSpaceVariety_succ_iso (m : ℕ) :
    Nonempty (affineSpaceVariety k (m + 1) ≅
      pullbackVariety (toPoint affineLineVariety) (toPoint (affineSpaceVariety k m))) := by
  let e : TensorProduct k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin m) k) ≃ₐ[k]
      MvPolynomial (Fin (m + 1)) k :=
    (MvPolynomial.tensorEquivSum k (Fin 1) (Fin m) k).trans
      (renameEquiv k (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))))
  have hP : IsPushout (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k)))
      (CommRingCat.ofHom
        ((e.toAlgHom.comp Algebra.TensorProduct.includeLeft).toRingHom))
      (CommRingCat.ofHom
        ((e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom)) :=
    (CommRingCat.isPushout_tensorProduct k _ _).of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _)
      e.symm.toRingEquiv.toCommRingCatIso (by simp) (by simp)
      (CommRingCat.hom_ext (RingHom.ext fun x => (e.symm_apply_apply _).symm))
      (CommRingCat.hom_ext (RingHom.ext fun x => (e.symm_apply_apply _).symm))
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ hP
  have hw : Spec.map (CommRingCat.ofHom
      (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin (m + 1)) k))) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
      (e.toAlgHom.comp Algebra.TensorProduct.includeRight).commutes c))
  exact ⟨(smoothSeparated k).isoMk (Over.isoMk
    (h.isoIsPullback _ _
      (isPullback_pullbackVariety (toPoint affineLineVariety)
        (toPoint (affineSpaceVariety k m))))
    ((h.isoIsPullback_hom_snd_assoc _ _
      (isPullback_pullbackVariety (toPoint affineLineVariety)
        (toPoint (affineSpaceVariety k m))) _).trans hw))⟩

variable {k} [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (DerivedGeometry.differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- **Homotopy invariance: inverse image along `A¹ × Y ⟶ Y` is fully faithful** on holonomic
complexes. -/
theorem nonempty_fullyFaithful_holPull_affineLineProduct (Y : SmoothVariety k) :
    Nonempty (P.holPull
      (pullbackSnd (toPoint affineLineVariety) (toPoint Y))).FullyFaithful := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have hcomm : ∀ U V : SmoothVariety k,
      Nonempty (HolonomicPreservation.ProjectionDual.{w} U V) := fun U V =>
    P.nonempty_projectionDual U V nonempty_holDual_derivedInverseImage_iso
  obtain ⟨s, hs⟩ := exists_point_affineLine (k := k)
  obtain ⟨e₀⟩ := I.operations.nonempty_shift_star_iso_pull_toPoint affineLineVariety
    (P.nonempty_shift_holStar_iso_holPull affineLineVariety point 1 (hcomm _ _)).some
  obtain ⟨e⟩ := P.nonempty_shift_holStar_iso_holPull affineLineVariety Y 1 (hcomm _ _)
  have := I.operations.isIso_starAdj_unit_affineLine Y e e₀
    (I.operations.nonempty_star_push_unit_iso _
      (I.operations.bijective_star_map_unit (toPoint affineLineVariety) hs
        not_isZero_holUnit (I.isIso_of_ne_zero_star_unit e₀) (I.eq_zero_of_shift_star_unit e₀)))
  exact nonempty_fullyFaithful_pull_of_isIso_unit I.operations _ e

/-- **Inverse image from the point to an affine space is fully faithful** on holonomic
complexes. -/
theorem nonempty_fullyFaithful_holPull_toPoint_affineSpace (m : ℕ) :
    Nonempty (P.holPull (toPoint (affineSpaceVariety k m))).FullyFaithful := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  induction m with
  | zero =>
    let f : affineSpaceVariety k 0 ≅ point := (smoothSeparated k).isoMk (Over.isoMk
      (Scheme.Spec.mapIso
        ((isEmptyAlgEquiv k (Fin 0)).symm.toRingEquiv.toCommRingCatIso.op))
      ((Category.comp_id _).trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ =>
        rfl)))))
    rw [hom_ext_point (toPoint (affineSpaceVariety k 0)) f.hom]
    exact nonempty_fullyFaithful_pull_of_iso I.operations f
  | succ m ih =>
    obtain ⟨f⟩ := nonempty_affineSpaceVariety_succ_iso k m
    rw [hom_ext_point (toPoint (affineSpaceVariety k (m + 1)))
      ((f.hom ≫ pullbackSnd (toPoint affineLineVariety) (toPoint (affineSpaceVariety k m))) ≫
        toPoint (affineSpaceVariety k m))]
    exact nonempty_fullyFaithful_pull_comp I.operations _ _
      (nonempty_fullyFaithful_pull_comp I.operations _ _
        (nonempty_fullyFaithful_pull_of_iso I.operations f)
        (nonempty_fullyFaithful_holPull_affineLineProduct P _)) ih

end SatakePackage.LanglandsSatake

end
