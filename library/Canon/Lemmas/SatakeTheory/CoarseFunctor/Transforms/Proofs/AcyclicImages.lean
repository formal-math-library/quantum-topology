import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GraphCohomology

/-!
# Direct images of crystals without cohomology along an affine space

Let a crystal on a locally closed part of a proper scheme have no cohomology along an affine space
that is a factor of this part.  Then the direct image of its extension by zero is zero.

## Main results

* `SatakeTheory.Transforms.isZero_obj_extend_of_isAcyclic`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite DerivedGeometry
open AlgebraicGeometry (Spec Scheme IsProper Smooth IsSeparated IsImmersion IsClosedImmersion
  QuasiCompact LocallyOfFiniteType IsAffine algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

open scoped AlgebraicGeometry in
/-- Affine schemes of finite type are closed in affine spaces. -/
theorem exists_isClosedImmersion_affineSpace (J : Over (Spec (.of k))) [LocallyOfFiniteType J.hom]
    [IsAffine J.left] : ∃ (m : ℕ) (i : J ⟶ affineSpace k m), IsClosedImmersion i.left := by
  let φ : CommRingCat.of k ⟶ Γ(J.left, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ J.hom.appTop
  have hφ : J.left.isoSpec.hom ≫ Spec.map φ = J.hom := by
    rw [Spec.map_comp, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality_assoc,
      AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let _ : Algebra k Γ(J.left, ⊤) := φ.hom.toAlgebra
  have hf : Algebra.FiniteType k Γ(J.left, ⊤) := by
    have : LocallyOfFiniteType (Spec.map φ) := by
      rw [← J.left.isoSpec.inv_hom_id_assoc (Spec.map φ), hφ]
      infer_instance
    exact (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hf
  let i : J ⟶ (algSpec (.of k)).obj (op (.of k Γ(J.left, ⊤))) := Over.homMk J.left.isoSpec.hom hφ
  have : IsClosedImmersion ((algSpec (.of k)).map (CommAlgCat.ofHom f).op).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom f.toRingHom) hf
  exact ⟨m, i ≫ (algSpec (.of k)).map (CommAlgCat.ofHom f).op,
    @IsClosedImmersion.comp _ _ _ J.left.isoSpec.hom _ inferInstance this⟩

variable [CharZero k]

/-- **Extensions by zero** in two steps. -/
theorem nonempty_extend_comp_extend {A B Y : Over (Spec (.of k))} [LocallyOfFiniteType B.hom]
    [QuasiCompact B.hom] [IsSeparated B.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] (a : A ⟶ B) [IsImmersion a.left] (b : B ⟶ Y) [IsImmersion b.left]
    [IsImmersion (a ≫ b).left] : Nonempty (extend a ⋙ extend b ≅ extend (a ≫ b)) := by
  refine nonempty_iso_of_isSupportedOn (a ≫ b) (fun M K _ _ y hy => isZero_pull_extend b y ?_)
    (fun M => isSupportedOn_extend _ M) ?_
  · rintro z rfl
    refine isSupportedOn_extend a M K z (Set.disjoint_left.2 ?_)
    rintro _ ⟨t, rfl⟩ ⟨x, hx⟩
    exact Set.disjoint_left.1 hy ⟨t, rfl⟩ ⟨x, congrArg b.left hx⟩
  · exact Functor.isoWhiskerLeft _ (pullComp a b).symm ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (extendPullIso b) _ ≪≫ Functor.leftUnitor _) ≪≫
          extendPullIso a ≪≫ (extendPullIso (a ≫ b)).symm

variable {n : ℕ} {S J Y : Over (Spec (.of k))} [Smooth S.hom]
  [QuasiCompact S.hom] [IsSeparated S.hom] [Smooth J.hom] [IsAffine J.left]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] {p : Y ⟶ S} [IsProper p.left]

/-- **Crystals without cohomology along an affine space** have no direct image. -/
theorem isZero_obj_extend_of_isAcyclic {a : affineSpace k n ⊗ S ⊗ J ⟶ Y} [IsImmersion a.left]
    (h : a ≫ p = snd _ _ ≫ fst _ _) {L : Crystals (schemePoints Y) ⥤ Crystals (schemePoints S)}
    (adj : L ⊣ Crystals.pull (schemeMap p))
    {M : Crystals (schemePoints (affineSpace k n ⊗ S ⊗ J))}
    (hM : IsAcyclic (schemeMap (snd (affineSpace k n) (S ⊗ J))) M) :
    IsZero (L.obj ((extend a).obj M)) := by
  obtain ⟨m, i₀, _⟩ := exists_isClosedImmersion_affineSpace J
  obtain ⟨T, _, _, j, _, -⟩ := exists_compactification (k := k) n
  obtain ⟨T', _, _, j', _, -⟩ := exists_compactification (k := k) m
  let i : J ⟶ T' := i₀ ≫ j'
  have : IsImmersion i.left := inferInstanceAs (IsImmersion (i₀.left ≫ j'.left))
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom S J
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom S T'
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom T (S ⊗ J)
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom T (S ⊗ T')
  have : Smooth (S ⊗ J).hom := inferInstanceAs (Smooth (pullback.fst S.hom J.hom ≫ S.hom))
  have : Smooth (T ⊗ S ⊗ J).hom :=
    inferInstanceAs (Smooth (pullback.fst T.hom (S ⊗ J).hom ≫ T.hom))
  have := isImmersion_whiskerLeft_left S i
  have := isImmersion_whiskerLeft_left T (S ◁ i)
  have := isOpenImmersion_whiskerRight_left j (S ⊗ J)
  have : IsImmersion (j ▷ (S ⊗ J) ≫ T ◁ S ◁ i).left :=
    inferInstanceAs (IsImmersion ((j ▷ (S ⊗ J)).left ≫ (T ◁ S ◁ i).left))
  have := isProper_snd_left T (S ⊗ J)
  have := isProper_snd_left T (S ⊗ T')
  have := isProper_fst_left S T'
  have : IsProper (snd T (S ⊗ T') ≫ fst S T').left :=
    inferInstanceAs (IsProper ((snd T (S ⊗ T')).left ≫ (fst S T').left))
  have := (hasDirectImages_schemeMap (snd T (S ⊗ J))).isRightAdjoint_pull
  have := (hasDirectImages_schemeMap (snd T (S ⊗ T'))).isRightAdjoint_pull
  have := (hasDirectImages_schemeMap (fst S T')).isRightAdjoint_pull
  have := IsProduct.isLeftAdjoint_pull (isProduct_schemeMap (p := fst (affineSpace k n) (S ⊗ J))
    (q := snd (affineSpace k n) (S ⊗ J)) (IsPullback.of_hasPullback _ _))
  let F := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (snd T (S ⊗ J))))
  let G := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (snd T (S ⊗ T'))))
  let H := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (fst S T')))
  let R := Adjunction.ofIsLeftAdjoint (Crystals.pull (schemeMap (snd (affineSpace k n) (S ⊗ J))))
  obtain ⟨e₁⟩ := nonempty_extend_comp_iso_cohomology F R (whiskerRight_snd j (S ⊗ J))
  obtain ⟨e₂⟩ := nonempty_extend_comp_iso (whiskerLeft_snd T (S ◁ i)) G F
  obtain ⟨e₃⟩ := nonempty_extend_comp_extend (j ▷ (S ⊗ J)) (T ◁ S ◁ i)
  obtain ⟨e₄⟩ := nonempty_extend_comp_iso_of_comp_eq (b := j ▷ (S ⊗ J) ≫ T ◁ S ◁ i)
    (q := snd T (S ⊗ T') ≫ fst S T') (h.trans (by simp)) adj
    ((G.comp H).ofNatIsoRight (pullComp _ _))
  have h₁ := ((shiftFunctor _ (2 * n : ℤ)).map_isZero ((isAcyclic_iff_isZero R).1 hM)).of_iso
    (e₁.app M)
  have h₂ : IsZero ((extend (S ◁ i)).obj _) := isZero_of_forall_point fun K _ _ y =>
    isZero_pull_extend (S ◁ i) y fun z _ => (Crystals.pull (schemeMap z)).map_isZero h₁
  exact (Functor.map_isZero _ (h₂.of_iso (e₂.app _))).of_iso
    (e₄.app M ≪≫ (Crystals.pull (schemeMap (fst S T'))).leftAdjoint.mapIso
      ((Crystals.pull (schemeMap (snd T (S ⊗ T')))).leftAdjoint.mapIso (e₃.symm.app M)))

end SatakeTheory.Transforms

end
