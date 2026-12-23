import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SupportedCohomology

/-!
# Cohomology of direct images along an affine space

The cohomology along an affine space `U` of a direct image along a proper scheme `Γ` is the direct
image of the cohomology along `U`.  If this is supported on an affine space in `Γ`, over which the
crystal is supported on the graph of a map to `U`, it is the cohomology of the restriction to the
graph.

## Main results

* `SatakeTheory.Transforms.nonempty_comp_cohomology_iso`: cohomology commutes with direct images.
* `SatakeTheory.Transforms.nonempty_cohomology_iso`: crystals supported on a graph.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
open AlgebraicGeometry (Spec Scheme IsProper Smooth IsSeparated IsImmersion IsOpenImmersion
  QuasiCompact LocallyOfFiniteType)

/-- Shifts move to the other side of an isomorphism of functors. -/
def CategoryTheory.Functor.isoOfShift {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    {F G : D ⥤ C} {a b c : ℤ} (h : b - a = c)
    (e : F ⋙ shiftFunctor C a ≅ G ⋙ shiftFunctor C b) : F ≅ G ⋙ shiftFunctor C c :=
  F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F (shiftFunctorCompIsoId C a (-a) (by simp)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G (shiftFunctorAdd' C b (-a) c (by lia)).symm

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

section Assembly

variable {n : ℕ} {S Y : Over (Spec (.of k))} [Smooth S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : Y ⟶ S} [IsProper f.left]
  {F : Crystals (schemePoints Y) ⥤ Crystals (schemePoints S)} (b : F ⊣ Crystals.pull (schemeMap f))
  {R : Crystals (schemePoints (affineSpace k n ⊗ S)) ⥤ Crystals (schemePoints S)}
  (adj : Crystals.pull (schemeMap (snd (affineSpace k n) S)) ⊣ R)

include b adj

/-- Direct images along a proper scheme of extensions by zero from a locally closed affine space are
the cohomology along it. -/
theorem nonempty_extend_comp_iso_cohomology [LocallyOfFiniteType Y.hom]
    {a : affineSpace k n ⊗ S ⟶ Y} [IsImmersion a.left] (h : a ≫ f = snd _ _) :
    Nonempty (extend a ⋙ F ≅ R ⋙ shiftFunctor _ (2 * n : ℤ)) := by
  obtain ⟨T, _, _, j, _, hT⟩ := exists_compactification (k := k) n
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom T S
  have := isProper_snd_left T S
  have := isOpenImmersion_whiskerRight_left j S
  have := (hasDirectImages_schemeMap (snd T S)).isRightAdjoint_pull
  let c := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (snd T S)))
  obtain ⟨e⟩ := hT S c adj
  obtain ⟨i⟩ := nonempty_extend_comp_iso_of_supported e
  obtain ⟨i'⟩ := nonempty_extend_comp_iso_of_comp_eq (b := j ▷ S)
    (h.trans (whiskerRight_snd j S).symm) b c
  exact ⟨i' ≪≫ i⟩

/-- **Cohomology along an affine space commutes with proper direct images.** -/
theorem nonempty_comp_cohomology_iso [Smooth Y.hom]
    {R' : Crystals (schemePoints (affineSpace k n ⊗ Y)) ⥤ Crystals (schemePoints Y)}
    (adj' : Crystals.pull (schemeMap (snd (affineSpace k n) Y)) ⊣ R')
    {L : Crystals (schemePoints (affineSpace k n ⊗ Y)) ⥤
      Crystals (schemePoints (affineSpace k n ⊗ S))}
    (b' : L ⊣ Crystals.pull (schemeMap (affineSpace k n ◁ f))) :
    Nonempty (L ⋙ R ⋙ shiftFunctor _ (2 * n : ℤ) ≅ (R' ⋙ shiftFunctor _ (2 * n : ℤ)) ⋙ F) := by
  obtain ⟨T, _, _, j, _, hT⟩ := exists_compactification (k := k) n
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom T S
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom T Y
  have := isProper_snd_left T S
  have := isProper_snd_left T Y
  have := isProper_whiskerLeft_left T f
  have := isProper_whiskerLeft_left (affineSpace k n) f
  have := isOpenImmersion_whiskerRight_left j S
  have := isOpenImmersion_whiskerRight_left j Y
  have := (hasDirectImages_schemeMap (snd T S)).isRightAdjoint_pull
  have := (hasDirectImages_schemeMap (snd T Y)).isRightAdjoint_pull
  have := (hasDirectImages_schemeMap (T ◁ f)).isRightAdjoint_pull
  let c := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (snd T S)))
  let d := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (snd T Y)))
  let e := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (T ◁ f)))
  obtain ⟨i⟩ := nonempty_extend_comp_iso_of_supported (hT S c adj).some
  obtain ⟨i'⟩ := nonempty_extend_comp_iso_of_supported (hT Y d adj').some
  obtain ⟨u⟩ := nonempty_extend_comp_iso (whisker_exchange j f).symm e b'
  exact ⟨Functor.isoWhiskerLeft L i.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight u.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (pushComp (whiskerLeft_snd T f) e c
        ((d.comp b).ofNatIsoRight (pullComp (snd T Y) f))) ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight i' F⟩

end Assembly

variable {D : Type*} [Category* D] {S : Over (Spec (.of k))} [Smooth S.hom] [QuasiCompact S.hom]
  [IsSeparated S.hom]

/-- **Cohomology of direct images along an affine space.**  Let `V` be the direct image along a
smooth proper scheme `Γ` of a crystal `M` on the product of `Γ` with `S` and an affine space `U`.
Let `M` be supported over finitely many parts of `Γ`, and have no cohomology along `U` over all but
one of them, an affine space, over which it is supported on the graph of a map to `U`.  Then the
cohomology of `V` along `U` is that of the restriction of `M` to this graph. -/
theorem nonempty_cohomology_iso [IsAlgClosed k] {Γ : Over (Spec (.of k))} [IsProper Γ.hom]
    [Smooth Γ.hom] {m n : ℕ} (a : affineSpace k m ⟶ Γ) [IsImmersion a.left]
    (q : affineSpace k m ⟶ affineSpace k n)
    {M : D ⥤ Crystals (schemePoints (affineSpace k n ⊗ S ⊗ Γ))}
    {V : D ⥤ Crystals (schemePoints (affineSpace k n ⊗ S))}
    (η : M ⟶ V ⋙ Crystals.pull (schemeMap (affineSpace k n ◁ fst S Γ)))
    (hη : ∀ F, (Crystals.pull _).IsUniversalArrowTo (η.app F))
    {O : (affineSpace k n ⊗ S ⊗ Γ).left.Opens}
    (hO : ∀ F, IsZero ((Crystals.pull (schemeMap (Over.homMk O.ι :
      Over.mk (O.ι ≫ (affineSpace k n ⊗ S ⊗ Γ).hom) ⟶ _))).obj (M.obj F)))
    {ι : Type*} [Finite ι] {A : ι → Over (Spec (.of k))} [∀ i, LocallyOfFiniteType (A i).hom]
    [∀ i, QuasiCompact (A i).hom] (b : ∀ i, A i ⟶ Γ)
    (hA : ∀ i F, IsAcyclic (schemeMap (snd (affineSpace k n) (S ⊗ A i)))
      ((Crystals.pull (schemeMap (affineSpace k n ◁ S ◁ b i))).obj (M.obj F)))
    {c : affineSpace k m ⊗ S ⟶ affineSpace k n ⊗ S ⊗ Γ}
    (hc : c = lift (fst _ _ ≫ q) (lift (snd _ _) (fst _ _ ≫ a)))
    (hk : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ affineSpace k n ⊗ S ⊗ Γ, ¬ Set.range z.left ⊆ O →
      (∃ y, y ≫ c = z) ∨ (∃ i, ∃ y : 𝟙_ _ ⟶ A i, y ≫ b i = z ≫ snd _ _ ≫ snd _ _) ∧
        ¬ ∃ y, y ≫ a = z ≫ snd _ _ ≫ snd _ _)
    {R : Crystals (schemePoints (affineSpace k n ⊗ S)) ⥤ Crystals (schemePoints S)}
    (adj : Crystals.pull (schemeMap (snd (affineSpace k n) S)) ⊣ R)
    {R' : Crystals (schemePoints (affineSpace k m ⊗ S)) ⥤ Crystals (schemePoints S)}
    (adj' : Crystals.pull (schemeMap (snd (affineSpace k m) S)) ⊣ R') :
    Nonempty (V ⋙ R ≅ M ⋙ Crystals.pull (schemeMap c) ⋙ R' ⋙
      shiftFunctor _ (2 * m - 2 * n : ℤ)) := by
  let U := affineSpace k n
  let Y := S ⊗ Γ
  let f : Y ⟶ S := fst S Γ
  let a' : affineSpace k m ⊗ S ⟶ Y := lift (snd _ _) (fst _ _ ≫ a)
  have hca : c ≫ snd U Y = a' := hc ▸ lift_snd _ _
  have ha : a' = (β_ _ _).hom ≫ S ◁ a := by ext <;> simp [a']
  have : IsImmersion (S ◁ a).left := isImmersion_whiskerLeft_left S a
  have : IsImmersion a'.left :=
    ha ▸ inferInstanceAs (IsImmersion ((β_ (affineSpace k m) S).hom.left ≫ (S ◁ a).left))
  have : IsImmersion (c.left ≫ (snd U Y).left) := by
    rwa [← Over.comp_left, hca]
  have : IsImmersion c.left := .of_comp _ (snd U Y).left
  have : Smooth Y.hom := inferInstanceAs (Smooth (pullback.fst S.hom Γ.hom ≫ S.hom))
  obtain ⟨-, _, _⟩ := finiteType_tensor_hom S Γ
  have : LocallyOfFiniteType U.hom :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))).2
        (RingHom.finiteType_algebraMap.2 inferInstance)
  have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated U.hom := inferInstanceAs (IsSeparated (Spec.map _))
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom U Y
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom U S
  have := isProper_fst_left S Γ
  have := isProper_whiskerLeft_left U f
  have := (hasDirectImages_schemeMap f).isRightAdjoint_pull
  have := (hasDirectImages_schemeMap (U ◁ f)).isRightAdjoint_pull
  have := IsProduct.isLeftAdjoint_pull (isProduct_schemeMap (p := fst U Y) (q := snd U Y)
    (IsPullback.of_hasPullback U.hom Y.hom))
  let F := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap f))
  let L := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (U ◁ f)))
  let G := Adjunction.ofIsLeftAdjoint (Crystals.pull (schemeMap (snd U Y)))
  obtain ⟨i⟩ := L.nonempty_iso_of_isUniversalArrowTo hη
  obtain ⟨i₁⟩ := nonempty_comp_cohomology_iso F adj G L
  obtain ⟨i₂⟩ := nonempty_extend_comp_iso_cohomology (a := a') F adj' (lift_fst _ _)
  let o : Over.mk (O.ι ≫ (U ⊗ Y).hom) ⟶ U ⊗ Y := Over.homMk O.ι
  have : IsOpenImmersion o.left := inferInstanceAs (IsOpenImmersion O.ι)
  obtain ⟨i₃⟩ := nonempty_cohomology_iso_extend hca G (o := o) hO (fun i => S ◁ b i) hA fun x => by
    obtain h | h | ⟨⟨i, y, hy⟩, h⟩ :=
      AlgebraicGeometry.mem_of_forall_point (snd U Y ≫ snd S Γ) b a c hk x
    · exact .inl (O.range_ι.symm ▸ h)
    · exact .inr (.inl h)
    · obtain ⟨t, -, ht⟩ := Scheme.exists_preimage_of_isPullback
        ((FourierMukai.isPullback_snd_whiskerLeft S (b i)).map (Over.forget _)) y _ hy
      refine .inr (.inr ⟨⟨i, t, ht⟩, ?_⟩)
      rintro ⟨t, ht⟩
      exact h ⟨(fst _ _ : _ ⟶ affineSpace k m).left t, (congrArg (fun g : _ ⟶ Γ => g.left t)
        (lift_snd (snd _ S) (fst _ S ≫ a))).symm.trans (congrArg (snd S Γ).left ht)⟩
  let e : (V ⋙ R) ⋙ shiftFunctor _ (2 * n : ℤ) ≅
      (M ⋙ Crystals.pull (schemeMap c) ⋙ R') ⋙ shiftFunctor _ (2 * m : ℤ) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft M i₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight i₃ _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (M ⋙ Crystals.pull (schemeMap c)) i₂
  exact ⟨Functor.isoOfShift rfl e⟩

end SatakeTheory.Transforms
