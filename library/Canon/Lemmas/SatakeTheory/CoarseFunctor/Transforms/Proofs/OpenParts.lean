import Canon.Lemmas.CategoryTheory.Triangulated.CoverEquivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FieldPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SupportedCrystals

/-!
# Crystals supported on an open part

Crystals on a scheme of finite type that are supported on an open are the same as crystals on it.

## Main results

* `SatakeTheory.Transforms.isEquivalence_pull_of_isOpenImmersion`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Pretriangulated DerivedGeometry SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec IsSeparated QuasiCompact LocallyOfFiniteType IsImmersion
  IsOpenImmersion IsAffine algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals on schemes are zero if they are zero at all points over fields. -/
theorem isZero_of_forall_point {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    {N : Crystals (schemePoints Y)}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y),
      IsZero ((Crystals.pull (schemeMap y)).obj N)) : IsZero N :=
  isZero_of_forall_field fun K _ _ _ => ⟨K, _, _, AlgHom.id k K, h K _⟩

section Adjunction

variable {U Y : Over (Spec (.of k))} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] {r : U ⟶ Y} [IsOpenImmersion r.left]
  {R : Crystals (schemePoints U) ⥤ Crystals (schemePoints Y)}
  (adj : Crystals.pull (schemeMap r) ⊣ R) [R.Full] [R.Faithful]

/-- **Crystals supported on an open** are direct images from it. -/
theorem isIso_unit_app_of_isSupportedOn {N : Crystals (schemePoints Y)} (hN : IsSupportedOn r N) :
    IsIso (adj.unit.app N) := by
  obtain ⟨Z, f, d, hT⟩ := distinguished_cocone_triangle (adj.unit.app N)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_forall_point fun K _ _ y => ?_)
  obtain hy | ⟨y, rfl⟩ := disjoint_or_exists_comp_eq r y
  · exact Triangle.isZero₃_of_isZero₁₂ _ ((Crystals.pull _).map_distinguished _ hT) (hN K y hy)
      (isSupportedOn_obj_of_adjunction adj _ K y hy)
  · have : IsZero ((Crystals.pull (schemeMap r)).obj Z) :=
      (Triangle.isZero₃_iff_isIso₁ _ ((Crystals.pull _).map_distinguished _ hT)).2
        (inferInstanceAs (IsIso ((Crystals.pull (schemeMap r)).map (adj.unit.app N))))
    exact ((Crystals.pull (schemeMap y)).map_isZero this).of_iso ((pullComp y r).app Z).symm

include adj in
/-- Maps to crystals supported on an open are given on the open. -/
theorem bijective_map_of_isSupportedOn {N : Crystals (schemePoints Y)} (hN : IsSupportedOn r N)
    (M : Crystals (schemePoints Y)) :
    Function.Bijective ((Crystals.pull (schemeMap r)).map : (M ⟶ N) → _) := by
  have := isIso_unit_app_of_isSupportedOn adj hN
  have h : (adj.homEquiv M _) ∘ ((Crystals.pull (schemeMap r)).map : (M ⟶ N) → _) =
      (Iso.refl M).homCongr (asIso (adj.unit.app N)) := by
    ext f
    simp [Adjunction.homEquiv_unit]
  exact (Function.Bijective.of_comp_iff' (adj.homEquiv M _).bijective _).1
    (h ▸ Equiv.bijective _)

end Adjunction

omit [CharZero k] in
/-- Locally closed parts of schemes of finite type are of finite type. -/
theorem quasiCompact_hom_of_isImmersion {A Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] (a : A ⟶ Y) [IsImmersion a.left] : QuasiCompact A.hom :=
  have : AlgebraicGeometry.IsLocallyNoetherian Y.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : AlgebraicGeometry.IsNoetherian Y.left := {}
  have : TopologicalSpace.NoetherianSpace A.left := a.left.isEmbedding.isInducing.noetherianSpace
  inferInstance

/-- **Crystals supported on an open part** of a scheme are the same as crystals on it. -/
theorem isEquivalence_pull_of_isOpenImmersion {O Y : Over (Spec (.of k))} [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (j : O ⟶ Y) [IsOpenImmersion j.left] :
    ((IsSupportedOn j).ι ⋙ Crystals.pull (schemeMap j)).IsEquivalence := by
  have := quasiCompact_hom_of_isImmersion j
  have : LocallyOfFiniteType O.hom := Over.w j ▸ inferInstance
  have : IsSeparated O.hom := Over.w j ▸ inferInstance
  have : CompactSpace O.left := QuasiCompact.compactSpace_of_compactSpace O.hom
  let c := O.left.affineCover.finiteSubcover
  let U (i : c.I₀) : Over (Spec (.of k)) := Over.mk (c.f i ≫ O.hom)
  let q (i : c.I₀) : U i ⟶ O := Over.homMk (c.f i)
  have (i : c.I₀) : IsOpenImmersion (q i).left := inferInstanceAs (IsOpenImmersion (c.f i))
  have (i : c.I₀) : IsAffine (U i).left := inferInstanceAs (IsAffine (c.X i))
  have (i : c.I₀) : IsOpenImmersion (q i ≫ j).left :=
    inferInstanceAs (IsOpenImmersion ((q i).left ≫ j.left))
  have (i : c.I₀) : LocallyOfFiniteType (U i).hom :=
    inferInstanceAs (LocallyOfFiniteType (c.f i ≫ O.hom))
  have hcov {K : Type u} [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ O) :
      ∃ i y', y' ≫ q i = y := by
    let x := y.left (Classical.arbitrary (PrimeSpectrum K))
    exact ⟨_, (disjoint_or_exists_comp_eq (q (c.idx x)) y).resolve_left
      (Set.not_disjoint_iff.2 ⟨x, ⟨_, rfl⟩, c.covers x⟩)⟩
  have hj' (i : c.I₀) : Set.range (q i ≫ j).left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(q i).left x, rfl⟩
  have hj (i : c.I₀) {K : Type u} [Field K] [Algebra k K]
      (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ O)
      (hy : Disjoint (Set.range y.left) (Set.range (q i).left)) :
      Disjoint (Set.range (y ≫ j).left) (Set.range (q i ≫ j).left) := by
    have := Set.disjoint_image_of_injective j.left.isOpenEmbedding.injective hy
    rwa [← Set.range_comp, ← Set.range_comp] at this
  choose R adj hR hR' using fun i => exists_rightAdjoint_of_isAffine (q i ≫ j)
  choose Q adjQ hQ hQ' using fun i => exists_rightAdjoint_of_isAffine (q i)
  have hR₀ (i : c.I₀) (M) : IsSupportedOn (q i) ((Crystals.pull (schemeMap j)).obj ((R i).obj M)) :=
    fun K _ _ y hy => (isZero_pull_pull_iff y j).2
      (isSupportedOn_obj_of_adjunction (adj i) M K (y ≫ j) (hj i y hy))
  have hR₁ (i : c.I₀) (M) : IsSupportedOn j ((R i).obj M) := fun K _ _ y hy =>
    isSupportedOn_obj_of_adjunction (adj i) M K y (hy.mono_right (hj' i))
  let R' (i : c.I₀) : Crystals (schemePoints (U i)) ⥤ (IsSupportedOn j).FullSubcategory :=
    (IsSupportedOn j).lift (R i) (hR₁ i)
  have a (i : c.I₀) : (IsSupportedOn j).ι ⋙ Crystals.pull (schemeMap (q i ≫ j)) ⊣ R' i :=
    (adj i).restrictFullyFaithful (IsSupportedOn j).fullyFaithfulι (Functor.FullyFaithful.id _)
      (Functor.rightUnitor _).symm (Functor.leftUnitor _)
  have (i : c.I₀) : (R' i).Full := inferInstanceAs ((IsSupportedOn j).lift (R i) (hR₁ i)).Full
  have (i : c.I₀) : (R' i).Faithful :=
    inferInstanceAs ((IsSupportedOn j).lift (R i) (hR₁ i)).Faithful
  refine Triangulated.isEquivalence_of_cover a _ (fun i => Crystals.pull (schemeMap (q i)))
    (fun i => 𝟭 _) (fun i => Functor.rightUnitor _ ≪≫
      Functor.isoWhiskerLeft (IsSupportedOn j).ι (pullComp (q i) j).symm) ?_ ?_
        (fun i t M => bijective_map_of_isSupportedOn (adjQ i) (hR₀ i M) t) ?_
  · intro X hX
    suffices h : IsZero X.obj from IsZero.of_full_of_faithful_of_isZero (IsSupportedOn j).ι X h
    refine isZero_of_forall_point fun K _ _ y => ?_
    obtain hy | ⟨y, rfl⟩ := disjoint_or_exists_comp_eq j y
    · exact X.2 K y hy
    · obtain ⟨i, y, rfl⟩ := hcov y
      exact Category.assoc y (q i) j ▸ (isZero_pull_pull_iff y (q i ≫ j)).1
        ((Crystals.pull (schemeMap y)).map_isZero (hX i))
  · refine fun t ht => isZero_of_forall_point fun K _ _ y => ?_
    obtain ⟨i, y, rfl⟩ := hcov y
    exact (isZero_pull_pull_iff y (q i)).1 ((Crystals.pull (schemeMap y)).map_isZero (ht i))
  · intro i i' t M ht he
    have e : M ≅ (Crystals.pull (schemeMap (q i))).obj t := he.some
    refine isZero_of_forall_point fun K _ _ y => ?_
    refine (isZero_pull_pull_iff y (q i')).2 ?_
    have hy := (isZero_pull_pull_iff y (q i')).1 ((Crystals.pull (schemeMap y)).map_isZero ht)
    obtain hy' | ⟨y', hy'⟩ := disjoint_or_exists_comp_eq (q i) (y ≫ q i')
    · exact hR₀ i M K _ hy'
    · rw [← hy'] at hy ⊢
      exact (isZero_pull_pull_iff y' (q i)).1 (((isZero_pull_pull_iff y' (q i)).2 hy).of_iso
        ((Crystals.pull (schemeMap y')).mapIso ((pullComp (q i) j).app ((R i).obj M) ≪≫
          asIso ((adj i).counit.app M) ≪≫ e)))

end SatakeTheory.Transforms
