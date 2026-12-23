import Canon.Lemmas.AlgebraicGeometry.ConstructiblePoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.Compactification
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ExtensionByZero

/-!
# Supports of the cohomology along an affine space

Let `M` be a crystal on the product of an affine space with a scheme `Y`.  Its cohomology along the
affine space is supported on a locally closed part `A` of `Y` if there is none elsewhere.  If `M` is
supported on a section over `A`, its cohomology is the extension by zero of its restriction to this
section.

## Main results

* `SatakeTheory.Transforms.isSupportedOn_obj_of_isAcyclic`: supports.
* `SatakeTheory.Transforms.nonempty_cohomology_iso_extend`: crystals supported on a section.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite DerivedGeometry
open AlgebraicGeometry (Spec IsProper Smooth IsSeparated IsImmersion IsOpenImmersion QuasiCompact
  LocallyOfFiniteType algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals are supported on a locally closed part if they vanish at the other points after
extensions of the fields. -/
theorem isSupportedOn_of_forall_exists {A Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    (a : A ⟶ Y) [IsImmersion a.left] {N : Crystals (schemePoints Y)}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y),
      Disjoint (Set.range y.left) (Set.range a.left) →
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (i : K →ₐ[k] L), IsZero ((Crystals.pull
          (schemeMap ((algSpec (.of k)).map (CommAlgCat.ofHom i).op ≫ y))).obj N)) :
    IsSupportedOn a N := by
  intro K _ _ y hy
  obtain ⟨Z, i, y', hi, rfl, hZ⟩ := exists_isImmersion_of_disjoint a y hy
  have : LocallyOfFiniteType Z.hom := Over.w i ▸ inferInstance
  refine (isZero_pull_pull_iff y' i).1 ((Crystals.pull (schemeMap y')).map_isZero
    (isZero_of_forall_field fun K _ _ z => ?_))
  obtain ⟨L, _, _, ι, hι⟩ := h K (z ≫ i) (hZ.mono_left (Set.range_comp_subset_range z.left i.left))
  exact ⟨L, _, _, ι, (isZero_pull_pull_iff _ _).2 (by rwa [Category.assoc])⟩

section Supports

variable {n : ℕ} {Y : Over (Spec (.of k))}
  {R : Crystals (schemePoints (affineSpace k n ⊗ Y)) ⥤ Crystals (schemePoints Y)}
  (adj : Crystals.pull (schemeMap (snd (affineSpace k n) Y)) ⊣ R)
  {M : Crystals (schemePoints (affineSpace k n ⊗ Y))}

include adj

/-- Cohomology along an affine space vanishes on a part when the crystal has none there. -/
theorem isZero_pull_obj_iff {B : Over (Spec (.of k))} (b : B ⟶ Y) :
    IsZero ((Crystals.pull (schemeMap b)).obj (R.obj M)) ↔
      IsAcyclic (schemeMap (snd (affineSpace k n) B))
        ((Crystals.pull (schemeMap (affineSpace k n ◁ b))).obj M) :=
  IsProduct.isZero_pull_obj_iff (isProduct_schemeMap (p := fst (affineSpace k n) Y)
    (q := snd (affineSpace k n) Y) (IsPullback.of_hasPullback (affineSpace k n).hom Y.hom))
      (isCartesian_schemeMap (FourierMukai.isPullback_snd_whiskerLeft (affineSpace k n) b).flip)
        adj M

/-- **Supports of the cohomology along an affine space.** -/
theorem isSupportedOn_obj_of_isAcyclic {A : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    (a : A ⟶ Y) [IsImmersion a.left] {O : Over (Spec (.of k))} {o : O ⟶ affineSpace k n ⊗ Y}
    [IsOpenImmersion o.left] (hO : IsZero ((Crystals.pull (schemeMap o)).obj M)) {ι : Type*}
    {B : ι → Over (Spec (.of k))} (b : ∀ i, B i ⟶ Y)
    (hB : ∀ i, IsAcyclic (schemeMap (snd (affineSpace k n) (B i)))
      ((Crystals.pull (schemeMap (affineSpace k n ◁ b i))).obj M))
    (h : ∀ x, x ∈ Set.range o.left ∨ (snd (affineSpace k n) Y).left x ∈ Set.range a.left ∨
      ∃ i, (snd (affineSpace k n) Y).left x ∈ Set.range (b i).left) :
    IsSupportedOn a (R.obj M) := by
  refine isSupportedOn_of_forall_exists a fun K _ _ y hy => ?_
  by_cases hb : ∃ i, ¬ Disjoint (Set.range y.left) (Set.range (b i).left)
  · obtain ⟨i, hi⟩ := hb
    obtain ⟨L, _, _, ι, y', hy'⟩ := AlgebraicGeometry.exists_field_lift (b i) y hi
    exact ⟨L, _, _, ι, hy' ▸ (isZero_pull_pull_iff _ _).1 ((Crystals.pull (schemeMap y')).map_isZero
      ((isZero_pull_obj_iff adj (b i)).2 (hB i)))⟩
  · refine ⟨K, _, _, AlgHom.id k K, ?_⟩
    rw [show (algSpec (.of k)).map (CommAlgCat.ofHom (AlgHom.id k K)).op = 𝟙 _ from
      (algSpec (.of k)).map_id _, Category.id_comp]
    let f := affineSpace k n ◁ y
    have hf : Set.range f.left ⊆ Set.range o.left := by
      rintro _ ⟨t, rfl⟩
      have ht : (snd (affineSpace k n) Y).left (f.left t) =
          y.left ((snd (affineSpace k n) ((algSpec (.of k)).obj (op (.of k K)))).left t) :=
        congrArg (fun g : _ ⟶ Y => g.left t) (whiskerLeft_snd (affineSpace k n) y)
      obtain h | ⟨s, hs⟩ | ⟨i, s, hs⟩ := h (f.left t)
      · exact h
      · exact (Set.disjoint_left.1 hy ⟨_, ht.symm⟩ ⟨s, hs⟩).elim
      · exact (hb ⟨i, Set.not_disjoint_iff.2 ⟨_, ⟨_, ht.symm⟩, s, hs⟩⟩).elim
    have hg := IsOpenImmersion.lift_fac o.left f.left hf
    let g : _ ⟶ O := Over.homMk (IsOpenImmersion.lift o.left f.left hf) (by
      rw [← Over.w o, reassoc_of% hg, Over.w f])
    have hgo : g ≫ o = f := Over.OverMorphism.ext hg
    have h₀ := (isZero_pull_pull_iff g o).1 ((Crystals.pull (schemeMap g)).map_isZero hO)
    rw [hgo] at h₀
    exact (isZero_pull_obj_iff adj y).2 fun N => ⟨fun _ _ => h₀.eq_of_tgt _ _⟩

end Supports

/-- Extensions by zero are zero at a point if the given crystal is zero at it. -/
theorem isZero_pull_extend {U E : Over (Spec (.of k))} [LocallyOfFiniteType E.hom]
    [QuasiCompact E.hom] [IsSeparated E.hom] (s : U ⟶ E) [IsImmersion s.left]
    {M : Crystals (schemePoints U)} {K : Type u} [Field K] [Algebra k K]
    (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ E)
    (h : ∀ z, z ≫ s = y → IsZero ((Crystals.pull (schemeMap z)).obj M)) :
    IsZero ((Crystals.pull (schemeMap y)).obj ((extend s).obj M)) := by
  obtain hy | ⟨z, rfl⟩ := disjoint_or_exists_comp_eq s y
  · exact isSupportedOn_extend s M K y hy
  · exact (isZero_pull_pull_iff z s).1 ((h z rfl).of_iso
      ((Crystals.pull (schemeMap z)).mapIso ((extendPullIso s).app M)))

/-- **Cohomology along an affine space of crystals supported on a section** is the restriction. -/
theorem nonempty_cohomology_comp_pull_iso {D : Type*} [Category* D] {n : ℕ}
    {A Y : Over (Spec (.of k))} [Smooth Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] {a : A ⟶ Y}
    [IsImmersion a.left] {c : A ⟶ affineSpace k n ⊗ Y} (h : c ≫ snd _ _ = a)
    {R : Crystals (schemePoints (affineSpace k n ⊗ Y)) ⥤ Crystals (schemePoints Y)}
    (adj : Crystals.pull (schemeMap (snd (affineSpace k n) Y)) ⊣ R)
    {M : D ⥤ Crystals (schemePoints (affineSpace k n ⊗ Y))}
    (hM : ∀ F (K : Type u) [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ _)
      (y' : _ ⟶ A), y' ≫ a = y ≫ snd _ _ → Disjoint (Set.range y.left) (Set.range c.left) →
        IsZero ((Crystals.pull (schemeMap y)).obj (M.obj F))) :
    Nonempty ((M ⋙ R ⋙ shiftFunctor _ (2 * n : ℤ)) ⋙ Crystals.pull (schemeMap a) ≅
      M ⋙ Crystals.pull (schemeMap c)) := by
  obtain ⟨T, _, _, j, _, hT⟩ := exists_compactification (k := k) n
  obtain ⟨_, _, _⟩ := finiteType_tensor_hom T Y
  have := isProper_snd_left T Y
  have := isOpenImmersion_whiskerRight_left j Y
  have := (hasDirectImages_schemeMap (snd T Y)).isRightAdjoint_pull
  let d := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap (snd T Y)))
  obtain ⟨i⟩ := nonempty_extend_comp_iso_of_supported (hT Y d adj).some
  obtain ⟨u⟩ := nonempty_id_adjunction A
  have : IsProper (𝟙 A : A ⟶ A).left := inferInstanceAs (IsProper (𝟙 A.left))
  have hc : (c ≫ j ▷ Y) ≫ snd T Y = 𝟙 A ≫ a := by
    rw [Category.assoc, whiskerRight_snd, h, Category.id_comp]
  have : IsImmersion (c.left ≫ (snd (affineSpace k n) Y).left) := by
    rwa [← Over.comp_left, h]
  have : IsImmersion c.left := .of_comp _ (snd (affineSpace k n) Y).left
  have : IsImmersion (c ≫ j ▷ Y).left := inferInstanceAs (IsImmersion (c.left ≫ (j ▷ Y).left))
  obtain ⟨v⟩ := nonempty_comp_pull_iso hc d u (R := M ⋙ extend (j ▷ Y)) fun F K _ _ y y' hy hd =>
    isZero_pull_extend (j ▷ Y) y fun z hz => hM F K z y'
      (by rw [hy, ← hz, Category.assoc, whiskerRight_snd]) (Set.disjoint_left.2 (by
        rintro _ ⟨t, rfl⟩ ⟨x, hx⟩
        exact Set.disjoint_left.1 hd ⟨t, hz ▸ rfl⟩ ⟨x, congrArg (j ▷ Y).left hx⟩))
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft M i.symm ≪≫
    (Functor.associator _ _ _).symm) _ ≪≫ Functor.associator _ _ _ ≪≫ v ≪≫
      Functor.isoWhiskerLeft _ (Functor.rightUnitor _ ≪≫ (pullComp c (j ▷ Y)).symm) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft M (extendPullIso (j ▷ Y)) ≪≫ M.rightUnitor) _⟩

/-- **Cohomology along an affine space of crystals supported on a graph**, over a locally closed
part, and without cohomology elsewhere is the extension by zero of the restriction to the graph. -/
theorem nonempty_cohomology_iso_extend {D : Type*} [Category* D] {n : ℕ} {A Y : Over (Spec (.of k))}
    [Smooth Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] {a : A ⟶ Y} [IsImmersion a.left]
    {c : A ⟶ affineSpace k n ⊗ Y} (h : c ≫ snd _ _ = a)
    {R : Crystals (schemePoints (affineSpace k n ⊗ Y)) ⥤ Crystals (schemePoints Y)}
    (adj : Crystals.pull (schemeMap (snd (affineSpace k n) Y)) ⊣ R)
    {M : D ⥤ Crystals (schemePoints (affineSpace k n ⊗ Y))} {O : Over (Spec (.of k))}
    {o : O ⟶ affineSpace k n ⊗ Y} [IsOpenImmersion o.left]
    (hO : ∀ F, IsZero ((Crystals.pull (schemeMap o)).obj (M.obj F))) {ι : Type*}
    {B : ι → Over (Spec (.of k))} (b : ∀ i, B i ⟶ Y)
    (hB : ∀ i F, IsAcyclic (schemeMap (snd (affineSpace k n) (B i)))
      ((Crystals.pull (schemeMap (affineSpace k n ◁ b i))).obj (M.obj F)))
    (hx : ∀ x, x ∈ Set.range o.left ∨ x ∈ Set.range c.left ∨
      (∃ i, (snd (affineSpace k n) Y).left x ∈ Set.range (b i).left) ∧
        (snd (affineSpace k n) Y).left x ∉ Set.range a.left) :
    Nonempty (M ⋙ R ⋙ shiftFunctor _ (2 * n : ℤ) ≅
      (M ⋙ Crystals.pull (schemeMap c)) ⋙ extend a) := by
  have hc (x) : (snd (affineSpace k n) Y).left (c.left x) = a.left x :=
    congrArg (fun g : A ⟶ Y => g.left x) h
  obtain ⟨i⟩ := nonempty_cohomology_comp_pull_iso h adj (M := M) fun F K _ _ y y' hy hd => by
    obtain hy' | ⟨z, rfl⟩ := disjoint_or_exists_comp_eq o y
    · let t : ((algSpec (.of k)).obj (op (.of k K))).left := Classical.arbitrary (PrimeSpectrum K)
      obtain h | h | h := hx (y.left t)
      · exact (Set.disjoint_left.1 hy' ⟨t, rfl⟩ h).elim
      · exact (Set.disjoint_left.1 hd ⟨t, rfl⟩ h).elim
      · exact (h.2 ⟨y'.left t, congrArg (fun g : _ ⟶ Y => g.left t) hy⟩).elim
    · exact (isZero_pull_pull_iff z o).1 ((Crystals.pull (schemeMap z)).map_isZero (hO F))
  refine nonempty_iso_of_isSupportedOn a (fun F => ?_) (fun F => isSupportedOn_extend a _)
    (i ≪≫ (M ⋙ Crystals.pull (schemeMap c)).rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft _ (extendPullIso a).symm ≪≫ (Functor.associator _ _ _).symm)
  refine (IsSupportedOn a).le_shift (2 * n : ℤ) _ (isSupportedOn_obj_of_isAcyclic adj a (hO F) b
    (hB · F) fun x => (hx x).imp_right fun h => h.imp ?_ And.left)
  rintro ⟨t, rfl⟩
  exact ⟨t, (hc t).symm⟩

end SatakeTheory.Transforms
