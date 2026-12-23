import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImageFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ImmersedParts

/-!
# Extension by zero of crystals on a locally closed part

Crystals on a locally closed part of a scheme are the same as crystals on the scheme that are
supported on it.  Direct images along proper maps of such extensions by zero are extensions of direct
images.  So they do not depend on the proper scheme that contains the part.

## Main definitions and results

* `SatakeTheory.Transforms.extend`: extension by zero.
* `SatakeTheory.Transforms.nonempty_extend_comp_iso`: direct images.
* `SatakeTheory.Transforms.nonempty_extend_comp_iso_of_comp_eq`: independence of the scheme.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme IsProper IsSeparated IsImmersion IsOpenImmersion
  IsClosedImmersion QuasiCompact LocallyOfFiniteType algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {D : Type*} [Category* D]

omit [CharZero k] in
/-- A point over a field off a locally closed part lies in a locally closed part that is disjoint
from it. -/
theorem exists_isImmersion_of_disjoint {A Y : Over (Spec (.of k))} (a : A ⟶ Y) [IsImmersion a.left]
    {K : Type u} [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y)
    (h : Disjoint (Set.range y.left) (Set.range a.left)) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ Y) (y' : _ ⟶ Z), IsImmersion i.left ∧ y' ≫ i = y ∧
      Disjoint (Set.range i.left) (Set.range a.left) := by
  let x := y.left (Classical.arbitrary (PrimeSpectrum K))
  have : Subsingleton ((algSpec (.of k)).obj (op (.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hx : Set.range y.left = {x} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨_, rfl⟩)
    rintro _ ⟨z, rfl⟩
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hx, Set.disjoint_singleton_left] at h
  by_cases hc : x ∈ closure (Set.range a.left)
  · let Z : Over (Spec (.of k)) := Over.mk (y.left.imageι ≫ Y.hom)
    let i : Z ⟶ Y := Over.homMk y.left.imageι
    let y' : (algSpec (.of k)).obj (op (.of k K)) ⟶ Z := Over.homMk y.left.toImage
    have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion y.left.imageι)
    have : AlgebraicGeometry.IsNoetherian ((algSpec (.of k)).obj (op (.of k K))).left :=
      inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of K)))
    refine ⟨Z, i, y', inferInstance, Over.OverMorphism.ext y.left.toImage_imageι, ?_⟩
    have h₁ : Disjoint (coborder (Set.range a.left)) (Set.range y.left) := by
      rw [hx, Set.disjoint_singleton_right]
      exact fun h' => h' ⟨hc, h⟩
    refine (Disjoint.mono subset_coborder ?_
      (h₁.closure_right a.left.isLocallyClosed_range.isOpen_coborder)).symm
    exact ((Scheme.IdealSheafData.range_subschemeι _).trans y.left.support_ker).le
  · let U : Y.left.Opens := ⟨(closure (Set.range a.left))ᶜ, isClosed_closure.isOpen_compl⟩
    let i : Over.mk (U.ι ≫ Y.hom) ⟶ Y := Over.homMk U.ι
    have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
    have hU : Set.range i.left = U := U.range_ι
    obtain ⟨y', hy'⟩ := (disjoint_or_exists_comp_eq i y).resolve_left (by
      rw [hx, hU, Set.disjoint_singleton_left, not_not]
      exact hc)
    refine ⟨_, i, y', inferInstance, hy', ?_⟩
    rw [hU]
    exact Set.disjoint_compl_left_iff_subset.2 subset_closure

section Extension

variable {A Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] (a : A ⟶ Y) [IsImmersion a.left]

/-- **Extension by zero** of crystals on a locally closed part. -/
def extend : Crystals (schemePoints A) ⥤ Crystals (schemePoints Y) :=
  have := isEquivalence_pull_of_isImmersion a
  ((IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a)).inv ⋙ (IsSupportedOn a).ι

theorem isSupportedOn_extend (M : Crystals (schemePoints A)) : IsSupportedOn a ((extend a).obj M) :=
  have := isEquivalence_pull_of_isImmersion a
  (((IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a)).inv.obj M).2

/-- Extensions by zero restrict to the given crystal. -/
def extendPullIso : extend a ⋙ Crystals.pull (schemeMap a) ≅ 𝟭 _ :=
  have := isEquivalence_pull_of_isImmersion a
  ((IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a)).asEquivalence.counitIso

variable {a} in
/-- Functors on crystals supported on a locally closed part, as functors of the restrictions. -/
theorem nonempty_extend_comp_iso_of_supported {C : Type*} [Category* C]
    {F : Crystals (schemePoints Y) ⥤ C} {G : Crystals (schemePoints A) ⥤ C}
    (e : (IsSupportedOn a).ι ⋙ F ≅ (IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a) ⋙ G) :
    Nonempty (extend a ⋙ F ≅ G) :=
  have := isEquivalence_pull_of_isImmersion a
  ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft
    ((IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a)).inv e ≪≫
      (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ extendPullIso a) G ≪≫ G.leftUnitor⟩

/-- Crystals supported on a locally closed part are determined by their restrictions to it. -/
theorem nonempty_iso_of_isSupportedOn {M N : D ⥤ Crystals (schemePoints Y)}
    (hM : ∀ F, IsSupportedOn a (M.obj F)) (hN : ∀ F, IsSupportedOn a (N.obj F))
    (e : M ⋙ Crystals.pull (schemeMap a) ≅ N ⋙ Crystals.pull (schemeMap a)) : Nonempty (M ≅ N) := by
  have := isEquivalence_pull_of_isImmersion a
  let Φ := (IsSupportedOn a).ι ⋙ Crystals.pull (schemeMap a)
  let e' : (IsSupportedOn a).lift M hM ⋙ Φ ≅ (IsSupportedOn a).lift N hN ⋙ Φ := e
  exact ⟨Functor.isoWhiskerRight
    (((Functor.FullyFaithful.ofFullyFaithful Φ).whiskeringRight D).preimageIso e')
      (IsSupportedOn a).ι⟩

end Extension

section Images

variable {A B E Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] {p : E ⟶ Y} [IsProper p.left] {b : B ⟶ Y} [IsImmersion b.left] {c : A ⟶ E}
  {q : A ⟶ B} (h : c ≫ p = q ≫ b)
  {L : Crystals (schemePoints E) ⥤ Crystals (schemePoints Y)}
  (adj : L ⊣ Crystals.pull (schemeMap p))

include h adj

/-- **Supports of direct images.** -/
theorem isSupportedOn_obj_of_isProper {R : Crystals (schemePoints E)} (hR : IsSupportedOn c R) :
    IsSupportedOn b (L.obj R) := by
  intro K _ _ y hy
  obtain ⟨Z, i, y', hi, rfl, hZ⟩ := exists_isImmersion_of_disjoint b y hy
  have sq := IsPullback.of_hasPullback p i
  have : IsImmersion (pullback.fst p i).left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (sq.map (Over.forget _)).flip hi
  have : LocallyOfFiniteType E.hom := Over.w p ▸ inferInstance
  have : LocallyOfFiniteType (pullback p i).hom := Over.w (pullback.fst p i) ▸ inferInstance
  obtain ⟨ζ, hζ⟩ := IsDirectImage.baseChange ⟨_, adj.isUniversalArrowTo_unit R⟩
    (hasDirectImages_schemeMap p) (isCartesian_schemeMap sq)
  have h₀ : IsZero ((Crystals.pull (schemeMap (pullback.fst p i))).obj R) :=
    isZero_of_forall_point fun K _ _ z => (isZero_pull_pull_iff _ _).2 (hR K _ (by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      have hs : (z ≫ pullback.fst p i) ≫ p = (z ≫ pullback.snd p i) ≫ i := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      exact Set.disjoint_left.1 hZ ⟨(z ≫ pullback.snd p i).left s, rfl⟩ ⟨q.left t,
        (congrArg (fun f : A ⟶ Y => f.left t) h).symm.trans ((congrArg p.left ht).trans
          (congrArg (fun f : _ ⟶ Y => f.left s) hs))⟩))
  exact (isZero_pull_pull_iff y' i).1 ((Crystals.pull (schemeMap y')).map_isZero
    ((IsZero.iff_id_eq_zero _).2 ((hζ _).1 (h₀.eq_of_src _ _))))

/-- **Restrictions of direct images.** -/
theorem nonempty_comp_pull_iso [IsImmersion c.left] [IsProper q.left]
    {L' : Crystals (schemePoints A) ⥤ Crystals (schemePoints B)}
    (adj' : L' ⊣ Crystals.pull (schemeMap q)) {R : D ⥤ Crystals (schemePoints E)}
    (hR : ∀ F (K : Type u) [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ E)
      (y' : _ ⟶ B), y' ≫ b = y ≫ p → Disjoint (Set.range y.left) (Set.range c.left) →
        IsZero ((Crystals.pull (schemeMap y)).obj (R.obj F))) :
    Nonempty (R ⋙ L ⋙ Crystals.pull (schemeMap b) ≅
      R ⋙ Crystals.pull (schemeMap c) ⋙ L') := by
  let t := pullback.fst p b
  let p' := pullback.snd p b
  let c' : A ⟶ pullback p b := pullback.lift c q h
  have sq := IsPullback.of_hasPullback p b
  have sq' := sq.map (Over.forget _)
  have : IsImmersion t.left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) sq'.flip ‹IsImmersion b.left›
  have : IsProper p'.left :=
    MorphismProperty.of_isPullback (P := @IsProper) sq' ‹IsProper p.left›
  have hc : c' ≫ t = c := pullback.lift_fst _ _ _
  have hq : c' ≫ p' = q := pullback.lift_snd _ _ _
  have : IsImmersion (c'.left ≫ t.left) := by
    rwa [← Over.comp_left, hc]
  have : IsImmersion c'.left := .of_comp _ t.left
  have : IsProper (c'.left ≫ p'.left) := by
    rwa [← Over.comp_left, hq]
  have : IsProper c'.left := .of_comp _ p'.left
  have : IsClosedImmersion c'.left := .of_isPreimmersion _ c'.left.isClosedMap.isClosed_range
  have : LocallyOfFiniteType B.hom := Over.w b ▸ inferInstance
  have : IsSeparated B.hom := Over.w b ▸ inferInstance
  have : QuasiCompact B.hom := quasiCompact_hom_of_isImmersion b
  have : LocallyOfFiniteType (pullback p b).hom := Over.w p' ▸ inferInstance
  have : IsSeparated (pullback p b).hom := Over.w p' ▸ inferInstance
  have : QuasiCompact (pullback p b).hom := Over.w p' ▸ inferInstance
  have := (hasDirectImages_schemeMap p').isRightAdjoint_pull
  have := (hasDirectImages_schemeMap c').isRightAdjoint_pull
  let a₁ := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap p'))
  let a₂ := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap c'))
  obtain ⟨i₁⟩ := (hasDirectImages_schemeMap p).nonempty_iso (isCartesian_schemeMap sq) adj a₁
  let ε : (R ⋙ Crystals.pull (schemeMap t)) ⋙ Crystals.pull (schemeMap c') ⋙
    (Crystals.pull (schemeMap c')).leftAdjoint ⟶ R ⋙ Crystals.pull (schemeMap t) :=
      Functor.whiskerLeft (R ⋙ Crystals.pull (schemeMap t)) a₂.counit
  have hε (F) : IsIso (ε.app F) := by
    refine isIso_counit_app_of_isSupportedOn a₂ fun K _ _ y hy =>
      (isZero_pull_pull_iff y t).2 (hR F K (y ≫ t) (y ≫ p') ?_ ?_)
    · rw [Category.assoc, Category.assoc, pullback.condition]
    · have := Set.disjoint_image_of_injective t.left.isEmbedding.injective hy
      rw [← Set.range_comp, ← Set.range_comp] at this
      exact hc ▸ this
  have := NatIso.isIso_of_isIso_app ε
  exact ⟨Functor.isoWhiskerLeft R i₁ ≪≫ Functor.isoWhiskerRight (asIso ε).symm
    (Crystals.pull (schemeMap p')).leftAdjoint ≪≫ Functor.isoWhiskerLeft R
      (Functor.isoWhiskerRight (pullComp c' t ≪≫ eqToIso (by rw [hc]))
        ((Crystals.pull (schemeMap c')).leftAdjoint ⋙ (Crystals.pull (schemeMap p')).leftAdjoint) ≪≫
      Functor.isoWhiskerLeft (Crystals.pull (schemeMap c)) (pushComp hq a₂ a₁ adj'))⟩

/-- **Direct images of extensions by zero** are extensions of direct images. -/
theorem nonempty_extend_comp_iso [LocallyOfFiniteType E.hom] [QuasiCompact E.hom]
    [IsSeparated E.hom] [IsImmersion c.left] [IsProper q.left]
    {L' : Crystals (schemePoints A) ⥤ Crystals (schemePoints B)}
    (adj' : L' ⊣ Crystals.pull (schemeMap q)) : Nonempty (extend c ⋙ L ≅ L' ⋙ extend b) := by
  obtain ⟨i⟩ := nonempty_comp_pull_iso h adj adj' (R := extend c) fun _ K _ _ y _ _ =>
    isSupportedOn_extend c _ K y
  exact nonempty_iso_of_isSupportedOn b (fun _ => isSupportedOn_obj_of_isProper h adj
    (isSupportedOn_extend c _)) (fun _ => isSupportedOn_extend b _)
    (i ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (extendPullIso c) L' ≪≫
      L'.leftUnitor ≪≫ L'.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L' (extendPullIso b).symm)

end Images

section Independence

variable {A E Y : Over (Spec (.of k))} [LocallyOfFiniteType E.hom] [QuasiCompact E.hom]
  [IsSeparated E.hom] {p : E ⟶ Y} [IsProper p.left]

/-- Direct images of extensions by zero from a part that is mapped isomorphically. -/
theorem nonempty_extend_comp_iso_extend [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] {a : A ⟶ Y} [IsImmersion a.left] {c : A ⟶ E} [IsImmersion c.left]
    (h : c ≫ p = a) {L : Crystals (schemePoints E) ⥤ Crystals (schemePoints Y)}
    (adj : L ⊣ Crystals.pull (schemeMap p)) : Nonempty (extend c ⋙ L ≅ extend a) := by
  obtain ⟨i⟩ := nonempty_id_adjunction A
  have : IsProper (𝟙 A : A ⟶ A).left := inferInstanceAs (IsProper (𝟙 A.left))
  obtain ⟨j⟩ := nonempty_extend_comp_iso (h.trans (Category.id_comp a).symm) adj i
  exact ⟨j ≪≫ (extend a).leftUnitor⟩

/-- **Direct images of extensions by zero** do not depend on the proper scheme. -/
theorem nonempty_extend_comp_iso_of_comp_eq {E' : Over (Spec (.of k))} [LocallyOfFiniteType E'.hom]
    [QuasiCompact E'.hom] [IsSeparated E'.hom] {q : E' ⟶ Y} [IsProper q.left] {a : A ⟶ E}
    [IsImmersion a.left] {b : A ⟶ E'} [IsImmersion b.left] (h : a ≫ p = b ≫ q)
    {L : Crystals (schemePoints E) ⥤ Crystals (schemePoints Y)}
    (adj : L ⊣ Crystals.pull (schemeMap p))
    {L' : Crystals (schemePoints E') ⥤ Crystals (schemePoints Y)}
    (adj' : L' ⊣ Crystals.pull (schemeMap q)) : Nonempty (extend a ⋙ L ≅ extend b ⋙ L') := by
  let f := pullback.fst p q
  let g := pullback.snd p q
  let c : A ⟶ pullback p q := pullback.lift a b h
  have sq := (IsPullback.of_hasPullback p q).map (Over.forget _)
  have : IsProper f.left := MorphismProperty.of_isPullback (P := @IsProper) sq.flip ‹IsProper q.left›
  have : IsProper g.left := MorphismProperty.of_isPullback (P := @IsProper) sq ‹IsProper p.left›
  have hf : c ≫ f = a := pullback.lift_fst _ _ _
  have hg : c ≫ g = b := pullback.lift_snd _ _ _
  have : IsImmersion (c.left ≫ f.left) := by
    rwa [← Over.comp_left, hf]
  have : IsImmersion c.left := .of_comp _ f.left
  have : LocallyOfFiniteType (pullback p q).hom := Over.w f ▸ inferInstance
  have : QuasiCompact (pullback p q).hom := Over.w f ▸ inferInstance
  have : IsSeparated (pullback p q).hom := Over.w f ▸ inferInstance
  have := (hasDirectImages_schemeMap f).isRightAdjoint_pull
  have := (hasDirectImages_schemeMap g).isRightAdjoint_pull
  let F := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap f))
  let G := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap g))
  obtain ⟨i⟩ := nonempty_extend_comp_iso_extend hf F
  obtain ⟨j⟩ := nonempty_extend_comp_iso_extend hg G
  exact ⟨Functor.isoWhiskerRight i.symm L ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (extend c) (pushComp pullback.condition F adj
      ((G.comp adj').ofNatIsoRight (pullComp g q))) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight j L'⟩

end Independence

end SatakeTheory.Transforms
