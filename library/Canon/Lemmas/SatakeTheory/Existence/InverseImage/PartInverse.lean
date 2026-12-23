import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.ClosedInverse

/-!
# Inverse images of D-modules supported on a closed subscheme, on one codimension

Along a closed immersion of smooth schemes the derived inverse image of the direct image of a
quasi-coherent D-module is the module, shifted by the codimension of the part on which it lives.

## Main results

* `SatakeTheory.nonempty_comp_componentShift_iso`: componentwise shifts of complexes on one part.
* `SatakeTheory.nonempty_partInverse_iso`: the derived inverse image.
* `SatakeTheory.nonempty_partCrystal_iso`: the same for crystals.
-/

noncomputable section

universe w₁ w₂ u t

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands DerivedCategory
open ClassicalLanglands.SixOperations
open DerivedGeometry.SmoothCrystals (fromKFlat)

namespace SatakeTheory

section

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {ι : Type t}
  {W : ι → Opens X} [CompactSpace X] (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤) [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing (W i) R))]

/-- **On complexes that live on one part** the componentwise shift is the shift by its number. -/
theorem nonempty_comp_componentShift_iso (d : ι → ℤ) {C : Type*} [Category* C]
    {G : C ⥤ DerivedCategory (SheafOfModules.{u} R)} (i : ι)
    (hG : ∀ j ≠ i, ∀ c, IsZero ((restrictModules (W j) R).mapDerivedCategory.obj (G.obj c))) :
    Nonempty (G ⋙ componentShift R hdisj hcov d ≅ G ⋙ shiftFunctor _ (d i)) := by
  have := finite_nonempty_of_cover hdisj hcov
  refine ⟨(nonemptyPartsSplitFamily (R := R) hdisj hcov).natIso fun j => ?_⟩
  let r := (restrictModules (W j.1) R).mapDerivedCategory
  let a : (G ⋙ componentShift R hdisj hcov d) ⋙ r ≅ (G ⋙ r) ⋙ shiftFunctor _ (d j.1) :=
    Functor.isoWhiskerLeft G (componentShiftRestrictIso hdisj hcov d j.1 le_rfl)
  let b : (G ⋙ shiftFunctor _ (d i)) ⋙ r ≅ (G ⋙ r) ⋙ shiftFunctor _ (d i) :=
    Functor.isoWhiskerLeft G (r.commShiftIso (d i))
  by_cases h : j.1 = i
  · exact a ≪≫ eqToIso (congrArg (fun n => (G ⋙ r) ⋙ shiftFunctor _ n) (congrArg d h)) ≪≫ b.symm
  · have hz (n : ℤ) (c : C) : IsZero (((G ⋙ r) ⋙ shiftFunctor _ n).obj c) :=
      (shiftFunctor _ n).map_isZero (hG j.1 h c)
    exact a ≪≫ NatIso.ofComponents (fun c => (hz _ c).iso (hz _ c))
      (fun _ => (hz _ _).eq_of_tgt _ _) ≪≫ b.symm

end

section

variable {B S C B' S' : Type*} [Category* B] [Category* S] [Category* C] [Category* B']
  [Category* S'] [Abelian B] [Abelian S] [Abelian B'] [Abelian S'] [HasDerivedCategory B]
  [HasDerivedCategory S] [HasDerivedCategory B'] [HasDerivedCategory S'] (ι : B ⥤ S) [ι.Full]
  [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι] [PreservesFiniteColimits ι] (ι' : B' ⥤ S')
  [ι'.Additive] [PreservesFiniteLimits ι'] [PreservesFiniteColimits ι'] {push : S ⥤ S'}
  {d shr : DerivedCategory S' ⥤ DerivedCategory S} {L : DerivedCategory B' ⥤ DerivedCategory B}

/-- If `d`, followed by an equivalence that is the shift by `-c` on some objects, undoes `push`,
then a functor `L` of complexes in the subcategories that is `d` on the objects takes their direct
images to the objects, shifted by `c`. -/
theorem nonempty_iso_singleFunctor_of_comp {c m n : ℤ} (hn : c + n = m)
    {s s' : DerivedCategory S ⥤ DerivedCategory S} (i : s ⋙ s' ≅ 𝟭 _) (j : shr ≅ d ⋙ s)
    (κ : push ⋙ singleFunctor S' m ⋙ shr ≅ singleFunctor S m)
    (β : singleFunctor B' m ⋙ ι'.mapDerivedCategory ⋙ d ≅
      singleFunctor B' m ⋙ L ⋙ ι.mapDerivedCategory)
    {F : C ⥤ B} {F' : C ⥤ B'} (θ : F ⋙ ι ⋙ push ≅ F' ⋙ ι')
    (σ : (F ⋙ ι ⋙ singleFunctor S m) ⋙ s' ≅ (F ⋙ ι ⋙ singleFunctor S m) ⋙ shiftFunctor _ c) :
    Nonempty (F' ⋙ singleFunctor B' m ⋙ L ≅ F ⋙ singleFunctor B n) := by
  let d' : d ≅ shr ⋙ s' := d.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft d i.symm ≪≫
    Functor.isoWhiskerRight j.symm s'
  let e : (F' ⋙ singleFunctor B' m ⋙ L) ⋙ ι.mapDerivedCategory ≅ F ⋙ ι ⋙ singleFunctor S n :=
    Functor.isoWhiskerLeft F' β.symm ≪≫
    Functor.isoWhiskerLeft F' (Functor.isoWhiskerRight (ι'.mapDerivedCategorySingleFunctor m) d) ≪≫
    Functor.isoWhiskerRight θ.symm (singleFunctor S' m ⋙ d) ≪≫
    Functor.isoWhiskerLeft (F ⋙ ι ⋙ push ⋙ singleFunctor S' m) d' ≪≫
    Functor.isoWhiskerLeft (F ⋙ ι) (Functor.isoWhiskerRight κ s') ≪≫ σ ≪≫
    Functor.isoWhiskerLeft (F ⋙ ι) ((singleFunctors S).shiftIso c n m hn)
  exact nonempty_iso_singleFunctor_of_mapDerivedCategory ι e

end

/-- Isomorphic composites agree on single objects. -/
theorem nonempty_obj_iso_of_const {A B C A' B' D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* A'] [Category* B'] [Category* D] {K : A ⥤ B} {E : B ⥤ C} {H : C ⥤ D} {K' : A' ⥤ B'}
    {E' : B' ⥤ D} {N : A} {M : A'} (θ : (Functor.const (Discrete PUnit.{1})).obj N ⋙ K ⋙ E ⋙ H ≅
      (Functor.const (Discrete PUnit.{1})).obj M ⋙ K' ⋙ E') {y : C} (a : y ≅ E.obj (K.obj N)) :
    Nonempty (H.obj y ≅ E'.obj (K'.obj M)) :=
  ⟨H.mapIso a ≪≫ θ.app ⟨⟨⟩⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [HasDerivedCategory.{w₁} (DModule X)] [HasDerivedCategory.{w₂} (DModule Y)] {p : ℕ × ℕ} {m n : ℤ}
  (hn : (p.2 : ℤ) - p.1 + n = m) (W : MorphismProperty (isKFlatDModuleComplex Y).FullSubcategory)
  [(fromKFlat Y ⋙ Q).IsLocalization W] {C : Type*} [Category* C] {F : C ⥤ DModule X}
  {F' : C ⥤ DModule Y} (hF : ∀ c (V : X.left.Opens), Disjoint V (dimensionPairLocus g p) →
    IsZeroOn (F.obj c).obj V)
  (θ : F ⋙ (isQuasicoherentDModule X).ι ⋙ pushforwardDModule g ≅
    F' ⋙ (isQuasicoherentDModule Y).ι)

include hn W hF θ

/-- **The inverse image of a direct image** along a closed immersion is the module, shifted by the
codimension of the part on which it lives. -/
theorem nonempty_partInverse_iso {L : DerivedCategory (DModule Y) ⥤ DerivedCategory (DModule X)}
    (e : (fromKFlat Y ⋙ Q) ⋙ L ≅ transferKFlat g ⋙ fromKFlat X ⋙ Q) :
    Nonempty (F' ⋙ singleFunctor _ m ⋙ L ≅ F ⋙ singleFunctor _ n) := by
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus g p) (differentialOperatorSheaf X)))
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  obtain ⟨β⟩ := nonempty_derivedInverseImage_iso g W e (singleFunctor _ m) m
  obtain ⟨κ⟩ := nonempty_pushforwardDModule_shriekPullback_iso g m
  let δ (q : ℕ × ℕ) : ℤ := q.1 - q.2
  let s := componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus g)
    (iSup_dimensionPairLocus g)
  let i : s δ ⋙ s (-δ) ≅ 𝟭 _ := componentShiftAddIso _ _ δ (-δ) ≪≫
    componentShiftCongr _ _ (fun q _ => add_neg_cancel (δ q)) ≪≫ componentShiftZeroIso _ _
  obtain ⟨σ⟩ := nonempty_comp_componentShift_iso (pairwise_disjoint_dimensionPairLocus g)
    (iSup_dimensionPairLocus g) (-δ)
    (G := F ⋙ (isQuasicoherentDModule X).ι ⋙ singleFunctor _ m) p fun q hq c => by
      have h : Disjoint (dimensionPairLocus g q) (dimensionPairLocus g p) :=
        disjoint_iff.2 (pairwise_disjoint_dimensionPairLocus g hq)
      exact ((singleFunctor _ m).map_isZero
        (LanglandsSatake.isZero_restrictModules_of_isZeroOn (hF c _ h))).of_iso
          (((restrictModules (dimensionPairLocus g q)
            (differentialOperatorSheaf X)).mapDerivedCategorySingleFunctor m).app (F.obj c).obj)
  exact nonempty_iso_singleFunctor_of_comp (isQuasicoherentDModule X).ι (isQuasicoherentDModule Y).ι
    (by rw [← hn]; simp [δ]) i (Iso.refl _) κ β θ σ

/-- **Restriction of the crystal of a direct image.**  Let `E` and `E'` read complexes of D-modules
on `X` and on `Y` as crystals, and `H` the pullback of crystals.  Then `H` takes the crystal of the
direct image of a module to that of the module, shifted by the codimension of the part on which it
lives. -/
theorem nonempty_partCrystal_iso {CX CY : Type*} [Category* CX] [Category* CY]
    {E : DerivedCategory (DModule X) ⥤ CX} [E.IsEquivalence]
    {E' : DerivedCategory (DModule Y) ⥤ CY} {H : CY ⥤ CX}
    (i : transferKFlat g ⋙ (fromKFlat X ⋙ Q) ⋙ E ≅ ((fromKFlat Y ⋙ Q) ⋙ E') ⋙ H) :
    Nonempty (F' ⋙ singleFunctor _ m ⋙ E' ⋙ H ≅ F ⋙ singleFunctor _ n ⋙ E) := by
  obtain ⟨e⟩ := nonempty_partInverse_iso g hn W hF θ (L := E' ⋙ H ⋙ E.inv)
    (Functor.isoWhiskerRight i.symm E.inv ≪≫
      Functor.isoWhiskerLeft (transferKFlat g ⋙ fromKFlat X ⋙ Q) E.asEquivalence.unitIso.symm)
  exact ⟨Functor.isoWhiskerLeft (F' ⋙ singleFunctor _ m ⋙ E' ⋙ H)
    E.asEquivalence.counitIso.symm ≪≫ Functor.isoWhiskerRight e E⟩

omit hF θ in
/-- The crystal of the direct image of one module. -/
theorem nonempty_partCrystal_obj_iso {CX CY : Type*} [Category* CX] [Category* CY]
    {E : DerivedCategory (DModule X) ⥤ CX} [E.IsEquivalence]
    {E' : DerivedCategory (DModule Y) ⥤ CY} {H : CY ⥤ CX}
    (i : transferKFlat g ⋙ (fromKFlat X ⋙ Q) ⋙ E ≅ ((fromKFlat Y ⋙ Q) ⋙ E') ⋙ H)
    {M : DModule X} (hM : ∀ V : X.left.Opens, Disjoint V (dimensionPairLocus g p) →
      IsZeroOn M.obj V) {N : DModule Y} (hN : Nonempty (N.obj ≅ (pushforwardDModule g).obj M.obj))
    {y : CY} (a : y ≅ E'.obj ((singleFunctor _ m).obj N)) :
    Nonempty (H.obj y ≅ E.obj ((singleFunctor _ n).obj M)) := by
  let J := Discrete PUnit.{1}
  obtain ⟨θ⟩ := nonempty_partCrystal_iso g hn W (F := (Functor.const J).obj M)
    (F' := (Functor.const J).obj N) (fun _ => hM)
    (Functor.constComp J M ((isQuasicoherentDModule X).ι ⋙ pushforwardDModule g) ≪≫
      (Functor.const J).mapIso hN.some.symm ≪≫
      (Functor.constComp J N (isQuasicoherentDModule Y).ι).symm) i
  exact nonempty_obj_iso_of_const θ a

end SatakeTheory
