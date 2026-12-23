import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartShifts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalChart
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.RightAdjoint
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.TwistedCrystal

/-!
# The direct image along an affine line over a smooth affine scheme

Crystals on a smooth affine scheme are complexes of modules over the operators. In these terms the
direct image along the affine line over the scheme is the direct image of complexes, shifted by two.

## Main definition and result

* `SatakeTheory.MainEquivalence.universalLinePoint`: the universal point of the line.
* `SatakeTheory.MainEquivalence.nonempty_lineImage_iso`: the direct image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Polynomial LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartComplex directImage directImageAdjunction
  isComplement_of_isUniversalArrowTo_lineBase isEquivalence_chartComplex
  nonempty_commShift_chartComplex nonempty_hoPull_chartComplex_iso)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours isEquivalence_stableColours

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The universal point of the affine line over an affine scheme. -/
def universalLinePoint (S : CommAlgCat.{u} k) :
    (timesFunctor (ofFunctor (coyoneda.obj (op S))) (forget (CommAlgCat.{u} k))).obj :=
  ⟨⟨CommAlgCat.of k S[X], CommAlgCat.ofHom (IsScalarTower.toAlgHom k S S[X])⟩,
    (Polynomial.X : S[X])⟩

omit [CharZero k] in
/-- The universal point of the affine line has a unique map to each point. -/
theorem nonempty_unique_universalLinePoint_hom (S : CommAlgCat.{u} k)
    (z : (timesFunctor (ofFunctor (coyoneda.obj (op S))) (forget (CommAlgCat.{u} k))).obj) :
    Nonempty (Unique (universalLinePoint S ⟶ z)) := by
  obtain ⟨⟨R, f⟩, r⟩ := z
  let f' : S ⟶ R := f
  let r' : R := r
  let g : CommAlgCat.of k S[X] ⟶ R := CommAlgCat.ofHom (aevalTower f'.hom r')
  refine ⟨⟨⟨⟨⟨g, ?_⟩, ?_⟩⟩, fun h => Subtype.ext (Subtype.ext (CommAlgCat.hom_ext
    (algHom_ext' ?_ ?_)))⟩⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun s => aevalTower_C f'.hom r' s)
  · exact aevalTower_X f'.hom r'
  · exact AlgHom.ext fun s => (congrArg (fun φ : S ⟶ R => φ.hom s) h.1.2).trans
      (aevalTower_C f'.hom r' s).symm
  · exact Eq.trans h.2 (aevalTower_X f'.hom r').symm

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The right adjoint of inverse image between affine schemes is the direct image of complexes of
modules over the operators. -/
theorem exists_adjunction_colourPullback {Y : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {y : Y.obj} {x : X.obj}
    [Algebra.Smooth k (Y.p.obj y)] [Algebra.Smooth k (X.p.obj x)] [(chartComplex y).IsEquivalence]
    [(chartComplex x).IsEquivalence] (g : x ⟶ F.obj y) {φ : X.p.obj x ⟶ Y.p.obj y}
    [hφ : X.p.IsHomLift φ g] :
    ∃ σ ρ, Nonempty (σ ⋙ chartComplex x ≅ chartComplex y ⋙ directImage φ.hom) ∧
      Nonempty (stableColours Y.deRham ⋙ ρ ≅ σ ⋙ stableColours X.deRham) ∧
        Nonempty (colourPullback (deRhamMap F) ⊣ ρ) := by
  obtain ⟨a⟩ := nonempty_hoPull_chartComplex_iso F g (φ := φ)
  obtain ⟨σ, ⟨adj⟩, b⟩ :=
    Functor.exists_adjunction_of_equivalence_symm a (directImageAdjunction φ.hom)
  obtain ⟨ρ, adj', c⟩ := Functor.exists_adjunction_of_equivalence
    (stableColoursIso (deRhamMap F)) adj
  exact ⟨σ, ρ, b, c, adj'⟩

/-- The direct image along lines over a prestack with a universal point. -/
theorem nonempty_lineImage_iso_of_isEquivalence {x : X.obj}
    {y : (timesFunctor X (forget (CommAlgCat.{u} k))).obj} [Algebra.Smooth k (X.p.obj x)]
    [Algebra.Smooth k ((timesFunctor X (forget (CommAlgCat.{u} k))).p.obj y)]
    [(chartComplex y).IsEquivalence] [(chartComplex x).IsEquivalence] (g : x ⟶ y.1)
    {φ : X.p.obj x ⟶ (timesFunctor X (forget (CommAlgCat.{u} k))).p.obj y}
    [hφ : X.p.IsHomLift φ g]
    (hcomp : ∀ {M N} (c : M ⟶ (colourPullback (deRhamMap
      (timesFunctorProj X (unionLine k).points))).obj N), (colourPullback _).IsUniversalArrowTo c →
        (colourPullback (deRhamMap (timesFunctorProj X (unionLine k).points))).IsComplement c)
    {R} (hR : (unionLine k).IsLineImage (X := X) R)
    {G : StableHomotopy (isStableCategory_qcoh
        (timesFunctor X (forget (CommAlgCat.{u} k))).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham)}
    (i : stableColours _ ⋙ R ≅ G ⋙ stableColours _) :
    Nonempty (G ⋙ chartComplex x ≅
      chartComplex y ⋙ directImage φ.hom ⋙ shiftFunctor _ (2 : ℤ)) := by
  obtain ⟨σ, ρ, ⟨b⟩, ⟨c⟩, ⟨adj⟩⟩ := exists_adjunction_colourPullback (y := y)
    (timesFunctorProj X (forget (CommAlgCat.{u} k))) g (hφ := hφ)
  obtain ⟨t⟩ := nonempty_tensorRight_lineImage_iso hR
  let V := tensorRight (R.obj (𝟙_ _))
  have : V.IsEquivalence := by
    have : (stableColours X.deRham ⋙ V).IsEquivalence := Functor.isEquivalence_of_iso t.symm
    exact Functor.isEquivalence_of_comp_left (stableColours X.deRham) V
  obtain ⟨r⟩ := nonempty_lineImage_iso_tensorRight hR hcomp adj
  let h : G ⋙ stableColours X.deRham ≅ (σ ⋙ shiftFunctor _ (2 : ℤ)) ⋙ stableColours X.deRham :=
    i.symm ≪≫ Functor.isoWhiskerLeft _ r ≪≫ (Functor.associator _ ρ V).symm ≪≫
      Functor.isoWhiskerRight c V ≪≫ Functor.associator σ _ V ≪≫ Functor.isoWhiskerLeft σ t ≪≫
        (Functor.associator σ _ _).symm
  obtain ⟨_⟩ := nonempty_commShift_chartComplex x
  exact ⟨Functor.isoWhiskerRight (Functor.fullyFaithfulCancelRight (stableColours X.deRham) h)
      (chartComplex x) ≪≫ Functor.associator σ _ _ ≪≫
        Functor.isoWhiskerLeft σ ((chartComplex x).commShiftIso (2 : ℤ)) ≪≫
          (Functor.associator σ _ _).symm ≪≫ Functor.isoWhiskerRight b (shiftFunctor _ (2 : ℤ)) ≪≫
            Functor.associator _ _ _⟩

/-- **The direct image along one line** over a smooth affine scheme. -/
theorem nonempty_lineImage_iso {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op S))).p.obj ⟨S, 𝟙 S⟩)]
    [Algebra.Smooth k ((timesFunctor (ofFunctor (coyoneda.obj (op S)))
      (forget (CommAlgCat.{u} k))).p.obj (universalLinePoint S))]
    {R : sheafColours
      (timesFunctor (ofFunctor (coyoneda.obj (op S))) (forget (CommAlgCat.{u} k))).deRham ⥤
        sheafColours (ofFunctor (coyoneda.obj (op S))).deRham} (hR : (unionLine k).IsLineImage R)
    {G : StableHomotopy (isStableCategory_qcoh
        (timesFunctor (ofFunctor (coyoneda.obj (op S))) (forget (CommAlgCat.{u} k))).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (ofFunctor (coyoneda.obj (op S))).deRham)}
    (i : toSheafColours _ ⋙ R ≅ G ⋙ toSheafColours _) :
    Nonempty (G ⋙ chartComplex (⟨S, 𝟙 S⟩ : (ofFunctor (coyoneda.obj (op S))).obj) ≅
      chartComplex (universalLinePoint S) ⋙ directImage (IsScalarTower.toAlgHom k S S[X]) ⋙
        shiftFunctor _ (2 : ℤ)) := by
  let x : (ofFunctor (coyoneda.obj (op S))).obj := ⟨S, 𝟙 S⟩
  have : (chartComplex x).IsEquivalence := isEquivalence_chartComplex fun y =>
    ⟨⟨⟨⟨y.2, Category.id_comp y.2⟩⟩, fun f => Subtype.ext ((Category.id_comp f.1).symm.trans f.2)⟩⟩
  have : (chartComplex (universalLinePoint S)).IsEquivalence :=
    isEquivalence_chartComplex (nonempty_unique_universalLinePoint_hom S)
  let f := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S S[X])
  let g : x ⟶ (universalLinePoint S).1 := ⟨f, rfl⟩
  have hg : (ofFunctor (coyoneda.obj (op S))).p.IsHomLift f g :=
    inferInstanceAs ((ofFunctor (coyoneda.obj (op S))).p.IsHomLift
      ((ofFunctor (coyoneda.obj (op S))).p.map g) g)
  exact nonempty_lineImage_iso_of_isEquivalence (y := universalLinePoint S) g (hφ := hg)
    (fun _ hc => isComplement_timesFunctorProj
      (fun _ => isComplement_of_isUniversalArrowTo_lineBase) hc) hR i

end SatakeTheory.MainEquivalence
