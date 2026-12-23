import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters

/-!
# Functors with kernels preserve colimits

A functor of sheaves with a kernel comes from a functor of infinity-categories that preserves small
colimits.  So it is exact and preserves coproducts.  As a functor of the kernel it is such a
functor, too.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.exists_preservesSmallColimits`: colimits.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_obj_iso`: values as functors of the kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y H : Prestack k}

/-- **Tensor products with a sheaf** come from a functor that preserves small colimits. -/
theorem exists_tensorRight_iso (K : sheafColours H) :
    ∃ F : (QCoh H : SSet.{u + 1}) ⟶ (QCoh H : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} F ∧
      Nonempty (toSheafColours H ⋙ tensorRight K ≅
        (hoFunctor.map F).toFunctor ⋙ toSheafColours H) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨K₀, hK⟩ := exists_fibreObj_eq (sheafTensor H) K.1 K.2
  obtain rfl : K = objColour K₀ := Subtype.ext hK.symm
  obtain ⟨T, hT⟩ := exists_tensorProduct (sheafTensor H)
  exact ⟨lift (𝟙 _) (SSet.const K₀) ≫ T, (preservesColimitsInEachVariable_qcoh_of_field
    (isCoCartesianFamily_moduleFamilyProj k) H hT).1 K₀,
      nonempty_tensorRight_iso (C := sheafTensor H) hT K₀⟩

/-- **Direct images** come from a functor that preserves small colimits. -/
theorem exists_directImage {b : H ⟶ Y} (hb : IsUniversallyLeftAdjointable b) :
    ∃ L : (QCoh H : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} L ∧
      ∃ η : toSheafColours H ⟶
          ((hoFunctor.map L).toFunctor ⋙ toSheafColours Y) ⋙ colourPullback b,
        ∀ M, (colourPullback b).IsUniversalArrowTo (η.app M) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨L, ⟨adj⟩⟩ := hb.exists_adjunction_underlyingPullback
    (underlyingQCat (sheafTensor H)).property (underlyingQCat (sheafTensor Y)).property
  let ν := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback b)
  let R : qcohHo.obj (.op H) ⥤ qcohHo.obj (.op Y) := (hoFunctor.map L.hom).toFunctor
  let η : toSheafColours H ⟶ (R ⋙ toSheafColours Y) ⋙ colourPullback b :=
    Functor.whiskerRight adj.homotopyCategoryAdjunction.unit (toSheafColours H) ≫
      Functor.whiskerLeft R ν.inv
  exact ⟨L.hom, fun _ _ _ _ hc => adj.mapsToColimit hc, η, fun M =>
    (isUniversalArrowTo_colourPullback_iff b _).2
      (adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit _)⟩

/-- Functors given by universal arrows, the second after a functor `P`. -/
theorem nonempty_iso_comp_of_isUniversalArrowTo {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] {G : C ⥤ D} {S J} {P : A ⥤ B} {U : B ⥤ D} {R : B ⥤ C}
    (s : S ≅ P ⋙ U) {η : S ⟶ J ⋙ G} (hη : ∀ M, G.IsUniversalArrowTo (η.app M)) {ζ : U ⟶ R ⋙ G}
    (hζ : ∀ M, G.IsUniversalArrowTo (ζ.app M)) : Nonempty (J ≅ P ⋙ R) := by
  obtain ⟨j, -⟩ := Functor.IsUniversalArrowTo.exists_natIso s hη (J' := P ⋙ R)
    (η' := Functor.whiskerLeft P ζ) fun M => hζ _
  exact ⟨j⟩

/-- **Functors with kernels preserve small colimits.** -/
theorem HasKernel.exists_preservesSmallColimits {a : H ⟶ X} {b : H ⟶ Y}
    {K : sheafColours H} {Φ : sheafColours X ⥤ sheafColours Y} (h : HasKernel a b K Φ)
    (hb : IsUniversallyLeftAdjointable b) :
    ∃ F : (QCoh X : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} F ∧
      Nonempty (toSheafColours X ⋙ Φ ≅ (hoFunctor.map F).toFunctor ⋙ toSheafColours Y) := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨T, hT, ⟨i⟩⟩ := exists_tensorRight_iso K
  obtain ⟨L, hL, ζ, hζ⟩ := exists_directImage hb
  refine ⟨underlyingPullback a ≫ T ≫ L, PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field a)
      (PresentableObj.preservesSmallColimits_comp hT hL), ?_⟩
  let s : toSheafColours X ⋙ colourPullback a ⋙ tensorRight K ≅
      (sheafPullback a ⋙ (hoFunctor.map T).toFunctor) ⋙ toSheafColours H :=
    Functor.isoWhiskerRight (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback a))
      (tensorRight K) ≪≫ Functor.isoWhiskerLeft (sheafPullback a) i
  let ηX : toSheafColours X ⋙ colourPullback a ⋙ tensorRight K ⟶
      (toSheafColours X ⋙ Φ) ⋙ colourPullback b := Functor.whiskerLeft (toSheafColours X) η
  obtain ⟨j⟩ := nonempty_iso_comp_of_isUniversalArrowTo s (η := ηX) (fun M => hη _) hζ
  have e : (hoFunctor.map (underlyingPullback a ≫ T ≫ L)).toFunctor =
      (sheafPullback a ⋙ (hoFunctor.map T).toFunctor) ⋙ (hoFunctor.map L).toFunctor := by
    rw [hoFunctor.map_comp, hoFunctor.map_comp]
    rfl
  rw [e]
  exact ⟨j⟩

/-- **The value at a sheaf is a functor of the kernel**, which has the pullback of the sheaf as its
kernel. -/
theorem HasKernel.nonempty_obj_iso {a : H ⟶ X} {b : H ⟶ Y} {K : sheafColours H}
    {Φ : sheafColours X ⥤ sheafColours Y} (hΦ : HasKernel a b K Φ) {A : sheafColours X}
    {Ψ : sheafColours H ⥤ sheafColours Y} (hΨ : HasKernel (𝟙 H) b ((colourPullback a).obj A) Ψ) :
    Nonempty (Φ.obj A ≅ Ψ.obj K) := by
  obtain ⟨η, hη⟩ := hΦ
  obtain ⟨ζ, hζ⟩ := hΨ
  let e : (colourPullback a).obj A ⊗ K ≅
      (colourPullback (𝟙 H)).obj K ⊗ (colourPullback a).obj A :=
    β_ _ _ ≪≫ whiskerRightIso (eqToIso (colourPullback_id_obj K).symm) _
  have h := (Functor.IsUniversalArrowTo.precomp_iff e.hom _).2 (hζ K)
  obtain ⟨d, hd⟩ := (hη A _).2 (e.hom ≫ ζ.app K)
  rw [← hd] at h
  have : IsIso d := (hη A).isIso_of_comp h
  exact ⟨asIso d⟩

end SatakeTheory.MainEquivalence

end
