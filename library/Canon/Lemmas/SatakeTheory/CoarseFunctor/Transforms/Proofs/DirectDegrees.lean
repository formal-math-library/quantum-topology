import Canon.Lemmas.LanglandsSatake.Exact.ProductSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ClosedParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.StrataDegrees

/-!
# Direct images raise the degrees of crystals by a bounded number

Let `Γ` be a closed subscheme of a smooth scheme.  Direct images of crystals along the projections
`S × Γ → S` raise degrees by at most a constant, and the constant serves for all smooth affine
schemes `S`.

## Main results

* `SatakeTheory.Transforms.Crystals.IsLE.of_isDirectImage`: direct images along smooth maps.
* `SatakeTheory.Transforms.Crystals.exists_forall_isLE_of_isDirectImage`: projections.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open AlgebraicGeometry (Spec Scheme algSpec IsOpenImmersion IsSeparated QuasiCompact
  IsClosedImmersion)
open scoped AlgebraicGeometry

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images along a composition** are direct images of direct images. -/
theorem IsDirectImage.of_comp {X Y Z : ClassicalPrestack k}
    {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {M : Crystals X} {V : Crystals Y} {U : Crystals Z} (h : IsDirectImage f M V)
    (h' : IsDirectImage (f.comp g) M U) : IsDirectImage g V U := by
  obtain ⟨η, hη⟩ := h
  rw [IsDirectImage, Crystals.pull_comp] at h'
  obtain ⟨ζ, hζ⟩ := h'
  obtain ⟨θ, rfl⟩ := (hη _).2 ζ
  exact ⟨θ, (hη.comp_iff θ).1 hζ⟩

namespace Crystals

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Direct images along smooth maps** to affine schemes preserve bounds. -/
theorem IsLE.of_isDirectImage {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {Y : Over (Spec (.of k))}
    [IsSeparated Y.hom] (f : Y ⟶ (algSpec (.of k)).obj (op S)) [AlgebraicGeometry.Smooth f.left]
    {M : Crystals (schemePoints Y)} {V : Crystals (affinePoints S)}
    (h : IsDirectImage (schemeMap f) M V) {n : ℤ} (hM : M.IsLE n) : V.IsLE n := by
  obtain ⟨η, hη⟩ := h
  have hS : AlgebraicGeometry.Smooth ((algSpec (.of k)).obj (op S)).hom :=
    (smooth_iff_algSpec S).1 ‹_›
  have : AlgebraicGeometry.Smooth Y.hom := by
    rw [← Over.w f]
    infer_instance
  obtain ⟨Λ, R, ι, ha, t, hι, -, ht⟩ := exists_tStructure_schemePoints Y
  obtain ⟨t', ht'⟩ := exists_tStructure_affinePoints S
  refine (ht' n V).1.1 ((t'.isLE_iff_orthogonal n (n + 1) rfl V).2 fun W g hW => (hη W).1 ?_).le
  let T := Crystals.toStable (schemePoints Y)
  have h₁ : t.IsLE (T.obj M) n := ⟨(ht n _).1.2 fun l =>
    (DerivedCategory.isLE_iff _ n).1 (hM (schemePoint (ι l)))⟩
  have h₂ : t.IsGE (T.obj ((Crystals.pull (schemeMap f)).obj W)) (n + 1) := by
    refine ⟨(ht (n + 1) _).2.2 fun l i hi => ?_⟩
    have h0 := (DerivedCategory.isGE_iff _ _).1 ((ht' (n + 1) W).2.1 hW.ge) i hi
    obtain ⟨φ, hφ⟩ := exists_hom_algSpec (ι l ≫ f)
    have hs : AlgebraicGeometry.Smooth ((algSpec (.of k)).map φ.op).left := by
      rw [hφ, Over.comp_left]
      infer_instance
    let m : universalPoint S ⟶ (schemeMap f).obj (schemePoint (ι l)) :=
      ⟨φ, (Category.comp_id _).trans hφ⟩
    have hm : (imageMap (schemeMap f) m).hom.toRingHom.Smooth :=
      (congrArg (fun φ : S ⟶ R l => φ.hom.toRingHom.Smooth) (Category.comp_id φ)).mpr
        ((AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).1 hs)
    obtain ⟨e⟩ := nonempty_chartCohomology_pull (schemeMap f) m hm i
    let := (imageMap (schemeMap f) m).hom.toRingHom.toAlgebra
    have : IsScalarTower k ((affinePoints S).p.obj (universalPoint S))
        ((schemePoints Y).p.obj (schemePoint (ι l))) :=
      .of_algebraMap_eq fun c => ((imageMap (schemeMap f) m).hom.commutes c).symm
    exact ((SmoothCrystals.inverseImage k ((affinePoints S).p.obj (universalPoint S))
      ((schemePoints Y).p.obj (schemePoint (ι l)))).map_isZero h0).of_iso (e.symm.app W)
  refine T.map_injective ?_
  dsimp only
  rw [Functor.map_comp, Functor.map_comp, Functor.map_zero, Functor.map_zero, comp_zero]
  exact t.zero_of_isLE_of_isGE _ n (n + 1) (lt_add_one n) h₁ h₂

/-- **Direct images along the projection from a product** with a closed part of a smooth scheme
raise degrees by a bounded number. -/
theorem exists_forall_isLE_of_isDirectImage {Γ D : Over (Spec (.of k))} (i : Γ ⟶ D)
    [IsClosedImmersion i.left] [AlgebraicGeometry.Smooth D.hom] [IsSeparated D.hom]
    [QuasiCompact D.hom] : ∃ c : ℕ, ∀ {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
      {P : Crystals (schemePoints ((algSpec (.of k)).obj (op S) ⨯ Γ))}
      {V : Crystals (affinePoints S)} (_ : IsDirectImage (schemeMap prod.fst) P V) {a : ℤ},
      P.IsLE a → V.IsLE (a + c) := by
  obtain ⟨c, hc⟩ := exists_forall_isLE_of_isClosedImmersion i
  refine ⟨c, fun {S} _ {P V} h {a} hP => ?_⟩
  let T := (algSpec (.of k)).obj (op S)
  let j : T ⨯ Γ ⟶ T ⨯ D := prod.map (𝟙 T) i
  have hj : IsPullback j prod.snd prod.snd i := LanglandsSatake.isPullback_prod_map_id T i
  have : IsClosedImmersion j.left :=
    MorphismProperty.of_isPullback (hj.map (Over.forget _)).flip ‹_›
  have hT : IsPullback (prod.fst : T ⨯ D ⟶ T).left (prod.snd : T ⨯ D ⟶ D).left
      T.hom D.hom :=
    Over.isPullback_of_binaryFan_isLimit (.mk prod.fst prod.snd) (prodIsProd T D)
  have h₁ : AlgebraicGeometry.Smooth (prod.fst : T ⨯ D ⟶ T).left :=
    MorphismProperty.of_isPullback hT.flip ‹_›
  have h₂ : IsSeparated (prod.fst : T ⨯ D ⟶ T).left := MorphismProperty.of_isPullback hT.flip ‹_›
  have h₃ : QuasiCompact (prod.fst : T ⨯ D ⟶ T).left := MorphismProperty.of_isPullback hT.flip ‹_›
  have hS : AlgebraicGeometry.Smooth T.hom := (smooth_iff_algSpec S).1 ‹_›
  have h₄ : AlgebraicGeometry.Smooth (prod.snd : T ⨯ D ⟶ D).left :=
    MorphismProperty.of_isPullback hT ‹_›
  have : AlgebraicGeometry.IsAffineHom T.hom :=
    inferInstanceAs (AlgebraicGeometry.IsAffineHom (Spec.map _))
  have h₅ : AlgebraicGeometry.Smooth (T ⨯ D).hom := by
    rw [← Over.w prod.fst]
    infer_instance
  have h₆ : IsSeparated (T ⨯ D).hom := by
    rw [← Over.w prod.fst]
    infer_instance
  have h₇ : QuasiCompact (T ⨯ D).hom := by
    rw [← Over.w prod.fst]
    infer_instance
  have hj' : HasDirectImages (schemeMap j) := hasDirectImages_schemeMap j
  obtain ⟨Q, _, hQ⟩ := hj'.exists_isPushed (Algebra.ofId k (End P))
  have hQ := hQ.isDirectImage
  have hf : (schemeMap j).comp (schemeMap prod.fst) = schemeMap prod.fst :=
    (schemeMap_comp _ _).trans (congrArg schemeMap ((prod.map_fst _ _).trans (Category.comp_id _)))
  refine .of_isDirectImage (prod.fst : T ⨯ D ⟶ T) (hQ.of_comp (hf ▸ h)) (hc prod.snd
    fun S' w _ hw => ?_)
  obtain ⟨v, hv⟩ | hw := hw
  · have : Mono j := Over.mono_of_mono_left j
    obtain ⟨ζ, hζ⟩ := hQ
    have := isIso_of_isUniversalArrowTo_of_mono hj' hζ
    have hw : (schemeMap (prod.lift (w ≫ prod.fst) v)).comp (schemeMap j) = schemeMap w := by
      rw [schemeMap_comp, prod.lift_map, Category.comp_id, hv]
      exact congrArg schemeMap (prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _))
    rw [← hw, Crystals.pull_comp]
    exact (hP.of_iso (asIso ζ)).pull _
  · refine .of_isZero (isZero_pull_of_disjoint hj' hQ w ?_) a
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    refine Set.disjoint_left.1 hw ⟨x, rfl⟩ ⟨(prod.snd : T ⨯ Γ ⟶ Γ).left y, ?_⟩
    have h1 := congrArg (fun f => f.left y) hj.w
    have h2 := congrArg (prod.snd : T ⨯ D ⟶ D).left hy
    exact h1.symm.trans h2

end Crystals

end SatakeTheory.Transforms

end
