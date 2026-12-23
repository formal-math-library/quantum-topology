import Canon.Lemmas.ClassicalLanglands.Fourier.DerivedEndofunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.AffinePushforwardHomotopy

/-!
# A functor to crystals over the Fourier square

Let `f : Y ⟶ X` be an affine flat homomorphism, `Z` a scheme and `D` a category with a model `D'`
of its homotopy category, over the derived category of `Z` by a forgetful functor.  If an
equivalence `T` from `D'` to the derived category of `Y` covers a functor `Φ` from `Z` to `X`, a
left adjoint `l` from the sheaves on the stack of `Y` to `D`, followed by an autoequivalence and
`Φ`, being pushforward along `f`, is an equivalence.

See more: Laumon, *Transformation de Fourier généralisée*, proof of Theorem 3.2.1.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_of_fourier_square`
-/

universe w v v₁ u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

/-- An inverse map gives the inverse functor of homotopy categories. -/
theorem nonempty_iso_inverse_of_areNaturallyEquivalent {X Y : SSet.{v}} [Quasicategory X]
    [Quasicategory Y] {u : X ⟶ Y} [(hoFunctor.map u).toFunctor.IsEquivalence] {v : Y ⟶ X}
    (h : AreNaturallyEquivalent (v ≫ u) (𝟙 Y)) :
    Nonempty ((hoFunctor.map v).toFunctor ≅ (hoFunctor.map u).toFunctor.asEquivalence.inverse) := by
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at i
  let U := (hoFunctor.map u).toFunctor.asEquivalence
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ U.unitIso ≪≫
    (Functor.associator (hoFunctor.map v).toFunctor U.functor U.inverse).symm ≪≫
    Functor.isoWhiskerRight i U.inverse ≪≫ Functor.leftUnitor _⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)] {E : SSet.{u + 1}}
  {q : E ⟶ Scheme.operatorBase
    (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k)))}
  {L : nerve (Scheme.KFlatTuple
    (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶ E}
  (h : Scheme.IsDerivedQCohFamily
    (Scheme.quasicompactSeparated (AlgebraicGeometry.Spec (CommRingCat.of k))) L q)
  [InnerFibration q] (hM : IsCoCartesianFamily (moduleFamilyProj k))
  (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
  {X Y Z : (Scheme.quasicompactSeparated
    (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Y.obj.left.IsSeparated]
  [CompactSpace Y.obj.left] [Z.obj.left.IsSeparated] [CompactSpace Z.obj.left]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp Y.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (Scheme.Modules.qcProp Z.obj.left).FullSubcategory]
  (f : Y ⟶ X) [IsAffineHom f.hom.left] [GrpObj Y.obj] [GrpObj X.obj] [IsMonHom f.hom]
  [Flat f.hom.left]
  {uX : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
  {uY : (Scheme.familyValue q Y : SSet.{u + 1}) ⟶ (QCoh (F.obj Y.obj) : SSet.{u + 1})}
  {uZ : (Scheme.familyValue q Z : SSet.{u + 1}) ⟶ (QCoh (F.obj Z.obj) : SSet.{u + 1})}
  (hX : InfinityCat.IsEquivalence uX) (hY : InfinityCat.IsEquivalence uY)
  (hZ : InfinityCat.IsEquivalence uZ)
  {F₁ : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ Scheme.familyValue q Y}
  (hF₁ : Scheme.IsFamilyPullback q f F₁)
  (hp : AreNaturallyEquivalent (F₁ ≫ uY) (uX ≫ underlyingPullback (F.map f.hom)))
  {P : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
    underlyingQCat (qcohMonoidal hM (F.obj X.obj))}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) P)

include h hX hY hZ hF₁ hp adj in
/-- **A left adjoint over the Fourier square is an equivalence.** -/
theorem isEquivalence_of_fourier_square
    (hΓ : Function.Surjective (Y.obj.hom.appTop : _ → Γ(Y.obj.left, ⊤))) {D : Prestack k}
    {s : F.obj Z.obj ⟶ D} {D' : Type v} [Category.{v₁} D']
    (Λ : D' ≌ hoFunctor.obj (QCoh D : SSet.{u + 1}))
    (forget : D' ⥤ DerivedCategory (Scheme.Modules.qcProp Z.obj.left).FullSubcategory)
    (hΛ : Nonempty (Λ.functor ⋙ (hoFunctor.map (underlyingPullback s)).toFunctor ⋙
      (homotopyEquivalenceOfScheme h Z hZ).functor ≅ forget))
    {Φ : (Scheme.familyValue q Z : SSet.{u + 1}) ⟶ Scheme.familyValue q X}
    [PreservesFiniteLimits (Scheme.Modules.qcPushforward f.hom.left)]
    [PreservesFiniteColimits (Scheme.Modules.qcPushforward f.hom.left)]
    (T : D' ⥤ DerivedCategory (Scheme.Modules.qcProp Y.obj.left).FullSubcategory) [T.IsEquivalence]
    (hT : Nonempty (forget ⋙ (h.homotopyEquivalence Z).inverse ⋙ (hoFunctor.map Φ).toFunctor ⋙
      (h.homotopyEquivalence X).functor ≅
        T ⋙ (Scheme.Modules.qcPushforward f.hom.left).mapDerivedCategory))
    {l : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶ underlyingQCat (qcohMonoidal hM D)}
    {r : underlyingQCat (qcohMonoidal hM D) ⟶ underlyingQCat (qcohMonoidal hM (F.obj Y.obj))}
    (al : InfinityCat.Adjunction l r)
    {Θ : (QCoh D : SSet.{u + 1}) ⟶ (QCoh D : SSet.{u + 1})} (hΘ : InfinityCat.IsEquivalence Θ)
    {vX : (QCoh (F.obj X.obj) : SSet.{u + 1}) ⟶ (Scheme.familyValue q X : SSet.{u + 1})}
    {vZ : (QCoh (F.obj Z.obj) : SSet.{u + 1}) ⟶ (Scheme.familyValue q Z : SSet.{u + 1})}
    (hvX : AreNaturallyEquivalent (vX ≫ uX) (𝟙 _)) (hvZ : AreNaturallyEquivalent (vZ ≫ uZ) (𝟙 _))
    (hsq : AreNaturallyEquivalent (l.hom ≫ Θ ≫ underlyingPullback s ≫ vZ ≫ Φ) (P.hom ≫ vX)) :
    InfinityCat.IsEquivalence l.hom := by
  have := h.quasicategory_derivedQCoh X
  have := h.quasicategory_derivedQCoh Y
  have := h.quasicategory_derivedQCoh Z
  have := fun W : Prestack k => (underlyingQCat (qcohMonoidal hM W)).property
  have := isEquivalence_hoFunctor_map hX
  have := isEquivalence_hoFunctor_map hZ
  have := isEquivalence_hoFunctor_map hΘ
  obtain ⟨i⟩ := nonempty_iso_mapDerivedCategory h hM F f hX hY hF₁ hp adj
  obtain ⟨jX⟩ := nonempty_iso_inverse_of_areNaturallyEquivalent hvX
  obtain ⟨jZ⟩ := nonempty_iso_inverse_of_areNaturallyEquivalent hvZ
  obtain ⟨θ⟩ := hsq.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp,
    hoFunctor.map_comp] at θ
  obtain ⟨a⟩ := hΛ
  obtain ⟨b⟩ := hT
  let eY := homotopyEquivalenceOfScheme h Y hY
  let H := h.homotopyEquivalence Z
  let l' := (hoFunctor.map l.hom).toFunctor
  let Θ' := (hoFunctor.map Θ).toFunctor
  let Φ' := (hoFunctor.map Φ).toFunctor
  let UZ := (hoFunctor.map uZ).toFunctor.asEquivalence
  let S := (hoFunctor.map (underlyingPullback s)).toFunctor
  let hXf := (h.homotopyEquivalence X).functor
  let π := (Scheme.Modules.qcPushforward f.hom.left).mapDerivedCategory
  have : l'.IsLeftAdjoint :=
    (show l' ⊣ (hoFunctor.map r.hom).toFunctor from al.homotopyCategoryAdjunction).isLeftAdjoint
  let φ := eY.inverse ⋙ l' ⋙ Θ' ⋙ Λ.inverse ⋙ T
  let c : UZ.inverse ⋙ H.functor ⋙ H.inverse ⋙ Φ' ⋙ hXf ≅
      (hoFunctor.map vZ).toFunctor ⋙ Φ' ⋙ hXf :=
    Functor.isoWhiskerLeft UZ.inverse
      (Functor.isoWhiskerRight H.unitIso.symm (Φ' ⋙ hXf) ≪≫ Functor.leftUnitor _) ≪≫
    Functor.isoWhiskerRight jZ.symm (Φ' ⋙ hXf)
  have e₁ : Λ.inverse ⋙ T ⋙ π ≅ S ⋙ (hoFunctor.map vZ).toFunctor ⋙ Φ' ⋙ hXf :=
    Functor.isoWhiskerLeft Λ.inverse
      (b.symm ≪≫ Functor.isoWhiskerRight a.symm (H.inverse ⋙ Φ' ⋙ hXf)) ≪≫
    Functor.isoWhiskerRight Λ.counitIso (S ⋙ UZ.inverse ⋙ H.functor ⋙ H.inverse ⋙ Φ' ⋙ hXf) ≪≫
    Functor.leftUnitor _ ≪≫ Functor.isoWhiskerLeft S c
  have e : φ ⋙ π ≅ π :=
    Functor.isoWhiskerLeft (eY.inverse ⋙ l' ⋙ Θ') e₁ ≪≫
    Functor.isoWhiskerLeft eY.inverse (Functor.isoWhiskerRight θ hXf ≪≫
      Functor.isoWhiskerLeft (hoFunctor.map P.hom).toFunctor (Functor.isoWhiskerRight jX hXf)) ≪≫ i
  have hφ : φ.IsEquivalence :=
    Scheme.Modules.isEquivalence_of_pushforward_comp f.hom hΓ (Adjunction.ofIsLeftAdjoint φ) e.symm
  have : (l' ⋙ Θ' ⋙ Λ.inverse ⋙ T).IsEquivalence :=
    Functor.isEquivalence_of_comp_left eY.inverse _
  have : l'.IsEquivalence := Functor.isEquivalence_of_comp_right l' (Θ' ⋙ Λ.inverse ⋙ T)
  have : (HoCat.functor l).IsEquivalence := this
  exact al.isEquivalence_of_isEquivalence_functor

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
