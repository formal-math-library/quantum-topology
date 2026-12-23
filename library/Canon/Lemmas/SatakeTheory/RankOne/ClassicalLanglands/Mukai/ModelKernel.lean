import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.AffinePushforward
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelLineBundle

/-!
# Line bundles as kernels in a family of derived categories

In a family of derived categories of quasi-coherent sheaves, an isomorphism
`p^* M ≅ p₁^* M ⊗ p₂^* M` of line bundles is an invertible edge between the derived pullbacks
and the derived tensor product of the sheaf `M` in degree zero, and a derived pushforward sends
a sheaf in a degree to a sheaf in a degree as soon as the derived direct image does.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_edge_pullback_tensor`
* `AlgebraicGeometry.Scheme.IsFamilyPushforward.isSheafInDegree_app` and
  `AlgebraicGeometry.Scheme.IsFamilyPushforward.isSheafInDegree_of_isAffineHom`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)
  {W N : P.FullSubcategory}

namespace IsDerivedQCohFamily

/-- A complex of quasi-coherent sheaves with one cohomology sheaf gives that sheaf in that
degree. -/
theorem isSheafInDegree_toKFlat [W.obj.left.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι]
    {U : ι → W.obj.left.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (A : CochainComplex (qcProp W.obj.left).FullSubcategory ℤ) {n : ℤ}
    (h₀ : ∀ m : ℤ, m ≠ n → IsZero (A.homology m)) {M : (qcProp W.obj.left).FullSubcategory}
    (e : A.homology n ≅ M) :
    IsPlacedSheaf q L M.obj n
      ((h.modelLocalization W).app (op ⦋0⦌) (nerveEquiv.symm ((toKFlat hU).obj A))) := by
  let B := (kFlatReplacement hU).obj A
  have := quasiIso_kFlatReplacementToSections hU A
  have := quasiIso_toSectionsReplacement hU hcov A
  let i (m : ℤ) : B.homology m ≅ A.homology m :=
    isoOfQuasiIsoAt ((kFlatReplacementToSections hU).app A) m ≪≫
      (isoOfQuasiIsoAt ((toSectionsReplacement hU).app A) m).symm
  let j (m : ℤ) : ((toKFlat hU).obj A).obj.homology m ≅
      (qcProp W.obj.left).ι.obj (A.homology m) :=
    (B.sc m).mapHomologyIso (qcProp W.obj.left).ι ≪≫ (qcProp W.obj.left).ι.mapIso (i m)
  exact h.isSheafInDegree_modelLocalization _
    (fun m hm => ((qcProp W.obj.left).ι.map_isZero (h₀ m hm)).of_iso (j m))
    (j n ≪≫ (qcProp W.obj.left).ι.mapIso e)

include h in
/-- **A biextension as an edge**: if the inverse image of a line bundle along `p` is the tensor
product of those along `p₁` and `p₂`, then the derived pullback along `p` of the bundle in degree
zero is joined by an invertible edge to the derived tensor product of the other two. -/
theorem exists_edge_pullback_tensor [W.obj.left.IsSeparated] [CompactSpace W.obj.left]
    {p p₁ p₂ : N ⟶ W} {M : W.obj.left.Modules} (hM : M.IsInvertible)
    (φ : (Modules.pullback p.hom.left).obj M ≅ Modules.tensorObj
      ((Modules.pullback p₁.hom.left).obj M) ((Modules.pullback p₂.hom.left).obj M))
    {c : (familyValue q W : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M 0 c)
    {F F₁ F₂ : (familyValue q W : SSet.{u + 1}) ⟶ familyValue q N}
    (hF : IsFamilyPullback q p F) (hF₁ : IsFamilyPullback q p₁ F₁)
    (hF₂ : IsFamilyPullback q p₂ F₂)
    {T : (familyValue q N : SSet.{u + 1}) ⊗ (familyValue q N : SSet.{u + 1}) ⟶ familyValue q N}
    (hT : IsFamilyTensor q N T) :
    ∃ a : Edge (F.app _ c) (T.app _ (F₁.app _ c, F₂.app _ c)),
      InfinityCat.IsInvertibleEdge a := by
  have := h.quasicategory_derivedQCoh N
  let K := lineComplex M hM
  obtain ⟨a, ha⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl M) hc (h.isSheafInDegree_single hM 0)
  have hK : IsModelledOn q L c K := (h.isRepresentedBy_iff c K).2 ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hF.exists_edge_modelLocalization h hK
  obtain ⟨t, ht⟩ := hT.exists_edge_modelLocalization h
    ((h.isRepresentedBy_iff _ _).2 (hF₁.exists_edge_modelLocalization h hK))
    ((h.isRepresentedBy_iff _ _).2 (hF₂.exists_edge_modelLocalization h hK))
  obtain ⟨i⟩ := nonempty_kFlatPullback_lineComplex_iso_kFlatTensor p.hom.left p₁.hom.left
    p₂.hom.left hM φ
  have hi := IsInvertibleEdge.map (isInvertibleEdge_edgeMk_of_isIso i.hom) (h.modelLocalization N)
  rw [isInvertibleEdge_iff_isIso_class] at hb ht hi
  exact exists_isInvertibleEdge_of_iso
    (asIso (Truncated.HomotopyCategory.homMk b.toTruncated) ≪≫
      asIso (Truncated.HomotopyCategory.homMk
        ((nerve.edgeMk i.hom).map (h.modelLocalization N)).toTruncated) ≪≫
        (asIso (Truncated.HomotopyCategory.homMk t.toTruncated)).symm)

end IsDerivedQCohFamily

section Pushforward

variable {X Y : P.FullSubcategory} [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left] {f : X ⟶ Y} [QuasiCompact f.hom.left]
  [QuasiSeparated f.hom.left] [HasDerivedCategory.{w} (qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y.obj.left).FullSubcategory]
  {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.obj.left.Opens}
  [∀ s : Finset κ, QuasiCompact (s.inf U).ι]

include h in
/-- **The pushforward of a sheaf**: if the derived direct image of `M` is `M'` in degree `n`, so
is the value of every derived pushforward at `M`, here taken in any degree `m`. -/
theorem IsFamilyPushforward.isSheafInDegree_app
    (hUf : ∀ s : Finset κ, s.Nonempty → ∀ V : Y.obj.left.Opens, IsAffineOpen V →
      IsAffineOpen (s.inf U ⊓ f.hom.left ⁻¹ᵁ V))
    (hU : ⨆ i, U i = ⊤) {M : (qcProp X.obj.left).FullSubcategory}
    {M' : (qcProp Y.obj.left).FullSubcategory} {m n : ℤ}
    (e : (derivedPushforward f.hom.left U hUf).obj
        ((DerivedCategory.singleFunctor _ m).obj M) ≅
      (DerivedCategory.singleFunctor _ n).obj M')
    {R : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hR : IsFamilyPushforward q f R)
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M.obj m c) :
    IsPlacedSheaf q L M'.obj n (R.app _ c) := by
  obtain ⟨F, hY', hX', hF, ⟨adj⟩⟩ := hR
  obtain ⟨nX, UX, hUX, hUXc⟩ := exists_finite_affine_cover X.obj.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := exists_finite_affine_cover Y.obj.left
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUYc
  let DX : SSet.QCat.{u + 1} := ⟨(familyValue q X : SSet.{u + 1}), hX'⟩
  let DY : SSet.QCat.{u + 1} := ⟨(familyValue q Y : SSet.{u + 1}), hY'⟩
  let lX : nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ DX :=
    ObjectProperty.homMk (h.modelLocalization X)
  let lY : nerveQCat (isKFlatQuasicoherent Y.obj.left).FullSubcategory ⟶ DY :=
    ObjectProperty.homMk (h.modelLocalization Y)
  obtain ⟨L₀, R₀, hL₀, hR₀, ⟨adj₀⟩⟩ := exists_derivedAdjunction hX hY hYc hXc f.hom.left U hUf hU
    (locX := lX) (locY := lY) (h.isLocalizationAt_modelLocalization X)
    (h.isLocalizationAt_modelLocalization Y)
  have eR : AreNaturallyEquivalent R R₀.hom :=
    adj.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp (h.isLocalizationAt_modelLocalization Y) hX'
        (natEquiv_of_areNaturallyEquivalent
          ((hF.areNaturallyEquivalent_modelLocalization h).trans hL₀.symm))))
  -- `c` is the value at the replacement of the one term complex
  let A : CochainComplex (qcProp X.obj.left).FullSubcategory ℤ :=
    (HomologicalComplex.single _ (.up ℤ) m).obj M
  obtain ⟨a, ha⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl M.obj) hc
    (h.isSheafInDegree_toKFlat hX hXc A
      (fun _ hm => HomologicalComplex.isZero_single_obj_homology _ _ _ _ hm)
      (HomologicalComplex.singleObjHomologySelfIso _ _ M))
  obtain ⟨b, hb⟩ := eR.exists_edge c
  have hb' := hR₀.exists_edge (nerveEquiv.symm A)
  have hvX (K : CochainComplex (qcProp X.obj.left).FullSubcategory ℤ) :
      (nerveMap (toKFlat hX) ≫ h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K) =
        (h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm ((toKFlat hX).obj K)) :=
    congrArg ((h.modelLocalization X).app (op ⦋0⦌)) (nerveEquiv.injective rfl)
  have hvY (K : CochainComplex (qcProp Y.obj.left).FullSubcategory ℤ) :
      (nerveMap (toKFlat hY) ≫ h.modelLocalization Y).app (op ⦋0⦌) (nerveEquiv.symm K) =
        (h.modelLocalization Y).app (op ⦋0⦌) (nerveEquiv.symm ((toKFlat hY).obj K)) :=
    congrArg ((h.modelLocalization Y).app (op ⦋0⦌)) (nerveEquiv.injective rfl)
  have hvB : (nerveMap (cechFunctor U ⋙
      (qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ))).app
      (op ⦋0⦌) (nerveEquiv.symm A) = nerveEquiv.symm
        (((qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj A)) :=
    nerveEquiv.injective rfl
  rw [show ((nerveMap (toKFlat hX) ≫ lX.hom) ≫ R₀.hom).app (op ⦋0⦌) (nerveEquiv.symm A) =
      R₀.hom.app (op ⦋0⦌) ((h.modelLocalization X).app (op ⦋0⦌)
        (nerveEquiv.symm ((toKFlat hX).obj A))) from congrArg (R₀.hom.app (op ⦋0⦌)) (hvX A),
    show (nerveMap (cechFunctor U ⋙ (qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (toKFlat hY) ≫ lY.hom).app (op ⦋0⦌) (nerveEquiv.symm A) = _ from
      (congrArg ((nerveMap (toKFlat hY) ≫ lY.hom).app (op ⦋0⦌)) hvB).trans (hvY _)] at hb'
  obtain ⟨b', hb'⟩ := hb'
  -- the direct image of the Čech resolution has the cohomology of the derived direct image
  let B := ((qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ)).obj
    ((cechFunctor U).obj A)
  let i : DerivedCategory.Q.obj B ≅ (DerivedCategory.singleFunctor _ n).obj M' :=
    ((Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso (qcProp X.obj.left).FullSubcategory (.up ℤ))
      (cechFunctor U ⋙ (qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q) (derivedPushforward f.hom.left U hUf)).app A).symm ≪≫
    (derivedPushforward f.hom.left U hUf).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ m).app M).symm ≪≫ e
  let j (l : ℤ) : B.homology l ≅
      (DerivedCategory.homologyFunctor _ l).obj ((DerivedCategory.singleFunctor _ n).obj M') :=
    ((DerivedCategory.homologyFunctorFactors _ l).app B).symm ≪≫
      (DerivedCategory.homologyFunctor _ l).mapIso i
  have hB := h.isSheafInDegree_toKFlat hY hYc B (n := n) (M := M') (fun l hl => by
      refine IsZero.of_iso ?_ (j l)
      rcases lt_or_gt_of_ne hl with hl | hl
      · exact DerivedCategory.isZero_of_isGE _ n l hl
      · exact DerivedCategory.isZero_of_isLE _ n l hl)
    (j n ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app M')
  exact h.isSheafInDegree_of_edge hb (h.isSheafInDegree_of_edge (IsInvertibleEdge.map ha R₀.hom)
    (h.isSheafInDegree_of_edge hb' hB))

end Pushforward

include h in
/-- **The pushforward along an affine morphism** of a sheaf in a degree is its direct image in
that degree. -/
theorem IsFamilyPushforward.isSheafInDegree_of_isAffineHom {X Y : P.FullSubcategory}
    [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Y.obj.left.IsSeparated]
    [CompactSpace Y.obj.left] {f : X ⟶ Y} [QuasiCompact f.hom.left] [QuasiSeparated f.hom.left]
    [IsAffineHom f.hom.left] {M : (qcProp X.obj.left).FullSubcategory} {m : ℤ}
    {R : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hR : IsFamilyPushforward q f R)
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M.obj m c) :
    IsPlacedSheaf q L ((qcPushforward f.hom.left).obj M).obj m (R.app _ c) := by
  let : HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  obtain ⟨n, U, hU, hUc⟩ := exists_finite_affine_cover X.obj.left
  have := quasiCompact_finsetInf_ι U hU
  have hUf := isAffineOpen_finsetInf_inf_preimage U f.hom.left hU
  let A : CochainComplex (qcProp X.obj.left).FullSubcategory ℤ :=
    (HomologicalComplex.single _ (.up ℤ) m).obj M
  have := isIso_derivedPushforwardUnit_app_of_isAffineHom f.hom.left U hUf hUc A
  exact hR.isSheafInDegree_app h hUf hUc
    ((derivedPushforward f.hom.left U hUf).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ m).app M) ≪≫
      (asIso ((derivedPushforwardUnit f.hom.left U hUf).app A)).symm ≪≫
        DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
          (qcPushforward f.hom.left) (.up ℤ) m).app M) ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ (qcProp Y.obj.left).FullSubcategory m).app
            ((qcPushforward f.hom.left).obj M)).symm) hc

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
