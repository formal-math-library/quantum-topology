import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.AbelianFourier
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.IntegralFunctorHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.SquareRightAdjoints

/-!
# The Fourier transform of D-modules commutes with forgetting the connection

For an abelian variety `A` with dual `B` and the moduli scheme `S` of line bundles with
connection, affine over `B`, the de Rham transform gives an equivalence of derived categories from
D-modules on `A` to quasi-coherent modules on `S`.  Followed by direct image to `B` it is forgetting
the connection followed by the integral functor of the Poincaré bundle.

See more: Laumon, *Transformation de Fourier généralisée*, Proposition 3.1.2.

## Main results

* `LanglandsSpectral.RankOne.exists_equivalence_fourier_forget`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry Simplicial Opposite SSet ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open AlgebraicGeometry.Scheme (quasicompactSeparated KFlatTuple operatorBase familyValue
  IsDerivedQCohFamily IsFamilyIntegral IsPlacedSheaf)
open AlgebraicGeometry.Scheme.Modules (qcProp)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option synthInstance.maxHeartbeats 100000

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] [A.left.IsSeparated] [CompactSpace A.left] [B.left.IsSeparated]
  [CompactSpace B.left] {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))}

/-- **The transform of D-modules over the transform of modules**: an equivalence of derived
categories whose composite with direct image to the dual variety is forgetting the connection
followed by the integral functor of the Poincaré bundle. -/
theorem exists_equivalence_fourier_forget [IsCommMonObj A] (F : InvariantFrame A)
    {Pd : RigidifiedLineBundle η[A] B} (hPd : IsDualAbelianVariety A B Pd) {V : Over B.left}
    [GrpObj ((Over.map B.hom).obj V)]
    (P : ConnectionLineBundle A ((Over.map B.hom).obj V))
    (e₀ : (connectionFunctor F Pd.bundle.2).RepresentableBy V)
    (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj Pd.bundle.1 ≅ P.obj)
    [IsAffineHom (point V).left] [Flat (point V).left]
    [Smooth ((Over.map B.hom).obj V).hom]
    (hpoint : (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e₀.homEquiv (𝟙 V))
    (h : IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    {hA : quasicompactSeparated _ A} {hB : quasicompactSeparated _ B}
    {hAB : quasicompactSeparated _ (A ⊗ B)}
    {Φ : (familyValue q ⟨A, hA⟩ : SSet.{u + 1}) ⟶ familyValue q ⟨B, hB⟩}
    {c : (familyValue q ⟨A ⊗ B, hAB⟩ : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L (X := ⟨A ⊗ B, hAB⟩) Pd.bundle.1 0 c)
    (hΦ : IsFamilyIntegral q
      (ObjectProperty.homMk (fst A B) : (⟨A ⊗ B, hAB⟩ :
        (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) ⟶ ⟨A, hA⟩)
      (ObjectProperty.homMk (snd A B) : (⟨A ⊗ B, hAB⟩ :
        (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) ⟶ ⟨B, hB⟩) c Φ)
    (he : InfinityCat.IsEquivalence Φ)
    [HasDerivedCategory.{u + 1} (qcProp A.left).FullSubcategory]
    [HasDerivedCategory.{u + 1} (qcProp B.left).FullSubcategory]
    [HasDerivedCategory.{u + 1} (qcProp ((Over.map B.hom).obj V).left).FullSubcategory]
    [HasDerivedCategory.{u + 1} (DModule A)] [Smooth A.hom]
    [PreservesFiniteLimits (Scheme.Modules.qcPushforward (point V).left)]
    [PreservesFiniteColimits (Scheme.Modules.qcPushforward (point V).left)] :
    ∃ T : DerivedCategory (DModule A) ⥤
        DerivedCategory (qcProp ((Over.map B.hom).obj V).left).FullSubcategory,
      T.IsEquivalence ∧ Nonempty ((forgetQuasicoherent A).mapDerivedCategory ⋙
          (h.homotopyEquivalence ⟨A, hA⟩).inverse ⋙ (hoFunctor.map Φ).toFunctor ⋙
          (h.homotopyEquivalence ⟨B, hB⟩).functor ≅
        T ⋙ (Scheme.Modules.qcPushforward (point V).left).mapDerivedCategory) := by
  have := IsAbelianVariety.isIntegral B
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have : QuasiCompact ((Over.map B.hom).obj V).hom := by
    rw [← Over.w (point V)]; infer_instance
  have : IsSeparated ((Over.map B.hom).obj V).hom := by
    rw [← Over.w (point V)]; infer_instance
  have := isGrothendieckAbelian_qc_of_finiteType (S := (Over.map B.hom).obj V)
  have := quasiCompact_snd_left (X := A) (S := B)
  have := quasiCompact_snd_left (X := A) (S := (Over.map B.hom).obj V)
  have := isSeparated_snd_left (X := A) (S := B)
  have := isSeparated_snd_left (X := A) (S := (Over.map B.hom).obj V)
  have : IsSeparated (A ⊗ B).hom :=
    inferInstanceAs (IsSeparated (pullback.fst A.hom B.hom ≫ A.hom))
  have : IsSeparated (A ⊗ ((Over.map B.hom).obj V)).hom :=
    inferInstanceAs (IsSeparated (pullback.fst A.hom ((Over.map B.hom).obj V).hom ≫ A.hom))
  have : (A ⊗ B).left.IsSeparated := ⟨by rw [← terminal.comp_from (A ⊗ B).hom]; infer_instance⟩
  have : (A ⊗ ((Over.map B.hom).obj V)).left.IsSeparated := ⟨by
    rw [← terminal.comp_from (A ⊗ ((Over.map B.hom).obj V)).hom]; infer_instance⟩
  have := hAB.1
  have : CompactSpace (A ⊗ B).left := QuasiCompact.compactSpace_of_compactSpace (A ⊗ B).hom
  have : QuasiCompact (fst A B).left :=
    inferInstanceAs (QuasiCompact (pullback.fst A.hom B.hom))
  have : QuasiSeparated (fst A B).left :=
    inferInstanceAs (QuasiSeparated (pullback.fst A.hom B.hom))
  have := Pd.bundle.2.isQuasicoherent
  have := P.isInvertible.isQuasicoherent
  obtain ⟨N, U, hcov, hU⟩ := exists_framedCover F.field fun x => by
    obtain ⟨m, W, -, hxW, hW, ⟨c⟩⟩ := exists_coordinateChart (X := A) (U := ⊤) (x := x) trivial
    exact ⟨W, hxW, hW, exists_frame_of_globalFrame F.field F.bijective F.bracket_eq_zero hW hW
      le_rfl c⟩
  have haff := fun i => (hU i).1
  have hmeets {T : Over (Spec (CommRingCat.of k))} :
      HasAffineMeets (snd A T).left fun i => (fst A T).left ⁻¹ᵁ U i := fun s hs W hW => by
    rw [← Scheme.Modules.preimage_finsetInf]
    exact isAffineOpen_preimage_fst_inf_preimage_snd
      (Scheme.Modules.isAffineOpen_finsetInf haff hs) hW
  have (i : Finset (Fin N)) : QuasiCompact (i.inf U).ι := by
    rcases i.eq_empty_or_nonempty with rfl | hi
    · rw [Finset.inf_empty]; infer_instance
    · have : IsAffine (i.inf U : A.left.Opens) := Scheme.Modules.isAffineOpen_finsetInf haff hi
      infer_instance
  have hVd := fun s => Scheme.Modules.quasiCompact_finsetInf_preimage_ι U (fst A B).left s
  have hV := fun s =>
    Scheme.Modules.quasiCompact_finsetInf_preimage_ι U (fst A ((Over.map B.hom).obj V)).left s
  have hflat : Flat (fst A ((Over.map B.hom).obj V)).left := flat_fst_left
  have := mapsQuasiIsos_mukaiTransform (p := fst A B) (P := Pd.bundle.1) (f := (snd A B).left)
    (V := fun i => (fst A B).left ⁻¹ᵁ U i) flat_fst_left Pd.bundle.2 hmeets
  have := isEquivalence_descend_mukaiTransform_abelianVariety U hcov haff Pd.bundle.2 h hc hΦ he
  have : CochainComplex.MapsQuasiIsos (mukaiTransform
      (ObjectProperty.homMk (fst A B) : (⟨A ⊗ B, hAB⟩ :
        (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) ⟶ ⟨A, hA⟩).hom
      Pd.bundle.1
      (ObjectProperty.homMk (snd A B) : (⟨A ⊗ B, hAB⟩ :
        (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory) ⟶ ⟨B, hB⟩).hom.left
      fun i => (fst A B).left ⁻¹ᵁ U i) :=
    ‹CochainComplex.MapsQuasiIsos
      (mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left fun i => (fst A B).left ⁻¹ᵁ U i)›
  obtain ⟨iΦ⟩ := nonempty_iso_integralFunctor_homotopy h
    (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (Z := ⟨A ⊗ B, hAB⟩)
    (p := ObjectProperty.homMk (fst A B)) (f := ObjectProperty.homMk (snd A B))
    flat_fst_left Pd.bundle.2 (isAffineOpen_finsetInf_preimage_fst_inf U haff)
    (by rw [← Scheme.Hom.preimage_iSup, hcov]; rfl) hc hΦ
  have hρ : fst A ((Over.map B.hom).obj V) = A ◁ (point V) ≫ fst A B :=
    (whiskerLeft_fst A (point V)).symm
  have H : IsPullback (snd A ((Over.map B.hom).obj V)).left (A ◁ (point V)).left (point V).left
      (snd A B).left :=
    (ClassicalLanglands.isPullback_whiskerLeft_left (point V)).flip
  have hι₀ : IsIso
      (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ (point V)).left).homEquiv _ _).symm
      ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ (point V)).left).homEquiv _ _
        φ₀.hom)) := by
    rw [Equiv.symm_apply_apply]; infer_instance
  obtain ⟨e, he'⟩ := exists_transformSquare (B := B) hρ
    ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ (point V)).left).homEquiv _ _ φ₀.hom) hι₀ H
    P.connection F.field F.bijective (fun i => (fst A B).left ⁻¹ᵁ U i)
    (fun i => (fst A ((Over.map B.hom).obj V)).left ⁻¹ᵁ U i) (fun i => by rw [hρ]; rfl)
    (fun i => ⟨U i, haff i, le_rfl, (hU i).2⟩) hmeets hmeets
    fun C' hC' => exists_cover_isMonomialPresentation F Pd.bundle.2 e₀
      ⟨Pd.rigidification⟩ hPd.hasPicZeroFibres φ₀ hpoint C'
      (fun i D h s => hC' i D h _ s) U haff
  let T := P.connection.cechTransformQc (fun i => (fst A ((Over.map B.hom).obj V)).left ⁻¹ᵁ U i)
    F.field F.bijective
  have hVX : ∀ i, ∃ W : A.left.Opens, IsAffineOpen W ∧
      (fst A ((Over.map B.hom).obj V)).left ⁻¹ᵁ U i ≤
        (fst A ((Over.map B.hom).obj V)).left ⁻¹ᵁ W := fun i => ⟨U i, haff i, le_rfl⟩
  have : CochainComplex.MapsQuasiIsos T :=
    P.connection.mapsQuasiIsos_cechTransformQc _ F.field F.bijective hflat P.isInvertible hVX
      hmeets
  have := isEquivalence_descend_of_induced he'
    (triangulatedGenerates_qcPullback_point F Pd.bundle.2 e₀)
  obtain ⟨j⟩ := nonempty_iso_descend_square he'
  exact ⟨CochainComplex.descend T, inferInstance,
    ⟨Functor.isoWhiskerLeft _ iΦ ≪≫ j⟩⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
