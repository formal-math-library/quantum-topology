import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Exact.Amplitude
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.StarPullbackShift

/-!
# Lower bounds for direct images

The direct image along an affine immersion keeps lower bounds on degrees, and along a smooth
morphism of relative dimension `d` lowers them by at most `d`, the inverse image `f^*` raising
upper bounds by `d`.

## Main results

* `LanglandsSatake.isGE_directImage_of_isImmersion`
* `LanglandsSatake.isLE_starPullback_of_smooth`
* `LanglandsSatake.isGE_holPush_of_smooth`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **An affine immersion keeps lower bounds.** -/
theorem isGE_directImage_of_isImmersion (j : X ⟶ Y) [IsImmersion j.left] [IsAffineHom j.left]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) {n : ℤ} (hn : K.IsGE n) : ((directImage j).obj K).IsGE n := by
  obtain ⟨⟨-, b, hb⟩, hH⟩ := hK
  rw [← add_zero n]
  refine isGE_obj_of_single (directImage j) IsHolonomicDModule (fun M hM => ?_) hn hb hH
  exact (isGE_iff _ _).2 fun i hi =>
    isZero_homology_directImage_of_ne_zero (hasTransferCharts j) hM.isQuasicoherent hi.ne

omit [Smooth X.hom] in
/-- The derived inverse image along a smooth morphism keeps upper bounds. -/
theorem isLE_derivedInverseImage_of_smooth (f : X ⟶ Y) [Smooth f.left]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))} {b : ℤ}
    (hb : M.IsLE b) : ((derivedInverseImage f).obj M).IsLE b := by
  have hT := isStalkFlat_transferBimodule f
  have := hT.preservesFiniteLimits_sheafTensorOnSheaves
  have := hT.preservesFiniteColimits_sheafTensorOnSheaves
  refine (isLE_iff _ b).2 fun i hi => ?_
  exact (((transferBimodule f).sheafTensorOnSheaves.map_isZero
    (isZero_of_isLE M b i hi)).of_iso
      (((transferBimodule f).sheafTensorOnSheaves.mapDerivedHomologyIso i).app M)).of_iso
    ((homologyFunctor _ i).mapIso
      ((hT.derivedTensorIsoOfFlat (_root_.ClassicalLanglands.constantsHom Y)).app ⟨M, ⟨b, hb⟩⟩))

/-- **Along a smooth morphism of relative dimension `d`, `f^*` raises upper bounds by `d`.** -/
theorem isLE_starPullback_of_smooth (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]
    [IsAlgClosed k] [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hM : holonomicComplexes Y M) {b : ℤ} (hb : M.IsLE b) :
    ((starPullback f).obj M).IsLE (b + d) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  let := fun p => HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus f p) (differentialOperatorSheaf X)))
  obtain ⟨c⟩ := nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f d
  let e := (starPullbackShiftIso f (fun N hN => holonomicComplexes_duality _ N hN) c.symm).app
    ⟨M, hM⟩
  let s : componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
      (iSup_dimensionPairLocus f) (-fun p => (p.1 : ℤ) - p.2) ≅ shiftFunctor _ (-(d : ℤ)) :=
    componentShiftCongr (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f)
      (fun p hp => by
        obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hp
        show -((p.1 : ℤ) - p.2) = -(d : ℤ)
        rw [eq_add_of_mem_dimensionPairLocus f d hx]
        push_cast
        ring) ≪≫ componentShiftConstIso _ _ _
  have h1 := isLE_derivedInverseImage_of_smooth f hb
  have h2 : (((derivedInverseImage f).obj M)⟦-(d : ℤ)⟧).IsLE (b + d) :=
    TStructure.t.isLE_shift _ b (-(d : ℤ)) (b + d) (by omega)
  exact (isLE_iff _ _).2 fun i hi => (isZero_of_isLE _ (b + d) i hi (hX := h2)).of_iso
    ((homologyFunctor _ i).mapIso (e ≪≫ s.app _))

end SatakePackage.LanglandsSatake

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
/-- **Along a smooth morphism of relative dimension `d` the direct image lowers lower bounds by at
most `d`.** -/
theorem isGE_holPush_of_smooth {X Y : SmoothVariety k} (f : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom f)] (K : Hol.{w} X) {n : ℤ} (hn : K.obj.IsGE n) :
    ((P.holPush f).obj K).obj.IsGE (n - d) := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := Y.property.1
  have := Y.property.2.1
  have := Y.property.2.2
  obtain ⟨adj⟩ := (I.nonempty_adjunctions f).2
  let N := ((P.holPush f).obj K).obj
  let T := (TStructure.t.triangleLTGE (n - d)).obj N
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished (n - d) N
  have h₁ : T.obj₁.IsLE (n - d - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT (n - d)).obj N) (n - d - 1))
  have h₃ : T.obj₃.IsGE (n - d) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (n - d)).obj N) (n - d))
  have hhom : holonomicComplexes Y.obj N := ((P.holPush f).obj K).property
  have hiso : ∀ i, i < n - d → IsIso ((homologyFunctor _ i).map T.mor₁) := fun i hi => by
    have : Mono ((homologyFunctor _ i).map T.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)).2
        ((isZero_of_isGE T.obj₃ (n - d) (i - 1) (by omega)).eq_of_src _ _)
    have : Epi ((homologyFunctor _ i).map T.mor₁) :=
      (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
        ((isZero_of_isGE T.obj₃ (n - d) i hi).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  obtain ⟨⟨⟨a, ha⟩, -⟩, hH⟩ := hhom
  have hL : holonomicComplexes Y.obj T.obj₁ := by
    refine ⟨⟨⟨a, (isGE_iff _ a).2 fun i hi => ?_⟩, ⟨n - d - 1, h₁⟩⟩, fun i => ?_⟩
    · rcases lt_or_ge i (n - d) with h | h
      · exact (isZero_of_isGE N a i hi (hX := ha)).of_iso (@asIso _ _ _ _ _ (hiso i h))
      · exact isZero_of_isLE T.obj₁ (n - d - 1) i (by omega)
    · rcases lt_or_ge i (n - d) with h | h
      · exact ObjectProperty.prop_of_iso _ (@asIso _ _ _ _ _ (hiso i h)).symm (hH i)
      · exact ObjectProperty.prop_of_isZero _ (isZero_of_isLE T.obj₁ (n - d - 1) i (by omega))
  let g : (⟨T.obj₁, hL⟩ : Hol.{w} Y) ⟶ (P.holPush f).obj K := ObjectProperty.homMk T.mor₁
  have hle : ((P.holStar f).obj ⟨T.obj₁, hL⟩).obj.IsLE (n - d - 1 + d) :=
    isLE_starPullback_of_smooth f.hom d hL h₁
  have hg : g = 0 := by
    refine (adj.homEquiv _ _).symm.injective ?_
    refine ObjectProperty.hom_ext _ ?_
    refine (TStructure.t.zero_of_isLE_of_isGE _ (n - d - 1 + d) n (by omega) hle hn).trans ?_
    exact (TStructure.t.zero_of_isLE_of_isGE _ (n - d - 1 + d) n (by omega) hle hn).symm
  refine (isGE_iff _ _).2 fun i hi => ?_
  have := hiso i hi
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h0 : T.mor₁ = 0 := congrArg (fun φ => φ.hom) hg
  refine (cancel_epi ((homologyFunctor _ i).map T.mor₁)).1 ?_
  refine ((Category.comp_id _).trans ?_).trans comp_zero.symm
  exact (congrArg (homologyFunctor _ i).map h0).trans (Functor.map_zero _ _ _)

end SatakePackage.LanglandsSatake

end
