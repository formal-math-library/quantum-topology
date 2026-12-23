import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatDegree
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.KFlatTensorFunctor

/-!
# Line bundles as K-flat complexes

A line bundle in one degree is a K-flat complex of quasi-coherent sheaves. Its inverse image is
the inverse image of the bundle, and the tensor product of two of them is the tensor product of
the bundles in the sum of the degrees, so isomorphisms of bundles such as those of a biextension
are isomorphisms of K-flat complexes.

## Main definitions and results

* `AlgebraicGeometry.Scheme.lineComplex`
* `AlgebraicGeometry.Scheme.Modules.nonempty_tensorComplex_single_iso`
* `AlgebraicGeometry.Scheme.nonempty_kFlatPullback_lineComplex_iso_kFlatTensor`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace SatakeTheory.RankOne

/-- A bifunctor of objects in single degrees is its value in the sum of the degrees. -/
theorem HomologicalComplex.nonempty_mapBifunctor_single_iso {C₁ C₂ D : Type*} [Category* C₁]
    [Category* C₂] [Category* D] [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ M, (F.obj M).PreservesZeroMorphisms] (M : C₁) (N : C₂)
    {p q n : ℤ} (h : p + q = n)
    [HasMapBifunctor ((single C₁ (up ℤ) p).obj M) ((single C₂ (up ℤ) q).obj N) F (up ℤ)] :
    Nonempty (mapBifunctor ((single C₁ (up ℤ) p).obj M) ((single C₂ (up ℤ) q).obj N) F (up ℤ) ≅
      (single D (up ℤ) n).obj ((F.obj M).obj N)) := by
  let C := mapBifunctor ((single C₁ (up ℤ) p).obj M) ((single C₂ (up ℤ) q).obj N) F (up ℤ)
  have hl (M' : C₁) (hM' : IsZero M') (N' : C₂) : IsZero ((F.obj M').obj N') :=
    (F.map_isZero hM').obj N'
  have hz : ∀ m, m ≠ n → IsZero (C.X m) := fun m hm =>
    (IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun i j hij => by
      change i + j = m at hij
      by_cases hi : i = p
      · exact ((F.obj _).map_isZero
          (isZero_single_obj_X (up ℤ) q N j (by omega))).eq_of_src _ _
      · exact (hl _ (isZero_single_obj_X (up ℤ) p M i hi) _).eq_of_src _ _)
  let e : (F.obj (((single C₁ (up ℤ) p).obj M).X p)).obj (((single C₂ (up ℤ) q).obj N).X q) ≅
      C.X n :=
    { hom := ιMapBifunctor _ _ F (up ℤ) p q n h
      inv := mapBifunctorDesc fun i j hij =>
        if hi : i = p then
          (F.map (XIsoOfEq _ hi).hom).app _ ≫ (F.obj _).map (XIsoOfEq _ (show j = q by
              change i + j = n at hij; omega)).hom
        else 0
      hom_inv_id := by
        rw [ι_mapBifunctorDesc, dif_pos rfl]
        simp
      inv_hom_id := by
        refine mapBifunctor.hom_ext fun i j hij => ?_
        change i + j = n at hij
        by_cases hi : i = p
        · subst hi
          obtain rfl : j = q := by omega
          rw [ι_mapBifunctorDesc_assoc, dif_pos rfl]
          simp [C]
        · exact (hl _ (isZero_single_obj_X (up ℤ) p M i hi) _).eq_of_src _ _ }
  let f : (F.obj (((single C₁ (up ℤ) p).obj M).X p)).obj (((single C₂ (up ℤ) q).obj N).X q) ≅
      (F.obj M).obj N :=
    (F.mapIso (singleObjXSelf (up ℤ) p M)).app _ ≪≫ (F.obj M).mapIso (singleObjXSelf (up ℤ) q N)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun m => if hm : m = n then
      XIsoOfEq _ hm ≪≫ e.symm ≪≫ f ≪≫ (singleObjXSelf (up ℤ) n _).symm ≪≫ (XIsoOfEq _ hm).symm
    else (hz m hm).iso (isZero_single_obj_X _ _ _ _ hm)) fun i j r => ?_⟩
  by_cases hi : i = n
  · have hj : j ≠ n := by have : i + 1 = j := r; omega
    exact (isZero_single_obj_X (up ℤ) n ((F.obj M).obj N) j hj).eq_of_tgt _ _
  · exact (hz i hi).eq_of_src _ _

/-- A bifunctor of complexes with objects in single degrees is its value in the sum of the
degrees. -/
theorem HomologicalComplex.nonempty_mapBifunctor_iso_of_eq_single {C₁ C₂ D : Type*} [Category* C₁]
    [Category* C₂] [Category* D] [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ M, (F.obj M).PreservesZeroMorphisms] {M : C₁} {N : C₂}
    {p q n : ℤ} (h : p + q = n) {K : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ}
    (hK : (single C₁ (up ℤ) p).obj M = K) (hL : (single C₂ (up ℤ) q).obj N = L)
    [HasMapBifunctor K L F (up ℤ)] {V : D} (hV : (F.obj M).obj N = V) :
    Nonempty (mapBifunctor K L F (up ℤ) ≅ (single D (up ℤ) n).obj V) := by
  subst hK hL hV
  exact nonempty_mapBifunctor_single_iso F M N h

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- An invertible module in one degree is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_single {M : X.Modules} (hM : M.IsInvertible) (n : ℤ) :
    isKFlatQuasicoherent X ((single X.Modules (up ℤ) n).obj M) := by
  refine isKFlatQuasicoherent_of_d_eq_zero (fun m => ?_) (fun _ _ => rfl) fun U hU m => ?_
  · by_cases h : m = n
    · subst h
      exact (Modules.qcProp X).prop_of_iso (singleObjXSelf _ m _).symm hM.isQuasicoherent
    · exact (Modules.qcProp X).prop_of_isZero (isZero_single_obj_X _ _ _ _ h)
  · by_cases h : m = n
    · subst h
      have := hM.invertible_sections hU
      exact projective_sections_of_iso (singleObjXSelf _ m M).symm U
    · exact projective_sections_of_isZero (isZero_single_obj_X _ _ _ _ h) U

/-- An invertible module in degree zero, as a K-flat complex. -/
def lineComplex (M : X.Modules) (hM : M.IsInvertible) :
    (isKFlatQuasicoherent X).FullSubcategory :=
  ⟨(single X.Modules (up ℤ) 0).obj M, isKFlatQuasicoherent_single hM 0⟩

namespace Modules

open _root_.AlgebraicGeometry.Scheme.Modules

/-- The tensor product of modules in single degrees is their tensor product in the sum of the
degrees. -/
theorem nonempty_tensorComplex_single_iso (M N : X.Modules) {p q n : ℤ} (h : p + q = n) :
    Nonempty (tensorComplex ((single X.Modules (up ℤ) p).obj M)
        ((single X.Modules (up ℤ) q).obj N) ≅
      (single X.Modules (up ℤ) n).obj (Modules.tensorObj M N)) :=
  HomologicalComplex.nonempty_mapBifunctor_iso_of_eq_single (tensorFunctor X) h rfl rfl rfl

end Modules

/-- The inverse image of a line bundle as a complex is that of the bundle. -/
theorem nonempty_kFlatPullback_lineComplex_iso (f : X ⟶ Y) {M : Y.Modules} (hM : M.IsInvertible) :
    Nonempty ((kFlatPullback f).obj (lineComplex M hM) ≅
      lineComplex ((Modules.pullback f).obj M) (hM.pullback f)) :=
  ⟨(isKFlatQuasicoherent X).fullyFaithfulι.preimageIso
    ((singleMapHomologicalComplex (Modules.pullback f) (up ℤ) 0).app M)⟩

/-- **Multiplicativity as complexes**: if the inverse image of a line bundle along `p` is the
tensor product of those along `p₁` and `p₂`, so is that of its complex. -/
theorem nonempty_kFlatPullback_lineComplex_iso_kFlatTensor (p p₁ p₂ : X ⟶ Y) {M : Y.Modules}
    (hM : M.IsInvertible)
    (e : (Modules.pullback p).obj M ≅
      Modules.tensorObj ((Modules.pullback p₁).obj M) ((Modules.pullback p₂).obj M)) :
    Nonempty ((kFlatPullback p).obj (lineComplex M hM) ≅
      (kFlatTensor X).obj
        ((kFlatPullback p₁).obj (lineComplex M hM),
          (kFlatPullback p₂).obj (lineComplex M hM))) := by
  obtain ⟨a⟩ := nonempty_kFlatPullback_lineComplex_iso p hM
  obtain ⟨a₁⟩ := nonempty_kFlatPullback_lineComplex_iso p₁ hM
  obtain ⟨a₂⟩ := nonempty_kFlatPullback_lineComplex_iso p₂ hM
  obtain ⟨c⟩ := Modules.nonempty_tensorComplex_single_iso ((Modules.pullback p₁).obj M)
    ((Modules.pullback p₂).obj M) (p := 0) (q := 0) (n := 0) rfl
  refine ⟨a ≪≫ ?_ ≪≫ ((kFlatTensor X).mapIso (a₁.prod a₂)).symm⟩
  exact (isKFlatQuasicoherent X).fullyFaithfulι.preimageIso ((single _ _ 0).mapIso e ≪≫ c.symm)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
