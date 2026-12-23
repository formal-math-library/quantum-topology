import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ExternalInvariance

/-!
# The inverse image of an external product to the pairs over a point

The ambient over an algebra is its spectrum times the ambient.  So, once the extraordinary inverse
image of `M ⊠ B` along `x × 1` is `p^*M' ⊠ B`, that along the pairs over the point `x` is the
inverse image of `M' ⊠ B` by `p` and the projection.

## Main results

* `LanglandsSatake.nonempty_transferPullback_prodMap_externalProduct_iso`
* `LanglandsSatake.nonempty_shriekPullback_pairPoint_iso`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]

/-- The inverse image of an external product along a product of maps is the external product of
the inverse images. -/
theorem nonempty_transferPullback_prodMap_externalProduct_iso
    {X Y X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth X'.hom]
    [Smooth Y'.hom] (p : X' ⟶ X) (q : Y' ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty (transferPullback (prod.map p q) (((externalProduct X Y).obj M).obj N) ≅
      ((externalProduct X' Y').obj (transferPullback p M)).obj (transferPullback q N)) := by
  have := smooth_prod_hom ‹Smooth X'.hom› ‹Smooth Y'.hom›
  obtain ⟨e⟩ := nonempty_transferPullback_externalProduct_iso (prod.map p q) M N
  obtain ⟨t⟩ := nonempty_tensorOverFunctions_iso
    ((transferPullbackCongr (prod.map_fst p q)).app M ≪≫
      ((transferPullbackCompIso prod.fst p).app M).symm)
    ((transferPullbackCongr (prod.map_snd p q)).app N ≪≫
      ((transferPullbackCompIso prod.snd q).app N).symm)
  rw [externalProduct_obj_obj X' Y']
  exact ⟨e ≪≫ t⟩

/-- Inverse images along the identity of a product factor. -/
theorem nonempty_externalProduct_id_iso {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty (((externalProduct X Y).obj M).obj (transferPullback (𝟙 Y) N) ≅
      ((externalProduct X Y).obj M).obj N) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  obtain ⟨t⟩ := nonempty_tensorOverFunctions_iso
    (Iso.refl (transferPullback (prod.fst : X ⨯ Y ⟶ X) M))
    ((transferPullbackCompIso (prod.snd : X ⨯ Y ⟶ Y) (𝟙 Y)).app N ≪≫
      (transferPullbackCongr (Category.comp_id _)).app N)
  rw [externalProduct_obj_obj, externalProduct_obj_obj]
  exact ⟨t⟩

variable [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

omit [IsAlgClosed k] in
include P in
/-- Composed with an isomorphism, an extraordinary inverse image which is a module is its inverse
image. -/
theorem nonempty_shriekPullback_comp_isIso {S₀ T Z : SmoothVariety k} (φ : S₀ ⟶ T) [IsIso φ.hom]
    (g : T ⟶ Z) {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (hM : haveI := Z.property.1; IsHolonomicDModule M)
    {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (e : (shriekPullback g.hom).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ 0).obj L) :
    Nonempty ((shriekPullback (φ ≫ g).hom).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj (transferPullback φ.hom L)) := by
  have := Z.property.1
  have := T.property.1
  have : IsIso φ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map φ.hom))
  have : SmoothOfRelativeDimension 0 (toSchemeHom φ) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 φ.hom.left)
  obtain ⟨c⟩ := P.nonempty_holPullComp φ g
  obtain ⟨s⟩ := nonempty_shriekPullback_single_shift_iso φ 0 L
  exact ⟨((holonomicComplexes _).ι.mapIso
      (c.app ⟨_, holonomicComplexes_single Z.obj hM⟩)).symm ≪≫
    (shriekPullback φ.hom).mapIso e ≪≫ s ≪≫ (shiftFunctorZero _ ℤ).app _⟩

omit [IsAlgClosed k] in
include P in
/-- Composed with an isomorphism, an extraordinary inverse image which is an inverse image is the
inverse image by the composite, on spaces beneath smooth varieties. -/
theorem nonempty_shriekPullback_comp_iso_transfer {S₀ T Z : SmoothVariety k} (φ : S₀ ⟶ T)
    [IsIso φ.hom] (g : T ⟶ Z) {S₁ T₁ Z₁ W : Over (Spec (CommRingCat.of k))} (hS : S₀.obj = S₁)
    (hT : T.obj = T₁) (hZ : Z.obj = Z₁) [Smooth S₁.hom] [QuasiCompact S₁.hom] [Smooth T₁.hom]
    [QuasiCompact T₁.hom] [Smooth Z₁.hom] [Smooth W.hom] {φ₁ : S₁ ⟶ T₁} (hφ : HEq φ.hom φ₁)
    {g₁ : T₁ ⟶ Z₁} (hg : HEq g.hom g₁) {f : S₁ ⟶ Z₁} (hf : φ₁ ≫ g₁ = f) {q : T₁ ⟶ W}
    {v : S₁ ⟶ W} (hv : φ₁ ≫ q = v) {M : SheafOfModules.{u} (differentialOperatorSheaf Z₁)}
    (hM : IsHolonomicDModule M) {L : SheafOfModules.{u} (differentialOperatorSheaf T₁)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf W)} (l : L ≅ transferPullback q N)
    (e : (shriekPullback g₁).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ 0).obj L) :
    Nonempty ((shriekPullback f).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj (transferPullback v N)) := by
  subst hS hT hZ; cases hφ; cases hg; subst hf hv
  obtain ⟨c⟩ := nonempty_shriekPullback_comp_isIso P φ g hM e
  exact ⟨c ≪≫ (singleFunctor _ 0).mapIso ((transferBimodule φ.hom).sheafTensorOnSheaves.mapIso l ≪≫
    (transferPullbackCompIso φ.hom q).app N)⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a : ℕ}
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  {G T : Over (Spec (CommRingCat.of k))} (hG : smoothSeparated k G) (hT : smoothSeparated k T)
  (x : parameterSpace (k := k) S ⟶ G) (q : G ⟶ T)
  (hS : smoothSeparated k (parameterSpace (k := k) S))
  {M : SheafOfModules.{u} (differentialOperatorSheaf G)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf T)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

omit [IsAlgClosed k] in
include P hT in
/-- **The pairs over a point.** If `(x × 1)^! (M ⊠ B)` is `(x q)^* M' ⊠ B`, the extraordinary
inverse image of `M ⊠ B` to the pairs over `x` is the inverse image of `M' ⊠ B` by `q` and the
identity. -/
theorem nonempty_shriekPullback_pairPoint_iso
    (hMB : haveI := hG.1; haveI := (smoothSeparated_latticeAmbient ρ a).1
      haveI := smooth_prod_hom hG.1 (smoothSeparated_latticeAmbient ρ a).1
      IsHolonomicDModule (((externalProduct G (ρ.latticeAmbient a k)).obj M).obj B))
    (e : haveI := (smoothSeparated_prod hG (smoothSeparated_latticeAmbient ρ a)).1
      haveI := (smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)).1
      haveI := (smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)).2.2
      (shriekPullback (prod.map x (𝟙 (ρ.latticeAmbient a k)))).obj ((singleFunctor _ 0).obj
        (((externalProduct G (ρ.latticeAmbient a k)).obj M).obj B)) ≅
      (singleFunctor _ 0).obj
        (((externalProduct _ (ρ.latticeAmbient a k)).obj (transferPullback (x ≫ q) M')).obj B)) :
    haveI := (smoothSeparated_prod hG (smoothSeparated_latticeAmbient ρ a)).1
    haveI := (smoothSeparated_familySource ρ S a).1
    haveI := (smoothSeparated_familySource ρ S a).2.2
    Nonempty ((shriekPullback (prod.lift (familyParameter ρ S a ≫ x)
        (ρ.ambientProjection a S))).obj ((singleFunctor _ 0).obj
          (((externalProduct G (ρ.latticeAmbient a k)).obj M).obj B)) ≅
      (singleFunctor _ 0).obj (transferPullback
        (prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S) ≫ prod.map q (𝟙 _))
        (((externalProduct T (ρ.latticeAmbient a k)).obj M').obj B))) := by
  have := hG.1
  have := hT.1
  have := hS.1
  have := (smoothSeparated_latticeAmbient ρ a).1
  have := (smoothSeparated_prod hT (smoothSeparated_latticeAmbient ρ a)).1
  have := (smoothSeparated_familySource ρ S a).1
  have := (smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)).1
  have := (smoothSeparated_prod hG (smoothSeparated_latticeAmbient ρ a)).1
  let φ : familyVariety ρ S a ⟶
      (⟨_, smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)⟩ : SmoothVariety k) :=
    ObjectProperty.homMk (prod.lift (familyParameter ρ S a) (ρ.ambientProjection a S))
  have : IsIso φ.hom := by
    have := isIso_familySource_lift ρ S a
    have h : φ.hom = prod.lift (ρ.ambientProjection a S) (familyParameter ρ S a) ≫
        (prod.braiding (ρ.latticeAmbient a k) (parameterSpace (k := k) S)).hom := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.braiding_hom, prod.lift_fst, prod.lift_snd]
        exact prod.lift_fst _ _
      · rw [Category.assoc, prod.braiding_hom, prod.lift_snd, prod.lift_fst]
        exact prod.lift_snd _ _
    rw [h]
    infer_instance
  let g : (⟨_, smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)⟩ : SmoothVariety k) ⟶
      ⟨_, smoothSeparated_prod hG (smoothSeparated_latticeAmbient ρ a)⟩ :=
    ObjectProperty.homMk (prod.map x (𝟙 (ρ.latticeAmbient a k)))
  have hcomp : prod.lift (familyParameter ρ S a) (ρ.ambientProjection a S) ≫
      prod.map x (𝟙 (ρ.latticeAmbient a k)) =
      prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S) := by
    rw [prod.lift_map, Category.comp_id]
  obtain ⟨m⟩ := nonempty_transferPullback_prodMap_externalProduct_iso (x ≫ q)
    (𝟙 (ρ.latticeAmbient a k)) M' B
  obtain ⟨i⟩ := nonempty_externalProduct_id_iso (transferPullback (x ≫ q) M') B
  have := (smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)).2.2
  have := (smoothSeparated_familySource ρ S a).2.2
  exact nonempty_shriekPullback_comp_iso_transfer P φ g (S₁ := familySource ρ S a)
    (T₁ := parameterSpace (k := k) S ⨯ ρ.latticeAmbient a k)
    (Z₁ := G ⨯ ρ.latticeAmbient a k) (W := T ⨯ ρ.latticeAmbient a k)
    rfl rfl rfl
    (φ₁ := prod.lift (familyParameter ρ S a) (ρ.ambientProjection a S)) HEq.rfl
    (g₁ := prod.map x (𝟙 (ρ.latticeAmbient a k))) HEq.rfl hcomp
    (q := prod.map (x ≫ q) (𝟙 (ρ.latticeAmbient a k)))
    (v := prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S) ≫
      prod.map q (𝟙 (ρ.latticeAmbient a k)))
    (by rw [prod.lift_map, prod.lift_map, Category.assoc]) hMB
    (L := ((externalProduct _ _).obj (transferPullback (x ≫ q) M')).obj B)
    (N := ((externalProduct T (ρ.latticeAmbient a k)).obj M').obj B) (i.symm ≪≫ m.symm) e

end SatakePackage.LanglandsSatake
