/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.Convolution
import Canon.Lemmas.LanglandsSatake.Exact.TwistedCharts
import Canon.Lemmas.LanglandsSatake.Fibre.ProductMember
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.ClosedProduct
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.ProductHomology
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.Straighten

/-!
# The twisted product on a chart is an external product

Let slice data over an open `u : Spec R → Amb (M + N)` hold the graphs of the loops of level `N`
there. On the open of pairs with first lattice in the open, seen as `Spec R × Amb (M + N)` by the
straightened matrices of the data, the twisted product of a module `A` of level `N` and an
invariant module `B` of level `M` is `u^* A ⊠ e_* B`, `e` the graft by unit rows.

## Main results

* `SatakeTheory.nonempty_restrict_twistedProduct_iso`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod
  smooth_prodVariety quasiCompact_prodVariety

/-- A map of varieties with image in an open factors through it. -/
theorem exists_lift_openInclusion_of_range {k : Type u} [Field k] {Y X : SmoothVariety k}
    (f : Y ⟶ X) (W : X.obj.left.Opens) (h : Set.range (toSchemeHom f) ⊆ (W : Set X.obj.left)) :
    ∃ f' : Y ⟶ restrictOpen X W, f' ≫ openInclusion X W = f := by
  have hsub : Set.range (toSchemeHom f) ⊆ Set.range W.ι := h.trans W.range_ι.ge
  let l : Y.obj.left ⟶ W.toScheme := IsOpenImmersion.lift W.ι (toSchemeHom f) hsub
  refine ⟨ObjectProperty.homMk (Over.homMk l
    ((IsOpenImmersion.lift_fac_assoc W.ι (toSchemeHom f) hsub X.obj.hom).trans (Over.w f.hom))), ?_⟩
  exact ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι (toSchemeHom f) hsub))

/-- The direct image of a holonomic complex is its direct image. -/
theorem obj_holPush_obj {k : Type u} [Field k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} {S T : SmoothVariety k} [Smooth S.obj.hom] [Smooth T.obj.hom]
    (π : S ⟶ T) (M : Hol.{w} S) :
    ((P.holPush π).obj M).obj = (directImage π.hom).obj M.obj :=
  rfl

/-- A restricted holonomic module which is a direct image along a closed immersion of a restricted
one is one as a module. -/
theorem nonempty_restrict_iso_pushforward {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} {X X' S T : SmoothVariety k} [Smooth S.obj.hom]
    [Smooth T.obj.hom] [Smooth X.obj.hom] [Smooth X'.obj.hom] (j : T ⟶ X)
    [IsOpenImmersion j.hom.left] (t : S ⟶ X') [IsOpenImmersion t.hom.left] (c : S ⟶ T)
    [IsClosedImmersion c.hom.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) {N : SheafOfModules.{u} (differentialOperatorSheaf X'.obj)}
    (hN : IsHolonomicDModule N)
    (e : (P.holPull j).obj ⟨_, holonomicComplexes_single _ hM⟩ ≅
      (P.holPush c).obj ((P.holPull t).obj ⟨_, holonomicComplexes_single _ hN⟩)) :
    Nonempty ((restrictDModules j.hom).obj M ≅
      (pushforwardDModule c.hom).obj ((restrictDModules t.hom).obj N)) := by
  obtain ⟨s₁⟩ := nonempty_holPull_single_iso (P := P) j hM
  obtain ⟨s₂⟩ := nonempty_holPull_single_iso (P := P) t hN
  obtain ⟨p⟩ := nonempty_directImage_singleObj_iso c.hom ((restrictDModules t.hom).obj N)
  exact ⟨(singleFunctor _ 0).preimageIso (s₁.symm ≪≫ (holonomicComplexes _).ι.mapIso e ≪≫
    (directImage c.hom).mapIso s₂ ≪≫ p)⟩

/-- A holonomic module is quasi-coherent. -/
theorem isQuasicoherentDModule_of_isHolonomicDModule {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    isQuasicoherentDModule X M :=
  hM.1.1

/-- The lowest cohomology of a product with the spectrum of an algebra, read on that spectrum. -/
theorem nonempty_productHomology_lowest_iso_of_eq {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K]
    [IsDomain K] (ε : K →ₐ[k] k) (d : ℕ)
    (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {J X : SmoothVariety k} (hJ : J = ⟨_, smoothSeparated_baseOver (k := k) K⟩) [Smooth X.obj.hom]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hN : IsHolonomicDModule N) :
    Nonempty ((productHomology (P := P) J ⟨_, holonomicComplexes_single X.obj hN⟩
      (-(d : ℤ) - d)).obj ≅ (singleFunctor _ 0).obj N) := by
  subst hJ
  rw [Int.sub_eq_add_neg]
  exact nonempty_productHomology_lowest_iso ε d hd hN

/-- What a complex is on a part of a chart of it. -/
theorem nonempty_holPull_iso_holPush_of_chart {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {S T V X Y F : SmoothVariety k}
    (o : V ⟶ X) (w : T ⟶ V) [Mono (toSchemeHom w)] {j : T ⟶ X} (hw : w ≫ o = j) (c : S ⟶ T)
    (t : S ⟶ F) [IsIso (toSchemeHom t)] (ι : F ⟶ V) (hsq : c ≫ w = t ≫ ι) (j₀ : F ⟶ Y) {q : S ⟶ Y}
    (hq : t ≫ j₀ = q) {E : Hol.{w} X} {N' : Hol.{w} Y} [Smooth Y.obj.hom]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hN : IsHolonomicDModule N)
    (e : (P.holPull o).obj E ≅ (P.holPush ι).obj ((P.holPull j₀).obj N'))
    (f : N'.obj ≅ (singleFunctor _ 0).obj N) :
    Nonempty ((P.holPull j).obj E ≅
      (P.holPush c).obj ((P.holPull q).obj ⟨_, holonomicComplexes_single Y.obj hN⟩)) := by
  subst hw hq
  obtain ⟨c₁⟩ := P.nonempty_holPullComp w o
  obtain ⟨c₂⟩ := P.nonempty_holPullComp t j₀
  obtain ⟨b⟩ := nonempty_pull_push_iso_of_mono I t c ι w hsq
    ((P.holPull j₀).obj ⟨_, holonomicComplexes_single Y.obj hN⟩)
  exact ⟨(c₁.app _).symm ≪≫ (P.holPull w).mapIso (e ≪≫ (P.holPush ι).mapIso
      ((P.holPull j₀).mapIso ((holonomicComplexes _).fullyFaithfulι.preimageIso
        (Y := (⟨_, holonomicComplexes_single Y.obj hN⟩ : Hol.{w} Y)) f))) ≪≫ b ≪≫
    (P.holPush c).mapIso (c₂.app _)⟩

/-- A restricted cohomology of a direct image which is a closed direct image of a restricted module
is one as a module. -/
theorem nonempty_restrict_homology_iso_pushforward {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} {X Y S T Z : SmoothVariety k} [Smooth S.obj.hom]
    [Smooth T.obj.hom] [Smooth X.obj.hom] [Smooth Y.obj.hom] [Smooth Z.obj.hom] (j : T ⟶ X)
    [IsOpenImmersion j.hom.left] (t : S ⟶ Y) [IsOpenImmersion t.hom.left] (c : S ⟶ T)
    [IsClosedImmersion c.hom.left] (π : Z ⟶ X) (E : Hol.{w} Z) (n : ℤ)
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hN : IsHolonomicDModule N)
    (e : (P.holPull j).obj (pushHomology (P := P) π E n) ≅
      (P.holPush c).obj ((P.holPull t).obj ⟨_, holonomicComplexes_single _ hN⟩)) :
    Nonempty ((restrictDModules j.hom).obj
        ((homologyFunctor _ n).obj ((directImage π.hom).obj E.obj)) ≅
      (pushforwardDModule c.hom).obj ((restrictDModules t.hom).obj N)) :=
  nonempty_restrict_iso_pushforward j t c (((P.holPush π).obj E).property.2 n) hN e

/-- The restriction of `F ⊠ G` along `v × 1` is `v^* F ⊠ G`. -/
theorem nonempty_restrict_externalProduct_left_iso {k : Type u} [Field k] [CharZero k]
    {U W Y : Over (Spec (CommRingCat.of k))} [Smooth U.hom] [Smooth W.hom] [Smooth Y.hom]
    (v : U ⟶ W) [IsOpenImmersion v.left] {q : U ⨯ Y ⟶ W ⨯ Y} [IsOpenImmersion q.left]
    (hq : q = prod.map v (𝟙 Y)) (F : SheafOfModules.{u} (differentialOperatorSheaf W))
    (G : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty ((restrictDModules q).obj (((externalProduct W Y).obj F).obj G) ≅
      ((externalProduct U Y).obj ((restrictDModules v).obj F)).obj G) :=
  ⟨((sheafTensorTransferIso q).app (((externalProduct W Y).obj F).obj G)).symm ≪≫
    (transferPullbackCongr hq).app _ ≪≫
    (((externalProductBaseExchange (Y := Y) v).app F).app G).symm ≪≫
    ((externalProduct U Y).mapIso ((sheafTensorTransferIso v).app F)).app G⟩

/-- A cohomology of a direct image whose restriction to `U × B` is the closed direct image along
`1 × γ` of a restriction of `F ⊠ G` is `F|_U ⊠ γ_* G` there. -/
theorem nonempty_restrict_homology_iso_externalProduct {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {U W B₀ B X Y Z : SmoothVariety k}
    {U₁ W₁ B₁ B₂ X₁ : Over (Spec (CommRingCat.of k))} [Smooth W₁.hom] [Smooth B₁.hom]
    [Smooth B₂.hom] [Smooth Y.obj.hom] (hU : U.obj = U₁) (hW : W.obj = W₁) (hB₀ : B₀.obj = B₁)
    (hB : B.obj = B₂) (hX : X.obj = X₁) (hY : Y = prodVariety W B₀) (π : Z ⟶ X) (E : Hol.{w} Z)
    (n : ℤ) (γ : B₀ ⟶ B) [IsClosedImmersion (toSchemeHom γ)] {γ₁ : B₁ ⟶ B₂} (hγ : HEq γ.hom γ₁)
    (j : prodVariety U B ⟶ X) {j₁ : U₁ ⨯ B₂ ⟶ X₁} (hj : HEq j.hom j₁) [IsOpenImmersion j₁.left]
    (v : U₁ ⟶ W₁) [IsOpenImmersion v.left] (q : prodVariety U B₀ ⟶ Y)
    (hq : HEq q.hom (prod.map v (𝟙 B₁)))
    {F : SheafOfModules.{u} (differentialOperatorSheaf W₁)} (hF : IsHolonomicDModule F)
    {G : SheafOfModules.{u} (differentialOperatorSheaf B₁)} (hG : IsHolonomicDModule G)
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hN₀ : IsHolonomicDModule N)
    (hN : HEq N (((externalProduct W₁ B₁).obj F).obj G))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
    (hM : HEq M ((homologyFunctor _ n).obj ((directImage π.hom).obj E.obj)))
    (e : (P.holPull j).obj (pushHomology (P := P) π E n) ≅
      (P.holPush (secondFactorMap U γ)).obj
        ((P.holPull q).obj ⟨_, holonomicComplexes_single _ hN₀⟩)) :
    Nonempty ((restrictDModules j₁).obj M ≅
      ((externalProduct U₁ B₂).obj ((restrictDModules v).obj F)).obj
        ((pushforwardDModule γ₁).obj G)) := by
  subst hU hW hB₀ hB hX hY
  cases hγ
  cases hj
  cases hN
  cases hM
  obtain ⟨v, rfl⟩ : ∃ v' : U ⟶ W, v'.hom = v := ⟨ObjectProperty.homMk v, rfl⟩
  have hq' : q.hom = prod.map v.hom (𝟙 B₀.obj) := eq_of_heq hq
  have : IsOpenImmersion q.hom.left := by
    rw [hq']
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((isPullback_prod_map_id_right v.hom B₀.obj).map (Over.forget _)).flip
      ‹IsOpenImmersion v.hom.left›
  have := U.property.1
  have := X.property.1
  have := Z.property.1
  have := isClosedImmersion_secondFactorMap U γ
  obtain ⟨e₁⟩ := nonempty_restrict_homology_iso_pushforward j q (secondFactorMap U γ) π E n hN₀ e
  obtain ⟨e₂⟩ := nonempty_restrict_externalProduct_left_iso v.hom hq' F G
  obtain ⟨e₃⟩ := nonempty_pushforward_externalProduct_right_iso I (U := U) γ
    (F := (restrictDModules v.hom).obj F) (isHolonomicDModule_restrictDModules_hom v hF) hG
  exact ⟨e₁ ≪≫ (pushforwardDModule (secondFactorMap U γ).hom).mapIso e₂ ≪≫ e₃⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {M N : ℕ}

/-- The product of the spectrum of an algebra and the lattices of a level, as a variety. -/
abbrev chartProduct (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] (L : ℕ) :
    SmoothVariety k :=
  prodVariety ⟨parameterSpace (k := k) R, smoothSeparated_baseOver R⟩ (ambientVariety ρ L)

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (D : SliceData ρ M (M + N) R) (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k)

/-- The embedded product, as a map of varieties. -/
abbrev chartEmbeddingHom : chartProduct ρ R (M + N) ⟶ latticePairs ρ (M + N) :=
  ObjectProperty.homMk (chartEmbedding D u)

/-- The graft by unit rows, as a map of varieties. -/
abbrev constantGraftHom : ambientVariety ρ M ⟶ ambientVariety ρ (M + N) :=
  ObjectProperty.homMk (constantGraft D)

/-- The pairs with first lattice in the open, from the product, as a map of varieties. -/
abbrev productPairHom : chartProduct ρ R M ⟶ ambientPair ρ (M + N) M :=
  (ObjectProperty.homMk (productFamilyIso (k := k) (ρ := ρ) (R := R) M).inv :
      chartProduct ρ R M ⟶ familyVariety ρ R M) ≫ ObjectProperty.homMk (pairInclusion ρ u)

omit [IsAlgClosed k] [CharZero k] in
/-- On the product that map is `u` times the identity. -/
theorem productPairHom_hom :
    (productPairHom ρ (M := M) u).hom = prod.map u (𝟙 (ρ.latticeAmbient M k)) := by
  change (productFamilyIso M).inv ≫ pairInclusion ρ u = _
  rw [Iso.inv_comp_eq, productFamilyIso_hom, prod.lift_map, Category.comp_id]

omit [IsAlgClosed k] in
/-- The twisted product is the lowest cohomology of the direct image of its torsor module. -/
theorem twistedProduct_obj_obj_eq [Smooth (graphPairs ρ M (M + N)).obj.hom]
    [Smooth (latticePairs ρ (M + N)).obj.hom]
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ((twistedProduct ρ M (M + N)).obj A).obj B =
      (homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (latticePairs ρ (M + N)).obj))
        (-(jetsDimension k H (2 * M) : ℤ))).obj
        ((directImage (pairVarietyHom ρ M (M + N)).hom).obj
          ((singleFunctor (SheafOfModules.{u}
            (differentialOperatorSheaf (graphPairs ρ M (M + N)).obj)) 0).obj
          (((externalProduct (graphAmbient ρ M (M + N)) (ρ.latticeAmbient M k)).obj
            ((graphLift ρ M (M + N)).obj A)).obj B))) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  exact (obj_obj_eq_of_eq_comp (graphLift ρ M (M + N))
    (externalProduct (graphAmbient ρ M (M + N)) (ρ.latticeAmbient M k))
    (pairDescent ρ M (M + N)) (K := twistedProduct ρ M (M + N)) rfl A B).trans
      (obj_eq_of_eq_comp
        (singleFunctor (SheafOfModules.{u}
          (differentialOperatorSheaf (graphPairs ρ M (M + N)).obj)) 0)
        (directImage (pairVarietyHom ρ M (M + N)).hom)
        (homologyFunctor (SheafOfModules.{u}
          (differentialOperatorSheaf (latticePairs ρ (M + N)).obj))
          (-(jetsDimension k H (2 * M) : ℤ))) (K := pairDescent ρ M (M + N)) rfl _)

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  [Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * M))]
  [IsOpenImmersion u.left] [IsOpenImmersion (chartEmbedding D u).left]
  (hq : D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left)
  (hsub : Set.range D.jetPointHom.left ⊆
    Set.range ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u.left.opensRange).ι)
  (hclosed : IsClosedImmersion (IsOpenImmersion.lift _ D.jetPointHom.left hsub))
  (hlocus : loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u.left =
    D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
      (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
        (u.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
  (hA : IsHolonomicDModule A)
  (hA₀ : IsZeroOn A
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))}
  (hB : IsHolonomicDModule B)
  (hinv : IsInvariantAlong (ρ.ambientAction M)
    (ρ.ambientProjection M (JetAlgebra k H (2 * M))) B)

set_option maxHeartbeats 800000 in
include hG hq hclosed hlocus hA hA₀ hB hinv in
/-- On the embedded product the lowest direct image of the torsor module is the closed image of
`A ⊠ B`. -/
theorem nonempty_pull_chartEmbedding_pushHomology_iso
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
    [Smooth (graphPairs ρ M (M + N)).obj.hom] [Smooth (ambientPair ρ (M + N) M).obj.hom]
    [Smooth (graphAmbient ρ M (M + N)).hom]
    (hE : IsHolonomicDModule
      (((externalProduct _ _).obj ((graphLift ρ M (M + N)).obj A)).obj B))
    (hN₀ : IsHolonomicDModule (((externalProduct _ _).obj A).obj B)) :
    Nonempty ((P.holPull (chartEmbeddingHom ρ D u)).obj
        (pushHomology (P := P) (pairVarietyHom ρ M (M + N))
          ⟨_, holonomicComplexes_single (graphPairs ρ M (M + N)).obj hE⟩
          (-(jetsDimension k H (2 * M) : ℤ))) ≅
      (P.holPush (secondFactorMap _ (constantGraftHom ρ D))).obj
        ((P.holPull (productPairHom ρ u)).obj
          ⟨_, holonomicComplexes_single (ambientPair ρ (M + N) M).obj hN₀⟩)) := by
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * M)
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * M)
  let d := jetsDimension k H (2 * M)
  let C := closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g})
  -- the module on graphs and its chart
  have hLA := isHolonomicDModule_graphLift ρ (a := M) hA
  have hrange : ∀ y ∈ (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.left.opensRange,
      y ∈ graphLocus ρ M (M + N) → y ∈ Set.range D.jetPointHom.left :=
    fun y hy hyE => (hlocus.subset ⟨(coe_graphLocus ρ M N).subset hyE, hy⟩).imp fun _ h => h.2
  have hover : ∀ s, D.jetPointHom.left s ∉ graphLocus ρ M (M + N) →
      (graphLattice ρ M (M + N)).left (D.jetPointHom.left s) ∈
        (⟨Cᶜ, isClosed_closure.isOpen_compl⟩ : (ρ.latticeAmbient (M + N) k).left.Opens) := by
    intro s hs hsC
    refine hs ((coe_graphLocus ρ M N).ge (hlocus.ge ⟨s, ?_, rfl⟩).1)
    refine (congrArg (· ∈ C) ?_).mp hsC
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun f : Spec _ ⟶ _ => f s) hq).trans (Scheme.Hom.comp_apply _ _ _))
  have : SmoothOfRelativeDimension d (D.jetPointHom ≫ graphLattice ρ M (M + N)).left := by
    rw [Over.comp_left, hq]
    have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
    have hR : SmoothOfRelativeDimension d
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M))))) :=
      MorphismProperty.of_isPullback (isPullback_SpecMap_of_isPushout _ _ _ _
        (CommRingCat.isPushout_tensorProduct k R (JetAlgebra k H (2 * M)))).flip
        (smoothOfRelativeDimension_jets hG (2 * M))
    exact (Nat.add_zero d) ▸ inferInstanceAs
      (SmoothOfRelativeDimension (d + 0)
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[k] JetAlgebra k H (2 * M)))) ≫ u.left))
  obtain ⟨γ, ι, hγ, hι, hγ', hι', hcomm⟩ := D.exists_jetSliceGeometry u hq hsub hclosed
  have : IsClosedImmersion (toSchemeHom γ) := hγ
  have : IsClosedImmersion (toSchemeHom ι) := hι
  have := (familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M).property.1
  have := (familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M).property.2.2
  have hS₁ : smoothSeparated k (parameterSpace (k := k) (R ⊗[k] JetAlgebra k H (2 * M))) :=
    smoothSeparated_baseOver (R ⊗[k] JetAlgebra k H (2 * M))
  obtain ⟨e'⟩ := nonempty_pull_externalProduct_iso_chart I ρ hS₁ D.jetPointHom _ hsub hA hLA _ hA₀
    hrange hover hB (toSchemeHom (pairVarietyHom ρ M (M + N)) ⁻¹ᵁ pairBase ρ u)
    (preimage_pairBase ρ u) γ hγ'
  have := ρ.smooth_latticeAmbient_jets M
  obtain ⟨g⟩ := nonempty_transferPullback_jetPoint_iso ρ D u hq
    (isQuasicoherentDModule_of_isHolonomicDModule hN₀)
    (exists_jetSliceMatrix_mul_eq_one M R)
    (isInvariantAlong_externalProduct _ _ _ _ (isQuasicoherentDModule_of_isHolonomicDModule hA)
      (isQuasicoherentDModule_of_isHolonomicDModule hB)
      (isQuasicoherentDModule_of_isHolonomicDModule hN₀)
      (isInvariantAlong_of_nonempty_iso (𝟙 (ρ.latticeAmbient (M + N) k)) (𝟙 _)
        (isQuasicoherentDModule_of_isHolonomicDModule hA) ⟨Iso.refl _⟩) hinv)
  let h : familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M ⟶ familyVariety ρ R M :=
    ObjectProperty.homMk
    (familyMap ρ M (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M))
      (fun j => jetSliceMatrix ρ M j R) (exists_jetSliceMatrix_mul_eq_one M R))
  let j₀ : familyVariety ρ R M ⟶ ambientPair ρ (M + N) M :=
    ObjectProperty.homMk (pairInclusion ρ u)
  let q : familyVariety ρ (R ⊗[k] JetAlgebra k H (2 * M)) M ⟶
      ⟨_, smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * M))⟩ :=
    ObjectProperty.homMk (Over.homMk (tensorParameter ρ M R (JetAlgebra k H (2 * M)))
      ((isPullback_familyMap_tensor ρ M R (JetAlgebra k H (2 * M)) _
        (exists_jetSliceMatrix_mul_eq_one M R)).w.symm.trans (Over.w h.hom)))
  have hdJ : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * M))))) :=
    smoothOfRelativeDimension_jets hG (2 * M)
  have : SmoothOfRelativeDimension d (toSchemeHom h) :=
    smoothOfRelativeDimension_familyMap_tensor ρ M R _ _ _ hdJ
  have : IsOpenImmersion (toSchemeHom j₀) := isOpenImmersion_pairInclusion ρ u
  obtain ⟨f⟩ := nonempty_directImage_single_congr (T₁ := familySource ρ R M)
    (S₁ := familySource ρ (R ⊗[k] JetAlgebra k H (2 * M)) M)
    (X₁ := ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient M k) rfl rfl rfl
    (Z := graphPairs ρ M (M + N))
    (U := toSchemeHom (pairVarietyHom ρ M (M + N)) ⁻¹ᵁ pairBase ρ u)
    (U' := toSchemeHom (pairVarietyHom ρ M (M + N)) ⁻¹ᵁ pairBase ρ u) rfl (γ := γ) (γ' := γ)
    HEq.rfl (h := h) (h₁ := familyMap ρ M (Algebra.TensorProduct.includeLeft :
        R →ₐ[k] R ⊗[k] JetAlgebra k H (2 * M))
      (fun j => jetSliceMatrix ρ M j R) (exists_jetSliceMatrix_mul_eq_one M R)) HEq.rfl (j := j₀)
    (j₁ := pairInclusion ρ u) HEq.rfl (N₁ := ((externalProduct _ _).obj A).obj B) HEq.rfl
    (M₁ := transferPullback (prod.lift (familyParameter ρ (R ⊗[k] JetAlgebra k H (2 * M)) M ≫
      D.jetPointHom) (ρ.ambientProjection M (R ⊗[k] JetAlgebra k H (2 * M))) ≫
        prod.map (graphLattice ρ M (M + N)) (𝟙 _)) (((externalProduct _ _).obj A).obj B))
    HEq.rfl e' g
  obtain ⟨loc⟩ := nonempty_localForm_homology I (pairVarietyHom ρ M (M + N)) (pairBase ρ u) γ ι h
    hcomm d q (isPullback_familyMap_tensor ρ M R (JetAlgebra k H (2 * M)) _ _).flip j₀ hE hN₀ f
    (-(d : ℤ))
  obtain ⟨low⟩ := nonempty_productHomology_lowest_iso_of_eq (P := P) (X := ambientPair ρ (M + N) M)
    (J := ⟨_, smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * M))⟩)
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * M)) d hdJ rfl hN₀
  -- the embedded product
  let t : chartProduct ρ R M ⟶ familyVariety ρ R M :=
    ObjectProperty.homMk (productFamilyIso (k := k) (ρ := ρ) (R := R) M).inv
  have : IsIso (toSchemeHom t) := inferInstanceAs (IsIso ((Over.forget _).map
    (productFamilyIso (k := k) (ρ := ρ) (R := R) M).inv))
  let j := chartEmbeddingHom ρ D u
  obtain ⟨w, hw⟩ := exists_lift_openInclusion_of_range j (pairBase ρ u)
    (range_chartEmbedding D u).le
  have : Mono (toSchemeHom w) := by
    have : Mono (toSchemeHom w ≫ toSchemeHom (openInclusion _ (pairBase ρ u))) := by
      rw [show toSchemeHom w ≫ toSchemeHom (openInclusion _ (pairBase ρ u)) = toSchemeHom j from
        congrArg toSchemeHom hw]
      exact inferInstanceAs (Mono (chartEmbedding D u).left)
    exact mono_of_mono _ (toSchemeHom (openInclusion _ (pairBase ρ u)))
  have hsq : secondFactorMap _ (constantGraftHom ρ D) ≫ w = t ≫ ι := by
    have : Mono (toSchemeHom (openInclusion (latticePairs ρ (M + N)) (pairBase ρ u))) :=
      inferInstanceAs (Mono (pairBase ρ u).ι)
    refine hom_eq_of_comp_mono (openInclusion (latticePairs ρ (M + N)) (pairBase ρ u)) ?_
    rw [Category.assoc, Category.assoc, hw, hι']
    refine ObjectProperty.hom_ext _ ?_
    change prod.map (𝟙 _) (constantGraft D) ≫ chartEmbedding D u =
      (productFamilyIso M).inv ≫ prod.lift _ _
    rw [lift_graftHom_eq, Iso.inv_hom_id_assoc]
  exact nonempty_holPull_iso_holPush_of_chart I
    (S := prodVariety ⟨parameterSpace (k := k) R, smoothSeparated_baseOver R⟩ (ambientVariety ρ M))
    (T := prodVariety ⟨parameterSpace (k := k) R, smoothSeparated_baseOver R⟩
      (ambientVariety ρ (M + N)))
    (openInclusion (latticePairs ρ (M + N)) (pairBase ρ u)) w (j := chartEmbeddingHom ρ D u) hw
    (secondFactorMap _ (constantGraftHom ρ D)) t ι hsq j₀ (q := productPairHom ρ u) rfl hN₀ loc low

include hG hq hclosed hlocus hA hA₀ hB hinv in
/-- **The twisted product on a chart is an external product.** -/
theorem nonempty_restrict_twistedProduct_iso [Smooth (parameterSpace (k := k) R).hom] :
    Nonempty ((restrictDModules (chartEmbedding D u)).obj
        (((twistedProduct ρ M (M + N)).obj A).obj B) ≅
      ((externalProduct (parameterSpace (k := k) R) (ρ.latticeAmbient (M + N) k)).obj
        ((restrictDModules u).obj A)).obj ((pushforwardDModule (constantGraft D)).obj B)) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have P : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have : Algebra.Smooth k H := hG.1
  have := smooth_graphAmbient ρ M (M + N)
  have := (graphPairs ρ M (M + N)).property.1
  have := (ambientPair ρ (M + N) M).property.1
  have := (latticePairs ρ (M + N)).property.1
  have hE : IsHolonomicDModule
      (((externalProduct _ _).obj ((graphLift ρ M (M + N)).obj A)).obj B) :=
    isHolonomicDModule_externalProduct (graphPairs ρ M (M + N)).property.1
      (isHolonomicDModule_graphLift ρ (a := M) hA) hB
  have hN₀ : IsHolonomicDModule (((externalProduct _ _).obj A).obj B) :=
    isHolonomicDModule_externalProduct (ambientPair ρ (M + N) M).property.1 hA hB
  obtain ⟨iso⟩ := nonempty_pull_chartEmbedding_pushHomology_iso ρ D u hG hq hsub hclosed hlocus
    hA hA₀ hB hinv I hE hN₀
  have : IsClosedImmersion (toSchemeHom (constantGraftHom ρ D)) :=
    isClosedImmersion_constantGraft D
  exact nonempty_restrict_homology_iso_externalProduct I
    (U := ⟨parameterSpace (k := k) R, smoothSeparated_baseOver R⟩) (W := ambientVariety ρ (M + N))
    (B₀ := ambientVariety ρ M) (B := ambientVariety ρ (M + N)) (X := latticePairs ρ (M + N))
    (Y := ambientPair ρ (M + N) M) (U₁ := parameterSpace (k := k) R)
    (W₁ := ρ.latticeAmbient (M + N) k) (B₁ := ρ.latticeAmbient M k)
    (B₂ := ρ.latticeAmbient (M + N) k) (X₁ := pairAmbient ρ (M + N))
    rfl rfl rfl rfl rfl rfl (pairVarietyHom ρ M (M + N))
    ⟨_, holonomicComplexes_single (graphPairs ρ M (M + N)).obj hE⟩
    (-(jetsDimension k H (2 * M) : ℤ)) (constantGraftHom ρ D) (γ₁ := constantGraft D) HEq.rfl
    (chartEmbeddingHom ρ D u) (j₁ := chartEmbedding D u) HEq.rfl u (productPairHom ρ (M := M) u)
    (heq_of_eq (productPairHom_hom ρ u)) hA hB hN₀ HEq.rfl
    (heq_of_eq (twistedProduct_obj_obj_eq ρ A B)) iso

end SatakeTheory

end
