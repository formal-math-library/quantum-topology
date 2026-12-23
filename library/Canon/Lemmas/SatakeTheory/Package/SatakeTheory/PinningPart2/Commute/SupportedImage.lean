import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartTotal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The right adjoint of the inverse image keeps holonomicity and supports

Along a smooth map `f` of smooth separated quasi-compact schemes the right adjoint of the inverse
image takes a holonomic module to a bounded complex with holonomic cohomology, whose stalks vanish
over every open over whose preimage the module vanishes: on the part of each relative dimension it
is the direct image shifted.

## Main results

* `SatakeTheory.holonomicComplexes_kInjectiveDerived`
* `SatakeTheory.isZero_stalk_homology_kInjectiveDerived`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

section Parts

variable {C D E A : Type*} [Category C] [Category D] [Category E] [Category A] [Preadditive C]
  [Preadditive D] [Preadditive E] [Preadditive A] [HasFiniteBiproducts C] {J : Type} [Finite J]
  {L : J → C ⥤ C} {K : C} {S : C ⥤ D} [S.Additive] {R T : D ⥤ E} [R.Additive] {U : J → E ⥤ E}

/-- Let an object be the finite sum of its parts, on each of which the functor `R` is `T` followed
by another one. Then a property closed under finite products that the latter have holds for the
value of `R`. -/
private theorem prop_obj_of_parts [HasFiniteBiproducts E] (P : ObjectProperty E)
    [P.IsClosedUnderFiniteProducts] [P.IsClosedUnderIsomorphisms]
    (e : Nonempty ((⨁ fun a => (L a).obj K) ≅ K))
    (i : ∀ a, Nonempty (L a ⋙ S ⋙ R ≅ L a ⋙ S ⋙ T ⋙ U a))
    (h : ∀ a, P ((U a).obj (T.obj (S.obj ((L a).obj K))))) : P (R.obj (S.obj K)) := by
  obtain ⟨e⟩ := e
  exact P.prop_of_iso ((biproduct.isoProduct _).symm ≪≫ ((S ⋙ R).mapBiproduct _).symm ≪≫
    (S ⋙ R).mapIso e) (P.prop_product fun a =>
      (i a).elim fun i => P.prop_of_iso (i.app K).symm (h a))

/-- The same for the values that two other functors kill. -/
private theorem isZero_obj_of_parts {B : Type*} [Category B] [Preadditive B] [HasFiniteBiproducts B]
    {H : E ⥤ A} [H.Additive] {G : A ⥤ B} [G.Additive] {V : J → E ⥤ A}
    (e : Nonempty ((⨁ fun a => (L a).obj K) ≅ K))
    (i : ∀ a, Nonempty (L a ⋙ S ⋙ R ≅ L a ⋙ S ⋙ T ⋙ U a)) (j : ∀ a, U a ⋙ H ≅ V a)
    (h : ∀ a, IsZero (G.obj ((V a).obj (T.obj (S.obj ((L a).obj K)))))) :
    IsZero (G.obj (H.obj (R.obj (S.obj K)))) := by
  obtain ⟨e⟩ := e
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun a =>
    IsZero.eq_of_tgt ?_ _ _)) (((S ⋙ R ⋙ H ⋙ G).mapIso e).symm ≪≫ (S ⋙ R ⋙ H ⋙ G).mapBiproduct _)
  exact (i a).elim fun i => (h a).of_iso (G.mapIso (H.mapIso (i.app K) ≪≫ (j a).app _))

end Parts

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift
  HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]
  (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (f : X ⟶ Y) [Smooth f.left]
  {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : IsHolonomicDModule K)

omit [Smooth f.left] [IsAlgClosed k]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint] in
include hX hK in
/-- The extension of a holonomic module from a part of a relative dimension is holonomic. -/
theorem isHolonomicDModule_extendFromPart (r : ℤ) :
    IsHolonomicDModule ((extendFromOpen (relativeDimensionPart f r)
      (differentialOperatorSheaf X)).obj K) := by
  have := hX.2.2
  have := compactSpace_of_quasiCompact X
  have hc := isClosed_relativeDimensionPart f r
  have : CompactSpace (relativeDimensionPart f r) := isCompact_iff_compactSpace.1 hc.isCompact
  have : QuasiCompact ((relativeDimensionPart f r).ι ≫ X.hom) :=
    (quasiCompact_iff_compactSpace _).2 ‹_›
  have := hX.2.1
  have : QuasiCompact (relativeDimensionPart f r).ι := QuasiCompact.of_comp _ X.hom
  exact isHolonomicDModule_extendFromOpen _ hK

include hX hY hK in
/-- **The right adjoint of the inverse image of a holonomic module is a bounded complex with
holonomic cohomology.** -/
theorem holonomicComplexes_kInjectiveDerived :
    holonomicComplexes Y
      ((kInjectiveDerived (transferBimodule f).sheafHom).obj ((singleFunctor _ 0).obj K)) := by
  have := hX.2.2
  have := compactSpace_of_quasiCompact X
  have : Finite {r : ℤ // relativeDimensionPart f r ≠ ⊥} :=
    (finite_relativeDimensionPart_ne_bot f).to_subtype
  let P : {r : ℤ // relativeDimensionPart f r ≠ ⊥} → X.left.Opens := fun a =>
    relativeDimensionPart f a.1
  have hc : ⨆ a, P a = ⊤ := eq_top_iff.2 fun y hy => by
    obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hy)
    exact Opens.mem_iSup.2 ⟨⟨r, fun e => Set.notMem_empty y
      ((Opens.coe_bot (α := X.left)) ▸ e ▸ hr)⟩, hr⟩
  have : (holonomicComplexes Y).IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.mk'
  refine prop_obj_of_parts (holonomicComplexes Y) (nonempty_parts_biproduct_iso
    (isClosed_relativeDimensionIndex f) (pairwise_disjoint_relativeDimensionIndex f) hc K)
    (fun a => nonempty_kInjectiveDerived_part_iso f a.1) fun a =>
      (holonomicComplexes Y).le_shift _ _ ?_
  obtain ⟨S, rfl⟩ : ∃ S : SmoothVariety k, S.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : SmoothVariety k, T.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : S ⟶ T, φ.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  exact (holonomicPreservation.{u + 1} (k := k)).push φ _
    (holonomicComplexes_of_module (isHolonomicDModule_extendFromPart hX φ.hom hK a.1))

include hX hY hK in
/-- **The stalks of its cohomology vanish over an open over whose preimage the module vanishes.** -/
theorem isZero_stalk_homology_kInjectiveDerived {W : Y.left.Opens}
    (hW : IsZeroOn K (f.left ⁻¹ᵁ W)) (n : ℤ) {y : Y.left} (hy : y ∈ W) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj
      ((homologyFunctor _ n).obj ((kInjectiveDerived (transferBimodule f).sheafHom).obj
        ((singleFunctor _ 0).obj K)))) := by
  have := hX.2.2
  have := compactSpace_of_quasiCompact X
  have : Finite {r : ℤ // relativeDimensionPart f r ≠ ⊥} :=
    (finite_relativeDimensionPart_ne_bot f).to_subtype
  let P : {r : ℤ // relativeDimensionPart f r ≠ ⊥} → X.left.Opens := fun a =>
    relativeDimensionPart f a.1
  have hc : ⨆ a, P a = ⊤ := eq_top_iff.2 fun y hy => by
    obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hy)
    exact Opens.mem_iSup.2 ⟨⟨r, fun e => Set.notMem_empty y
      ((Opens.coe_bot (α := X.left)) ▸ e ▸ hr)⟩, hr⟩
  refine isZero_obj_of_parts (nonempty_parts_biproduct_iso (isClosed_relativeDimensionIndex f)
    (pairwise_disjoint_relativeDimensionIndex f) hc K)
    (fun a => nonempty_kInjectiveDerived_part_iso f a.1)
    (fun a => (homologyFunctor _ 0).shiftIso (-a.1) n (-a.1 + n) rfl) fun a => ?_
  let K' := (extendFromOpen (relativeDimensionPart f a.1) (differentialOperatorSheaf X)).obj K
  have hW' : IsZeroOn K' (f.left ⁻¹ᵁ W) := by
    have hs : SplitMono (extendFromClopenSection (differentialOperatorSheaf X)
        (isClosed_relativeDimensionPart f a.1) K) :=
      ⟨(extendFromOpenUnit _ _).app K, extendFromClopenSection_unit _ _ K⟩
    have := hs.mono
    exact fun V hV => ⟨fun _ _ => app_injective_of_mono (extendFromClopenSection
      (differentialOperatorSheaf X) (isClosed_relativeDimensionPart f a.1) K) V
      ((hW V hV).elim _ _)⟩
  refine Semipurity.isZero_stalkAb_of_isZeroOn (V := W) ?_ hy
  -- the direct image of a module that vanishes over `W` vanishes over `W`
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs.{u + 1}
    (P := holonomicPreservation (k := k))
  have hK' := isHolonomicDModule_extendFromPart hX f hK a.1
  obtain ⟨S, rfl⟩ : ∃ S : SmoothVariety k, S.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : SmoothVariety k, T.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : S ⟶ T, φ.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  have := T.property.1
  let j : restrictOpen T W ⟶ T := openInclusion T W
  have := (restrictOpen T W).property.1
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have : Smooth (toSchemeHom j) := inferInstanceAs (Smooth W.ι)
  have h0 := (isZero_shriekPullback_iff j.hom _).1
    ((holonomicComplexes (restrictOpen T W).obj).ι.map_isZero
      (I.operations.vanishesOn_push φ (M := ⟨_, holonomicComplexes_of_module hK'⟩)
        ((vanishesOn_single_iff I (Y := S) _ _ hK'.isQuasicoherent (Iso.refl _)).2 hW')))
  obtain ⟨i'⟩ := nonempty_homology_derivedInverseImage_iso j
    ((holonomicPreservation.{u + 1} (k := k)).push φ _ (holonomicComplexes_of_module hK'))
    (-a.1 + n)
  have := isZeroOn_range_of_isZero_transferPullback j.hom
    (((homologyFunctor _ (-a.1 + n)).map_isZero h0).of_iso i'.symm)
  rwa [show j.hom.left.opensRange = W from W.opensRange_ι] at this

end SatakePackage.SatakeTheory

end
