import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Operations
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.OpenExtensionRestrict
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.RestrictionExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# The image of the inverse image along a projection is local

For the projection `p : S ⟶ B` from the product with the spectrum of a smooth domain with a
rational point, a module on `S` which over the members of an open cover of `B` is the inverse
image of a holonomic module is the inverse image of one: the inverse image is fully faithful over
every affine open of `B`, so the local modules glue.

## Main results

* `LanglandsSatake.exists_transferPullback_iso_of_local`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section OpenImmersion

variable {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]

omit [CharZero k] in
/-- A map invertible on restriction along an open immersion is bijective on the sections inside
the image. -/
theorem bijective_app_of_isIso_restrictDModules
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (f : A ⟶ B)
    [IsIso ((restrictDModules j).map f)] {O : Y.left.Opens} (hO : O ≤ j.left.opensRange) :
    Function.Bijective (f.val.app (op O)) := by
  have hO' : j.left ''ᵁ (j.left ⁻¹ᵁ O) = O := by
    rw [j.left.image_preimage_eq_opensRange_inf, inf_eq_right.2 hO]
  let g := (restrictDModules j).map f
  have h : Function.Bijective (g.val.app (op (j.left ⁻¹ᵁ O))) :=
    Function.bijective_iff_has_inverse.2 ⟨(inv g).val.app (op (j.left ⁻¹ᵁ O)),
      fun z => congr(($(IsIso.hom_inv_id g)).val.app (op (j.left ⁻¹ᵁ O)) z),
      fun z => congr(($(IsIso.inv_hom_id g)).val.app (op (j.left ⁻¹ᵁ O)) z)⟩
  change Function.Bijective (f.val.app (op (j.left ''ᵁ (j.left ⁻¹ᵁ O)))) at h
  rwa [hO'] at h

omit [CharZero k] in
/-- A map bijective on the sections inside the image is invertible on restriction. -/
theorem isIso_restrictDModules_map_of_bijective
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (f : A ⟶ B)
    (hf : ∀ O ≤ j.left.opensRange, Function.Bijective (f.val.app (op O))) :
    IsIso ((restrictDModules j).map f) :=
  isIso_of_bijective_app_affine _ fun W _ => hf _ (j.left.image_le_opensRange W)

omit [CharZero k] in
/-- Maps into the extension from an open are the maps of restrictions along its inclusion. -/
theorem bijective_restrictDModules_map_of_eq {W : Y.left.Opens} (hW : j.left.opensRange = W)
    (M N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Function.Bijective fun h : M ⟶ (extendFromOpen W (differentialOperatorSheaf Y)).obj N =>
      (restrictDModules j).map h := by
  subst hW
  exact bijective_restrictDModules_map j M N

end OpenImmersion

section Square

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D'] {T : C ⥤ C'}
  {r : C ⥤ D} {r' : C' ⥤ D'} {P : D ⥤ D'} (e : T ⋙ r' ≅ r ⋙ P)

include e

/-- In a square of functors, a map inverted by `r` is inverted by `T` and then `r'`. -/
theorem isIso_map_map_of_square {A A' : C} (f : A ⟶ A') [IsIso (r.map f)] :
    IsIso (r'.map (T.map f)) :=
  have : IsIso ((r ⋙ P).map f) := inferInstanceAs (IsIso (P.map (r.map f)))
  (NatIso.isIso_map_iff e f).2 this

/-- In a square of functors, if `r`, `r'` and `P` are bijective on the maps at hand, so is
`h ↦ T.map h ≫ u'` for `u'` inverted by `r'`. -/
theorem bijective_map_comp_of_square {A E : C} {E' : C'} (u' : T.obj E ⟶ E') [IsIso (r'.map u')]
    (hr : Function.Bijective fun h : A ⟶ E => r.map h)
    (hP : Function.Bijective fun g : r.obj A ⟶ r.obj E => P.map g)
    (hr' : Function.Bijective fun g : T.obj A ⟶ E' => r'.map g) :
    Function.Bijective fun h : A ⟶ E => T.map h ≫ u' := by
  refine hr'.of_comp_iff' _ |>.1 ?_
  have h : (fun h : A ⟶ E => r'.map (T.map h ≫ u')) = fun h =>
      ((e.app A).homCongr (e.app E)).symm (P.map (r.map h)) ≫ r'.map u' := funext fun h => by
    rw [Functor.map_comp]
    refine congrArg (· ≫ r'.map u') ?_
    exact ((Iso.eq_comp_inv (e.app E)).2 (e.hom.naturality h)).trans (Category.assoc _ _ _)
  change Function.Bijective fun h : A ⟶ E => r'.map (T.map h ≫ u')
  rw [h]
  exact ((asIso (r'.map u')).homToEquiv.bijective).comp
    ((Equiv.bijective _).comp (hP.comp hr))

end Square

section Extension

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {D D' : Type*} [Category* D] [Category* D']
  {T : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} {r : SheafOfModules.{u} R ⥤ D}
  {r' : SheafOfModules.{u} S ⥤ D'} {P : D ⥤ D'} {W : Opens X} {W' : Opens Y}

/-- In a square over restrictions to `W` and `W'`, the maps into an extension from `W` are the
maps of their images into the extension from `W'`. -/
theorem bijective_map_comp_unit_of_square (e : T ⋙ r' ≅ r ⋙ P)
    (hr : ∀ M N, Function.Bijective fun h : M ⟶ (extendFromOpen W R).obj N => r.map h)
    (hr' : ∀ M N, Function.Bijective fun h : M ⟶ (extendFromOpen W' S).obj N => r'.map h)
    (hinv : ∀ (A B : SheafOfModules.{u} S) (f : A ⟶ B),
      (∀ O ≤ W', Function.Bijective (f.val.app (op O))) → IsIso (r'.map f))
    (A A' : SheafOfModules.{u} R)
    (hP : Function.Bijective fun g : r.obj A ⟶ r.obj ((extendFromOpen W R).obj A') => P.map g) :
    Function.Bijective fun h : A ⟶ (extendFromOpen W R).obj A' =>
      T.map h ≫ (extendFromOpenUnit W' S).app (T.obj ((extendFromOpen W R).obj A')) :=
  have := hinv _ _ ((extendFromOpenUnit W' S).app (T.obj ((extendFromOpen W R).obj A')))
    fun _ hO => bijective_extendFromOpenUnit_app_of_le hO
  bijective_map_comp_of_square e _ (hr A A') hP (hr' _ _)

end Extension

section Restrict

omit [CharZero k]

variable {Y Y' V V' : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) (j' : V' ⟶ Y')
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
  (T : @SheafOfModules.{u} (@Opens Y.left Y.left.toPresheafedSpace.carrier.str) _
      (@Opens.grothendieckTopology Y.left Y.left.toPresheafedSpace.carrier.str)
      (differentialOperatorSheaf Y) ⥤
    @SheafOfModules.{u} (@Opens Y'.left Y'.left.toPresheafedSpace.carrier.str) _
      (@Opens.grothendieckTopology Y'.left Y'.left.toPresheafedSpace.carrier.str)
      (differentialOperatorSheaf Y'))
  {P : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf V')}
  (e : T ⋙ restrictDModules j' ≅ restrictDModules j ⋙ P)
  {W : @Opens Y.left Y.left.toPresheafedSpace.carrier.str}
  {W' : @Opens Y'.left Y'.left.toPresheafedSpace.carrier.str}
  (hr : j.left.opensRange = W) (hr' : j'.left.opensRange = W')

include e hr hr'

/-- A map bijective on the sections inside `W` goes to one bijective on those inside `W'`. -/
theorem bijective_map_app_of_square {A A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (f : A ⟶ A') (hf : ∀ O ≤ W, Function.Bijective (f.val.app (op O)))
    {O : @Opens Y'.left Y'.left.toPresheafedSpace.carrier.str} (hO : O ≤ W') :
    Function.Bijective ((T.map f).val.app (op O)) := by
  have := isIso_restrictDModules_map_of_bijective j f fun O hO => hf O (hr ▸ hO)
  have := isIso_map_map_of_square e f
  exact bijective_app_of_isIso_restrictDModules j' (T.map f) (hO.trans hr'.ge)

end Restrict

variable {B S : SmoothVariety k} (p : S ⟶ B) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S.obj.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback (toSchemeHom p) q B.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include d ε q hq in
/-- **A module that is locally an inverse image along the projection is one.** -/
theorem exists_transferPullback_iso_of_local
    (N : SheafOfModules.{u} (differentialOperatorSheaf S.obj))
    (hN : ∀ x : B.obj.left, ∃ (U : B.obj.left.Opens)
        (M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)),
      x ∈ U ∧ (haveI := B.property.1; IsHolonomicDModule M) ∧
      Nonempty ((restrictDModules (openInclusion S (toSchemeHom p ⁻¹ᵁ U)).hom).obj
          ((transferBimodule p.hom).sheafTensorOnSheaves.obj M) ≅
        (restrictDModules (openInclusion S (toSchemeHom p ⁻¹ᵁ U)).hom).obj N)) :
    ∃ M₀ : SheafOfModules.{u} (differentialOperatorSheaf B.obj),
      (haveI := B.property.1; IsHolonomicDModule M₀) ∧
      Nonempty ((transferBimodule p.hom).sheafTensorOnSheaves.obj M₀ ≅ N) := by
  classical
  have := B.property.1
  have := B.property.2.1
  have := B.property.2.2
  have := S.property.1
  let R := differentialOperatorSheaf B.obj
  let R' := differentialOperatorSheaf S.obj
  let T := (transferBimodule p.hom).sheafTensorOnSheaves
  have : B.obj.left.IsSeparated := ⟨by
    rw [← terminal.comp_from B.obj.hom]
    infer_instance⟩
  have : CompactSpace B.obj.left := QuasiCompact.compactSpace_of_compactSpace B.obj.hom
  have hqc : ∀ V : B.obj.left.Opens, IsAffineOpen V → QuasiCompact V.ι := fun V hV => by
    have : IsAffine V := hV
    have : IsAffineHom V.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
      (W' := @IsSeparated) V.ι (terminal.from B.obj.left) inferInstance inferInstance
    infer_instance
  have hhol : ∀ V : B.obj.left.Opens, IsAffineOpen V → ∀ M, IsHolonomicDModule M →
      IsHolonomicDModule ((extendFromOpen V R).obj M) := fun V hV _ hM =>
    haveI := hqc V hV
    isHolonomicDModule_extendFromOpen V hM
  -- an affine cover with local modules
  choose U M hxU hM e using hN
  choose V hV hxV hVU using fun x => exists_isAffineOpen_mem_and_subset (hxU x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set B.obj.left))
    (fun x => (V x).2) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  let ι : Type := Fin s.card
  let x₀ : ι → B.obj.left := fun i => (s.equivFin.symm i).1
  have hcov : ⨆ i, toSchemeHom p ⁻¹ᵁ V (x₀ i) = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨x, hxs, hy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (toSchemeHom p y)))
    exact Opens.mem_iSup.2 ⟨s.equivFin ⟨x, hxs⟩, by simpa [x₀] using hy⟩
  have hloc : ∀ i : ι, ∃ a : T.obj (M (x₀ i)) ⟶
      (extendFromOpen (toSchemeHom p ⁻¹ᵁ V (x₀ i)) R').obj N,
      ∀ O ≤ toSchemeHom p ⁻¹ᵁ V (x₀ i), Function.Bijective (a.val.app (op O)) := fun i => by
    have hle := (toSchemeHom p).preimage_mono (hVU (x₀ i))
    obtain ⟨a, ha⟩ : ∃ a : T.obj (M (x₀ i)) ⟶
        (extendFromOpen (toSchemeHom p ⁻¹ᵁ U (x₀ i)) R').obj N,
        ∀ O ≤ toSchemeHom p ⁻¹ᵁ U (x₀ i), Function.Bijective (a.val.app (op O)) := by
      have h := exists_bijective_map_extendFromOpen _ (e (x₀ i)).some
      have hr : (openInclusion S (toSchemeHom p ⁻¹ᵁ U (x₀ i))).hom.left.opensRange =
          toSchemeHom p ⁻¹ᵁ U (x₀ i) := Scheme.Opens.opensRange_ι _
      exact hr ▸ h
    exact ⟨a ≫ (extendFromOpenMap R' hle).app N, fun O hO =>
      (bijective_extendFromOpenMap_app hle (inf_le_right.trans hO)).comp (ha O (hO.trans hle))⟩
  choose a ha using hloc
  -- over an affine open it is the inverse image along the restricted projection
  have key : ∀ W : B.obj.left.Opens,
      ∃ (pW : restrictOpen S (toSchemeHom p ⁻¹ᵁ W) ⟶ restrictOpen B W),
        Nonempty (T ⋙ restrictDModules (openInclusion S (toSchemeHom p ⁻¹ᵁ W)).hom ≅
          restrictDModules (openInclusion B W).hom ⋙
            (transferBimodule pW.hom).sheafTensorOnSheaves) ∧
        ∀ A A' : SheafOfModules.{u} (differentialOperatorSheaf (restrictOpen B W).obj),
          (haveI := (restrictOpen B W).property.1; isQuasicoherentDModule _ A') →
          Function.Bijective fun g : A ⟶ A' =>
            (transferBimodule pW.hom).sheafTensorOnSheaves.map g := fun W => by
    let pW := restrictHom p W (toSchemeHom p ⁻¹ᵁ W) le_rfl
    let j := openInclusion B W
    let j' := openInclusion S (toSchemeHom p ⁻¹ᵁ W)
    have := (restrictOpen B W).property.1
    have := (restrictOpen S (toSchemeHom p ⁻¹ᵁ W)).property.1
    have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion W.ι)
    have : IsOpenImmersion j'.hom.left :=
      inferInstanceAs (IsOpenImmersion (toSchemeHom p ⁻¹ᵁ W).ι)
    have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
    have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
    have hpW : pW.hom.left = toSchemeHom p ∣_ W := Scheme.Hom.resLE_eq_morphismRestrict ..
    have hsq : IsPullback pW.hom.left ((toSchemeHom p ⁻¹ᵁ W).ι ≫ q) (restrictOpen B W).obj.hom
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
      rw [hpW]
      exact (isPullback_morphismRestrict (toSchemeHom p) W).paste_vert hq
    have : SmoothOfRelativeDimension d pW.hom.left := by
      rw [hpW]
      exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
        (isPullback_morphismRestrict (toSchemeHom p) W).flip ‹_›
    have hc : j'.hom ≫ p.hom = pW.hom ≫ j.hom :=
      congrArg (fun f => f.hom) (restrictHom_comp p W (toSchemeHom p ⁻¹ᵁ W) le_rfl).symm
    exact ⟨pW, ⟨Functor.isoWhiskerLeft T (sheafTensorTransferIso j'.hom).symm ≪≫
      transferPullbackCompIso j'.hom p.hom ≪≫ transferPullbackCongr hc ≪≫
      (transferPullbackCompIso pW.hom j.hom).symm ≪≫
      Functor.isoWhiskerRight (sheafTensorTransferIso j.hom) _⟩,
      fun A A' hA' => bijective_map_transferPullback pW.hom d ε _ hsq A hA'⟩
  obtain ⟨M₀, hM₀, hiso⟩ := exists_iso_of_local_essImage T (IsHolonomicDModule (X := B.obj))
    (@Functor.obj B.obj.left.Opens _ S.obj.left.Opens _ (Opens.map (toSchemeHom p).base))
    IsAffineOpen (fun i => V (x₀ i))
    (fun _ _ h => (toSchemeHom p).preimage_mono h) hcov (fun _ _ => rfl) (fun i => hV _)
    (fun _ _ h h' => h.inf h') (fun W M hW hM => hhol W hW M hM)
    (fun A hA => (IsHolonomicDModule (X := B.obj)).prop_product hA)
    (fun A hA => (IsHolonomicDModule (X := B.obj)).prop_product hA)
    (fun f hA hB => isHolonomicDModule_kernel f hA hB)
    (fun (W : B.obj.left.Opens) A A' f _ _ _ hf O hO => by
      obtain ⟨pW, ⟨eW⟩, -⟩ := key W
      exact bijective_map_app_of_square (openInclusion B W).hom _ T eW
        (Scheme.Opens.opensRange_ι _) (Scheme.Opens.opensRange_ι _) f hf hO)
    (fun (W : B.obj.left.Opens) A A' hW hA hA' => by
      obtain ⟨pW, ⟨eW⟩, hff⟩ := key W
      have := (restrictOpen B W).property.1
      exact bijective_map_comp_unit_of_square eW
        (bijective_restrictDModules_map_of_eq _ (Scheme.Opens.opensRange_ι _))
        (bijective_restrictDModules_map_of_eq _ (Scheme.Opens.opensRange_ι _))
        (fun _ _ f hf => isIso_restrictDModules_map_of_bijective
          (openInclusion S (toSchemeHom p ⁻¹ᵁ W)).hom f fun O hO => hf O
            (hO.trans (Scheme.Opens.opensRange_ι _).le)) A A' (hff _ _
          (isQuasicoherentDModule_restrictDModules _ (hhol W hW A' hA').isQuasicoherent)))
    (fun i => M (x₀ i)) (fun i => hM _) a ha
  exact ⟨M₀, hM₀, hiso⟩

end SatakePackage.LanglandsSatake

end
