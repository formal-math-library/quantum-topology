import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LeftInverseClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RationalSliceZeros
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SectionLeftInverse
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorLeftUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationLocal

/-!
# The direct image from a slice is bijective on classes

On a curve of parameters with a function `r` whose only zero is a rational point, the direct image
`N ↦ pr^* N ⊗ O[1/r]/O` from the slice over the point is the product with `O[1/r]/O`, the direct
image of the point.  So the derived inverse image along the slice, one degree down, undoes it
naturally on all modules, and it is bijective on the classes of holonomic modules, as inverse
image is injective on maps between direct images from the slice.

## Main results

* `LanglandsSatake.nonempty_sliceImage_leftInverse`: the left inverse.
* `LanglandsSatake.injective_map_derivedInverseImage_sliceImage`: its injectivity.
* `LanglandsSatake.bijective_mapExactFunctor_sliceImage`: bijectivity on classes.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A right adjoint is injective on maps between images of the left one when the unit is
invertible. -/
theorem injective_map_of_isIso_unit {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) [IsIso adj.unit] {a b : C} :
    Function.Injective fun f : F.obj a ⟶ F.obj b => G.map f := by
  intro f g h
  obtain ⟨u, rfl⟩ := adj.fullyFaithfulLOfIsIsoUnit.map_surjective f
  obtain ⟨v, rfl⟩ := adj.fullyFaithfulLOfIsIsoUnit.map_surjective g
  refine congrArg F.map ((cancel_mono (adj.unit.app b)).1 ?_)
  exact (adj.unit.naturality u).trans ((congrArg (adj.unit.app a ≫ ·) h).trans
    (adj.unit.naturality v).symm)

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) (φ : R →ₐ[k] k) {r : R}
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)

attribute [local instance] SheafOfModules.hasExt

/-- A function of the parameters as a section on their spectrum. -/
abbrev baseFunction (r : R) : Γ((baseOver k R).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv r

omit [IsAlgClosed k] [Algebra.Smooth k R] [CharZero k] in
/-- A derived inverse image into a component of relative dimension `-1` from the extraordinary
inverse image. -/
theorem nonempty_derivedInverseImage_iso_shift {A B : Over (Spec (CommRingCat.of k))}
    [Smooth A.hom] [Smooth B.hom] [QuasiCompact A.hom] (f : A ⟶ B)
    (h : ⊤ ≤ dimensionPairLocus f (0, 1))
    {Q : SheafOfModules.{u} (differentialOperatorSheaf B)}
    {O : SheafOfModules.{u} (differentialOperatorSheaf A)}
    (β : (shriekPullback f).obj ((singleFunctor _ 0).obj Q) ≅ (singleFunctor _ 0).obj O) :
    Nonempty ((derivedInverseImage f).obj ((singleFunctor _ 0).obj Q) ≅
      ((singleFunctor _ 0).obj O)⟦(1 : ℤ)⟧) :=
  ⟨(shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by omega)).symm.app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (eqToIso (congrArg
        (fun m : ℤ => (shiftFunctor _ m).obj
          ((derivedInverseImage f).obj ((singleFunctor _ 0).obj Q)))
        (by norm_num : (-1 : ℤ) = ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))) ≪≫
      ((shriekPullbackShiftIso f h).app _).symm ≪≫ β)⟩

omit [Algebra.Smooth k R] in
include I in
/-- `O[1/s]/O` restricted to a point section of a curve is the functions in degree one: the spaces
given as ones over the field, as the kernel is slow to unfold varieties of parameters. -/
theorem nonempty_derivedInverseImage_localQuotient_iso {T S : SmoothVariety k}
    {A B : Over (Spec (CommRingCat.of k))} [Smooth A.hom] [Smooth B.hom] (hA : T.obj = A)
    (hB : S.obj = B) {g : A ⟶ B} (e : T ⟶ S) (c : S ⟶ T) (hg : e.hom ≍ g) (hc : e ≫ c = 𝟙 T)
    [IsClosedImmersion (toSchemeHom e)] [SmoothOfRelativeDimension 1 (toSchemeHom c)]
    (hA₀ : SmoothOfRelativeDimension 0 A.hom) (hB₁ : SmoothOfRelativeDimension 1 B.hom)
    (s : Γ(B.left, ⊤)) (hs : g.left ⁻¹ᵁ B.left.basicOpen s = ⊥)
    (hscov : ∀ t : Γ(S.obj.left, ⊤), t ≍ s → ∀ x : point ⟶ S,
      pointImage x ∉ S.obj.left.basicOpen t → ∃ x', x' ≫ e = x) :
    Nonempty ((derivedInverseImage g).obj ((singleFunctor _ 0).obj (localQuotient s)) ≅
      ((singleFunctor _ 0).obj (structureModule A))⟦(1 : ℤ)⟧) := by
  subst hA hB
  cases hg
  have : Smooth c.hom.left :=
    haveI : SmoothOfRelativeDimension 1 c.hom.left :=
      ‹SmoothOfRelativeDimension 1 (toSchemeHom c)›
    SmoothOfRelativeDimension.smooth 1 _
  have : QuasiCompact T.obj.hom := T.property.2.2
  have : IsSeparated T.obj.hom := T.property.2.1
  have : QuasiCompact S.obj.hom := S.property.2.2
  have : IsSeparated S.obj.hom := S.property.2.1
  have hO : IsHolonomicDModule (structureModule T.obj) := isHolonomicDModule_structureModule
  have hOS : IsHolonomicDModule (structureModule S.obj) := isHolonomicDModule_structureModule
  obtain ⟨e₁⟩ := nonempty_holPull_section_iso I e c hc 1 (holonomicComplexes_single _ hO)
  let e₂ : (shriekPullback e.hom).obj ((singleFunctor _ 0).obj (structureModule S.obj)) ≅
      (singleFunctor _ (1 : ℤ)).obj (structureModule T.obj) :=
    (shriekPullback e.hom).mapIso ((singleFunctor _ 0).mapIso
      (transferPullbackEvalIso c.hom).symm) ≪≫ e₁
  have hscov' := hscov s HEq.rfl
  have := mono_localisationUnit_of_shriekPullback I e s hs hscov' hOS e₂
  obtain ⟨a⟩ := nonempty_cutTarget_iso_pushforward I e s hs hscov' hOS e₂
  obtain ⟨b⟩ := nonempty_shriekPullback_pushforward_iso I e hO
  let u : localQuotient s ≅ (pushforwardDModule e.hom).obj (structureModule T.obj) :=
    (tensorFunctorLeftUnit (X := S.obj)).app _ ≪≫ a
  exact nonempty_derivedInverseImage_iso_shift e.hom (fun _ _ =>
    ⟨(dimensionLocus_eq_top_of_smoothOfRelativeDimension 0).ge trivial,
      (dimensionLocus_eq_top_of_smoothOfRelativeDimension 1).ge trivial⟩)
    ((shriekPullback e.hom).mapIso ((singleFunctor _ 0).mapIso u) ≪≫ b)

include I h0 huniq hd in
/-- `O[1/r]/O` restricted to the point is the functions in degree one. -/
theorem nonempty_derivedInverseImage_cutQuotient_iso :
    Nonempty ((derivedInverseImage (baseMap k φ)).obj ((singleFunctor _ 0).obj
        (localQuotient (baseFunction (k := k) r))) ≅
      ((singleFunctor _ 0).obj (structureModule (baseOver k k)))⟦(1 : ℤ)⟧) := by
  let S := parameterVariety k R
  let T := parameterVariety k k
  let e : T ⟶ S := ObjectProperty.homMk (baseMap k φ)
  let c : S ⟶ T := ObjectProperty.homMk (baseMap k (Algebra.ofId k R))
  have hc : e ≫ c = 𝟙 T := ObjectProperty.hom_ext _ (by
    refine (baseMap_comp_baseMap (Algebra.ofId k R) φ).trans (Over.OverMorphism.ext ?_)
    rw [show φ.comp (Algebra.ofId k R) = AlgHom.id k k from AlgHom.ext fun x => φ.commutes x]
    exact Spec.map_id _)
  have : IsClosedImmersion (toSchemeHom e) :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap k R x, φ.commutes x⟩
  have : SmoothOfRelativeDimension 1 (toSchemeHom c) := hd
  have hT₀ : SmoothOfRelativeDimension 0 (baseOver k k).hom := by
    rw [show (baseOver k k).hom = 𝟙 (Spec (CommRingCat.of k)) from Spec.map_id _]
    exact inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of k))))
  have hT : Smooth (@baseOver k _ k _ (Algebra.id k)).hom := T.property.1
  have hS : Smooth (baseOver k R).hom := S.property.1
  refine nonempty_derivedInverseImage_localQuotient_iso I (A := @baseOver k _ k _ (Algebra.id k))
      (B := baseOver k R)
    rfl rfl e c HEq.rfl hc hT₀ hd _ ?_ fun t ht x hx => ?_
  · refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_)
    have hz' : (baseMap k φ).left z ∈ PrimeSpectrum.basicOpen r :=
      (basicOpen_eq_of_affine (R := CommRingCat.of R) r).le hz
    exact hz' (by
      change φ r ∈ z.asIdeal
      rw [h0]
      exact Submodule.zero_mem _)
  · cases ht
    obtain ⟨φ', hφ'⟩ := exists_algHom_of_point (Z := (point (k := k)).obj)
      (x := (𝟙 _ : Spec (CommRingCat.of k) ⟶ (point (k := k)).obj.left)) (K := R)
      ((Category.id_comp _).trans (Spec.map_id (CommRingCat.of k)).symm) x.hom
    replace hφ' := (Category.id_comp _).symm.trans hφ'
    obtain rfl : φ' = φ := huniq φ' (by
      by_contra h
      refine hx ((basicOpen_eq_of_affine (R := CommRingCat.of R) r).ge ?_)
      refine Eq.subst (motive := fun y => y ∈ PrimeSpectrum.basicOpen r)
        (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) =>
          f (default : PrimeSpectrum k)) hφ').symm ?_
      intro hm
      have hm' : φ' r ∈ (default : PrimeSpectrum k).asIdeal := hm
      exact h (by simpa [Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal] using hm'))
    refine ⟨ObjectProperty.homMk (toBaseOver (point (k := k)).obj), ObjectProperty.hom_ext _ ?_⟩
    refine Over.OverMorphism.ext (Eq.trans ?_ hφ'.symm)
    exact Category.id_comp _

omit [IsAlgClosed k] in
include I in
/-- **Inverse image along a closed immersion is injective** between direct images of holonomic
modules. -/
theorem injective_map_derivedInverseImage_of_iso_pushforward {X W : SmoothVariety k} (i : X ⟶ W)
    [IsClosedImmersion (toSchemeHom i)] [Smooth X.obj.hom] [Smooth W.obj.hom]
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) {M' N' : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (eM : M' ≅ (pushforwardDModule i.hom).obj M) (eN : N' ≅ (pushforwardDModule i.hom).obj N)
    (n : ℤ) :
    Function.Injective fun f : (singleFunctor _ 0).obj M' ⟶ ((singleFunctor _ 0).obj N')⟦n⟧ =>
      (derivedInverseImage i.hom).map f := by
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  have := X.property.2.2
  obtain ⟨adj, _⟩ := I.closedAdj i ‹_›
  obtain ⟨sM⟩ := nonempty_directImage_singleObj_iso i.hom M
  obtain ⟨sN⟩ := nonempty_directImage_singleObj_iso i.hom N
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_single _ hM⟩
  let N₀ : Hol.{w} X := ⟨_, holonomicComplexes_single _ hN⟩
  let a := (singleFunctor _ 0).mapIso eM ≪≫ sM.symm
  let b := (shiftFunctor _ n).mapIso ((singleFunctor _ 0).mapIso eN ≪≫ sN.symm) ≪≫
    ((directImage i.hom).commShiftIso n).symm.app _ ≪≫
    (directImage i.hom).mapIso (((holonomicComplexes X.obj).ι.commShiftIso n).app N₀).symm
  intro f g hfg
  have hfg' : (shriekPullback i.hom).map f = (shriekPullback i.hom).map g :=
    haveI : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
    congrArg (componentShift (differentialOperatorSheaf X.obj)
      (pairwise_disjoint_dimensionPairLocus i.hom) (iSup_dimensionPairLocus i.hom)
        fun p => (p.1 : ℤ) - p.2).map hfg
  apply (a.homCongr b).injective
  let f₀ : (P.holPush i).obj M₀ ⟶ (P.holPush i).obj (N₀⟦n⟧) :=
    ObjectProperty.homMk (a.homCongr b f)
  let g₀ : (P.holPush i).obj M₀ ⟶ (P.holPush i).obj (N₀⟦n⟧) :=
    ObjectProperty.homMk (a.homCongr b g)
  have h : (P.holPull i).map f₀ = (P.holPull i).map g₀ :=
    (holonomicComplexes X.obj).ι.map_injective (show (shriekPullback i.hom).map (a.homCongr b f) =
      (shriekPullback i.hom).map (a.homCongr b g) by simp [Iso.homCongr, hfg'])
  exact congrArg (fun t => (holonomicComplexes W.obj).ι.map t)
    (injective_map_of_isIso_unit adj h)

omit [Algebra.Smooth k R] in
include I in
/-- The direct image from the zeros of a function is the direct image along them: the spaces and
maps given as ones over the field, as the kernel is slow to unfold a product of varieties. -/
theorem nonempty_sliceImage_iso_pushforward_of_eq {T₀ T : SmoothVariety k}
    {Y : Over (Spec (CommRingCat.of k))} [Smooth T₀.obj.hom] [Smooth Y.hom] (hY : T.obj = Y)
    {i₀ : T₀.obj ⟶ Y} {r₀ : Y ⟶ T₀.obj} (i : T₀ ⟶ T) (p : T ⟶ T₀) (hi : i.hom ≍ i₀)
    (hp : p.hom ≍ r₀) (hip : i ≫ p = 𝟙 T₀) [IsClosedImmersion (toSchemeHom i)]
    [SmoothOfRelativeDimension 1 (toSchemeHom p)] (s : Γ(Y.left, ⊤))
    (hs : i₀.left ⁻¹ᵁ Y.left.basicOpen s = ⊥)
    (hscov : ∀ t : Γ(T.obj.left, ⊤), t ≍ s → ∀ x : point ⟶ T,
      pointImage x ∉ T.obj.left.basicOpen t → ∃ x', x' ≫ i = x)
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hM : IsHolonomicDModule M) :
    Nonempty ((sliceImage r₀ s).obj M ≅ (pushforwardDModule i₀).obj M) := by
  subst hY
  cases hi
  cases hp
  have : Smooth p.hom.left :=
    haveI : SmoothOfRelativeDimension 1 p.hom.left :=
      ‹SmoothOfRelativeDimension 1 (toSchemeHom p)›
    SmoothOfRelativeDimension.smooth 1 _
  have hK := isHolonomicDModule_transferPullback p.hom hM
  obtain ⟨e⟩ := nonempty_holPull_section_iso I i p hip 1 (holonomicComplexes_single _ hM)
  have hm := mono_localisationUnit_of_shriekPullback I i s hs (hscov s HEq.rfl) hK e
  obtain ⟨a⟩ := nonempty_cutTarget_iso_pushforward I i s hs (hscov s HEq.rfl) hK e
  unfold sliceImage
  rw [Functor.comp_obj]
  exact ⟨a⟩

omit [IsAlgClosed k] [Algebra.Smooth k R] in
include I in
/-- Inverse image along a closed immersion is injective between modules that are direct images
along it, at a space equal to the target. -/
theorem injective_map_derivedInverseImage_of_eq {X W : SmoothVariety k}
    {Y : Over (Spec (CommRingCat.of k))} (i : X ⟶ W) [IsClosedImmersion (toSchemeHom i)]
    [Smooth X.obj.hom] [Smooth Y.hom] (hY : W.obj = Y) {i₀ : X.obj ⟶ Y} (hi : i.hom ≍ i₀)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) {M' N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (eM : M' ≅ (pushforwardDModule i₀).obj M) (eN : N' ≅ (pushforwardDModule i₀).obj N) (n : ℤ) :
    Function.Injective fun f : (singleFunctor _ 0).obj M' ⟶ ((singleFunctor _ 0).obj N')⟦n⟧ =>
      (derivedInverseImage i₀).map f := by
  subst hY
  cases hi
  exact injective_map_derivedInverseImage_of_iso_pushforward I i hM hN eM eN n

variable (X : SmoothVariety k) [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom]

omit [IsAlgClosed k] [Algebra.Smooth k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom] in
/-- The direct image from a slice is inverse image tensored with that of the quotient. -/
theorem nonempty_sliceImage_iso_pullback_comp_tensor {Z A B : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [Smooth A.hom] [Smooth B.hom] (p : Z ⟶ A) (q : Z ⟶ B) (r₀ : Γ(B.left, ⊤)) :
    Nonempty (sliceImage p (q.left.appTop r₀) ≅ (transferBimodule p).sheafTensorOnSheaves ⋙
      (tensorFunctor Z).flip.obj
        ((transferBimodule q).sheafTensorOnSheaves.obj (localQuotient r₀))) :=
  have h : sliceImage p (q.left.appTop r₀) = (transferBimodule p).sheafTensorOnSheaves ⋙
      (tensorFunctor Z).flip.obj (localQuotient (q.left.appTop r₀)) := rfl
  have a : Nonempty ((transferBimodule q).sheafTensorOnSheaves.obj (localQuotient r₀) ≅
      localQuotient (q.left.appTop r₀)) :=
    ⟨@asIso _ _ _ _ (cutQuotientPullback q r₀) (isIso_cutQuotientPullback q r₀)⟩
  have key : ∀ {Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
      (Q' : SheafOfModules.{u} (differentialOperatorSheaf Z)), (Q ≅ Q') →
      Nonempty ((transferBimodule p).sheafTensorOnSheaves ⋙ (tensorFunctor Z).flip.obj Q' ≅
        (transferBimodule p).sheafTensorOnSheaves ⋙ (tensorFunctor Z).flip.obj Q) :=
    fun _ b => ⟨Functor.isoWhiskerLeft _ ((tensorFunctor Z).flip.mapIso b).symm⟩
  a.elim fun a => (key _ a).map fun b => eqToIso h ≪≫ b

omit [IsAlgClosed k] [Algebra.Smooth k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom] in
/-- The direct image from a slice of a product is the external product with the quotient on the
second factor. -/
theorem nonempty_sliceImage_iso_externalProduct_flip {A B : Over (Spec (CommRingCat.of k))}
    [Smooth A.hom] [Smooth B.hom] [Smooth (A ⨯ B).hom] (r₀ : Γ(B.left, ⊤))
    {s₀ : Γ((A ⨯ B).left, ⊤)} (hs₀ : (prod.snd : A ⨯ B ⟶ B).left.appTop r₀ = s₀) :
    Nonempty (sliceImage (prod.fst : A ⨯ B ⟶ A) s₀ ≅
      (externalProduct A B).flip.obj (localQuotient r₀)) := by
  subst hs₀
  obtain ⟨σ⟩ := nonempty_externalProduct_flip_obj_iso (X := A) (Y := B) (localQuotient r₀)
  exact (nonempty_sliceImage_iso_pullback_comp_tensor (prod.fst : A ⨯ B ⟶ A)
    (prod.snd : A ⨯ B ⟶ B) r₀).map fun e => e ≪≫ σ.symm

include I h0 huniq hd in
/-- **The left inverse of the direct image from a slice.** -/
theorem nonempty_sliceImage_leftInverse :
    Nonempty (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r) ⋙
        singleFunctor _ 0 ⋙ derivedInverseImage (rationalSlice φ X.obj) ⋙
          shiftFunctor _ (-1 : ℤ) ≅ singleFunctor _ 0) := by
  have hS : Smooth (baseOver k R).hom := (parameterVariety k R).property.1
  have hT : Smooth (baseOver k k).hom := (parameterVariety k k).property.1
  have : IsIso (baseOver k k).hom := by
    rw [show (baseOver k k).hom = 𝟙 _ from Spec.map_id _]
    infer_instance
  obtain ⟨b⟩ := nonempty_derivedInverseImage_cutQuotient_iso I φ h0 huniq hd
  let H := homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (baseOver k k))) 0
  obtain ⟨η⟩ := nonempty_sectionPullback_leftInverse (X := X.obj) (baseMap k φ)
    (localQuotient (baseFunction (k := k) r))
    ⟨(homologyFunctor _ (-1 : ℤ)).mapIso b ≪≫ ((H.shiftIso (1 : ℤ) (-1) 0 (by omega)).app _) ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _⟩
    fun i hi => (isZero_homology_singleFunctor_obj _ (show i + 1 ≠ 0 by omega)).of_iso
      ((homologyFunctor _ i).mapIso b ≪≫ (H.shiftIso (1 : ℤ) i (i + 1) (by omega)).app _)
  obtain ⟨τ⟩ := nonempty_sliceImage_iso_externalProduct_flip (A := X.obj) (B := baseOver k R)
    (baseFunction (k := k) r) (s₀ := parameterFunction X.obj r) rfl
  have hs : baseSection (X := X.obj) (baseMap k φ) = rationalSlice φ X.obj := by
    refine congrArg (fun t => prod.lift (𝟙 X.obj) (t ≫ baseMap k φ)) (Over.OverMorphism.ext ?_)
    simp [toBaseHom, toBaseOver]
  rw [hs] at η
  exact ⟨Functor.isoWhiskerRight τ _ ≪≫ η⟩

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N)

include I h0 huniq hd hM in
/-- The direct image from a slice is the direct image along it. -/
theorem nonempty_sliceImage_iso_pushforward :
    Nonempty ((sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj M ≅
      (pushforwardDModule (rationalSlice φ X.obj)).obj M) := by
  let S := parameterVariety k R
  let i : X ⟶ prodVariety X S := ObjectProperty.homMk (rationalSlice φ X.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  have : SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst X S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety X S).flip hd
  exact nonempty_sliceImage_iso_pushforward_of_eq I (T := prodVariety X S)
    (Y := X.obj ⨯ baseOver k R) rfl i (prodVarietyFst X S) HEq.rfl HEq.rfl
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) _ (preimage_rationalSlice_basicOpen φ h0 X.obj)
    (fun t ht => by cases ht; exact exists_comp_rationalSlice_eq φ huniq X) hM

include I h0 huniq hd hM hN in
/-- **The inverse image along the slice is injective** between direct images of holonomic
modules. -/
theorem injective_map_derivedInverseImage_sliceImage (n : ℤ) :
    Function.Injective fun f : (singleFunctor _ 0).obj ((sliceImage
          (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj M) ⟶
        ((singleFunctor _ 0).obj ((sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _)
          (parameterFunction X.obj r)).obj N))⟦n⟧ =>
      (derivedInverseImage (rationalSlice φ X.obj)).map f := by
  let eM := (nonempty_sliceImage_iso_pushforward I φ h0 huniq hd X hM).some
  let eN := (nonempty_sliceImage_iso_pushforward I φ h0 huniq hd X hN).some
  let i : X ⟶ prodVariety X (parameterVariety k R) := ObjectProperty.homMk (rationalSlice φ X.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  exact injective_map_derivedInverseImage_of_eq I i (W := prodVariety X (parameterVariety k R))
    (Y := X.obj ⨯ baseOver k R) rfl HEq.rfl hM hN eM eN n

variable [(sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).Additive]
  [PreservesFiniteLimits
    (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r))]
  [PreservesFiniteColimits
    (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]

include I h0 huniq hd hM hN in
/-- **The direct image from a slice is bijective on classes of holonomic modules.** -/
theorem bijective_mapExactFunctor_sliceImage (n : ℕ) :
    Function.Bijective fun x : Abelian.Ext M N n => x.mapExactFunctor
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)) := by
  obtain ⟨η⟩ := nonempty_sliceImage_leftInverse I φ h0 huniq hd X
  let := Pretriangulated.shiftFunctorCommShift
    (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))) (-1 : ℤ)
  have := Pretriangulated.isTriangulated_shiftFunctor
    (C := DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))) (-1 : ℤ)
  exact bijective_mapExactFunctor_of_leftInverse
    (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r))
    (derivedInverseImage (rationalSlice φ X.obj) ⋙ shiftFunctor _ (-1 : ℤ)) η
    fun f g hfg => injective_map_derivedInverseImage_sliceImage I φ h0 huniq hd X hM hN n
      ((shiftFunctor _ (-1 : ℤ)).map_injective hfg)

end SatakePackage.LanglandsSatake

end
