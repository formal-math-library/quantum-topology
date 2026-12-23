import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutInputs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutParts

/-!
# Cuts along a smooth map to a curve

Let `π : T ⟶ S` be a map to a smooth curve which is smooth of some relative dimension on each
member of a finite disjoint open cover of `T`, and let `s` be a function on `T` invertible exactly
off the fibre over a point. For the sequence `O ⟶ O[1/s] ⟶ cut O` the connecting class is
bijective on classes with values in modules with constant direct image, and some class from `O` to
the cut is universal among the modules on the fibre.

## Main results

* `LanglandsSatake.bijective_cutSequence_extClass_comp`
* `LanglandsSatake.exists_universal_cutSequence`
-/

universe w w' u t

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry TopologicalSpace DerivedCategory
  Abelian ClassicalLanglands SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k]

/-- A rational point over the point of a cartesian square lifts to its corner. -/
theorem exists_point_lift_of_isPullback {T₀ T S : SmoothVariety k} {i : T₀ ⟶ T} {f : T₀ ⟶ point}
    {π : T ⟶ S} {p : point ⟶ S}
    (h : IsPullback (toSchemeHom i) (toSchemeHom f) (toSchemeHom π) (toSchemeHom p))
    (x : point ⟶ T) (hx : x ≫ π = p) : ∃ x', x' ≫ i = x := by
  have w : toSchemeHom x ≫ toSchemeHom π = 𝟙 _ ≫ toSchemeHom p := by
    rw [Category.id_comp]; exact congrArg toSchemeHom hx
  refine ⟨ObjectProperty.homMk (Over.homMk (h.lift (toSchemeHom x) (𝟙 _) w) ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_fst _ _ w))⟩
  rw [← Over.w i.hom, ← Category.assoc, h.lift_fst _ _ w]
  exact Over.w x.hom

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T S : SmoothVariety k}
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]
  [SmoothOfRelativeDimension 1 S.obj.hom] (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
  (hp₀ : toSchemeHom p ⁻¹ᵁ U₀ = ⊥) (hpcov : ∀ y : point ⟶ S, pointImage y ∉ U₀ → y = p)
  (s : Γ(T.obj.left, ⊤)) (hs : T.obj.left.basicOpen s = toSchemeHom π ⁻¹ᵁ U₀) {ι : Type t}
  [Finite ι] {V : ι → SmoothVariety k} (j : ∀ n, V n ⟶ T)
  [∀ n, IsOpenImmersion (toSchemeHom (j n))]
  (hdisj : Pairwise fun n n' =>
    (toSchemeHom (j n)).opensRange ⊓ (toSchemeHom (j n')).opensRange = ⊥)
  (hcov : ⨆ n, (toSchemeHom (j n)).opensRange = ⊤) (e : ι → ℕ)
  [∀ n, SmoothOfRelativeDimension (e n) (j n ≫ π).hom.left]

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))] in
/-- A variety smooth of relative dimension `d` over a curve is smooth of dimension `d + 1`. -/
theorem smoothOfRelativeDimension_of_curve {V' : SmoothVariety k} (f : V' ⟶ S) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left] : SmoothOfRelativeDimension (d + 1) V'.obj.hom :=
  Over.w f.hom ▸ smoothOfRelativeDimension_comp (n := d) (m := 1) _ _

omit [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))] [Finite ι] in
include I e in
/-- The functions of `T` are, on each member of the cover, inverse images from the point. -/
theorem exists_pull_structureModule_iso (n : ι) :
    ∃ W : Hol.{w} (point (k := k)), Nonempty ((I.operations.pull (j n)).obj
        (⟨(singleFunctor _ 0).obj (structureModule T.obj),
          holonomicComplexes_single _ isHolonomicDModule_structureModule⟩ : Hol.{w} T) ≅
      ((I.operations.pull (j n ≫ π)).obj
        ((I.operations.pull (toPoint S)).obj W))⟦(-(2 * e n : ℤ))⟧) := by
  have := T.property.1
  have := (V n).property.1
  have := (V n).property.2.2
  have : IsOpenImmersion (j n).hom.left := ‹∀ n, IsOpenImmersion (toSchemeHom (j n))› n
  have := smoothOfRelativeDimension_of_curve (j n ≫ π) (e n)
  obtain ⟨c⟩ := nonempty_shriekPullback_structureModule_iso (j n).hom 0
  obtain ⟨W, ⟨a⟩⟩ := exists_structureModule_iso_pull_pull I (j n ≫ π) (e n + 1) (-(2 * e n : ℤ))
  exact ⟨W, ⟨(holonomicComplexes (V n).obj).ι.preimageIso
    (c ≪≫ (shiftFunctorZero _ ℤ).app _) ≪≫ a⟩⟩

omit [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Classes from the modules vanishing off the zeros of `s` to a localisation vanish. -/
theorem subsingleton_ext_localisation {C K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hC : IsHolonomicDModule C) (hU : IsZeroOn C (T.obj.left.basicOpen s)) (n : ℕ) :
    letI := T.property.1
    Subsingleton (Ext C ((localisation s).obj K) n) := by
  have := T.property.1
  have := isIso_localisationUnit_localisation (K := K) s
  have := enoughInjectives_differentialOperatorSheaf T.obj
  exact subsingleton_of_forall_eq 0 fun x => ext_eq_zero_of_isZero_obj
    (localisationUnit s) (isZero_localisation_of_isZeroOn s hC.isQuasicoherent hU) x

omit [SmoothOfRelativeDimension 1 S.obj.hom] in
include hp₀ hpcov in
/-- The counit at the point is the part supported off `U₀`. -/
theorem isSupportPart_counit_point (M : Hol.{w} S) :
    IsSupportPart I.operations U₀ ((I.operations.bangAdj p).counit.app M) :=
  isSupportPart_counit I.operations p hp₀
    (fun y hy => ⟨𝟙 point, by rw [Category.id_comp, hpcov y hy]⟩)
    (fun C hC => IsZero.of_full_of_faithful_of_isZero (holonomicComplexes S.obj).ι C
      (isZero_of_shriekPullback_at_points C.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero
          (X := (I.operations.pull x).obj C) (hC x))) M

include I hp₀ hpcov hs hdisj hcov e in
/-- **The connecting class of the cut of `O`** is bijective on classes with values in modules with
constant direct image. -/
theorem bijective_cutSequence_extClass_comp [(I.operations.pull (toPoint S)).Full]
    [(I.operations.pull (toPoint S)).Faithful] {V₀ : ι → SmoothVariety k} (i : ∀ n, V₀ n ⟶ V n)
    (h : ∀ n, IsPullback (toSchemeHom (i n)) (toSchemeHom (toPoint (V₀ n)))
      (toSchemeHom (j n ≫ π)) (toSchemeHom p))
    [letI := T.property.1; Mono ((localisationUnit s).app (structureModule T.obj))]
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    (hKc : constantObjects I.operations S ((I.operations.push π).obj
      ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩)) (m : ℕ) :
    letI := T.property.1
    Function.Bijective fun x : Ext (structureModule T.obj) K m =>
      (shortExact_cutSequence (K := structureModule T.obj) s).extClass.comp x (add_comm 1 m) := by
  have := T.property.1
  have hO : IsHolonomicDModule (structureModule T.obj) := isHolonomicDModule_structureModule
  obtain ⟨hG, hC⟩ := isHolonomicDModule_localisation_cutTarget s hO
  have : ∀ n, IsClosedImmersion (toSchemeHom (i n)) := fun n =>
    MorphismProperty.of_isPullback (h n).flip inferInstance
  have hd : ∀ n, SmoothOfRelativeDimension (e n) (toPoint (V₀ n)).hom.left := fun n =>
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := e n)).of_isPullback (h n) inferInstance
  choose W hW using exists_pull_structureModule_iso I π j e
  have hzero : IsZeroOn ((cutTarget s).obj (structureModule T.obj)) (toSchemeHom π ⁻¹ᵁ U₀) := by
    rw [← hs]
    exact isZeroOn_basicOpen_of_isZero_localisation s
      (isZero_localisation_cutTarget (K := structureModule T.obj) s)
  have hext : ∀ C, IsHolonomicDModule C → IsZeroOn C (toSchemeHom π ⁻¹ᵁ U₀) →
      ∀ n, Subsingleton (Ext C ((localisation s).obj (structureModule T.obj)) n) := by
    rw [← hs]
    exact fun C hC' hU n => subsingleton_ext_localisation s hC' hU n
  refine bijective_extClass_comp_of_parts I j hdisj hcov (U := toSchemeHom π ⁻¹ᵁ U₀) π p i h
    (fun n => -(2 * e n : ℤ))
    (fun n => (nonempty_shift_pull_adjunction_push I (j n ≫ π) (e n)).some)
    (fun n => haveI := hd n; (nonempty_shift_pull_adjunction_push I (toPoint (V₀ n)) (e n)).some)
    (fun n => isSupportPart_counit I.operations (i n) ?_ (fun x hx => ?_) (fun C hC' =>
      IsZero.of_full_of_faithful_of_isZero (holonomicComplexes (V n).obj).ι C
        (isZero_of_shriekPullback_at_points C.property fun x =>
          (holonomicComplexes (point (k := k)).obj).ι.map_isZero
            (X := (I.operations.pull x).obj C) (hC' x))))
    (A := ShortComplex.mk _ _ ((localisationUnit_comp_cutQuotient s (structureModule T.obj))))
    (shortExact_cutSequence (K := structureModule T.obj) s) hO hG hC
    hzero hext
    (A₀ := fun n => (I.operations.pull (toPoint S)).obj (W n))
    (fun n => ⟨W n, ⟨Iso.refl _⟩⟩) (fun n => (hW n).some) hK hKc m
  · change toSchemeHom (i n ≫ j n ≫ π) ⁻¹ᵁ U₀ = ⊥
    rw [show toSchemeHom (i n ≫ j n ≫ π) = toSchemeHom (toPoint (V₀ n)) ≫ toSchemeHom p from
        (h n).w,
      Scheme.Hom.comp_preimage, hp₀, Scheme.Hom.preimage_bot]
  · exact exists_point_lift_of_isPullback (h n) x (hpcov _ hx)

include I hp₀ hpcov hs hdisj hcov e in
/-- **A universal class from `O` to its cut.** -/
theorem exists_universal_cutSequence
    [letI := T.property.1; Mono ((localisationUnit s).app (structureModule T.obj))] :
    letI := T.property.1
    ∃ c : Ext (structureModule T.obj) ((cutTarget s).obj (structureModule T.obj)) 1,
      ∀ N, IsHolonomicDModule N → IsZeroOn N (T.obj.left.basicOpen s) → ∀ n,
        Function.Bijective fun f : Ext ((cutTarget s).obj (structureModule T.obj)) N n =>
          c.comp f (add_comm 1 n) := by
  have := T.property.1
  have hO : IsHolonomicDModule (structureModule T.obj) := isHolonomicDModule_structureModule
  obtain ⟨hG, hC⟩ := isHolonomicDModule_localisation_cutTarget s hO
  choose W hW using exists_pull_structureModule_iso I π j e
  have hzero : IsZeroOn ((cutTarget s).obj (structureModule T.obj)) (toSchemeHom π ⁻¹ᵁ U₀) := by
    rw [← hs]
    exact isZeroOn_basicOpen_of_isZero_localisation s
      (isZero_localisation_cutTarget (K := structureModule T.obj) s)
  have hext : ∀ C, IsHolonomicDModule C → IsZeroOn C (toSchemeHom π ⁻¹ᵁ U₀) →
      ∀ n, Subsingleton (Ext C ((localisation s).obj (structureModule T.obj)) n) := by
    rw [← hs]
    exact fun C hC' hU n => subsingleton_ext_localisation s hC' hU n
  rw [hs]
  exact exists_universal_cut_of_parts I j hdisj hcov π p
    (isSupportPart_counit_point I p hp₀ hpcov) (fun n => -(2 * e n : ℤ))
    (fun n => (nonempty_shift_pull_adjunction_push I (j n ≫ π) (e n)).some)
    (nonempty_shift_pull_toPoint_adjunction_push I S 1).some W
    (A := ShortComplex.mk _ _ ((localisationUnit_comp_cutQuotient s (structureModule T.obj))))
    (shortExact_cutSequence (K := structureModule T.obj) s) hO hG hC
    hzero hext
    (fun n => (hW n).some)

end SatakePackage.LanglandsSatake

end
